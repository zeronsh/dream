import assert from "node:assert/strict"
import { readFileSync } from "node:fs"
import { join } from "node:path"
import { PATIENCE, browse, serve } from "./browser.mjs"

const DIGITS = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
const [, , dir, ...callers] = process.argv
const map = JSON.parse(readFileSync(join(dir, "steps.wasm.map"), "utf8"))
const own = map.sources.findIndex(name => name.endsWith("steps.dream"))
const marks = []
const now = [0, 0, 0, 0]
for (const part of map.mappings.split(",")) {
  let value = 0, shift = 0, k = 0
  for (const letter of part) {
    const digit = DIGITS.indexOf(letter)
    value |= (digit & 31) << shift
    shift += 5
    if (digit & 32) continue
    now[k++] += value & 1 ? -(value >> 1) : value >> 1
    value = shift = 0
  }
  marks.push({ at: now[0], line: k > 1 && now[1] === own ? now[2] + 1 : 0 })
}
const line_of = at => marks.findLast(m => m.at <= at)?.line ?? 0
const places = frames => frames
  .filter(f => f.functionName.startsWith("$"))
  .map(f => [f.functionName.slice(1), line_of((f.location ?? f).columnNumber)])
  .filter(([, line]) => line > 0)
  .map(([name, line]) => `${name}:${line}`)

const server = await serve(dir)
const address = `http://127.0.0.1:${server.address().port}/`
await browse(process.env.DREAM_CHROME ?? "google-chrome", "400,300", async page => {
  const stops = [], ends = []
  let module
  page.hear("Debugger.scriptParsed", s => { if (s.scriptLanguage === "WebAssembly") module = s })
  page.hear("Debugger.paused", stop => stops.push(stop.callFrames))
  page.hear("Runtime.exceptionThrown", ({ exceptionDetails }) => ends.push(exceptionDetails))
  const wait = async all => {
    for (const end = Date.now() + PATIENCE; all.length === 0; await new Promise(done => setTimeout(done, 10))) assert(Date.now() < end, page.said.join("\n"))
    return all.shift()
  }
  await page.send("Debugger.enable")
  await page.open(address)
  await wait(ends)
  assert.equal(module.sourceMapURL, "steps.wasm.map")
  for (const line of [11, 3, 4, 5]) {
    const { at } = marks.filter(m => m.line === line).reduce((a, b) => a.at < b.at ? a : b)
    const { breakpointId, locations } = await page.send("Debugger.setBreakpointByUrl", { url: module.url, lineNumber: 0, columnNumber: at })
    assert.deepEqual(locations.map(l => line_of(l.columnNumber)), [line])
    page.open(address)
    const stack = places(await wait(stops))
    assert.deepEqual(stack, line === 11 ? callers : [`steps.deepened:${line}`, ...callers])
    await page.send("Debugger.removeBreakpoint", { breakpointId })
    await page.send("Debugger.resume")
    const { stackTrace, exception } = await wait(ends)
    assert.deepEqual(places(stackTrace.callFrames), ["steps.deepened:3", ...callers])
    assert.match(exception.description, /index out of bounds at .*steps\.dream:3:17\n/)
  }
}, false).finally(() => server.close())
console.log("ok")
