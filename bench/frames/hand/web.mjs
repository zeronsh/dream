import { existsSync, readFileSync, statSync } from "node:fs"
import { createServer } from "node:http"
import { join } from "node:path"
import { browse } from "../../../tests/web/browser.mjs"

const [, , built, only = "scene,swarm,filters,damage,passes", turns = "3", small = ""] = process.argv
const here = new URL(".", import.meta.url).pathname
const SETS = {
  scene: { size: "100000 1920 1080", small: "2000 320 200", frames: 400 },
  swarm: { size: "1000000 1920 1080", small: "20000 320 200", frames: 200 },
  filters: { size: "1920 1080", small: "360 240", frames: 300 },
  damage: { size: "40000 1920 1080", small: "2000 320 200", frames: 500 },
  passes: { size: "1920 1080", small: "320 200", frames: 300 },
}
const TYPES = { html: "text/html", js: "text/javascript", wasm: "application/wasm", wgsl: "text/plain" }
const page = body => `<!doctype html><meta charset="utf-8"><link rel="icon" href="data:,"><script src="probe.js"></script><script type="module">${body}</script>`
const PAGES = {
  dream: page(`import { start } from "./page.js"; const app = await start({ args, say: (text, is_error) => (is_error ? console.error : console.log)(text) }); await app.done`),
  hand: page(`import "./web.js"`),
}

const server = createServer((ask, reply) => {
  const [, name, who, file] = new URL(ask.url, "http://localhost").pathname.split("/")
  const says = { "cross-origin-opener-policy": "same-origin", "cross-origin-embedder-policy": "require-corp", "cache-control": "no-store" }
  if (!file) return reply.writeHead(200, { ...says, "content-type": "text/html" }).end(PAGES[who] ?? "")
  const at = file === "probe.js" ? join(here, file) : file === "hand.js" ? join(here, "web.js") : who === "dream" ? join(built, name, file) : join(here, "..", name, file)
  if (!existsSync(at) || !statSync(at).isFile()) return reply.writeHead(404).end()
  reply.writeHead(200, { ...says, "content-type": TYPES[at.split(".").pop()] ?? "application/octet-stream" }).end(readFileSync(at))
})
await new Promise(ready => server.listen(0, "127.0.0.1", ready))

const run = (name, who, args, warm, times, tells) => browse(process.env.DREAM_CHROME ?? "google-chrome", "400,300", async page => {
  await page.open(`http://127.0.0.1:${server.address().port}/${name}/${who}/?args=${encodeURIComponent(args)}&warm=${warm}${times ? "&times" : ""}`)
  const said = () => page.said.join("\n").split("\n")
  for (const end = Date.now() + 80000; !said().includes("end") && !/panic|uncaught|error/i.test(page.said.join("\n").slice(0, 20000)) && Date.now() < end;) await new Promise(done => setTimeout(done, 20))
  if (!said().includes("end")) throw new Error(`${name} ${who}: ${page.said.join("\n").slice(0, 2000)}`)
  return tells ? JSON.parse(await page.value("probe.tell().then(JSON.stringify)")) : JSON.parse(said().find(line => line.startsWith("[")))
}, false)

for (const name of only.split(",")) {
  const set = SETS[name], size = small ? set.small : set.size, frames = small ? 60 : set.frames, warm = small ? 10 : 40
  const last = name === "damage" ? " 40" : ""
  const [a, b] = await Promise.all(["dream", "hand"].map(who => run(name, who, `${set.small} 45 show${last}`, 10, false, false)))
  const off = a.map((x, i) => Math.abs(x - b[i])).filter(Boolean)
  console.log(`${name} ${set.small}, picture 45: ${a.length === b.length ? "" : "DIFFERENT SIZES, "}${off.length} of ${a.length} values differ, ${off.filter(x => x > 2).length} by more than 2, greatest ${off.reduce((x, y) => Math.max(x, y), 0)}`)
  const got = { dream: {}, hand: {} }
  for (let turn = 0; turn < +turns; turn++) for (const who of turn % 2 ? ["hand", "dream"] : ["dream", "hand"]) for (const times of [false, true]) {
    const told = await run(name, who, `${size} ${frames}${last && " -" + last}`, warm, times, true)
    for (const [key, value] of Object.entries(told)) if (times === key.startsWith("kernels") || times === key.startsWith("drawing") || !times) (got[who][key] ??= []).push(value)
  }
  console.log(`${name} ${size}, ${frames} frames, least (middle) of ${turns} turns`)
  console.log("".padEnd(16) + "dream".padStart(26) + "by hand".padStart(26))
  for (const key of Object.keys(got.dream)) console.log(key.padEnd(16) + ["dream", "hand"].map(who => { const all = got[who][key].filter(x => x !== 0 || !/kernels|drawing/.test(key)).sort((x, y) => x - y); return all.length ? `${all[0].toFixed(1)} (${all[all.length >> 1].toFixed(1)})`.padStart(26) : "-".padStart(26) }).join(""))
}
server.close()
