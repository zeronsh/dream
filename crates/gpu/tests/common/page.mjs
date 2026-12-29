import { mkdtempSync, rmSync, writeFileSync, writeSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { browse, serve } from "../../../../tests/web/browser.mjs"

const PLACES = 3
let held = Buffer.alloc(0), wake = () => {}, over = false
process.stdin.on("data", part => { held = Buffer.concat([held, part]); wake() })
process.stdin.on("end", () => { over = true; wake() })
async function take(count) {
  while (held.length < count) {
    if (over) return
    await new Promise(done => wake = done)
  }
  const part = held.subarray(0, count)
  held = held.subarray(count)
  return part
}
function put(...parts) {
  for (let part of parts) while (part.length > 0) {
    try { part = part.subarray(writeSync(1, part)) } catch (e) { if (e.code !== "EAGAIN") throw e }
  }
}
const word = k => Buffer.from(new Uint32Array([k]).buffer)

const PAGE = `
let device, layout
const places = []
const bytes = text => Uint8Array.from(atob(text), c => c.charCodeAt(0))
async function open() {
  const adapter = await navigator.gpu?.requestAdapter()
  if (!adapter) return "none"
  device = await adapter.requestDevice()
  return "ready"
}
async function run(code, groups, given, inputs) {
  device.pushErrorScope("validation")
  const module = device.createShaderModule({ code })
  const said = (await module.getCompilationInfo()).messages.filter(m => m.type === "error").map(m => m.lineNum + ": " + m.message)
  if (said.length) { await device.popErrorScope(); return "the browser says " + said.join("; ") }
  const pipeline = device.createComputePipeline({ layout: "auto", compute: { module, entryPoint: "main" } })
  const made = [], entries = []
  const buffer = (data, usage) => {
    const b = device.createBuffer({ size: Math.max(16, data.length + 3 & ~3), usage: usage | GPUBufferUsage.COPY_DST | GPUBufferUsage.COPY_SRC })
    device.queue.writeBuffer(b, 0, data)
    made.push(b)
    return b
  }
  const stores = inputs.map(text => buffer(bytes(text), GPUBufferUsage.STORAGE))
  const is_used = binding => binding === 2 ? /fn main[^]*\\btrouble\\b/.test(code) : code.split(new RegExp("\\\\bb" + binding + "\\\\b")).length > 2
  stores.forEach((buffer, binding) => { if (code.includes("@binding(" + binding + ")") && is_used(binding)) entries.push({ binding, resource: { buffer } }) })
  if (given && code.split(/\\bg\\b/).length > 2) entries.push({ binding: 3, resource: { buffer: buffer(bytes(given), GPUBufferUsage.UNIFORM) } })
  const group = device.createBindGroup({ layout: pipeline.getBindGroupLayout(0), entries })
  const encoder = device.createCommandEncoder()
  const pass = encoder.beginComputePass()
  pass.setPipeline(pipeline)
  pass.setBindGroup(0, group)
  pass.dispatchWorkgroups(...groups)
  pass.end()
  const reads = stores.map(from => {
    const to = device.createBuffer({ size: from.size, usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST })
    encoder.copyBufferToBuffer(from, 0, to, 0, from.size)
    made.push(to)
    return to
  })
  device.queue.submit([encoder.finish()])
  const wrong = await device.popErrorScope()
  if (wrong) return "the browser says " + wrong.message
  const all = []
  for (const r of reads) {
    await r.mapAsync(GPUMapMode.READ)
    let text = ""
    for (const b of new Uint8Array(r.getMappedRange())) text += String.fromCharCode(b)
    all.push(btoa(text))
  }
  made.forEach(b => b.destroy())
  return all
}
`

const dir = mkdtempSync(join(tmpdir(), "dream-gpu-page-"))
writeFileSync(join(dir, "index.html"), `<!doctype html><title>shaders</title><script>${PAGE}</script>`)
const server = await serve(dir)
await browse(process.env.DREAM_CHROME ?? "google-chrome", "200,200", async page => {
  await page.open(`http://127.0.0.1:${server.address().port}/`)
  await page.until("typeof open === 'function' && typeof run === 'function' && document.readyState === 'complete'")
  const works = await page.value("open()") === "ready"
  put(Buffer.from([works ? 1 : 0]))
  if (!works) return
  for (;;) {
    const head = await take(4 * (5 + PLACES))
    if (!head) return
    const [size, x, y, z, given, ...sizes] = new Uint32Array(Uint8Array.from(head).buffer)
    const code = (await take(size * 4)).toString("utf8")
    const hand = given ? (await take(given)).toString("base64") : ""
    const inputs = []
    for (const n of sizes) inputs.push((await take(n)).toString("base64"))
    const answer = await page.value(`run(${JSON.stringify(code)}, [${x}, ${y}, ${z}], ${JSON.stringify(hand)}, ${JSON.stringify(inputs)})`).catch(e => { if (page.gone) throw e; return String(e) })
    if (typeof answer === "string") put(word(Buffer.byteLength(answer)), Buffer.from(answer))
    else put(word(0), ...answer.map((text, k) => Buffer.from(text, "base64").subarray(0, sizes[k])))
  }
}, false).catch(e => {
  if (e.code !== "ENOENT") throw e
  put(Buffer.from([0]))
}).finally(() => { server.close(); rmSync(dir, { recursive: true, force: true }) })
process.exit(0)
