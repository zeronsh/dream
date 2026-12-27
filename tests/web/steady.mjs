import assert from "node:assert/strict"
import { browse } from "./browser.mjs"

const [, , address] = process.argv
const COUNTED = `(() => {
  globalThis.made = {}
  const count = (type, name) => {
    const own = type.prototype[name]
    type.prototype[name] = function (...given) {
      made[name] = (made[name] ?? 0) + 1
      return own.apply(this, given)
    }
  }
  for (const name of ["createBuffer", "createBindGroup", "createTexture", "createSampler", "createShaderModule", "createBindGroupLayout", "createRenderPipeline", "createRenderBundleEncoder", "createComputePipeline"]) count(GPUDevice, name)
  count(GPURenderPassEncoder, "draw")
  const log = console.log
  console.log = text => {
    globalThis.counts ??= {}
    if (text.startsWith("frame ")) counts[text] = { ...made }
    log(text)
  }
})()`
await browse(process.env.DREAM_CHROME ?? "google-chrome", "400,300", async page => {
  await page.send("Page.addScriptToEvaluateOnNewDocument", { source: COUNTED })
  await page.open(address)
  for (const end = Date.now() + 90000; page.said.length < 5 && !page.said.some(line => line.startsWith("uncaught")) && Date.now() < end;) await new Promise(done => setTimeout(done, 20))
  assert.deepEqual(page.said, ["frame 20", "frame 60", "frame 80", "frame 120", "added true"])
  const counts = await page.value("counts")
  assert.deepEqual(counts["frame 60"], counts["frame 20"])
  assert.deepEqual(counts["frame 120"], counts["frame 80"])
}, false)
console.log("ok")
