import assert from "node:assert/strict"
import { browse } from "./browser.mjs"

const [, , address] = process.argv
const COUNTED = `(() => {
  globalThis.made = {}
  for (const name of ["createBuffer", "createBindGroup", "createTexture", "createSampler", "createShaderModule", "createBindGroupLayout", "createRenderPipeline", "createComputePipeline"]) {
    const make = GPUDevice.prototype[name]
    GPUDevice.prototype[name] = function (...given) {
      made[name] = (made[name] ?? 0) + 1
      return make.apply(this, given)
    }
  }
  const log = console.log
  console.log = text => {
    if (text === "frame 20") globalThis.before = { ...made }
    if (text === "frame 60") globalThis.after = { ...made }
    log(text)
  }
})()`
await browse(process.env.DREAM_CHROME ?? "google-chrome", "400,300", async page => {
  await page.send("Page.addScriptToEvaluateOnNewDocument", { source: COUNTED })
  await page.open(address)
  for (const end = Date.now() + 90000; page.said.length < 3 && !page.said.some(line => line.startsWith("uncaught")) && Date.now() < end;) await new Promise(done => setTimeout(done, 20))
  assert.deepEqual(page.said, ["frame 20", "frame 60", "added true"])
  assert.deepEqual(await page.value("after"), await page.value("before"))
}, false)
console.log("ok")
