import assert from "node:assert/strict"
import { browse } from "./browser.mjs"

const [, , address] = process.argv
const chrome = process.env.DREAM_CHROME ?? "google-chrome"
const THE_MODULE_WAITS_FOR_THE_CARD = `(() => {
  const ask = GPU.prototype.requestAdapter, make = WebAssembly.instantiateStreaming
  globalThis.asked = 0
  const is_asked = new Promise(done => {
    GPU.prototype.requestAdapter = function (how) { asked++; done(); return ask.call(this, how) }
  })
  WebAssembly.instantiateStreaming = async (...given) => { await is_asked; return make(...given) }
  const submit = GPUQueue.prototype.submit
  globalThis.submitted = 0
  GPUQueue.prototype.submit = function (all) { submit.call(this, all); submitted++ }
})()`
await browse(chrome, "160,120", async page => {
  await page.send("Page.addScriptToEvaluateOnNewDocument", { source: THE_MODULE_WAITS_FOR_THE_CARD })
  await page.open(address)
  await page.until("submitted > 0")
  assert.equal(await page.value("asked"), 1)
  const loaded = await page.value(`performance.getEntriesByType("resource").map(r => [r.name.split(".").pop(), r.initiatorType])`)
  assert.deepEqual(loaded.sort(), [["js", "other"], ["wasm", "link"]])
  assert.deepEqual(page.said, [])
}, false)
console.log("ok")
process.exit(0)
