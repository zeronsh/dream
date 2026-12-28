import assert from "node:assert/strict"
import { browse } from "./browser.mjs"

const [, , address] = process.argv
await browse(process.env.DREAM_CHROME ?? "google-chrome", "400,300", async page => {
  await page.open(address)
  assert.equal(await page.until("document.querySelector('p')?.textContent"), "error: no GPU: nothing here draws")
  await page.heard(said => said.length > 0)
  assert.deepEqual(page.said, ["error: no GPU: nothing here draws"])
})
console.log("ok")
