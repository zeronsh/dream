import assert from "node:assert/strict"
import { browse } from "./browser.mjs"

const [, , address, trouble] = process.argv
await browse(process.env.DREAM_CHROME ?? "google-chrome", "400,300", async page => {
  await page.open(address)
  assert.ok((await page.until("document.querySelector('p')?.textContent")).includes(trouble))
  assert.ok(!page.said.some(line => line.startsWith("[") || line.startsWith("the trouble")))
})
console.log("ok")
