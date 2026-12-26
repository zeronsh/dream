import assert from "node:assert/strict"
import { browse } from "./browser.mjs"

const [, , address, name] = process.argv
await browse(process.env.DREAM_CHROME ?? "google-chrome", "400,300", async page => {
  await page.open(address)
  assert.ok((await page.until("document.querySelector('p')?.textContent")).includes(`${name}: nine is not a divisor, on the graphics card`))
  assert.ok(!page.said.some(line => line.startsWith("[") || line.startsWith("the trouble")))
})
console.log("ok")
