import assert from "node:assert/strict"
import { browse } from "./browser.mjs"

const [, , address] = process.argv
await browse(process.env.DREAM_CHROME ?? "google-chrome", "400,300", async page => {
  await page.open(address)
  for (const end = Date.now() + 30000; page.said.length === 0 && Date.now() < end;) await new Promise(done => setTimeout(done, 20))
  assert.match(page.said.join("\n"), /shader_trouble\.dream:7: nine is not a divisor, on the graphics card/)
  assert.ok(!page.said.some(line => line.startsWith("[")))
})
console.log("ok")
