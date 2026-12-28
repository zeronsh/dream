import assert from "node:assert/strict"
import { readFileSync } from "node:fs"
import { browse, serve } from "./browser.mjs"

const [, , dir, wanted, last] = process.argv
const chrome = process.env.DREAM_CHROME ?? "google-chrome"
const server = await serve(dir)
await browse(chrome, "400,300", async page => {
  await page.open(`http://127.0.0.1:${server.address().port}/`)
  await page.heard(said => said.join("\n").split("\n").includes(last))
  const said = page.said.filter(line => !line.includes("Failed to load resource") && !line.includes("net::ERR"))
  assert.equal(said.join("\n") + "\n", readFileSync(wanted, "utf8"))
}, false).finally(() => server.close())
console.log("ok")
