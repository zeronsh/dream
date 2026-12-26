import assert from "node:assert/strict"
import { readFileSync } from "node:fs"
import { browse, serve } from "./browser.mjs"

const [, , dir, wanted, last, seconds = "90"] = process.argv
const chrome = process.env.DREAM_CHROME ?? "google-chrome"
const server = await serve(dir)
await browse(chrome, "400,300", async page => {
  await page.open(`http://127.0.0.1:${server.address().port}/`)
  for (const end = Date.now() + 1000 * seconds; !page.said.join("\n").split("\n").includes(last) && !/panic|uncaught/.test(page.said.join("\n")) && Date.now() < end;) await new Promise(done => setTimeout(done, 20))
  const said = page.said.filter(line => !line.includes("Failed to load resource") && !line.includes("net::ERR"))
  assert.equal(said.join("\n") + "\n", readFileSync(wanted, "utf8"))
}, false).finally(() => server.close())
console.log("ok")
