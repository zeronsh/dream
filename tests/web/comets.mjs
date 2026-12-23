import assert from "node:assert/strict"
import { spawn } from "node:child_process"
import { join } from "node:path"
import { browse } from "./browser.mjs"

const PLAYERS = 32
const [, , dir] = process.argv
const chrome = process.env.DREAM_CHROME ?? "google-chrome"

const server = spawn(join(dir, "server"), [dir, "0"], { stdio: ["ignore", "pipe", "inherit"] })
const at = await new Promise(found => {
  let text = ""
  server.stdout.on("data", part => {
    const line = /http:\/\/([^/]+)\//.exec(text += part)
    if (line) found(line[1])
  })
})
const other = new WebSocket(`ws://${at}/play`)
other.binaryType = "arraybuffer"
const heard = []
other.onmessage = ({ data }) => heard.push(new DataView(data))
await new Promise((open, failed) => { other.onopen = open; other.onerror = failed })
const until = async (what, most = 20000) => {
  for (const end = Date.now() + most; ;) {
    const found = heard.length > 0 && what(heard.at(-1))
    if (found) return found
    assert.ok(Date.now() < end, `waited in vain for ${what}`)
    await new Promise(done => setTimeout(done, 20))
  }
}
const place_of = (scene, player) => {
  const bits = scene.getUint32(5 + player * 4, true)
  return bits === 0 ? null : { x: (bits >>> 16) / 65535, y: (bits & 0xffff) / 65535 }
}
const place = new DataView(new ArrayBuffer(4))
place.setUint32(0, 0xc000 << 16 | 0x4001, true)
other.send(place)
const me = await until(scene => [...Array(PLAYERS).keys()].find(p => Math.abs((place_of(scene, p)?.x ?? 9) - 0.75) < 0.001) + 1) - 1

await browse(chrome, "640,480", async page => {
  await page.open(`http://${at}/`)
  const its = await until(scene => [...Array(PLAYERS).keys()].find(p => p !== me && place_of(scene, p)) + 1 || 0) - 1
  const [width, height] = await page.value("[innerWidth, innerHeight]")
  await page.mouse("mouseMoved", width * 0.25, height * 0.7)
  await until(scene => {
    const seen = place_of(scene, its)
    return seen && Math.hypot(seen.x - 0.25, seen.y - 0.7) < 0.05
  })
  const color = await page.value(`(() => {
    const canvas = document.querySelector("canvas")
    return [...canvas.getContext("2d").getImageData(canvas.width * 0.75, canvas.height * 0.25, 1, 1).data]
  })()`)
  assert.ok(Math.min(...color.slice(0, 3)) > 200, `where the other player is, the page shows ${color}`)
  await page.picture(join(dir, "now.png"))
  assert.ok(!page.said.some(line => line.startsWith("uncaught")), page.said.join("\n"))
  await page.open("about:blank")
  await until(scene => !place_of(scene, its))
}).finally(() => {
  other.close()
  server.kill()
})
console.log("ok")
process.exit(0)
