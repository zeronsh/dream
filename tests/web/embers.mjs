import assert from "node:assert/strict"
import { spawn } from "node:child_process"
import { createServer } from "node:net"
import { join } from "node:path"
import { browse } from "./browser.mjs"

const [, , dir] = process.argv
const chrome = process.env.DREAM_CHROME ?? "google-chrome"
const WRITTEN = `(() => {
  const write = CanvasRenderingContext2D.prototype.fillText
  let now = new Set()
  globalThis.written = now
  CanvasRenderingContext2D.prototype.fillText = function (text, ...at) { now.add(text); write.call(this, text, ...at) }
  const frame = globalThis.requestAnimationFrame
  globalThis.requestAnimationFrame = work => frame(moment => { now = new Set(); work(moment); globalThis.written = now })
})()`
const WITHOUT_GPU = "Object.defineProperty(Navigator.prototype, 'gpu', { get: () => undefined })"

const port = await new Promise(found => {
  const probe = createServer().listen(0, "127.0.0.1", () => {
    const { port } = probe.address()
    probe.close(() => found(port))
  })
})
const server = spawn(join(dir, "server"), ["--page", dir, "--port", `${port}`, "--bots", "0"], { stdio: ["ignore", "pipe", "inherit"] })
await new Promise((ready, failed) => {
  let text = ""
  server.stdout.on("data", part => { if ((text += part).includes(`http://localhost:${port}/`)) ready() })
  server.once("exit", code => failed(new Error(`the server ended with ${code}: ${text}`)))
})
for (const part of ["", "page.js", "page.wasm"]) {
  const ask = headers => fetch(`http://localhost:${port}/${part}`, { headers })
  const [packed, plain] = [await ask({ "accept-encoding": "gzip" }), await ask({ "accept-encoding": "identity" })]
  assert.equal(packed.headers.get("content-encoding"), "gzip")
  assert.equal(plain.headers.get("content-encoding"), null)
  assert.ok(+packed.headers.get("content-length") < 0.6 * +plain.headers.get("content-length"))
  assert.deepEqual(await packed.bytes(), await plain.bytes())
  const known = { "accept-encoding": "gzip", "if-none-match": packed.headers.get("etag") }
  assert.equal((await ask(known)).status, 304)
  assert.equal((await ask({ ...known, "accept-encoding": "identity" })).status, 200)
}
const player = (name, first, work) => browse(chrome, "480,320", async page => {
  for (const source of [WRITTEN, ...first]) await page.send("Page.addScriptToEvaluateOnNewDocument", { source })
  await page.open(`http://localhost:${port}/?play=${name}`)
  const reads = (what, most) => page.until(`[...written].some(text => text.includes(${JSON.stringify(what)}))`, most)
  await work(page, reads)
  assert.ok(!page.said.some(line => line.startsWith("uncaught")), page.said.join("\n"))
}, false)

let leave
const left = new Promise(done => { leave = done })
try {
  await Promise.all([
    player("ann", [], async (page, reads) => {
      await reads("ann", 60000)
      await reads("ben", 60000)
      await reads("2 on the field")
      assert.equal(await page.value("[...written].some(text => text.includes('without the GPU'))"), false)
      const most = await page.value(`(async () => {
        const image = await createImageBitmap(await (await fetch("data:image/png;base64,${await page.picture(join(dir, "now.png"))}")).blob())
        const context = new OffscreenCanvas(image.width, image.height).getContext("2d")
        context.drawImage(image, 0, 0)
        const near = context.getImageData(image.width / 2 - 20, image.height / 2 - 20, 40, 40).data
        return Math.max(...near.filter((_, i) => i % 4 !== 3))
      })()`)
      assert.ok(most > 150, `the player in the middle of the picture is dark: ${most}`)
      leave()
      await reads("1 on the field", 60000)
    }),
    player("ben", [WITHOUT_GPU], async (_, reads) => {
      await reads("ann", 60000)
      await reads("drawn without the GPU")
      await left
    }),
  ])
} finally {
  server.removeAllListeners("exit")
  server.kill()
}
console.log("ok")
process.exit(0)
