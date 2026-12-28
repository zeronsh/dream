import { spawn } from "node:child_process"
import { mkdtempSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs"
import { createServer } from "node:http"
import { tmpdir } from "node:os"
import { extname, join, normalize } from "node:path"

const HAS_GROUPS = process.platform !== "win32"
export const PATIENCE = 600000
const FLAGS = [
  "--headless=new", "--disable-background-networking", "--disable-component-update", "--disable-sync", "--disable-default-apps", "--no-sandbox", "--no-first-run", "--remote-debugging-port=0", "--remote-debugging-pipe", "--hide-scrollbars",
  "--force-device-scale-factor=1", "--force-color-profile=srgb", "--enable-unsafe-webgpu", ...(process.env.DREAM_REAL_CARD ? ["--use-mock-keychain"] : ["--use-webgpu-adapter=swiftshader", "--enable-features=Vulkan", "--use-vulkan=swiftshader", "--use-angle=swiftshader"]),
  "--autoplay-policy=no-user-gesture-required",
]
const TYPES = { ".html": "text/html", ".js": "text/javascript", ".wasm": "application/wasm" }

export async function serve(dir) {
  const server = createServer((ask, reply) => {
    const path = normalize(new URL(ask.url, "http://localhost").pathname)
    if (path === "/never") return
    const file = join(dir, path === "/" ? "index.html" : path)
    if (!statSync(file, { throwIfNoEntry: false })?.isFile()) return reply.writeHead(404).end()
    reply.writeHead(200, { "content-type": TYPES[extname(file)] ?? "application/octet-stream" }).end(readFileSync(file))
  })
  await new Promise(ready => server.listen(0, "127.0.0.1", ready))
  return server
}

export async function browse(chrome, size, work, is_fixed = true) {
  const profile = mkdtempSync(join(tmpdir(), "dream-chrome-"))
  const browser = spawn(chrome, [...FLAGS, `--window-size=${size}`, `--user-data-dir=${profile}`, "about:blank"], { stdio: ["ignore", "ignore", "pipe", "pipe", "pipe"], detached: HAS_GROUPS })
  const ended = new Promise(done => { browser.once("exit", done); browser.once("error", done) })
  let limit
  try {
    const port = await new Promise((found, failed) => {
      let text = ""
      limit = setTimeout(() => failed(new Error(`Chrome did not start in ${PATIENCE / 1000} s: ${text}`)), PATIENCE)
      browser.stderr.on("data", part => {
        const at = /ws:\/\/127\.0\.0\.1:(\d+)/.exec(text += part)
        if (at) found(at[1])
      })
      browser.once("error", failed)
      browser.once("exit", () => failed(new Error(`Chrome ended: ${text}`)))
    })
    clearTimeout(limit)
    const pages = await (await fetch(`http://127.0.0.1:${port}/json`)).json()
    return await work(await attach(pages.find(p => p.type === "page").webSocketDebuggerUrl, size, is_fixed))
  } finally {
    clearTimeout(limit)
    if (HAS_GROUPS && browser.exitCode === null && browser.signalCode === null) process.kill(-browser.pid, "SIGKILL")
    else browser.kill("SIGKILL")
    await ended
    rmSync(profile, { recursive: true, force: true, maxRetries: 5, retryDelay: 100 })
  }
}

const SAME_EVERY_TIME = `(() => {
  const frame = globalThis.requestAnimationFrame, submit = globalThis.GPUQueue?.prototype.submit
  let moment = 1000, seed = 1, last = Promise.resolve()
  globalThis.frames_drawn = 0
  globalThis.frames_wanted = Infinity
  performance.now = () => moment
  Date.now = () => 1700000000000 + moment
  crypto.getRandomValues = into => {
    const bytes = new Uint8Array(into.buffer, into.byteOffset, into.byteLength)
    for (let i = 0; i < bytes.length; i++) {
      seed = seed + 0x6d2b79f5 | 0
      let mixed = Math.imul(seed ^ seed >>> 15, 1 | seed)
      mixed = mixed + Math.imul(mixed ^ mixed >>> 7, 61 | mixed) ^ mixed
      bytes[i] = mixed ^ mixed >>> 14
    }
    return into
  }
  if (submit) GPUQueue.prototype.submit = function (all) {
    submit.call(this, all)
    last = this.onSubmittedWorkDone()
  }
  globalThis.requestAnimationFrame = work => frame(async () => {
    await last
    while (frames_drawn >= frames_wanted) await new Promise(done => setTimeout(done, 5))
    frames_drawn++
    moment += 16
    work(moment)
  })
})()`

async function attach(address, size, is_fixed) {
  const socket = new WebSocket(address)
  await new Promise((open, failed) => { socket.onopen = open; socket.onerror = failed })
  const waiting = new Map()
  const said = []
  const heard = new Map()
  let last = 0, gone
  const lose = why => {
    gone ??= new Error(why)
    for (const asked of waiting.values()) asked.failed(gone)
    waiting.clear()
  }
  socket.onclose = () => lose("Chrome ended or closed the page")
  socket.onmessage = ({ data }) => {
    const { id, error, result, method, params } = JSON.parse(data)
    if (id) {
      const asked = waiting.get(id)
      waiting.delete(id)
      return error ? asked.failed(new Error(error.message)) : asked.done(result)
    }
    heard.get(method)?.(params)
    if (method === "Runtime.consoleAPICalled") said.push(params.args.map(a => a.value ?? a.description).join(" "))
    if (method === "Runtime.exceptionThrown") said.push(`uncaught: ${params.exceptionDetails.exception?.description ?? params.exceptionDetails.text}`)
  }
  const send = (method, params = {}) => new Promise((done, failed) => {
    if (gone) return failed(gone)
    const limit = setTimeout(() => lose(`Chrome gave no answer to ${method} for ${PATIENCE / 1000} s`), PATIENCE)
    const within = then => value => { clearTimeout(limit); then(value) }
    waiting.set(++last, { done: within(done), failed: within(failed) })
    socket.send(JSON.stringify({ id: last, method, params }))
  })
  await send("Runtime.enable")
  await send("Page.enable")
  const [width, height] = size.split(",").map(Number)
  await send("Emulation.setDeviceMetricsOverride", { width, height, deviceScaleFactor: 1, mobile: false })
  if (is_fixed) await send("Page.addScriptToEvaluateOnNewDocument", { source: SAME_EVERY_TIME })
  const page = {
    said,
    send,
    get gone() { return gone },
    hear: (method, work) => heard.set(method, work),
    open: url => send("Page.navigate", { url }),
    async value(expression) {
      const { result, exceptionDetails } = await send("Runtime.evaluate", { expression, awaitPromise: true, returnByValue: true })
      if (exceptionDetails) throw new Error(exceptionDetails.exception?.description ?? exceptionDetails.text)
      return result.value
    },
    async until(expression, most = PATIENCE) {
      for (const end = Date.now() + most; ;) {
        const value = await page.value(expression).catch(() => undefined)
        if (value) return value
        if (gone) throw gone
        if (Date.now() > end) throw new Error(`waited in vain for ${expression}\n${said.join("\n")}`)
        await new Promise(done => setTimeout(done, 20))
      }
    },
    async heard(is_enough) {
      for (const end = Date.now() + PATIENCE; !is_enough(said) && !said.some(line => /panic|uncaught/.test(line)) && !gone && Date.now() < end;) await new Promise(done => setTimeout(done, 20))
      if (gone) throw gone
    },
    async picture(file) {
      const { data } = await send("Page.captureScreenshot", { format: "png" })
      if (file) writeFileSync(file, Buffer.from(data, "base64"))
      return data
    },
    pixels: async spots => {
      const data = await page.picture()
      return page.value(`(async () => {
        const image = await createImageBitmap(await (await fetch("data:image/png;base64,${data}")).blob())
        const context = new OffscreenCanvas(image.width, image.height).getContext("2d")
        context.drawImage(image, 0, 0)
        return ${JSON.stringify(spots)}.map(([x, y]) => [...context.getImageData(Math.floor(x * image.width), Math.floor(y * image.height), 1, 1).data].slice(0, 3))
      })()`)
    },
    difference: (one, other) => page.value(`(async () => {
      const read = async text => {
        const image = await createImageBitmap(await (await fetch("data:image/png;base64," + text)).blob())
        const context = new OffscreenCanvas(image.width, image.height).getContext("2d")
        context.drawImage(image, 0, 0)
        return context.getImageData(0, 0, image.width, image.height)
      }
      const [a, b] = await Promise.all([read(${JSON.stringify(one)}), read(${JSON.stringify(other)})])
      if (a.width !== b.width || a.height !== b.height) return 1
      let apart = 0
      for (let i = 0; i < a.data.length; i += 4) {
        const most = Math.max(Math.abs(a.data[i] - b.data[i]), Math.abs(a.data[i + 1] - b.data[i + 1]), Math.abs(a.data[i + 2] - b.data[i + 2]))
        if (most > 24) apart++
      }
      return apart / (a.data.length / 4)
    })()`),
    mouse: (type, x, y, more = {}) => send("Input.dispatchMouseEvent", { type, x, y, ...more }),
    key: (type, key, code) => send("Input.dispatchKeyEvent", { type, key, code }),
  }
  return page
}
