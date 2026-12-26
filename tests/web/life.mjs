import assert from "node:assert/strict"
import { browse, serve } from "./browser.mjs"

const [, , dir, only] = process.argv
const GONE = "the graphics card was lost: the driver was reset"
const pause = ms => new Promise(done => setTimeout(done, ms))
const LOSES = `(() => {
  const ask = GPUAdapter.prototype.requestDevice
  GPUAdapter.prototype.requestDevice = async function (settings) {
    const device = await ask.call(this, settings)
    let told
    const lost = new Promise(done => { told = done })
    Object.defineProperty(device, "lost", { value: lost })
    globalThis.lose = () => {
      device.destroy()
      told({ reason: "unknown", message: "the driver was reset" })
    }
    if (globalThis.loses_at_once) lose()
    return device
  }
})()`
const COUNTS_FRAMES = `(() => {
  const frame = globalThis.requestAnimationFrame
  globalThis.asked = 0
  globalThis.requestAnimationFrame = work => { asked++; return frame(work) }
})()`
const only_gpu = answer => `Object.defineProperty(Navigator.prototype, "gpu", { get: () => (${answer}) })`

const server = await serve(dir)
const place = `http://127.0.0.1:${server.address().port}/`
await browse(process.env.DREAM_CHROME ?? "google-chrome", "400,300", async page => {
  const lines = () => page.said.flatMap(text => text.split("\n"))
  const says = async (text, most = 20000) => {
    for (const end = Date.now() + most; !page.said.join("\n").includes(text);) {
      assert.ok(Date.now() < end, `waited in vain for ${text}:\n${page.said.join("\n")}`)
      await pause(10)
    }
  }
  const run = async (what, first, work, at = place) => {
    if (only && only !== what) return
    const given = await Promise.all([COUNTS_FRAMES, ...first].map(source => page.send("Page.addScriptToEvaluateOnNewDocument", { source })))
    page.said.length = 0
    await page.open(`${at}?${what}`)
    try {
      await work()
    } catch (problem) {
      problem.message = `${what}: ${problem.message}\nsaid ${page.said.join("\n")}`
      throw problem
    }
    await Promise.all(given.map(({ identifier }) => page.send("Page.removeScriptToEvaluateOnNewDocument", { identifier })))
  }
  const ends_once = async text => {
    await page.until("document.querySelector('p')?.textContent")
    await pause(300)
    const asked = await page.value("asked")
    await pause(100)
    assert.equal(await page.value("asked"), asked)
    assert.equal(await page.value("document.querySelector('p').textContent"), text)
    const problems = page.said.filter(line => line !== "frame 3")
    assert.ok(problems.length === 1 && problems[0].startsWith(`uncaught: Panic: ${text}`), page.said.join("\n"))
  }
  const loses = async () => {
    await says("frame 3")
    await page.value("lose()")
    await ends_once(GONE)
  }
  await run("frames", [LOSES], loses)
  await run("reads", [LOSES], loses)
  await run("frames", [LOSES, "globalThis.loses_at_once = true"], () => ends_once(GONE))

  const missing = (answer, wanted) => run("asks", [only_gpu(answer)], async () => {
    await says("over")
    assert.match(lines()[0], wanted)
    assert.equal(lines().length, 2)
  })
  await missing("undefined", /^no GPU: this browser has no WebGPU/)
  await missing("({ requestAdapter: async () => null })", /^no GPU: the browser finds none that it may use/)
  await missing("({ requestAdapter: async () => { throw new Error('the adapter is asleep') } })", /^no GPU: the adapter is asleep/)
  await missing("({ requestAdapter: async () => ({ limits: {}, features: new Set, requestDevice: async () => { throw new Error('no device today') } }) })", /^no GPU: no device today/)
  await run("asks", ["const get = HTMLCanvasElement.prototype.getContext; HTMLCanvasElement.prototype.getContext = function (kind) { return kind === 'webgpu' ? null : get.call(this, kind) }"], async () => {
    await says("over")
    assert.match(lines()[0], /^no GPU: the canvas is already used/)
  })

  await run("sizes", [], async () => {
    await says("over")
    assert.deepEqual(lines(), ["axydz dz [1, 2, 3, 10, 11, 12, 13]", "over"])
  })
  await run("destroys", [], async () => {
    await says("over")
    assert.deepEqual(lines(), ["destroyed 5", "over"])
  })
  await run("keys", [], async () => {
    await says("busy")
    await page.value(`(() => {
      const canvas = document.querySelector("canvas")
      canvas.setPointerCapture = () => {}
      const point = (name, x) => canvas.dispatchEvent(new PointerEvent(name, { clientX: x, clientY: 5, pointerId: 1, pointerType: "mouse" }))
      const key = (name, code) => canvas.dispatchEvent(new KeyboardEvent(name, { code, key: "Shift" }))
      point("pointerdown", 1)
      key("keydown", "KeyA")
      for (let i = 0; i < 9000; i++) point("pointermove", i % 300)
      key("keyup", "KeyA")
      point("pointerup", 77)
      point("pointermove", 78)
    })()`)
    await says("over")
    assert.equal(lines()[1], "moved true to 78, held 0, let go false")
  })
  await run("keys", [], async () => {
    await says("busy")
    await page.value(`(() => {
      const canvas = document.querySelector("canvas")
      const key = (name, code) => canvas.dispatchEvent(new KeyboardEvent(name, { code, key: "Shift" }))
      for (let i = 0; i < 4095; i++) key("keydown", "KeyA")
      key("keydown", "KeyB")
      key("keyup", "KeyB")
      key("keyup", "KeyA")
    })()`)
    await says("over")
    assert.match(lines()[1], /let go true/)
  })
  const sizes = "(() => { const [a, b] = document.querySelectorAll('canvas'); return [a.width, a.height, b.width, b.height, b.style.width, b.style.height].join(' ') })()"
  await run("layers", [], async () => {
    const settles = async wanted => {
      await page.until(`${sizes} === ${JSON.stringify(wanted)}`, 5000).catch(async problem => { throw new Error(`${await page.value(sizes)} is not ${wanted}`) })
    }
    const shape = (width, height, deviceScaleFactor) => page.send("Emulation.setDeviceMetricsOverride", { width, height, deviceScaleFactor, mobile: false })
    await says("drawn")
    await settles("400 300 400 300 400px 300px")
    await page.value(`(() => {
      const [, over] = document.querySelectorAll("canvas"), look = () => {
        if (over.getContext("2d").getImageData(0, 0, 1, 1).data[3] === 0) globalThis.blank = true
      }
      const after = () => { const { port1, port2 } = new MessageChannel(); port1.onmessage = look; port2.postMessage(0); requestAnimationFrame(after) }
      requestAnimationFrame(after)
    })()`)
    await shape(500, 200, 1)
    await settles("500 200 500 200 500px 200px")
    await shape(500, 200, 2)
    await settles("1000 400 1000 400 500px 200px")
    await shape(500, 200, 1)
    await settles("500 200 500 200 500px 200px")
    await page.value("document.querySelector('canvas').style.width = '0px'")
    await settles("1 200 1 200 0px 200px")
    await page.value("document.querySelector('canvas').style.width = '100000px'")
    await settles(`${await page.value("navigator.gpu.requestAdapter().then(a => a.limits.maxTextureDimension2D)")} 16 8192 16 100000px 200px`)
    await page.value("document.querySelector('canvas').style.width = '100px'")
    await settles("100 200 100 200 100px 200px")
    assert.ok(!await page.value("globalThis.blank"))
    assert.equal(page.said.length, 1)
    await shape(400, 300, 1)
  })
}, false).finally(() => server.close())
console.log("ok")
