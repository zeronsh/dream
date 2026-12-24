import assert from "node:assert/strict"
import { readFileSync } from "node:fs"
import { join } from "node:path"
import { browse } from "./browser.mjs"

const MOST_APART = 0.01
const [, , dir, name, wanted, address] = process.argv
const chrome = process.env.DREAM_CHROME ?? "google-chrome"

const frames = async (page, count) => {
  await page.value(`globalThis.frames_wanted = ${count}`)
  for (let drawn = await page.value("globalThis.frames_drawn ?? 0"); drawn < count;) {
    await page.until(`frames_drawn > ${drawn}`, 180000)
    drawn = await page.value("frames_drawn")
  }
}
const examples = {
  rides: {
    size: "960,820",
    async play(page) {
      await page.until("globalThis.shown")
      const before = await page.value("document.getElementById('count').textContent")
      await page.mouse("mousePressed", 600, 330, { button: "left", clickCount: 1 })
      await page.mouse("mouseMoved", 720, 330, { button: "left" })
      await page.mouse("mouseReleased", 720, 330, { button: "left" })
      await page.until(`document.getElementById("count").textContent !== ${JSON.stringify(before)}`)
      assert.ok(await page.value("same_as_js()"))
    },
  },
  shapes: {
    size: "640,480",
    async play(page) {
      await frames(page, 10)
      for (let i = 0; i <= 12; i++) await page.mouse("mouseMoved", 120 + i * 25, 200 + 40 * Math.sin(i / 2))
      await frames(page, 24)
      await page.mouse("mousePressed", 420, 190, { button: "left", clickCount: 1 })
      await frames(page, 40)
    },
  },
  views: {
    size: "920,600",
    async play(page) {
      const press = async (x, y) => {
        await page.mouse("mousePressed", x, y, { button: "left", clickCount: 1 })
        await page.mouse("mouseReleased", x, y, { button: "left", clickCount: 1 })
      }
      const key = async name => {
        const text = name === "Enter" ? "\r" : name
        await page.send("Input.dispatchKeyEvent", { type: "keyDown", key: name, code: name, text })
        await page.send("Input.dispatchKeyEvent", { type: "keyUp", key: name, code: name })
      }
      const type = async text => {
        for (const c of text) await key(c)
      }
      await frames(page, 4)
      await press(100, 60)
      await type("hi there")
      await key("Enter")
      await press(31, 159)
      await press(560, 124)
      await press(560, 124)
      await press(400, 60)
      await type("Ada")
      await press(700, 80)
      await type("Emil")
      await press(700, 156)
      await type("emil")
      await frames(page, (await page.value("frames_drawn")) + 6)
    },
  },
  stars: {
    size: "360,300",
    async play(page) {
      await frames(page, 2)
      await page.mouse("mouseMoved", 130, 110)
      await frames(page, 7)
    },
  },
}

const { size, play } = examples[name]
await browse(chrome, size, async page => {
  await page.open(address)
  await play(page)
  await new Promise(done => setTimeout(done, 300))
  if (process.env.DREAM_BLESS !== undefined) await page.picture(wanted)
  const now = await page.picture(join(dir, "now.png"))
  const apart = await page.difference(now, readFileSync(wanted).toString("base64"))
  assert.ok(apart <= MOST_APART, `${(apart * 100).toFixed(2)} % of ${name} looks different: ${join(dir, "now.png")}\n${page.said.join("\n")}`)
  assert.ok(!page.said.some(line => line.startsWith("uncaught")), page.said.join("\n"))
})
console.log("ok")
