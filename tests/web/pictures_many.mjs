import assert from "node:assert/strict"
import { browse } from "./browser.mjs"

const [, , address] = process.argv
const chrome = process.env.DREAM_CHROME ?? "google-chrome"
const [WIDE, HIGH] = [4, 2]
const texel = ([first, width], x, y) => [0, 1, 2, 3].map(i => first + (y * width + x) * 4 + i)
const [a, b, c, d] = [[1, 4], [4, 4], [16, 4], [40, 5]]
const sum = (x, y) => [0, 1, 2, 3].map(i => [a, b, c, d].reduce((all, p) => all + texel(p, x, y)[i], 0))
const spots = [...Array(WIDE * HIGH).keys()].map(i => [i % WIDE, Math.floor(i / WIDE)])
const colors = [
  x => [texel(a, x, 1)[0] + texel(b, x, 0)[0], 0, 0],
  (x, y) => [texel(a, x, y)[0], texel(b, x, y)[1], texel(c, x, y)[2]],
  (x, y) => x % 2 ? [0, 0, y ? 0 : 51] : sum(x, y).slice(0, 3).map((k, i) => k + (y ? 0 : [51, 102, 0][i])),
]
const sums = spots.map(([x, y]) => sum(x, y).map((k, i) => x === 3 && i === 3 ? texel(d, 0, y)[3] + texel(a, 0, y)[3] : k * (x % 2 + 1)))

await browse(chrome, "400,300", async page => {
  await page.open(address)
  for (const end = Date.now() + 90000; !/drawn|panic|uncaught/.test(page.said.join("\n")) && Date.now() < end;) await new Promise(done => setTimeout(done, 20))
  assert.equal(page.said.join("\n"), [...sums.map(row => `[${row.join(", ")}]`), "drawn"].join("\n"))
  await new Promise(done => setTimeout(done, 300))
  const shown = await page.pixels(colors.flatMap((_, band) => spots.map(([x, y]) => [(x + 0.5) / WIDE, (band + (y + 0.5) / HIGH) / colors.length])))
  const wanted = colors.flatMap(color => spots.map(([x, y]) => color(x, y)))
  shown.forEach((color, i) => assert.ok(color.every((k, j) => Math.abs(k - wanted[i][j]) <= 1), `spot ${i}: ${color} for ${wanted[i]}`))
}, false)
console.log("ok")
