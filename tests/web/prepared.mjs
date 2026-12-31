import assert from "node:assert/strict"
import { browse } from "./browser.mjs"

const [, , address] = process.argv
const counted = answers => `(() => {
  globalThis.made = { RenderBeside: 0, Render: 0, ComputeBeside: 0, Compute: 0 }
  globalThis.came = 0
  const late = new Promise(done => { globalThis.let_go = done })
  const answers = {
    soon: making => making,
    never: () => Promise.reject(new Error("refused")),
    late: making => late.then(() => making),
  }
  const now = performance.now.bind(performance)
  let hours = 0
  if (${answers === "late"}) performance.now = () => now() + 3600000 * hours++
  for (const kind of ["Render", "Compute"]) {
    const name = "create" + kind + "Pipeline", type = GPUDevice.prototype, own = type[name], beside = type[name + "Async"]
    type[name] = function (plan) {
      made[kind]++
      return own.call(this, plan)
    }
    type[name + "Async"] = function (plan) {
      made[kind + "Beside"]++
      const making = answers.${answers}(beside.call(this, plan))
      making.then(() => came++, () => came++)
      return making
    }
  }
})()`
const shown = answers => browse(process.env.DREAM_CHROME ?? "google-chrome", "400,300", async page => {
  await page.send("Page.addScriptToEvaluateOnNewDocument", { source: counted(answers) })
  await page.open(address)
  await page.heard(said => said.some(text => /sum|uncaught|panic/.test(text)))
  const made = await page.value("made"), all = made.RenderBeside + made.ComputeBeside
  await page.value("let_go()")
  await page.until(`came === ${all}`)
  const [prepared, sum, ...more] = page.said.join("\n").split("\n")
  assert.equal(prepared, `prepared true, ${answers === "late" ? all : 0} left`)
  assert.match(sum, /^sum [0-9a-f]+$/)
  assert.deepEqual(more, [])
  return [sum, made]
}, false)
const [[sum, made], ...others] = await Promise.all(["soon", "never", "late"].map(shown))
assert.equal(made.RenderBeside, 205)
assert.ok(made.ComputeBeside >= 6)
assert.deepEqual([made.Render, made.Compute], [0, 0])
for (const [same, own] of others) {
  assert.equal(same, sum)
  assert.deepEqual(own, { ...made, Render: 205, Compute: 5 })
}
console.log("ok")
