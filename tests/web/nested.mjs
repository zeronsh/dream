import assert from "node:assert/strict"
import { readFileSync } from "node:fs"
import { join } from "node:path"
import { pathToFileURL } from "node:url"

const dir = process.argv[2]
const { start, Panic, Failure } = await import(pathToFileURL(join(dir, "nested.js")))
const { hooks } = await import(pathToFileURL(join(dir, "nested_page.js")))
const module = new WebAssembly.Module(readFileSync(join(dir, "nested.wasm")))

const with_program = async work => {
  hooks.calls = []
  const app = await start({ module })
  assert.equal(await app.done, 0)
  await work(app, app.pair_new())
}
const caught = work => n => {
  try {
    work(n)
  } catch {}
  return 1
}
const is_over = (app, pair, kind, says) => {
  assert.deepEqual(hooks.calls, says)
  for (const more of [() => app.change(pair, 1), () => app.halves(pair, 2), () => app.leave(0), () => app.pair_new()]) assert.throws(more, kind)
  assert.deepEqual(hooks.calls, says)
}

for (const ask of ["ask_risky", "ask_calm"]) {
  await with_program((app, pair) => {
    hooks.asked = n => Number(app.halves(app.pair_new(), n))
    assert.deepEqual([app[ask](pair, 8), app[ask](pair, 6)], [4, 3])
    assert.deepEqual(hooks.calls, [4, 3])
  })
  for (const goes_on of [false, true]) {
    await with_program((app, pair) => {
      const breaks = () => Number(app.change(app.pair_new(), 9))
      hooks.asked = goes_on ? caught(breaks) : breaks
      assert.throws(() => app[ask](pair, 9), Panic)
      is_over(app, pair, Panic, [])
    })
    await with_program((app, pair) => {
      const leaves = () => app.leave(3)
      hooks.asked = goes_on ? caught(leaves) : leaves
      assert.throws(() => app[ask](pair, 9), /ended with 3/)
      is_over(app, pair, /ended with 3/, [3])
    })
  }
}
await with_program((app, pair) => {
  assert.throws(() => app.halves(pair, 1), Failure)
  assert.equal(app.halves(pair, 2), 1n)
  hooks.asked = n => Number(app.halves(pair, n))
  assert.equal(app.ask_risky(pair, 1), -1)
  assert.equal(app.ask_risky(pair, 4), 2)
})
await with_program((app, pair) => {
  const other = app.pair_new()
  hooks.asked = n => Number(app.halves(other, n))
  assert.throws(() => app.ask_calm(pair, 1), Failure)
  is_over(app, pair, Failure, [])
})
for (const thrown of [new Error("of the page"), null, undefined, 7]) {
  await with_program((app, pair) => {
    hooks.asked = () => { throw thrown }
    assert.equal(app.ask_risky(pair, 1), -1)
    let said = "nothing"
    try {
      app.ask_calm(pair, 1)
    } catch (problem) {
      said = problem
    }
    assert.equal(said, thrown)
    is_over(app, pair, () => true, [-1])
  })
}
console.log("ok")
