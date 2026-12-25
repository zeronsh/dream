import assert from "node:assert/strict"
import { readFileSync } from "node:fs"
import { join } from "node:path"
import { pathToFileURL } from "node:url"
const dir = process.argv[2]
const { start, Panic } = await import(pathToFileURL(join(dir, "calls.js")))
const { kept } = await import(pathToFileURL(join(dir, "calls_page.js")))
const module = new WebAssembly.Module(readFileSync(join(dir, "calls.wasm")))
const app = await start({ module })
assert.equal(app.run(), 3)
assert.equal(app.several(), 38)
assert.equal(app.of_wide(), 2n ** 64n - 2n)
assert.equal(app.of_narrow(), 114006)
assert.equal(app.of_texts(), 708)
assert.equal(app.of_lists(), 47)
assert.equal(app.of_answers(), 16)
assert.equal(app.of_sorted(), 321)
assert.equal(app.of_truth(), true)
assert.equal(app.of_floats(), 6.25)
assert.equal(app.keep(), 1)
assert.throws(() => kept.f(1), /`f` was called after the function that it was given to had returned/)
assert.equal(app.keep(), 1)
assert.equal(app.nest(), 2)
assert.match(kept.said, /`f` was called while it still runs/)
assert.equal(app.break_in(3), 5)
assert.throws(() => app.break_in(9), Panic)
assert.match(kept.said, /in a callback/)
assert.throws(() => app.run(), Panic)
console.log("ok")
