import assert from "node:assert/strict"
import { readFileSync } from "node:fs"
import { pathToFileURL } from "node:url"

const [folder, script] = process.argv.slice(2)
const { start, Failure } = await import(pathToFileURL(folder + "/quill.js"))
const said = []
const app = await start({ module: readFileSync(folder + "/quill.wasm"), say: text => said.push(text) })
const q = app.quill_new()
app.quill_load(q, "fn round(x) { x + 0.5 - (x + 0.5) % 1 }")
app.quill_load(q, readFileSync(script, "utf8"))
assert.equal(app.quill_call(q, "fib", [20]), 6765)
assert.equal(app.quill_call(q, "area", [2.5, 1.7]), 4.3)
assert.equal(app.quill_show(q, 'greeting + " Zoë"'), "hello Zoë")
assert.equal(app.quill_call(q, "greet", [2]), 2)
assert.equal(said.join(), "hello hello  2")
assert.throws(() => app.quill_load(q, "1 +"), Failure)
assert.equal(app.quill_problem(q), "line 1: the text ends too early")
app.quill_load(q, "fn one() { 1 }")
const begun = process.hrtime.bigint()
for (let i = 0; i < 1000000; i++) app.quill_call(q, "one", [])
console.error(`Node, wasm: a call ${Number(process.hrtime.bigint() - begun) / 1e6 | 0} ns`)
app.quill_free(q)
console.log("ok")
