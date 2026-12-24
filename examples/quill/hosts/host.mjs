import assert from "node:assert/strict"
import { readFileSync } from "node:fs"
import { createRequire } from "node:module"

const [addon, script] = process.argv.slice(2)
const quill = createRequire(import.meta.url)(addon)
const q = quill.made()
quill.define(q, "round", 1, x => Math.floor(x + 0.5))
quill.show(q, readFileSync(script, "utf8"))
assert.equal(quill.call(q, "fib", 20), 6765)
assert.equal(quill.call(q, "area", 2.5, 1.7), 4.3)
assert.equal(quill.show(q, 'greeting + " Zoë"'), "hello Zoë")
assert.throws(() => quill.show(q, "1 +"), /line 1: the text ends too early/)
quill.show(q, "fn one() { 1 }")
const begun = process.hrtime.bigint()
for (let i = 0; i < 1000000; i++) quill.call(q, "one")
console.error(`Node, native: a call ${Number(process.hrtime.bigint() - begun) / 1e6 | 0} ns`)
console.log("ok")
