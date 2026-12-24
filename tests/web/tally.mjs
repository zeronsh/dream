import assert from "node:assert/strict"
import { readFileSync } from "node:fs"
import { join } from "node:path"
import { pathToFileURL } from "node:url"

const dir = process.argv[2]
const { start, Panic, Failure } = await import(pathToFileURL(join(dir, "tally.js")))
const begun = () => start({ module: readFileSync(join(dir, "tally.wasm")), say: () => {} })
const app = await begun()

const t = app.tally_new()
for (let i = 0; i < 30000; i++) assert.equal(app.tally_add(t, "wörd" + i % 30), BigInt(Math.floor(i / 30) + 1))
assert.equal(app.tally_count(t), 30)
assert.equal(app.tally_word(t, 7), "wörd7")
assert.equal(app.tally_joined(t, " ").split(" ")[29], "wörd29")
assert.deepEqual(app.tally_counts(t), new Uint32Array(30).fill(1000))
assert.throws(() => app.tally_add(t, ""), e => e instanceof Failure && /TallyError/.test(e.message))
assert.equal(app.tally_end(t), 30)
const first = app.memory.buffer.byteLength
for (let i = 0; i < 20000; i++) app.tally_free(app.tally_of("some words that need memory"))
assert.ok(app.memory.buffer.byteLength - first < 4 << 20)

for (const [wrong, why] of [
  [(app, t) => app.chain_sum(t), /`c` of `chain_sum` is something else/],
  [(app, t) => (app.tally_free(t), app.tally_count(t)), /`t` of `tally_count` was given back before/],
  [(app, t) => app.tally_risky(t, 9), /index out of bounds/]
]) {
  const app = await begun()
  const t = app.tally_of("one two one")
  assert.throws(() => wrong(app, t), e => e instanceof Panic && why.test(e.message))
  assert.throws(() => app.tally_count(t), Panic)
}
console.log("ok")
