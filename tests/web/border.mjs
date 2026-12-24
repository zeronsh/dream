import assert from "node:assert/strict"
import { readFileSync } from "node:fs"
import { join } from "node:path"
import { pathToFileURL } from "node:url"

const dir = process.argv[2]
const { start, Panic, Failure } = await import(pathToFileURL(join(dir, "border.js")))
const { calls } = await import(pathToFileURL(join(dir, "page.js")))
const module = readFileSync(join(dir, "border.wasm"))
const app = await start({ module })

assert.equal(await app.done, 0)
assert.deepEqual(calls, [3, "héllo", 16, [1.5, 2]])
assert.equal(app.twice(77), 154)
assert.equal(app.larger(2n ** 63n), 2n ** 63n + 1n)
assert.deepEqual([app.is_odd(3, false), app.is_odd(2, false), app.is_odd(2, true)], [true, false, true])
for (const text of ["", "x", "Zoë", "a".repeat(12), "a".repeat(13), "a".repeat(64), "a".repeat(65), "a".repeat(256), "a".repeat(257), "é" + "a".repeat(40), "a".repeat(200) + "é", "😀".repeat(50), "ß".repeat(9), "\ufeff", "\ufeffab", "\ufeff" + "x".repeat(20), "\ufeff" + "x".repeat(100), "a\ufeffb", "x".repeat(900000)]) {
  assert.equal(app.greet(text), "hello " + text)
}
assert.deepEqual(app.squares(new Float32Array([1, 2, 3])), new Float32Array([1, 4, 9]))
assert.deepEqual(app.squares([1, 2]), new Float32Array([1, 4]))
for (const numbers of [new Float32Array([2, 4]), [2, 4]]) {
  app.soften(numbers)
  assert.deepEqual([...numbers], [1, 2])
}
assert.equal(app.parsed("123456789012345"), 123456789012345n)
assert.throws(() => app.parsed("1x"), e => e instanceof Failure && /NotANumber/.test(e.message))
assert.equal(app.parsed("5"), 5n)
assert.equal(app.first("abc"), "a")
for (const text of ["\ufeff", "\ufeffab", "\ufeff" + "x".repeat(20), "\ufeff" + "x".repeat(100)]) assert.equal(app.same(text), text)
assert.equal(app.same("a\ud800b"), "a\ufffdb")
assert.deepEqual([app.tried(3), app.tried(9), app.tried(4)], ["6", "läuft nicht: 9", "8"])
for (let i = 0; i < 200; i++) app.greet("y".repeat(i * 500))
const before = app.memory.buffer.byteLength
for (let i = 0; i < 3000; i++) app.greet("y".repeat(i * 30))
assert.equal(app.memory.buffer.byteLength, before)

app.memory.grow(32768)
const long = "ö".repeat(4000000)
assert.equal(app.same(long), long)
for (const text of ["", "x", "Zoë", "a".repeat(300), "😀".repeat(50)]) assert.equal(app.greet(text), "hello " + text)
const halves = [2, 4]
app.soften(halves)
assert.deepEqual(halves, [1, 2])
assert.deepEqual(app.squares([1, 2]), new Float32Array([1, 4]))

assert.throws(() => app.first(""), Panic)
assert.throws(() => app.twice(1), Panic)

if (process.argv[3] === "measure") {
  const app = await start({ module })
  const best = (n, f) => {
    let least = Infinity
    for (let k = 0; k < 15; k++) {
      const from = performance.now()
      for (let i = 0; i < n; i++) f(i)
      least = Math.min(least, performance.now() - from)
    }
    return +(least * 1e6 / n).toFixed(1)
  }
  const long = "x".repeat(1024)
  console.log({ twice: best(1e6, app.twice), first4: best(3e5, () => app.first("abcd")), greet16: best(2e5, () => app.greet("0123456789abcdef")), greet1024: best(5e4, () => app.greet(long)) })
}
console.log("ok")
