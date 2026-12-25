"use strict"
const fs = require("fs")
let held = Buffer.alloc(0)
const chunk = Buffer.alloc(1 << 20)
function take(n) {
  while (held.length < n) {
    const got = fs.readSync(0, chunk, 0, chunk.length, null)
    if (got === 0) process.exit(0)
    held = Buffer.concat([held, chunk.subarray(0, got)])
  }
  const part = held.subarray(0, n)
  held = held.subarray(n)
  return part
}
function put(kind, value, bytes) {
  const head = Buffer.alloc(13)
  head.writeUInt8(kind, 0)
  head.writeBigInt64LE(BigInt.asIntN(64, value), 1)
  head.writeUInt32LE(bytes.length, 9)
  for (let part of [head, bytes]) {
    while (part.length > 0) part = part.subarray(fs.writeSync(1, part))
  }
}
const PAGE = 65536
const none = Buffer.alloc(0)
for (;;) {
  const [size, length, align] = new Uint32Array(Uint8Array.from(take(12)).buffer)
  const module = Uint8Array.from(take(size))
  const input = Uint8Array.from(take(length))
  let code = -1
  try {
    let memory
    const trapped = at => { code = new DataView(memory.buffer).getUint32(at + 4, true) >>> 28 }
    const instance = new WebAssembly.Instance(new WebAssembly.Module(module), { dream: { trapped } })
    memory = instance.exports.memory
    const pages = Math.ceil((length + align) / PAGE)
    const end = (memory.grow(pages) + pages) * PAGE
    const low = instance.exports.room && size % 2 === 0
    const at = low ? instance.exports.room() : (end - length) & -align
    new Uint8Array(memory.buffer).set(input, at)
    const result = instance.exports.main(at)
    put(0, result ?? 0n, Buffer.from(memory.buffer, at, length))
  } catch (e) {
    if (e instanceof WebAssembly.RuntimeError && code >= 0) put(1, BigInt(code), none)
    else put(2, 0n, Buffer.from(String(e && e.message || e)))
  }
}
