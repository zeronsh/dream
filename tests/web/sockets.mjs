import assert from "node:assert/strict"
import { createHash } from "node:crypto"
import { PATIENCE, browse, serve } from "./browser.mjs"

const [, , dir, only, count = 100000] = process.argv
const MANY = Number(count)
const pause = ms => new Promise(done => setTimeout(done, ms))
const TEXT = 1, BINARY = 2, CLOSE = 8
const framed = (code, bytes) => {
  const size = bytes.length, head = size < 126 ? Buffer.from([128 | code, size]) : size < 65536 ? Buffer.from([128 | code, 126, size >> 8, size & 255]) : Buffer.alloc(10)
  if (size >= 65536) head.writeUInt16BE((128 | code) << 8 | 127), head.writeBigUInt64BE(BigInt(size), 2)
  return Buffer.concat([head, bytes])
}
const say = text => framed(TEXT, Buffer.from(text))
const ended = new Set()
const ends = (wire, code) => {
  ended.add(wire)
  wire.write(framed(CLOSE, Buffer.from([code >> 8, code & 255])))
}
const paths = {
  "/echo": wire => (code, bytes) => wire.write(framed(code, bytes)),
  "/slow": wire => () => {
    wire.write(say("one"))
    setTimeout(() => wire.write(say("two")), 50)
    setTimeout(() => ends(wire, 3007), 100)
  },
  "/bytes": wire => () => {
    const one = framed(BINARY, Buffer.alloc(32, 1))
    wire.write(Buffer.concat(Array(MANY).fill(one)))
    ends(wire, 1000)
  },
  "/texts": wire => () => {
    const one = say("x".repeat(33))
    wire.write(Buffer.concat(Array(MANY).fill(one)))
    ends(wire, 1000)
  },
  "/leaves": wire => {
    const number = left++
    wire.write(say(`${number}`))
    setTimeout(() => number === 1 ? ends(wire, 1001) : wire.destroy(), 50)
    return () => {}
  },
  "/watched": wire => {
    wire.write(say("more"))
    watched = new Promise(done => wire.once("close", done))
    return () => {}
  },
}
let left = 0, watched

const server = await serve(dir)
server.on("upgrade", (ask, wire) => {
  const path = ask.url.split("?")[0]
  if (!paths[path]) return wire.destroy()
  const key = createHash("sha1").update(ask.headers["sec-websocket-key"] + "258EAFA5-E914-47DA-95CA-C5AB0DC85B11").digest("base64")
  wire.on("error", () => {})
  wire.write(`HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ${key}\r\n\r\n`)
  const hears = paths[path](wire)
  let kept = Buffer.alloc(0), whole = [], kind = 0
  wire.on("data", part => {
    kept = Buffer.concat([kept, part])
    while (kept.length >= 2) {
      const short = kept[1] & 127, head = short < 126 ? 2 : short === 126 ? 4 : 10
      if (kept.length < head + 4) return
      const size = short < 126 ? short : short === 126 ? kept.readUInt16BE(2) : Number(kept.readBigUInt64BE(2))
      if (kept.length < head + 4 + size) return
      const mask = kept.subarray(head, head + 4), bytes = Buffer.from(kept.subarray(head + 4, head + 4 + size))
      for (let i = 0; i < size; i++) bytes[i] ^= mask[i & 3]
      if (kept[0] & 15) kind = kept[0] & 15
      whole.push(bytes)
      const is_last = kept[0] & 128
      kept = kept.subarray(head + 4 + size)
      if (!is_last) continue
      if (kind === CLOSE) wire.end(ended.has(wire) ? undefined : framed(CLOSE, whole[0]))
      else hears(kind, Buffer.concat(whole))
      whole = []
    }
  })
})

await browse(process.env.DREAM_CHROME ?? "google-chrome", "400,300", async page => {
  const lines = () => page.said.flatMap(text => text.split("\n")).filter(line => !line.startsWith("in "))
  const run = async (what, wanted, last = "over") => {
    if (only && only !== what) return
    page.said.length = 0
    await page.open(`http://127.0.0.1:${server.address().port}/?${what}`)
    for (const end = Date.now() + PATIENCE; !lines().includes(last) && !page.said.some(line => line.startsWith("uncaught"));) {
      assert.ok(Date.now() < end, `${what} takes too long:\n${page.said.join("\n")}`)
      await pause(20)
    }
    if (wanted) assert.deepEqual(lines(), [...wanted, last])
    if (process.env.TELLS) console.log(page.said.join("\n"))
  }
  await run("echoes", ["echoed 60"])
  await run("waits", ["late 5, then true true, over true 3007"])
  await run("bytes", ["connected", `bytes ${MANY} ${MANY * 33}`])
  await run("texts", ["connected", `texts ${MANY} ${MANY * 33}`])
  await run("returns", ["0 hears 0", "0 lost", "1 hears 1", "1 over 1001", "2 hears 2", "2 lost", "refused true"])
  await run("breaks")
  if (only && only !== "breaks") return
  assert.ok(page.said[0].startsWith("uncaught: Panic") && page.said[0].includes("no more"), page.said.join("\n"))
  await Promise.race([watched, pause(5000).then(() => assert.fail("the socket of a program that ended stays open"))])
}, false).finally(() => server.close())
console.log("ok")
process.exit(0)
