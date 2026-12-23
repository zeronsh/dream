import fs from "node:fs"
import crypto from "node:crypto"

const [, file, ...args] = process.argv
const module = new WebAssembly.Module(fs.readFileSync(file))
const asked = WebAssembly.Module.imports(module)
const ABORTED = 134

let memory
let timer
const bytes = (address, length) => new Uint8Array(memory.buffer, address >>> 0, length >>> 0)

function put(fd, from) {
  while (from.length) {
    try {
      from = from.subarray(fs.writeSync(fd, from))
    } catch (e) {
      if (e.code === "EAGAIN") continue
      if (e.code === "EPIPE") process.exit(ABORTED)
      throw e
    }
  }
}

const say = text => put(2, Buffer.from(text + "\n"))
const names = Buffer.from([file, ...args].map(a => a + "\0").join(""))
const MOST_AT_ONCE = 65536

const dream = {
  panic: (address, length) => say(Buffer.from(bytes(address, length)).toString()),
  write: (fd, address, length) => put(fd, Buffer.from(bytes(address, length))),
  now: () => performance.now(),
  wall: () => Date.now(),
  random(address, length) {
    for (let at = 0; at < length; at += MOST_AT_ONCE) {
      crypto.getRandomValues(bytes(address + at, Math.min(MOST_AT_ONCE, length - at)))
    }
  },
  args(address, length) {
    if (length >>> 0 >= names.length) bytes(address, names.length).set(names)
    return names.length
  },
  exit: code => process.exit(code),
  wake_at(time) {
    clearTimeout(timer)
    if (time >= 0) timer = setTimeout(() => enter("resume"), Math.max(0, time - performance.now()))
  },
}

const given = { dream }
if (asked.some(i => i.module === "wasi_snapshot_preview1")) {
  const { WASI } = await import("node:wasi")
  const wasi = new WASI({
    version: "preview1",
    args: [file, ...args],
    env: process.env,
    preopens: { "/": "/", ".": "." },
    returnOnExit: false,
  })
  given.wasi_snapshot_preview1 = wasi.wasiImport
  given.bind = wasi
}
for (const { module: from, name, kind } of asked) {
  given[from] ??= {}
  if (kind !== "function" || given[from][name]) continue
  given[from][name] = () => {
    say(`panic: the program calls \`${name}\` of the module \`${from}\`, which only its page has`)
    process.exit(ABORTED)
  }
}

const { bind, ...imports } = given
const instance = new WebAssembly.Instance(module, imports)
memory = instance.exports.memory
bind?.finalizeBindings(instance, { memory })

function enter(name) {
  try {
    instance.exports[name]()
  } catch (e) {
    if (e instanceof RangeError) say("panic: stack overflow")
    else if (!(e instanceof WebAssembly.RuntimeError)) say(String(e?.stack ?? e))
    else if (e.message !== "unreachable") say(`panic: ${e.message}`)
    process.exit(ABORTED)
  }
}

enter("start")
