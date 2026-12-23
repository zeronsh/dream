import fs from "node:fs"
import crypto from "node:crypto"
import v8 from "node:v8"

const [, file, ...args] = process.argv
v8.setFlagsFromString("--no-turbo-fast-api-calls")
const module = new WebAssembly.Module(fs.readFileSync(file))
const asked = WebAssembly.Module.imports(module)
const ABORTED = 101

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

const PREVIEW = "wasi_snapshot_preview1"
const PROGRESS = 20
const WASI = asked.some(i => i.module === PREVIEW) && (await import("node:wasi")).WASI
let instance
let tests

function load() {
  const given = { dream }
  let wasi
  if (WASI) {
    const preopens = { "/": "/", ".": "." }
    wasi = new WASI({ version: "preview1", args: [file, ...args], env: { ...process.env, PWD: process.cwd() }, preopens })
    given[PREVIEW] = { ...wasi.wasiImport, proc_exit: code => process.exit(code) }
  }
  for (const { module: from, name, kind } of asked) {
    given[from] ??= {}
    if (kind !== "function" || given[from][name]) continue
    given[from][name] = () => {
      say(`panic: the program calls \`${name}\` of the module \`${from}\`, which only its page has`)
      process.exit(ABORTED)
    }
  }
  instance = new WebAssembly.Instance(module, given)
  memory = instance.exports.memory
  if (wasi?.finalizeBindings) wasi.finalizeBindings(instance, { memory })
  else wasi?.start({ exports: { memory, _start() {} } })
  tests = instance.exports.tests?.()
}

function test_the_rest() {
  const progress = bytes(tests, PROGRESS).slice()
  if (new Uint32Array(progress.buffer)[0] === 0) process.exit(ABORTED)
  clearTimeout(timer)
  load()
  bytes(tests, PROGRESS).set(progress)
  enter("start")
}

function enter(name) {
  try {
    instance.exports[name]()
  } catch (e) {
    if (e instanceof RangeError) say("panic: stack overflow")
    else if (!(e instanceof WebAssembly.RuntimeError)) say(String(e?.stack ?? e))
    else if (e.message !== "unreachable") say(`panic: ${e.message}`)
    if (tests === undefined) process.exit(ABORTED)
    setImmediate(test_the_rest)
  }
}

load()
enter("start")
