import fs from "node:fs"
import crypto from "node:crypto"
import v8 from "node:v8"

const [, file, ...args] = process.argv
v8.setFlagsFromString("--no-turbo-fast-api-calls")
const code = fs.readFileSync(file)
const LEVELS = [
  ["relaxed SIMD", [1, 5, 1, 96, 1, 123, 0, 3, 2, 1, 0, 10, 14, 1, 12, 0, 32, 0, 32, 0, 32, 0, 253, 135, 2, 26, 11]],
  ["wide arithmetic", [1, 5, 1, 96, 1, 126, 0, 3, 2, 1, 0, 10, 12, 1, 10, 0, 32, 0, 32, 0, 252, 22, 26, 26, 11]],
]
const PREAMBLE = [0, 97, 115, 109, 1, 0, 0, 0]
let module
try {
  module = new WebAssembly.Module(code)
} catch (e) {
  const missing = LEVELS.filter(([, probe]) => !WebAssembly.validate(new Uint8Array([...PREAMBLE, ...probe]))).map(([what]) => what)
  if (!(e instanceof WebAssembly.CompileError) || !missing.length) throw e
  console.error(`error: node ${process.version} does not know ${missing.join(" and ")}: compile ${file} for another --cpu\n${e.message}`)
  process.exit(1)
}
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

const is_quiet = () => tests && new Uint32Array(memory.buffer, tests, CASE + 1)[CASE] > RESTARTS
const say = text => put(2, Buffer.from(text + "\n"))
const names = Buffer.from([file, ...args].map(a => a + "\0").join(""))
const MOST_AT_ONCE = 65536

const dream = {
  panic: (address, length) => is_quiet() || say(Buffer.from(bytes(address, length)).toString()),
  write: (fd, address, length) => is_quiet() || put(fd, Buffer.from(bytes(address, length))),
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
const PROGRESS = 24
const CASE = 5
const RESTARTS = 1
const WASI = asked.some(i => i.module === PREVIEW) && (await import("node:wasi")).WASI
let instance
let tests

const with_unsigned_addresses = call => (...given) => call(...given.map(x => typeof x === "number" ? x >>> 0 : x))

function quiet_or(write) {
  return (fd, parts, count, written) => {
    if (!is_quiet()) return write(fd, parts, count, written)
    const words = new DataView(memory.buffer)
    let all = 0
    for (let i = 0; i < count; i++) all += words.getUint32(parts + i * 8 + 4, true)
    words.setUint32(written, all, true)
    return 0
  }
}

function load() {
  const given = { dream }
  let wasi
  if (WASI) {
    const preopens = { "/": "/", ".": "." }
    wasi = new WASI({ version: "preview1", args: [file, ...args], env: { ...process.env, PWD: process.cwd() }, preopens })
    given[PREVIEW] = { ...wasi.wasiImport, proc_exit: code => process.exit(code) }
    if (WebAssembly.Module.exports(module).some(e => e.name === "tests")) given[PREVIEW].fd_write = quiet_or(wasi.wasiImport.fd_write)
    for (const [name, call] of Object.entries(given[PREVIEW])) given[PREVIEW][name] = with_unsigned_addresses(call)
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
  if (tests) new Uint32Array(memory.buffer, tests, CASE + 1)[CASE] = RESTARTS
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
    if (is_quiet()) {
    } else if (e instanceof RangeError) say("panic: stack overflow")
    else if (!(e instanceof WebAssembly.RuntimeError)) say(String(e?.stack ?? e))
    else if (e.message !== "unreachable") say(`panic: ${e.message}`)
    if (tests === undefined) process.exit(ABORTED)
    setImmediate(test_the_rest)
  }
}

load()
enter("start")
