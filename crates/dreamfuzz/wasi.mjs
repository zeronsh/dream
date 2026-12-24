import { readFileSync } from "node:fs"
import { WASI } from "node:wasi"

const [, , file, ...args] = process.argv
const wasi = new WASI({ version: "preview1", args: [file, ...args], returnOnExit: true })
const with_unsigned_addresses = call => (...given) => call(...given.map(x => typeof x === "number" ? x >>> 0 : x))
const calls = Object.entries(wasi.wasiImport).map(([name, call]) => [name, with_unsigned_addresses(call)])
const { instance } = await WebAssembly.instantiate(readFileSync(file), { wasi_snapshot_preview1: Object.fromEntries(calls) })
try {
    process.exitCode = wasi.start(instance)
} catch (e) {
    console.error(`panic ${e}`)
    process.exitCode = 1
}
