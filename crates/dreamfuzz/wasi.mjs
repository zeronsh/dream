import { readFileSync } from "node:fs"
import { WASI } from "node:wasi"

const [, , file, ...args] = process.argv
const wasi = new WASI({ version: "preview1", args: [file, ...args], returnOnExit: true })
const { instance } = await WebAssembly.instantiate(readFileSync(file), wasi.getImportObject())
try {
    process.exitCode = wasi.start(instance)
} catch (e) {
    console.error(`panic ${e}`)
    process.exitCode = 1
}
