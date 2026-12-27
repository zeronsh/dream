const instantiated = async (source, imports) => {
  const got = await (typeof source === "string" || source instanceof URL ? fetch(source) : source)
  if (got instanceof WebAssembly.Module) return WebAssembly.instantiate(got, imports)
  if (!(got instanceof Response)) return (await WebAssembly.instantiate(got, imports)).instance
  if (!got.ok) throw new Error(`${got.url} answers ${got.status}`)
  return (await WebAssembly.instantiateStreaming(got, imports)).instance
}

export async function start(options = {}) {
  const d = new Program(options)
  const imports = { ...pages(d), dream: Object.assign({}, PIECES) }
  d.attach(await instantiated(options.module ?? new URL("./NAME.wasm", import.meta.url), imports))
  const app = exported(d, { done: d.done, memory: d.memory })
  d.call(() => d.exports.start())
  d.left_program()
  return app
}
