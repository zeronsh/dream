export const f = Math.fround

export async function open(shaders, features = []) {
  const fetched = fetch(shaders).then(r => r.text())
  const adapter = await navigator.gpu.requestAdapter({ powerPreference: "high-performance" })
  const has = features.filter(name => adapter.features.has(name))
  const { maxBufferSize, maxStorageBufferBindingSize } = adapter.limits
  const device = await adapter.requestDevice({ requiredFeatures: has, requiredLimits: { maxBufferSize, maxStorageBufferBindingSize } })
  device.onuncapturederror = e => console.error(e.error.message)
  const text = await fetched
  const code = device.createShaderModule({ code: text.replace(/var<immediate>/g, "@group(0) @binding(9) var<uniform>") })
  const card = { device, queue: device.queue, code, behind: [] }
  card.buffer = (what, usage = 0) => {
    const size = typeof what === "number" ? what : what.byteLength
    const made = device.createBuffer({ size, usage: usage | GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST | GPUBufferUsage.COPY_SRC, mappedAtCreation: typeof what !== "number" })
    if (typeof what !== "number") {
      new Uint8Array(made.getMappedRange()).set(new Uint8Array(what.buffer, what.byteOffset, size))
      made.unmap()
    }
    return made
  }
  card.values = size => device.createBuffer({ size, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST })
  card.texture = (width, height, format, usage) => device.createTexture({ size: [width, height], format, usage })
  card.kernel = entryPoint => device.createComputePipelineAsync({ layout: "auto", compute: { module: code, entryPoint } })
  card.bind = (pipeline, group, all) => device.createBindGroup({ layout: pipeline.getBindGroupLayout(group), entries: Object.entries(all).map(([binding, resource]) => ({ binding: +binding, resource })) })
  card.wait = async most => {
    card.behind.push(card.queue.onSubmittedWorkDone())
    while (card.behind.length > most) await card.behind.shift()
  }
  card.show = async (texture, width, height) => {
    const row = width * 4 + 255 & -256
    const back = device.createBuffer({ size: row * height, usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST })
    const work = device.createCommandEncoder()
    work.copyTextureToBuffer({ texture }, { buffer: back, bytesPerRow: row }, [width, height])
    card.queue.submit([work.finish()])
    await back.mapAsync(GPUMapMode.READ)
    const all = new Uint8Array(back.getMappedRange()), lines = []
    for (let y = 0; y < height; y++) lines.push(all.subarray(y * row, y * row + width * 4).join(", "))
    console.log(`[${lines.join(", ")}]`)
  }
  return card
}

export function numbers(seed = 88172645) {
  return () => {
    seed ^= seed << 13
    seed ^= seed >>> 17
    seed ^= seed << 5
    return (seed >>> 8) / 16777216
  }
}
