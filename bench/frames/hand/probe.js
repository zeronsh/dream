const asked = new URLSearchParams(location.search)
globalThis.args = (asked.get("args") ?? "").split(" ").filter(Boolean)
const warm = +(asked.get("warm") ?? 20), wants_times = asked.has("times")
const now = () => performance.now()
let frames = 0, work = 0, from = 0, is_idle = false, begun = 0, first = 0, sent = 0, held = 0, most = 0, calls = 0, passes = 0, device, query, room, used = 0

function around(of, name, act) {
  const own = of.prototype[name]
  if (own) of.prototype[name] = function (...given) { return act.call(this, own, given) }
}
const busy = () => { is_idle = false }
around(GPUAdapter, "requestDevice", async function (own, [plan = {}]) {
  const has = wants_times && this.features.has("timestamp-query")
  device = await own.call(this, has ? { ...plan, requiredFeatures: [...plan.requiredFeatures ?? [], "timestamp-query"] } : plan)
  if (has) query = device.createQuerySet({ type: "timestamp", count: 4096 }), room = device.createBuffer({ size: 32768, usage: GPUBufferUsage.QUERY_RESOLVE | GPUBufferUsage.COPY_SRC })
  return device
})
const parts = []
for (const [name, kind] of [["beginComputePass", "kernels"], ["beginRenderPass", "drawing"]]) around(GPUCommandEncoder, name, function (own, [plan = {}]) {
  if (frames >= warm) passes++
  if (!query || frames < warm || used + 2 > 4096) return own.call(this, plan)
  parts.push(kind), used += 2
  return own.call(this, { ...plan, timestampWrites: { querySet: query, beginningOfPassWriteIndex: used - 2, endOfPassWriteIndex: used - 1 } })
})
const size_of = plan => plan.size[0] * (plan.size[1] ?? 1) * ({ rgba16float: 8, r8unorm: 1 }[plan.format] ?? 4)
around(GPUDevice, "createBuffer", function (own, [plan]) { const made = own.call(this, plan); made.held = plan.size; held += plan.size; most = Math.max(most, held); return made })
around(GPUDevice, "createTexture", function (own, [plan]) { const made = own.call(this, plan); made.held = size_of(plan); held += made.held; most = Math.max(most, held); return made })
for (const of of [GPUBuffer, GPUTexture]) around(of, "destroy", function (own) { held -= this.held ?? 0; this.held = 0; own.call(this) })
around(GPUQueue, "writeBuffer", function (own, given) {
  const [, , data, , count] = given
  if (frames >= warm) sent += count === undefined ? data.byteLength : count * (data.BYTES_PER_ELEMENT ?? 1), calls++
  return own.apply(this, given)
})
around(GPUQueue, "onSubmittedWorkDone", function (own) {
  const at = now(), done = own.call(this)
  frames++
  if (frames > warm) work += at - from
  if (frames === warm) begun = at
  probe.ended = at
  from = now(), is_idle = true
  return done.then(() => {
    if (!first) first = now()
    if (is_idle) from = now()
    queueMicrotask(busy)
  })
})
for (const name of ["createCommandEncoder", "createBindGroup"]) around(GPUDevice, name, function (own, given) { is_idle = false; return own.apply(this, given) })
globalThis.probe = {
  ended: 0,
  async tell() {
    const count = frames - warm, sums = { kernels: 0, drawing: 0 }
    if (query && used) {
      const back = device.createBuffer({ size: used * 8, usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST }), list = device.createCommandEncoder()
      list.resolveQuerySet(query, 0, used, room, 0), list.copyBufferToBuffer(room, 0, back, 0, used * 8)
      device.queue.submit([list.finish()])
      await back.mapAsync(GPUMapMode.READ)
      const all = new BigUint64Array(back.getMappedRange())
      parts.forEach((kind, i) => { if (all[i * 2 + 1] > all[i * 2]) sums[kind] += Number(all[i * 2 + 1] - all[i * 2]) / 1e3 })
    }
    const timed = parts.length / (passes / (count - 1)) || 1
    return { first_ms: first, frame_us: (probe.ended - begun) / count * 1e3, work_us: work / count * 1e3, kernels_us: sums.kernels / timed, drawing_us: sums.drawing / timed, held_bytes: most, sent_bytes: sent / count, writes: calls / count, script_bytes: performance.getEntriesByType("resource").filter(e => !e.name.includes("probe")).reduce((sum, e) => sum + e.decodedBodySize, 0) }
  },
}
