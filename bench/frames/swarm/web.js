import { numbers, open } from "./hand.js"

const SIDE = 512, CELLS = SIDE * SIDE, PART = 1024
const [count = 1000000, width = 1920, height = 1080, frames = 600] = args.map(Number)
const card = await open("swarm.wgsl"), { device, queue, code } = card
const first = new Float32Array(count * 4), next = numbers()
for (let i = 0; i < first.length; i += 4) first[i] = next() * SIDE, first[i + 1] = next() * SIDE
const particles = { buffer: card.buffer(first) }, others = { buffer: card.buffer(count * 16) }, seats = { buffer: card.buffer(count * 8) }
const counts = { buffer: card.buffer(CELLS * 4) }, starts = { buffer: card.buffer(CELLS * 4) }, sums = { buffer: card.buffer(CELLS / PART * 4) }, before = { buffer: card.buffer(CELLS / PART * 4) }
const given = { buffer: card.values(16) }, seen = { buffer: card.values(16) }
const values = new Float32Array(4)
new Uint32Array(values.buffer)[0] = count, values[1] = 1 / 120
queue.writeBuffer(given.buffer, 0, values)
queue.writeBuffer(seen.buffer, 0, new Float32Array([Math.min(height / width, 1), Math.min(width / height, 1), 2 / width, 2 / height]))
const picture = card.texture(width, height, "rgba8unorm", GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC)
const add = { srcFactor: "one", dstFactor: "one", operation: "add" }
const [seated, summed, added, spread, sorted, pushed, sparks] = await Promise.all([...["seated", "summed", "added", "spread", "sorted", "pushed"].map(card.kernel), device.createRenderPipelineAsync({
  layout: "auto", vertex: { module: code, entryPoint: "spark" }, fragment: { module: code, entryPoint: "glow", targets: [{ format: "rgba8unorm", blend: { color: add, alpha: add } }] },
})])
const runs = [
  [seated, { 0: particles, 1: seats, 2: counts, 9: given }, Math.ceil(count / 64)],
  [summed, { 0: counts, 1: sums }, CELLS / PART],
  [added, { 0: sums, 1: before }, CELLS / PART / 256],
  [spread, { 0: counts, 1: before, 2: starts }, CELLS / PART],
  [sorted, { 0: particles, 1: seats, 2: starts, 3: others, 9: given }, Math.ceil(count / 64)],
  [pushed, { 0: others, 1: counts, 2: starts, 3: particles, 9: given }, Math.ceil(count / 64)],
].map(([kernel, all, groups]) => [kernel, card.bind(kernel, 0, all), groups])
const drawing = device.createRenderBundleEncoder({ colorFormats: ["rgba8unorm"] })
drawing.setPipeline(sparks), drawing.setBindGroup(0, card.bind(sparks, 0, { 0: particles, 9: seen })), drawing.draw(count * 3)
const shown = [drawing.finish()]
const painting = { colorAttachments: [{ view: picture.createView(), clearValue: [0, 0, 0, 1], loadOp: "clear", storeOp: "store" }] }
for (let frame = 0; frame < frames; frame++) {
  const list = device.createCommandEncoder()
  list.clearBuffer(counts.buffer)
  const work = list.beginComputePass()
  for (const [kernel, bound, groups] of runs) work.setPipeline(kernel), work.setBindGroup(0, bound), work.dispatchWorkgroups(groups)
  work.end()
  const pass = list.beginRenderPass(painting)
  pass.executeBundles(shown), pass.end()
  queue.submit([list.finish()])
  await card.wait(2)
}
await card.wait(0)
if (args.length > 4) await card.show(picture, width, height)
console.log("end")
