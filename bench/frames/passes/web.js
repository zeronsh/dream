import { f, open } from "./hand.js"

const [width = 1920, height = 1080, frames = 300] = args.map(Number)
const card = await open("passes.wgsl"), { device, queue, code } = card
const use = GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.TEXTURE_BINDING
const w = Math.max(width >> 2, 1), h = Math.max(height >> 2, 1)
const [far, full, glow, across] = [[width, height], [width, height], [w, h], [w, h]].map(([x, y]) => card.texture(x, y, "rgba16float", use).createView())
const picture = card.texture(width, height, "rgba8unorm", GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC), seen = picture.createView()
const smooth = device.createSampler({ magFilter: "linear", minFilter: "linear" })
const values = [32, 16, 16, 16, 16].map(card.values), [view, half, wide, high, time] = values.map(buffer => ({ buffer }))
const made = (entryPoint, format) => device.createRenderPipelineAsync({ layout: "auto", vertex: { module: code, entryPoint: "whole" }, fragment: { module: code, entryPoint, targets: [{ format }] } })
const [land, clouded, glowing, blurred, shown] = await Promise.all(["land", "clouded", "glowing", "blurred", "shown"].map(name => made(name, name === "shown" ? "rgba8unorm" : "rgba16float")))
queue.writeBuffer(half.buffer, 0, new Float32Array([0.5 / w, 0.5 / h, 0, 0]))
queue.writeBuffer(wide.buffer, 0, new Float32Array([1 / w, 0, 0, 0]))
queue.writeBuffer(high.buffer, 0, new Float32Array([0, 1 / h, 0, 0]))
const passes = [
  [far, land, { 0: view }],
  [full, clouded, { 0: view, 2: far, 4: smooth }],
  [glow, glowing, { 1: half, 2: full, 4: smooth }],
  [across, blurred, { 1: wide, 2: glow, 4: smooth }],
  [glow, blurred, { 1: high, 2: across, 4: smooth }],
  [seen, shown, { 1: time, 2: full, 3: glow, 4: smooth }],
].map(([view, pipeline, all]) => ({ pipeline, bound: card.bind(pipeline, 0, all), painting: { colorAttachments: [{ view, loadOp: "clear", storeOp: "store" }] } }))
const sun = [0.48, 0.42, 0.77], long = Math.hypot(...sun)
for (let frame = 0; frame < frames; frame++) {
  const now = f(frame * f(0.0167))
  queue.writeBuffer(view.buffer, 0, new Float32Array([now * 0.8, 3.6 + Math.sin(now * 0.4) * 0.3, now * 1.5 - 12, now, ...sun.map(x => x / long), width / height]))
  queue.writeBuffer(time.buffer, 0, new Float32Array([now, 0, 0, 0]))
  const list = device.createCommandEncoder()
  for (const { pipeline, bound, painting } of passes) {
    const pass = list.beginRenderPass(painting)
    pass.setPipeline(pipeline), pass.setBindGroup(0, bound), pass.draw(3), pass.end()
  }
  queue.submit([list.finish()])
  await card.wait(2)
}
await card.wait(0)
if (args.length > 3 && args[3] !== "-") await card.show(picture, width, height)
console.log("end")
