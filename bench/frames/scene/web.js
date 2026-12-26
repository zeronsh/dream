import { f, numbers, open } from "./hand.js"

const FAR = 400, WIDE = 60, SHADES = 2048
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
const unit = a => { const long = Math.sqrt(dot(a, a)); return [a[0] / long, a[1] / long, a[2] / long] }

function balls(corners, indices, n) {
  const first = indices.length
  for (let face = 0; face < 8; face++) {
    const sign = [1 - (face & 1) * 2, 1 - (face & 2), 1 - (face & 4) / 2], start = corners.length / 4
    for (let i = 0; i <= n; i++) for (let j = 0; j <= n - i; j++) {
      const p = [i * sign[0], j * sign[1], (n - i - j) * sign[2]], long = f(Math.sqrt(dot(p, p)))
      corners.push(p[0] / long, p[1] / long, p[2] / long, 0)
    }
    const turns = ((face ^ face >> 1 ^ face >> 2) & 1) === 1
    for (let i = 0; i < n; i++) for (let j = 0; j < n - i; j++) {
      const row = start + i * (2 * n + 3 - i) / 2, next = start + (i + 1) * (2 * n + 2 - i) / 2
      const a = row + j, b = next + j, c = row + j + 1, d = next + j + 1
      if (turns) indices.push(a, c, b); else indices.push(a, b, c)
      if (j + 1 < n - i) if (turns) indices.push(b, c, d); else indices.push(b, d, c)
    }
  }
  return [first, indices.length - first]
}

function thrown(count) {
  const all = new Float32Array(count * 8), words = new Uint32Array(all.buffer), next = numbers()
  for (let at = 0; at < all.length; at += 8) {
    all[at] = (next() * 2 - 1) * 120, all[at + 1] = (next() * 2 - 1) * 20, all[at + 2] = (next() * 2 - 1) * 120
    all[at + 3] = f(0.3) + f(f(0.9) * next())
    all[at + 4] = (next() * 2 - 1) * 6, all[at + 5] = (next() * 2 - 1) * 6, all[at + 6] = (next() * 2 - 1) * 6
    words[at + 7] = f(next() * 16777215)
  }
  return all
}

const [count = 100000, width = 1920, height = 1080, frames = 600] = args.map(Number)
const card = await open("scene.wgsl", ["indirect-first-instance"]), { device, queue, code } = card
const corners = [], indices = [], meshes = [8, 4, 2, 1].map(n => balls(corners, indices, n))
const draws = [[0, 0], [1, 1], [2, 2], [3, 3], [2, 0], [3, 1]].flatMap(([mesh, k]) => [meshes[mesh][1], 0, meshes[mesh][0], 0, k * count])
const held = card.buffer(new Float32Array(corners)), order = card.buffer(new Uint32Array(indices), GPUBufferUsage.INDEX)
const objects = card.buffer(thrown(count)), whole = card.buffer(new Uint32Array(draws))
const near = card.buffer(80, GPUBufferUsage.INDIRECT), dark = card.buffer(40, GPUBufferUsage.INDIRECT)
const seen = card.buffer(count * 16), casts = card.buffer(count * 8), moved = card.values(112), drawn = card.values(128)
const picture = card.texture(width, height, "rgba8unorm", GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC)
const depths = card.texture(width, height, "depth32float", GPUTextureUsage.RENDER_ATTACHMENT)
const shades = card.texture(SHADES, SHADES, "depth32float", GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.TEXTURE_BINDING)
const drawing = (entryPoint, topology, cullMode, has_color) => device.createRenderPipelineAsync({
  layout: "auto", vertex: { module: code, entryPoint }, primitive: { topology, cullMode, frontFace: "ccw" },
  fragment: has_color ? { module: code, entryPoint: "lit", targets: [{ format: "rgba8unorm" }] } : undefined,
  depthStencil: { format: "depth32float", depthWriteEnabled: true, depthCompare: "less" },
})
const [step, ball, ground, shadow] = await Promise.all([card.kernel("step"), drawing("ball", "triangle-list", "back", true), drawing("ground", "triangle-strip", "none", true), drawing("shadow", "triangle-list", "back", false)])
const stepped = card.bind(step, 0, { 0: { buffer: objects }, 1: { buffer: near }, 2: { buffer: dark }, 3: { buffer: seen }, 4: { buffer: casts }, 9: { buffer: moved } })
const sampler = device.createSampler({ compare: "less-equal", magFilter: "linear", minFilter: "linear" }), view = shades.createView()
const bundle = (colorFormats, record) => {
  const work = device.createRenderBundleEncoder({ colorFormats, depthStencilFormat: "depth32float" })
  record(work)
  return [work.finish()]
}
const cast = bundle([], work => {
  work.setPipeline(shadow)
  work.setBindGroup(0, card.bind(shadow, 0, { 0: { buffer: held }, 1: { buffer: casts }, 2: { buffer: objects }, 9: { buffer: drawn } }))
  work.setIndexBuffer(order, "uint32")
  for (let i = 0; i < 2; i++) work.drawIndexedIndirect(dark, i * 20)
})
const shown = bundle(["rgba8unorm"], work => {
  work.setPipeline(ball)
  work.setBindGroup(0, card.bind(ball, 0, { 0: { buffer: held }, 1: { buffer: seen }, 2: { buffer: objects }, 9: { buffer: drawn } }))
  work.setBindGroup(1, card.bind(ball, 1, { 0: view, 1: sampler }))
  work.setIndexBuffer(order, "uint32")
  for (let i = 0; i < 4; i++) work.drawIndexedIndirect(near, i * 20)
  work.setPipeline(ground)
  work.setBindGroup(0, card.bind(ground, 0, { 9: { buffer: drawn } }))
  work.setBindGroup(1, card.bind(ground, 1, { 0: view, 1: sampler }))
  work.draw(4)
})
const casting = { colorAttachments: [], depthStencilAttachment: { view, depthClearValue: 1, depthLoadOp: "clear", depthStoreOp: "store" } }
const painting = {
  colorAttachments: [{ view: picture.createView(), clearValue: [0.4, 0.6, 0.9, 1], loadOp: "clear", storeOp: "store" }],
  depthStencilAttachment: { view: depths.createView(), depthClearValue: 1, depthLoadOp: "clear", depthStoreOp: "discard" },
}
const lens = [1.5 * height / width, 1.5, FAR / (FAR - 0.5), -FAR * 0.5 / (FAR - 0.5)]
const wide = Math.sqrt(1 + lens[0] ** 2), high = Math.sqrt(1 + lens[1] ** 2)
const down = unit([0.5, -0.8, 0.3]), side = unit(cross(down, [0, 1, 0])), top = cross(side, down)
const given = new Float32Array(28), told = new Float32Array(32)
new Uint32Array(given.buffer)[27] = count
given.set([lens[0] / wide, 1 / wide, lens[1] / high, 1 / high], 12), given.set([1 / 60, FAR, 1 / WIDE], 24)
told.set(lens, 12), told.set([...down, 1 / SHADES], 28)
const row = (into, at, axis, from, by, shift) => { into[at] = axis[0] * by, into[at + 1] = axis[1] * by, into[at + 2] = axis[2] * by, into[at + 3] = shift - dot(axis, from) * by }
for (let frame = 0; frame < frames; frame++) {
  const u = frame % 240 / 240, from = [-60 + 120 * u, 12, 60 - 30 * u]
  const ahead = unit([-from[0], -4 - from[1], -from[2]]), right = unit(cross(ahead, [0, 1, 0])), up = cross(right, ahead)
  const middle = [from[0] + ahead[0] * 50, from[1] + ahead[1] * 50, from[2] + ahead[2] * 50]
  row(told, 0, right, from, 1, 0), row(told, 4, up, from, 1, 0), row(told, 8, ahead, from, 1, 0)
  row(told, 16, side, middle, 1 / WIDE, 0), row(told, 20, top, middle, 1 / WIDE, 0), row(told, 24, down, middle, 1 / 300, 0.5)
  given.set(told.subarray(0, 12)), given.set(told.subarray(16, 24), 16)
  queue.writeBuffer(moved, 0, given), queue.writeBuffer(drawn, 0, told)
  const list = device.createCommandEncoder()
  list.copyBufferToBuffer(whole, 0, near, 0, 80), list.copyBufferToBuffer(whole, 80, dark, 0, 40)
  const work = list.beginComputePass()
  work.setPipeline(step), work.setBindGroup(0, stepped), work.dispatchWorkgroups(Math.ceil(count / 64)), work.end()
  const shading = list.beginRenderPass(casting)
  shading.executeBundles(cast), shading.end()
  const pass = list.beginRenderPass(painting)
  pass.executeBundles(shown), pass.end()
  queue.submit([list.finish()])
  await card.wait(2)
}
await card.wait(0)
if (args.length > 4) await card.show(picture, width, height)
console.log("end")
