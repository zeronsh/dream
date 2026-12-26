import { f, numbers, open } from "./hand.js"

const PHOTO = 1024, SPAN = 30
const [most_wide = 1920, most_high = 1080, frames = 600] = args.map(Number)
const card = await open("filters.wgsl"), { device, queue } = card
const photo = new Uint8Array(PHOTO * PHOTO * 4), next = numbers()
for (let y = 0, at = 0; y < PHOTO; y++) for (let x = 0; x < PHOTO; x++, at += 4) {
  const grain = f(next() * 40), base = ((x >> 6) + (y >> 6)) % 5 === 0 ? 200 : 40, u = x / PHOTO, v = y / PHOTO
  photo[at] = f(f(base * (1 - u)) + grain), photo[at + 1] = f(f(base * v) + grain), photo[at + 2] = f(f(base * u) + grain), photo[at + 3] = 255
}
const source = card.texture(PHOTO, PHOTO, "rgba8unorm", GPUTextureUsage.TEXTURE_BINDING | GPUTextureUsage.COPY_DST)
queue.writeTexture({ texture: source }, photo, { bytesPerRow: PHOTO * 4 }, [PHOTO, PHOTO])
const [lifted, halved, joined, finished] = await Promise.all(["lifted", "halved", "joined", "finished"].map(card.kernel))
const smooth = device.createSampler({ magFilter: "linear", minFilter: "linear" }), given = { buffer: card.values(16) }, values = new Float32Array(4)
values[2] = 0.75

function pictures(width, height) {
  const usage = GPUTextureUsage.TEXTURE_BINDING | GPUTextureUsage.STORAGE_BINDING, all = []
  const made = (width, height, format = "rgba16float", more = 0) => {
    const texture = card.texture(width, height, format, usage | more)
    all.push(texture)
    return { texture, width, height, view: texture.createView() }
  }
  const level = i => made(Math.max(width >> i + 1, 1), Math.max(height >> i + 1, 1))
  const full = made(width, height), down = [0, 1, 2, 3, 4].map(level), up = [0, 1, 2, 3].map(level), shown = made(width, height, "rgba8unorm", GPUTextureUsage.COPY_SRC), photo = { view: source.createView() }
  const run = (kernel, into, from, other, more = {}) => [kernel, card.bind(kernel, 0, { 0: from.view, 1: smooth, 2: into.view, ...(other ? { 3: other.view } : {}), ...more }), Math.ceil(into.width / 8), Math.ceil(into.height / 8)]
  const runs = [run(lifted, full, photo, null, { 9: given }), run(halved, down[0], full)]
  for (let i = 1; i < 5; i++) runs.push(run(halved, down[i], down[i - 1]))
  runs.push(run(joined, up[3], down[4], down[3]))
  for (let i = 2; i >= 0; i--) runs.push(run(joined, up[i], up[i + 1], down[i]))
  runs.push(run(finished, shown, up[0], full))
  return { runs, shown, close: () => { for (const texture of all) texture.destroy() } }
}

let all = pictures(most_wide, most_high)
for (let frame = 0; frame < frames; frame++) {
  if (frame > 0 && frame % SPAN === 0) {
    const parts = [4, 3, 2, 3][frame / SPAN % 4]
    all.close()
    all = pictures(Math.floor(most_wide * parts / 4), Math.floor(most_high * parts / 4))
  }
  const turn = frame % 240 / 240
  values[0] = turn * 0.25, values[1] = 0.25 - turn * 0.25
  queue.writeBuffer(given.buffer, 0, values)
  const list = device.createCommandEncoder(), work = list.beginComputePass()
  for (const [kernel, bound, across, down] of all.runs) work.setPipeline(kernel), work.setBindGroup(0, bound), work.dispatchWorkgroups(across, down)
  work.end()
  queue.submit([list.finish()])
  await card.wait(2)
}
await card.wait(0)
if (args.length > 3) await card.show(all.shown.texture, all.shown.width, all.shown.height)
console.log("end")
