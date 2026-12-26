import { f, numbers, open } from "./hand.js"

const TILE = 32, GROUND = 0xffffffff, CLIPS = 256
const [count = 40000, width = 1920, height = 1080, frames = 600, , moves = 40] = args.map(Number)
const card = await open("damage.wgsl"), { device, queue, code } = card
const next = numbers(), clips = new Float32Array(CLIPS * 4)
for (let i = 0; i < clips.length; i += 4) clips[i] = next() * width, clips[i + 1] = next() * height, clips[i + 2] = 60 + f(next() * 200), clips[i + 3] = 60 + f(next() * 200)
const across = Math.ceil(width / TILE), down = Math.ceil(height / TILE)
const tiles = Array.from({ length: across * down }, () => []), marks = new Uint32Array(across * down)
let now = 1, changed = []
const numbers_ = new Float32Array(count * 8), words = new Uint32Array(numbers_.buffer)

function change(index, is_new) {
  const s = index * 8, x = numbers_[s], y = numbers_[s + 1], half_x = numbers_[s + 2], half_y = numbers_[s + 3]
  const left = Math.min(Math.max(f(f(x - half_x) - 1), 0) / TILE | 0, across - 1), right = Math.min(Math.max(f(f(x + half_x) + 1), 0) / TILE | 0, across - 1)
  const top = Math.min(Math.max(f(f(y - half_y) - 1), 0) / TILE | 0, down - 1), bottom = Math.min(Math.max(f(f(y + half_y) + 1), 0) / TILE | 0, down - 1)
  for (let row = top; row <= bottom; row++) for (let column = left; column <= right; column++) {
    const tile = row * across + column, all = tiles[tile]
    let low = 0, high = all.length
    while (low < high) {
      const middle = low + high >> 1
      if (all[middle] < index) low = middle + 1; else high = middle
    }
    if (is_new) all.splice(low, 0, index); else all.splice(low, 1)
    if (marks[tile] === now) continue
    marks[tile] = now
    changed.push(tile)
  }
}

for (let i = 0; i < count; i++) {
  const s = i * 8, clip = f(next() * CLIPS) | 0, k = clip * 4
  numbers_[s] = clips[k] + f((next() * 2 - 1) * clips[k + 2]), numbers_[s + 1] = clips[k + 1] + f((next() * 2 - 1) * clips[k + 3])
  numbers_[s + 2] = 3 + f(next() * 12), numbers_[s + 3] = 3 + f(next() * 12)
  numbers_[s + 4] = next() * Math.min(numbers_[s + 2], numbers_[s + 3])
  words[s + 5] = clip, words[s + 6] = f(next() * 16777215) | 100 + i % 156 << 24
  change(i, true)
}
const shapes = { buffer: card.buffer(numbers_) }, held = { buffer: card.buffer(clips) }, scale = { buffer: card.values(16) }
queue.writeBuffer(scale.buffer, 0, new Float32Array([2 / width, 2 / height, 0, 0]))
const picture = card.texture(width, height, "rgba8unorm", GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC)
const over = srcFactor => ({ srcFactor, dstFactor: "one-minus-src-alpha", operation: "add" })
const drawn = await device.createRenderPipelineAsync({
  layout: "auto", vertex: { module: code, entryPoint: "piece" }, primitive: { topology: "triangle-strip" },
  fragment: { module: code, entryPoint: "colored", targets: [{ format: "rgba8unorm", blend: { color: over("src-alpha"), alpha: over("one") } }] },
})
const painting = { colorAttachments: [{ view: picture.createView(), loadOp: "load", storeOp: "store" }] }
let pieces = new Uint32Array(1024), room, bound
for (let frame = 0; frame < frames; frame++) {
  if (frame > 0) {
    now++, changed.length = 0
    const moved = new Set()
    for (let n = 0; n < moves; n++) {
      const i = f(next() * count) | 0, s = i * 8
      change(i, false)
      numbers_[s] += f((next() * 2 - 1) * 20), numbers_[s + 1] += f((next() * 2 - 1) * 20)
      words[s + 6] = f(next() * 16777215) | words[s + 6] & 0xff000000
      change(i, true)
      moved.add(i)
    }
    for (const i of moved) queue.writeBuffer(shapes.buffer, i * 32, numbers_, i * 8, 8)
  }
  let used = 0
  for (const tile of changed) {
    const all = tiles[tile], at = tile % across | (tile / across | 0) << 16
    if (used + all.length * 2 + 2 > pieces.length) {
      const larger = new Uint32Array((used + all.length * 2 + 2) * 2)
      larger.set(pieces), pieces = larger
    }
    pieces[used++] = GROUND, pieces[used++] = at
    for (let k = 0; k < all.length; k++) pieces[used++] = all[k], pieces[used++] = at
  }
  if (!room || room.size < used * 4) {
    room?.destroy()
    room = card.buffer(pieces.byteLength)
    bound = card.bind(drawn, 0, { 0: { buffer: room }, 1: shapes, 2: held, 9: scale })
  }
  queue.writeBuffer(room, 0, pieces, 0, used)
  const list = device.createCommandEncoder(), pass = list.beginRenderPass(painting)
  pass.setPipeline(drawn), pass.setBindGroup(0, bound), pass.draw(4, used / 2), pass.end()
  queue.submit([list.finish()])
  await card.wait(2)
}
await card.wait(0)
if (args.length > 4 && args[4] !== "-") await card.show(picture, width, height)
console.log("end")
