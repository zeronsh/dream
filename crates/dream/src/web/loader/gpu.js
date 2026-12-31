const gpu = d => {
  let device, context, format, commands, pass, patches, near = 0, said = encoder.encode("")
  const COPIES = 12, READS_BACK = 9, DRAWN_ON = 16, PICTURE = 22, GIVEN = 192 | 8, WATCHED = 128 | 12
  const PLACE = 256, SLOTS = 256, NONE = 255, MOST_GROUPS = 4096, CANVAS = 24, SHADED = 22, QUIET = MOST_QUIET, SOON = 250
  const FORMATS = ["rgba8unorm", "r8unorm", "rgba16float", "depth32float", "rgba32float", "r32uint", "rgba32uint"], BYTES = { rgba8unorm: 4, r8unorm: 1, rgba16float: 8, depth32float: 4, rgba32float: 16, r32uint: 4, rgba32uint: 16 }
  const PATCH = 64, ON_CANVAS = 10, NOTHING_DRAWN = 9, DEEPNESS = [undefined, "depth24plus", FORMATS[3]]
  const PATCHES = "@group(0) @binding(0) var<storage, read_write> all: array<u32>;\n@group(0) @binding(1) var<storage> given: array<u32>;\n@compute @workgroup_size(1) fn main() { all[given[0]] = (all[given[0]] & ~given[1]) | given[2]; }"
  const kernels = new Map(), kernels_on = FORMATS.map(() => new Map()), painters = new Map(), with_groups = [], pages = [], leaving = [], batch = [null], multis = new Map(), depths = new Map()
  const color = { view: null, resolveTarget: undefined, storeOp: "store", clearValue: [0, 0, 0, 1], loadOp: "clear" }
  const deep = { view: null, depthClearValue: 1, depthLoadOp: "clear", depthStoreOp: "discard" }
  const picture = { colorAttachments: [color], depthStencilAttachment: undefined }
  const offsets = new Uint32Array(2), wanted = new Uint32Array(33)
  let stopped = null, looking = 0, idle = null, reads = 0, is_computing = false, tells_first = false, behind_us = [], quiet = 0, most_quiet = 1, timer = 0, is_busy = false, watched = [], slots = 0, names = 0, asked = Promise.resolve()
  const LIMIT = 1, USED = 2, ROOM = 3, SURE = 4, FRESH = 5, STALE = 6, DATA = 7, CHANGES = 8, HEAD = 64, IS_NEW = 256, REPEATS = 2
  let ring, current = null, head = 0, areas = [], here = null, looks = 0, pages_of_areas = 0, from = 0, age = 0, calls = [], told = 0, drawing = null, held = [], uses = []
  const fail = problem => {
    said = encoder.encode(String(problem?.message ?? problem))
    return 0
  }
  const checked = async (ticket, make) => {
    device.pushErrorScope("validation")
    const making = make()
    const [made, found] = await Promise.allSettled([making, device.popErrorScope()])
    const problem = made.reason ?? found.value
    d.wake(ticket, problem ? fail(problem) : d.put(made.value))
  }
  const module = async code => {
    const made = device.createShaderModule({ code })
    const { messages } = await made.getCompilationInfo()
    const wrong = messages.filter(m => m.type === "error")
    if (wrong.length > 0) {
      const lines = code.split("\n")
      throw new Error(wrong.map(m => `line ${m.lineNum} of the shader: ${m.message}\n  ${(lines[m.lineNum - 1] ?? "").trim()}`).join("\n"))
    }
    return made
  }
  const kept = (all, wanted, count) => {
    const { width, height } = context.canvas, old = all.get(count)
    if (old && old.width === width && old.height === height) return old.view
    old?.texture.destroy()
    const texture = device.createTexture({ size: [width, height], format: wanted, usage: DRAWN_ON, sampleCount: count })
    const view = texture.createView()
    all.set(count, { texture, view, width, height })
    return view
  }
  const ready = () => {
    if (device) return device
    throw new Panic("the GPU is used before it is open: `Gpu.open()?` comes first")
  }
  const send = u32 => {
    const fresh = u32[head + FRESH], stale = u32[head + STALE]
    if (stale > fresh) device.queue.writeBuffer(ring, fresh, u32.buffer, u32[head + DATA] + fresh, stale - fresh)
    u32[head + FRESH] = -1
    u32[head + STALE] = 0
  }
  const hand_over = u32 => {
    send(u32)
    u32[head + USED] = 0
    batch[0] = commands.finish()
    device.queue.submit(batch)
    batch[0] = null
    commands = undefined
    is_busy = true
  }
  const submit = (must_look = false) => {
    if (!commands || pass || is_computing) return
    const looks = watched.length > 0 && (must_look || looking === 0 && ++quiet >= most_quiet) ? look_after() : null
    hand_over(d.see().u32)
    if (watched.length > 0) timer ||= setTimeout(look, SOON)
    while (leaving.length > 0) leaving.pop().destroy()
    if (looks) {
      asked = Promise.all([asked, looks()])
      asked.catch(() => {})
    }
  }
  const repeated = () => {
    const { u32 } = d.see(), { reel } = here
    if (reel === null || from !== reel.base || u32[head] >>> 2 !== reel.end || u32[head + CHANGES] !== 0 || reel.age !== age || commands !== undefined) return false
    const { steps } = reel, work = device.createCommandEncoder()
    from = reel.end
    if (reel.looked !== looks) {
      reel.looked = looks
      reel.mades.forEach(looks_at)
    }
    for (let i = 0; i < steps.length; i++) {
      const step = steps[i], { kind } = step
      if (kind < 3) {
        if (kind === 1) on_canvas(step.film, step.note)
        const inner = work.beginRenderPass(step.picture)
        inner.executeBundles(step.bundle)
        inner.end()
      } else if (kind === 5) {
        const inner = work.beginComputePass(), { runs } = step
        let set = null
        for (let k = 0; k < runs.length; k++) {
          const run = runs[k]
          if (run.pipeline !== set) inner.setPipeline(set = run.pipeline)
          inner.setBindGroup(0, run.group, run.offsets, 0, run.count)
          inner.dispatchWorkgroups(run.across, run.down)
        }
        inner.end()
      } else if (kind === 7) work.clearBuffer(step.to)
      else work.copyBufferToBuffer(step.to, 0, step.by, 0, step.size)
    }
    if (leaving.length > 0 || watched.length > 0 && (quiet + 1 >= most_quiet || timer === 0)) {
      commands = work
      submit()
      return true
    }
    quiet++
    commands = work
    hand_over(u32)
    return true
  }
  const finish = () => {
    if (repeated()) return
    play()
    submit()
  }
  const look = () => {
    timer = 0
    if (watched.length === 0 || stopped || d.ended) return
    if (is_busy) timer = setTimeout(look, SOON)
    else look_now()
    is_busy = false
  }
  const look_now = () => {
    if (watched.length === 0) return
    recorded()
    submit(true)
  }
  const look_after = () => {
    const found = watched, size = slots * PLACE
    let copy = idle
    idle = null
    if (copy?.size !== size) {
      copy?.destroy()
      copy = device.createBuffer({ size, usage: READS_BACK })
    }
    pages.forEach((page, i) => commands.copyBufferToBuffer(page, 0, copy, i * SLOTS * PLACE, Math.min(slots - i * SLOTS, SLOTS) * PLACE))
    watched = []
    quiet = 0
    most_quiet = Math.min(most_quiet * 2, QUIET)
    looking++
    looks++
    found.forEach(kernel => kernel.is_watched = false)
    return async () => {
      await copy.mapAsync(1)
      const seen = new Uint32Array(copy.getMappedRange())
      for (const { slot, troubles } of found) {
        const trouble = seen[slot * PLACE / 4]
        if (trouble === 0 || stopped) continue
        stopped = `${troubles.split("\n")[trouble - 1] ?? "a panic"}, on the graphics card`
        if (reads === 0) d.stop(new Panic(stopped))
      }
      copy.unmap()
      idle?.destroy()
      idle = copy
      looking--
    }
  }
  const up_to_place = size => Math.max(size, 1) + PLACE - 1 & -PLACE
  const lay_ring = size => {
    const data = d.grow(Math.ceil(size / 65536)), { u32 } = d.see()
    ring = device.createBuffer({ size, usage: GIVEN })
    u32[head + USED] = 0
    u32[head + ROOM] = u32[head + SURE] = size
    u32[head + FRESH] = -1
    u32[head + STALE] = 0
    u32[head + DATA] = data
    age++
    for (const made of with_groups) made.forget()
  }
  const lay_areas = pages => {
    pages_of_areas = pages
    const at = d.grow(pages), half = pages * 32768
    if (head === 0) head = at >>> 2
    areas = [at + HEAD, at + half].map((start, i) => ({ start, end: at + (i + 1) * half, films: [], reel: null }))
    enter(areas[0])
  }
  const enter = next => {
    const { u32 } = d.see(), { start, end } = here = next
    u32[head] = start
    u32[head + CHANGES] = 0
    u32[head + LIMIT] = end
    from = start >>> 2
  }
  const other = () => here === areas[0] ? areas[1] : areas[0]
  const leaves = () => {
    const at = d.see().u32[head]
    if (from !== at >>> 2 || commands !== undefined) finish()
    if (at !== here.start) enter(other())
  }
  const facts_at = i => d.bytes(d.see().u32[i + 2], 14)
  const FILTERS = ["nearest", "linear", "linear"], samplers = []
  const KINDS = [undefined, "depth", "uint"]
  const READERS = [[16, "near:sampler;", "non-filtering"], [17, "even:sampler;", "filtering"], [SHADED, "shaded:sampler_comparison;", "comparison"]]
  const code_of = i => {
    const { u32 } = d.see()
    return d.text(u32[i], u32[i + 1])
  }
  const entries = (at, side, visibility, readers) => {
    const facts = facts_at(at), code = code_of(at), all = []
    READERS.forEach(([, name], i) => {
      if (code.includes(name)) readers[i] |= visibility
    })
    const filters = readers[1] & visibility
    for (let i = 0; i < facts[3]; i++) if (facts[6 + i] > 0) all.push({ binding: side * 4 + i, visibility, buffer: { type: facts[6 + i] === 1 ? "read-only-storage" : "storage" } })
    for (let i = 0; i < facts[4]; i++) all.push({ binding: 8 + side * 4 + i, visibility, texture: { sampleType: KINDS[facts[6 + facts[3] + i]] ?? (filters ? "float" : "unfilterable-float") } })
    if (facts[1] !== NONE) all.push({ binding: 18 + side, visibility, buffer: { type: "uniform", hasDynamicOffset: true } })
    if (facts[2] !== NONE) all.push({ binding: facts[2], visibility, buffer: { type: "storage" } })
    return all
  }
  const laid_out = (all, sides, readers, paints = "") => {
    READERS.forEach(([binding, , type], i) => {
      if (readers[i] > 0) all.push({ binding, visibility: readers[i], sampler: { type } })
    })
    if (paints) all.push({ binding: CANVAS, visibility: 4, storageTexture: { format: paints } })
    const layout = device.createBindGroupLayout({ entries: all })
    const plan = [], given = []
    sides.forEach((facts, side) => {
      for (let i = 0; i < facts[3] + facts[4]; i++) if (i >= facts[3] || facts[6 + i] > 0) plan.push({ side, word: 7 + i * 3, binding: side * 4 + (i < facts[3] ? i : 8 + i - facts[3]) })
      if (facts[1] !== NONE) given.push(side)
    })
    if (paints) plan.push({ side: 0, word: -2, binding: CANVAS })
    let groups = new Map(), count = 0
    const made = {
      layout, plan, given, readers, whole: device.createPipelineLayout({ bindGroupLayouts: [layout] }), troubles: undefined, slot: 0, place: NONE, is_watched: false,
      forget() {
        groups.clear()
        count = 0
      },
      known(hash, words) {
        for (let one = groups.get(hash); one; one = one.next) {
          let i = 0
          while (i < words && one.words[i] === wanted[i]) i++
          if (i === words) return one.group
        }
        return null
      },
      keep(hash, words, group) {
        if (count++ > MOST_GROUPS) this.forget()
        groups.set(hash, { words: wanted.slice(0, words), group, next: groups.get(hash) })
      },
    }
    with_groups.push(made)
    return made
  }
  const translated = (at, paints = "") => {
    const code = code_of(at)
    return device.createShaderModule({ code: paints && paints !== FORMATS[0] ? code.replaceAll(`texture_storage_2d<${FORMATS[0]}`, `texture_storage_2d<${paints}`) : code })
  }
  const watch = (made, i) => {
    const { u32 } = d.see(), place = facts_at(i)[2]
    if (place === NONE) return
    made.place = place
    made.slot = slots++
    made.troubles = d.text(u32[i + 3], u32[i + 4])
    if (made.slot >= pages.length * SLOTS) pages.push(device.createBuffer({ size: SLOTS * PLACE, usage: WATCHED }))
  }
  const looks_at = made => {
    if (made.troubles === undefined || made.is_watched) return
    made.is_watched = true
    watched.push(made)
  }
  const beside = { is_on: false, begun: new Set(), left: 0 }
  const begins_beside = (key, make) => {
    if (beside.begun.has(key)) return
    beside.begun.add(key)
    beside.is_on = true
    device.pushErrorScope("validation")
    try {
      make()
    } finally {
      device.popErrorScope().catch(() => {})
      beside.is_on = false
    }
  }
  const comes = async (all, key, made, making) => {
    beside.left++
    try {
      made.pipeline = await making
      if (!all.has(key)) all.set(key, made)
    } catch {}
    beside.left--
  }
  const kernel_of = (at, whole, on) => {
    const { u32 } = d.see(), code = whole ? -u32[at] : u32[at], all = on === NONE ? kernels : kernels_on[on]
    const known = all.get(code)
    if (known) return known
    const paints = on === NONE ? "" : FORMATS[on], readers = [0, 0, 0], made = laid_out(entries(at, 0, 4, readers), [facts_at(at)], readers, paints)
    const plan = { layout: made.whole, compute: { module: translated(at, paints), entryPoint: "main", constants: { whole } } }
    watch(made, at)
    if (ASKED.gpu_prepare) if (beside.is_on) return comes(all, code, made, device.createComputePipelineAsync(plan))
    made.pipeline = device.createComputePipeline(plan)
    all.set(code, made)
    return made
  }
  const mixed = (operation, from, to) => ({ operation, srcFactor: from, dstFactor: to })
  const OVER = "one-minus-src-alpha"
  const BLENDS = [
    undefined,
    { color: mixed("add", "src-alpha", OVER), alpha: mixed("add", "one", OVER) },
    { color: mixed("add", "src-alpha", "one"), alpha: mixed("add", "one", "one") },
    { color: mixed("add", "one", OVER), alpha: mixed("add", "one", OVER) },
  ]
  const UNMIXED = new Set(FORMATS.slice(4))
  const SHAPES = ["triangle-list", "triangle-strip", "line-list", "point-list"]
  const painter_of = (at, by, how) => {
    const { u32 } = d.see(), first = u32[at], second = by === 0 ? 0 : u32[by], wide = how + drawing.on, mode = how >> 5 & 3
    let all = painters.get(first)
    if (!all) painters.set(first, all = new Map())
    let kinds = all.get(second)
    if (!kinds) all.set(second, kinds = new Map())
    const known = kinds.get(wide)
    if (known) return known
    const points = facts_at(at), colors = by === 0 ? null : facts_at(by), { samples, drawn_on, deepness } = drawing
    const readers = [0, 0, 0], all_of = entries(at, 0, 1, readers)
    if (colors) all_of.push(...entries(by, 1, 2, readers))
    const made = laid_out(all_of, colors ? [points, colors] : [points], readers)
    const plan = {
      layout: made.whole,
      vertex: { module: translated(at), entryPoint: "main" },
      fragment: colors ? { module: translated(by), entryPoint: "main", targets: formats_of(drawing).map(format => ({ format, blend: UNMIXED.has(format) ? undefined : BLENDS[how >> 2 & 3] })) } : undefined,
      primitive: { topology: SHAPES[how & 3], cullMode: how >> 4 & 1 ? "back" : "none" },
      multisample: { count: samples },
      depthStencil: deepness > 0 ? { format: DEEPNESS[deepness], depthWriteEnabled: mode === 0, depthCompare: mode === 2 ? "always" : "less" } : undefined,
    }
    watch(made, colors ? by : at)
    if (ASKED.gpu_prepare) if (beside.is_on) return comes(kinds, wide, made, device.createRenderPipelineAsync(plan))
    made.pipeline = device.createRenderPipeline(plan)
    kinds.set(wide, made)
    return made
  }
  const formats_of = ({ drawn_on, all_beside }) => {
    const all = [drawn_on === ON_CANVAS ? format : FORMATS[drawn_on - 1]]
    for (let rest = all_beside; rest > 0; rest = Math.floor(rest / 8)) all.splice(1, 0, FORMATS[rest % 8 - 1])
    return all
  }
  const view_of = texture => texture.view_here ??= texture.createView()
  const group_of = (made, starts) => {
    const u32 = d.see().u32
    const all = made.plan.map(({ side, word, binding }, i) => {
      if (wanted[2 * i + 1] > 0) return { binding, resource: { buffer: ring, offset: wanted[2 * i], size: wanted[2 * i + 1] } }
      const object = d.objects[u32[starts[side] + word + 1]]
      return { binding, resource: object instanceof GPUTexture ? view_of(object) : { buffer: object } }
    })
    for (const side of made.given) all.push({ binding: 18 + side, resource: { buffer: ring, size: u32[starts[side] + 6] + 15 & ~15 } })
    if (made.troubles !== undefined) all.push({ binding: made.place, resource: { buffer: pages[Math.floor(made.slot / SLOTS)], offset: made.slot % SLOTS * PLACE, size: 4 } })
    READERS.forEach(([binding], i) => {
      if (made.readers[i] > 0) all.push({ binding, resource: samplers[i] ??= device.createSampler({ magFilter: FILTERS[i], minFilter: FILTERS[i], compare: i === 2 ? "less-equal" : undefined }) })
    })
    return device.createBindGroup({ layout: made.layout, entries: all })
  }
  const give = (made, first, second) => {
    const { u32 } = d.see(), { plan, given } = made
    let words = 0, hash = 0
    offsets[0] = offsets[1] = 0
    for (let i = 0; i < plan.length; i++) {
      const place = (plan[i].side === 0 ? first : second) + plan[i].word, is_kept = u32[place] === 2
      if (is_kept) held.push(u32[place + 1])
      wanted[words++] = is_kept ? d.objects[u32[place + 1]].name_here ??= ++names : u32[place + 1]
      wanted[words++] = is_kept ? 0 : up_to_place(u32[place + 2])
    }
    for (let i = 0; i < given.length; i++) offsets[i] = u32[(given[i] === 0 ? first : second) + 5]
    for (let i = 0; i < words; i++) {
      hash = Math.imul(hash ^ wanted[i], 0x9e3779b1)
      hash ^= hash >>> 15
    }
    hash &= 0x3fffffff
    let group = made.known(hash, words)
    if (group === null) made.keep(hash, words, group = group_of(made, [first, second]))
    return group
  }
  const issue = (into, all, count) => {
    let made = null, group = null, first = 0, second = 0, indices = null
    for (let i = 0; i < count; i++) {
      const call = all[i]
      if (call.made !== made) {
        made = call.made
        group = null
        into.setPipeline(made.pipeline)
      }
      if (call.group !== group || call.first !== first || call.second !== second) {
        group = call.group
        first = offsets[0] = call.first
        second = offsets[1] = call.second
        into.setBindGroup(0, group, offsets, 0, made.given.length)
      }
      if (call.draws === null) {
        into.draw(call.vertices, call.copies)
        continue
      }
      if (call.indices !== indices) into.setIndexBuffer(indices = call.indices, "uint32")
      for (let k = 0; k < call.copies; k++) into.drawIndexedIndirect(call.draws, 4 + k * 24)
    }
  }
  const played = () => {
    const old = drawing, count = told
    let is_same = old.count === count
    told = 0
    current = null
    for (let i = 0; is_same && i < count; i++) is_same = old.calls[i] === calls[i]
    if (!is_same) {
      const now = calls
      calls = old.calls
      old.calls = now
      old.count = count
      old.repeats = 0
      old.bundle = null
    } else if (old.repeats++ >= REPEATS) {
      if (old.bundle === null) {
        const work = device.createRenderBundleEncoder({ colorFormats: old.drawn_on === NOTHING_DRAWN ? [] : formats_of(old), depthStencilFormat: DEEPNESS[old.deepness], sampleCount: old.samples })
        issue(work, calls, count)
        old.bundle = [work.finish()]
      }
      return pass.executeBundles(old.bundle)
    }
    issue(pass, old.calls, count)
  }
  const passing = () => {
    if (is_computing) return computing()
    if (told > 0) played()
    current = null
    return pass
  }
  const opened = async () => {
    if (!globalThis.isSecureContext) throw new Error("a browser gives WebGPU only to pages from https or localhost")
    if (!navigator.gpu) throw new Error("this browser has no WebGPU, a current Chrome, Edge, Safari or Firefox has it")
    const adapter = await navigator.gpu.requestAdapter({ powerPreference: "high-performance" })
    if (!adapter) throw new Error("the browser finds none that it may use: turn on graphics acceleration in its settings, chrome://gpu says what is missing; without a window or a GPU Chrome needs --enable-unsafe-webgpu --use-webgpu-adapter=swiftshader --use-angle=swiftshader")
    const { maxStorageBufferBindingSize, maxBufferSize, maxTextureDimension2D, maxColorAttachmentBytesPerSample } = adapter.limits
    const requiredFeatures = ["indirect-first-instance", "float32-filterable", "subgroups"].filter(name => adapter.features?.has(name))
    tells_first = requiredFeatures[0] === "indirect-first-instance"
    const { subgroupMinSize: least, subgroupMaxSize: most } = adapter.info ?? {}
    near = requiredFeatures.includes("subgroups") && least > 3 && most < 129 ? least | most << 8 : 0
    return adapter.requestDevice({ requiredFeatures, requiredLimits: { maxStorageBufferBindingSize, maxBufferSize, maxTextureDimension2D, maxColorAttachmentBytesPerSample } })
  }
  let opening = opened()
  opening.catch(() => {})
  const recorded = () => {
    if (commands) return commands
    return commands = ready().createCommandEncoder()
  }
  const computing = () => {
    if (pass) return pass
    current = null
    return pass = recorded().beginComputePass()
  }
  const between = () => {
    if (pass && !is_computing) throw new Panic("a buffer is cleared before or after what is drawn, not between")
    pass?.end()
    pass = null
    return recorded()
  }
  const number_of = film => (film.deepness << 7 | film.samples << 9 | film.drawn_on << 13) + film.all_beside * 2 ** 17
  const begins = (films, i, is_known, make) => {
    let film = films[i]
    if (!film?.calls) film = films[i] = { age: 0, calls: [], count: 0, repeats: 0, bundle: null, on: 0, samples: 1, drawn_on: 0, all_beside: 0, deepness: 0, picture: null }
    if (!is_known) {
      film.age = age
      make(film, i)
      film.on = number_of(film)
    }
    drawing = film
    current = null
    pass = recorded().beginRenderPass(film.picture)
  }
  const on_canvas = (film, i) => {
    const { u32, f32 } = d.see(), samples = u32[i + 5], deepens = u32[i + 6] === 1
    const target = context.getCurrentTexture().createView(), clear = color.clearValue
    for (let k = 0; k < 4; k++) clear[k] = f32[i + 1 + k]
    color.view = samples > 1 ? kept(multis, format, samples) : target
    color.resolveTarget = samples > 1 ? target : undefined
    color.storeOp = samples > 1 ? "discard" : "store"
    if (deepens) deep.view = kept(depths, "depth24plus", samples)
    picture.depthStencilAttachment = deepens ? deep : undefined
    film.age = -1
    film.samples = samples
    film.all_beside = 0
    film.drawn_on = ON_CANVAS
    film.deepness = deepens ? 1 : 0
    film.picture = picture
  }
  const on_pictures = (film, i) => {
    const { u32 } = d.see(), how = u32[i + 1], deeper = u32[i + 2], count = (u32[i] >>> 16) - 11, clearValue = Array.from(new Float64Array(u32.slice(i + 3, i + 11).buffer))
    film.drawn_on = NOTHING_DRAWN
    film.all_beside = 0
    film.samples = 1
    film.deepness = deeper === 0 ? 0 : 2
    film.picture = { colorAttachments: [], depthStencilAttachment: deeper === 0 ? undefined : { view: view_of(d.objects[deeper]), depthClearValue: 1, depthLoadOp: "clear", depthStoreOp: how & 2 ? "store" : "discard" } }
    for (let k = 0; k < count; k++) {
      const texture = d.objects[u32[i + 11 + k]]
      film.picture.colorAttachments.push({ view: view_of(texture), clearValue, loadOp: how & 1 ? "clear" : "load", storeOp: "store" })
      if (k === 0) film.drawn_on = texture.kind_here + 1
      else film.all_beside = film.all_beside * 8 + texture.kind_here + 1
    }
  }
  const painted = i => {
    const { u32 } = d.see(), at = i + 7, by = u32[i + 6] === 0 ? 0 : at + u32[i + 6], made = painter_of(at, by, u32[i + 1]), group = give(made, at, by)
    const is_told = u32[i + 5] !== 0
    if (is_told) held.push(u32[i + 4], u32[i + 5])
    return { age, holds: held.splice(0), on: drawing.on, made, group, first: offsets[0], second: offsets[1], vertices: u32[i + 2], copies: u32[i + 3], indices: is_told ? d.objects[u32[i + 4]] : null, draws: is_told ? d.objects[u32[i + 5]] : null }
  }
  const ran = i => {
    const { u32 } = d.see(), made = kernel_of(i + 6, u32[i + 3], u32[i + 4] === 0 ? NONE : d.objects[u32[i + 5]].kind_here), group = give(made, i + 6, 0)
    return { age, holds: held.splice(0), on: 0, made, group, first: offsets[0], second: 0 }
  }
  const step_of_pipeline = (kind, [a, b, c, e]) => {
    const to = passing()
    if (kind === 9) to.setPipeline(d.objects[a])
    else if (kind === 10) {
      to.setBindGroup(a, d.objects[b])
      uses.push(d.objects[b].holds)
    } else if (kind === 11) {
      to.setVertexBuffer(a, d.objects[b])
      uses.push([b])
    } else if (kind === 12) {
      to.setIndexBuffer(d.objects[a], "uint32")
      uses.push([a])
    }
    else if (kind === 13) to.draw(a, b, c, e)
    else if (kind === 14) to.drawIndexed(a, b, c, 0, e)
    else to.dispatchWorkgroups(a, b, c)
  }
  const reel_of = (u32, films, base, end) => {
    const steps = [], mades = new Set()
    let runs = null, film = null, draws = 0
    const step = (kind, note, to = null, by = null, size = 0) => steps.push({ kind, picture: null, bundle: null, runs, film, note, to, by, size })
    for (let i = base; i < end; i += u32[i] >>> 16) {
      const kind = u32[i] & 255, own = films[i - base]
      if (kind === 5 || kind === 6) mades.add(own.made)
      if (kind < 3) {
        film = own
        draws = 0
        step(kind, i)
      } else if (kind === 4) {
        if (film) {
          if (draws > 0 && film.bundle === null) return null
          const { picture } = film, bundle = draws > 0 ? film.bundle : []
          Object.assign(steps.at(-1), { picture, bundle })
        }
        film = runs = null
      } else if (kind === 5) {
        if (!runs) {
          runs = []
          step(kind, i)
        }
        const { pipeline, given } = own.made
        runs.push({ pipeline, group: own.group, offsets: Uint32Array.of(own.first), count: given.length, across: u32[i + 1], down: u32[i + 2] })
      } else if (kind === 6) draws++
      else if (kind === 7 || kind === 8) {
        runs = null
        step(kind, i, d.objects[u32[i + 1]], d.objects[u32[i + 2]], u32[i + 3])
      } else if (kind !== 3) return { steps, mades, base: -1, end, looked: looks, age }
    }
    return { steps, mades, base, end, looked: looks, age }
  }
  const is_written = handle => {
    if ((pass || is_computing) && uses.flat().includes(handle)) throw new Panic("what a list of commands uses cannot be written before it is sent")
  }
  const play = () => {
    const { u32 } = d.see(), { start, films } = here, base = start >>> 2, end = u32[head] >>> 2, is_whole = from === base && !pass && !is_computing
    if (from === end) return
    let i = from, next = 0, is_new = false
    from = end
    for (; i < end; i = next) {
      const what = u32[i], k = i - base, kind = what & 255
      next = i + (what >>> 16)
      let film = films[k]
      const is_known = (what & IS_NEW) === 0 && film !== undefined && film.age === age
      if (what & IS_NEW) {
        here.reel = null
        is_new = true
        films.fill(undefined, k + 1, k + (what >>> 16))
      }
      if (kind < 4) {
        uses = []
        let to = next
        while (to < end && (u32[to] & 255) !== 4 && !(u32[to] & 16)) to += u32[to] >>> 16
        if (to >= end || u32[to] & 16) submit()
      }
      switch (kind) {
        case 1:
        case 2:
          begins(films, k, is_known, film => (kind === 1 ? on_canvas : on_pictures)(film, i))
          break
        case 3:
          recorded()
          is_computing = true
          break
        case 4:
          if (told > 0) played()
          pass?.end()
          pass = null
          is_computing = false
          break
        case 5: {
          if (!is_known) film = films[k] = ran(i)
          const { made } = film
          uses.push(film.holds)
          computing()
          if (current !== made) {
            current = made
            pass.setPipeline(made.pipeline)
          }
          offsets[0] = film.first
          pass.setBindGroup(0, film.group, offsets, 0, made.given.length)
          looks_at(made)
          pass.dispatchWorkgroups(u32[i + 1], u32[i + 2])
          break
        }
        case 6:
          if (!is_known || film.on !== drawing.on) film = films[k] = painted(i)
          calls[told++] = film
          uses.push(film.holds)
          looks_at(film.made)
          break
        case 7:
          between().clearBuffer(d.objects[u32[i + 1]])
          uses.push([u32[i + 1]])
          break
        case 8:
          between().copyBufferToBuffer(d.objects[u32[i + 1]], 0, d.objects[u32[i + 2]], 0, u32[i + 3])
          uses.push([u32[i + 1], u32[i + 2]])
          break
        case 16:
          is_written(u32[i + 1])
          submit()
          device.queue.writeBuffer(d.objects[u32[i + 1]], u32[i + 2], u32.buffer, 4 * i + 12, 4 * (next - i - 3))
          break
        default:
          if (ASKED.gpu_drawing) step_of_pipeline(kind, u32.subarray(i + 1, next))
      }
    }
    if (is_whole && !is_new && !pass && !is_computing && !(here.reel?.end === end && here.reel.age === age)) here.reel = reel_of(u32, films, base, end)
  }
  const brought = async (copy, ticket, make) => {
    reads++
    try {
      await Promise.all([copy.mapAsync(1), asked])
      d.wake(ticket, stopped ? fail(stopped) : d.put(make()))
    } catch (problem) {
      d.wake(ticket, fail(await is_lost(problem)))
    }
    reads--
  }
  const write_part = (target, word, bytes, first) => {
    const given = new Uint8Array(12)
    for (let i = 0; i < bytes.length; i++) {
      given[4 + first + i] = 255
      given[8 + first + i] = bytes[i]
    }
    new Uint32Array(given.buffer)[0] = word
    patches ??= device.createComputePipeline({ layout: "auto", compute: { module: device.createShaderModule({ code: PATCHES }), entryPoint: "main" } })
    const held = device.createBuffer({ size: PATCH, usage: GIVEN })
    device.queue.writeBuffer(held, 0, given)
    const encoder = device.createCommandEncoder(), work = encoder.beginComputePass()
    work.setPipeline(patches)
    work.setBindGroup(0, device.createBindGroup({ layout: patches.getBindGroupLayout(0), entries: [target, held].map((buffer, binding) => ({ binding, resource: { buffer } })) }))
    work.dispatchWorkgroups(1)
    work.end()
    device.queue.submit([encoder.finish()])
    held.destroy()
  }
  const is_lost = async problem => {
    if (problem?.name === "AbortError") await device.lost
    return problem
  }
  return {
    async gpu_open(screen, ticket) {
      const first = opening
      let found
      opening = null
      try {
        found = await (first ?? opened())
        found.lost.then(({ message }) => {
          if (device === found) d.stop(new Panic(`the graphics card was lost: ${message || "the browser does not say why"}`))
        })
        found.addEventListener("uncapturederror", ({ error }) => {
          if (d.ended) return
          console.error(error.message)
          d.stop(new Panic(error.message))
        })
        const canvas = d.objects[screen]
        context = canvas.getContext("webgpu")
        if (!context) throw new Error("the canvas is already used for drawing without the GPU")
        format = navigator.gpu.getPreferredCanvasFormat()
        context.configure({ device: found, format, alphaMode: "opaque" })
        device = found
        lay_areas(1)
        lay_ring(65536)
        d.at_leaving = leaves
        d.most_wide = found.limits.maxTextureDimension2D
        d.refit?.()
        d.wake(ticket, head * 4)
      } catch (problem) {
        found?.destroy()
        d.wake(ticket, fail(problem))
      }
    },
    gpu_near() {
      return near
    },
    gpu_problem(at) {
      if (at !== 0) d.bytes(at, said.length).set(said)
      return said.length
    },
    gpu_buffer(size, kind, at, length) {
      const uses = kind & 0xffff | COPIES
      if (kind >> 16 && device && !tells_first) throw new Panic("this browser counts copies of meshes only from the first: `first_copy` has to be 0")
      return d.put(ready().createBuffer({ size: size + 3 & ~3, usage: uses, label: d.text(at, length) }))
    },
    gpu_write(buffer, offset, at, size) {
      finish()
      is_written(buffer)
      const target = d.objects[buffer]
      if ((offset | size) & 3) {
        const bytes = d.bytes(at, size), head = Math.min(size, -offset & 3), rest = size - head & ~3
        if (head > 0) write_part(target, offset >>> 2, bytes.subarray(0, head), offset & 3)
        if (rest > 0) device.queue.writeBuffer(target, offset + head, bytes, head, rest)
        if (head + rest < size) write_part(target, offset + head + rest >>> 2, bytes.subarray(head + rest), 0)
      } else device.queue.writeBuffer(target, offset, d.memory.buffer, at >>> 0, size)
    },
    gpu_read(buffer, offset, size, ticket) {
      const skipped = offset & 3, whole = skipped + size + 3 & ~3
      const copy = device.createBuffer({ size: whole, usage: READS_BACK })
      play()
      recorded().copyBufferToBuffer(d.objects[buffer], offset - skipped, copy, 0, whole)
      submit(true)
      brought(copy, ticket, () => ({ copy, skipped }))
    },
    gpu_take(handle, at, size) {
      const { copy, skipped } = d.take(handle)
      d.bytes(at, size).set(new Uint8Array(copy.getMappedRange(), skipped, size))
      copy.destroy()
    },
    gpu_destroy(handle) {
      finish()
      age++
      const object = d.take(handle)
      if (commands) leaving.push(object)
      else object.destroy()
    },
    gpu_drop(handle) {
      play()
      d.drop(handle)
    },
    gpu_texture(width, height, at, size) {
      const made = ready().createTexture({ size: [width, height], format: "rgba8unorm", usage: PICTURE })
      made.kind_here = 0
      if (size > 0) device.queue.writeTexture({ texture: made }, d.memory.buffer, { offset: at >>> 0, bytesPerRow: width * 4 }, [width, height])
      return d.put(made)
    },
    gpu_sampler: (smooth, repeats) => {
      const filter = smooth ? "linear" : "nearest", mode = repeats ? "repeat" : "clamp-to-edge"
      return d.put(ready().createSampler({ magFilter: filter, minFilter: filter, addressModeU: mode, addressModeV: mode }))
    },
    gpu_drawing(at, length, ticket) {
      const { shader, settings } = JSON.parse(d.text(at, length))
      checked(ticket, async () => {
        const made = await module(shader)
        settings.vertex.module = settings.fragment.module = made
        settings.fragment.targets[0].format = format
        return device.createRenderPipelineAsync(settings)
      })
    },
    gpu_computing(at, length, ticket) {
      const { shader, entry } = JSON.parse(d.text(at, length))
      checked(ticket, async () => device.createComputePipelineAsync({ layout: "auto", compute: { module: await module(shader), entryPoint: entry } }))
    },
    gpu_bind(pipeline, group, at, count, ticket) {
      const handles = Array.from(d.see().u32.subarray(at >>> 2, (at >>> 2) + count))
      checked(ticket, async () => Object.assign(device.createBindGroup({
        layout: d.objects[pipeline].getBindGroupLayout(group),
        entries: handles.map((h, binding) => {
          const object = d.objects[h]
          return { binding, resource: object instanceof GPUBuffer ? { buffer: object } : object instanceof GPUTexture ? object.createView() : object }
        }),
      }), { holds: handles }))
    },
    gpu_play() {
      play()
      if (pages_of_areas < 64) lay_areas(pages_of_areas * 2)
      else enter(other())
    },
    gpu_room(bytes) {
      play()
      send(d.see().u32)
      leaving.push(ring)
      lay_ring(2 ** Math.ceil(Math.log2(Math.max(bytes, 2 * ring.size))))
    },
    gpu_lend(place, at, size) {
      const { u32 } = d.see()
      send(u32)
      if ((size & 3) === 0) device.queue.writeBuffer(ring, place, d.memory.buffer, at >>> 0, size)
      else {
        const whole = new Uint8Array(size + 3 & ~3)
        whole.set(d.bytes(at, size))
        device.queue.writeBuffer(ring, place, whole)
      }
      u32[head + SURE] = Math.min(u32[head + SURE], place)
    },
    gpu_picture(width, height, kind, painted) {
      const made = ready().createTexture({ size: [width, height], format: FORMATS[kind], usage: PICTURE | 1 | (painted ? 8 : 0) })
      made.kind_here = kind
      return d.put(made)
    },
    gpu_read_picture(handle, ticket) {
      const texture = d.objects[handle], { width, height } = texture, bytesPerRow = width * BYTES[texture.format] + 255 & -256
      const copy = device.createBuffer({ size: bytesPerRow * height, usage: READS_BACK })
      play()
      recorded().copyTextureToBuffer({ texture }, { buffer: copy, bytesPerRow }, [width, height])
      submit(true)
      brought(copy, ticket, () => copy)
    },
    gpu_take_picture(copy, at, row, height) {
      const buffer = d.take(copy), from = new Uint8Array(buffer.getMappedRange()), each = from.length / height, to = d.bytes(at, row * height)
      for (let y = 0; y < height; y++) to.set(from.subarray(y * each, y * each + row), y * row)
      buffer.destroy()
    },
    gpu_prepare(from, count) {
      const at = from >>> 2, by = at + 5, was = drawing, { u32 } = d.see()
      ready()
      if (count === 7) begins_beside([u32[at], u32[at + 5], u32[at + 6]].join(), () => kernel_of(at, u32[at + 5], u32[at + 6]))
      else if (count > 0) {
        const [how, samples, drawn_on, all_beside, deepness] = u32.slice(at + 10, at + 15)
        drawing = { samples, drawn_on, all_beside, deepness }
        drawing.on = number_of(drawing)
        try {
          begins_beside([u32[at], u32[by], how, drawing.on].join(), () => painter_of(at, u32[by] === 0 ? 0 : by, how))
        } finally {
          drawing = was
        }
      }
      return beside.left
    },
    gpu_wait(behind, ticket) {
      if (behind === 0) {
        play()
        look_now()
      }
      finish()
      behind_us.push(ready().queue.onSubmittedWorkDone())
      const last = behind === 0 ? Promise.all([...behind_us, asked]) : behind_us.length > behind ? behind_us[behind_us.length - behind - 1] : Promise.resolve()
      while (behind_us.length > behind) behind_us.shift()
      last.then(() => {
        if (d.ended) return
        try {
          d.exports.wake(ticket, stopped ? fail(stopped) : 1)
          leaves()
        } catch (problem) {
          d.breaks_off(problem)
        }
      }, async problem => d.wake(ticket, fail(await is_lost(problem))))
    },
  }
}
