const gpu = d => {
  let device, context, format, commands, pass, patches, near = 0, said = encoder.encode("")
  const COPIES = 12, READS_BACK = 9, DRAWN_ON = 16, PICTURE = 22, GIVEN = 192 | 8, WATCHED = 128 | 12
  const PLACE = 256, SLOTS = 256, NONE = 255, BY_WORDS = 1024, MOST_GROUPS = 4096, CANVAS = 24, SHADED = 22, QUIET = 16, SOON = 250
  const FORMATS = ["rgba8unorm", "r8unorm", "rgba16float", "depth32float", "rgba32float", "r32uint", "rgba32uint"], BYTES = { rgba8unorm: 4, r8unorm: 1, rgba16float: 8, depth32float: 4, rgba32float: 16, r32uint: 4, rgba32uint: 16 }
  const PATCH = 64
  const PATCHES = `@group(0) @binding(0) var<storage, read_write> all: array<u32>;
@group(0) @binding(1) var<storage> given: array<u32>;
@compute @workgroup_size(1) fn main() {
  all[given[0]] = (all[given[0]] & ~given[1]) | given[2];
}`
  const kernels = new Map(), kernels_on = FORMATS.map(() => new Map()), painters = new Map(), with_groups = [], pages = [], leaving = [], batch = [null], multis = new Map(), depths = new Map()
  const color = { view: null, resolveTarget: undefined, storeOp: "store", clearValue: [0, 0, 0, 1], loadOp: "clear" }
  const deep = { view: null, depthClearValue: 1, depthLoadOp: "clear", depthStoreOp: "discard" }
  const picture = { colorAttachments: [color], depthStencilAttachment: undefined }, one_color = picture.colorAttachments, sky = [0, 0, 0, 0], skies = []
  const offsets = new Uint32Array(2), wanted = new Uint32Array(33)
  let stopped = null, looking = 0, idle = null, is_late = false, reads = 0, samples = 1, drawn_on, depth_of = null, beside = [], all_beside = 0, is_computing = false, tells_first = false, behind_us = [], quiet = 0, most_quiet = 1, timer = 0, is_busy = false, watched = [], slots = 0, names = 0, asked = Promise.resolve()
  let staged = new Uint8Array(1 << 16), staged_words = new Uint32Array(staged.buffer), used = 0, fresh = Infinity, stale = 0, sure = Infinity, ring, current = null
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
  const send = () => {
    if (stale > fresh) device.queue.writeBuffer(ring, fresh, staged, fresh, stale - fresh)
    fresh = Infinity
    stale = 0
  }
  const submit = (must_look = false) => {
    if (!commands) return
    if (pass || is_computing) {
      is_late = true
      return
    }
    send()
    const looks = watched.length > 0 && (must_look || looking === 0 && ++quiet >= most_quiet) ? look_after() : null
    batch[0] = commands.finish()
    device.queue.submit(batch)
    batch[0] = null
    commands = undefined
    used = 0
    is_busy = true
    if (watched.length > 0) timer ||= setTimeout(look, SOON)
    while (leaving.length > 0) leaving.pop().destroy()
    if (looks) {
      asked = Promise.all([asked, looks()])
      asked.catch(() => {})
    }
  }
  const submit_soon = () => submit()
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
  const changed = (from, to) => {
    if (fresh > from) fresh = from
    if (stale < to) stale = to
  }
  const reserve = room => {
    if (ring && used + room <= staged.length) return
    send()
    if (ring) leaving.push(ring)
    if (room > staged.length || ring) {
      staged = new Uint8Array(2 ** Math.ceil(Math.log2(Math.max(room, 2 * staged.length))))
      staged_words = new Uint32Array(staged.buffer)
    }
    ring = device.createBuffer({ size: staged.length, usage: GIVEN })
    used = 0
    sure = staged.length >>> 2
    for (const made of with_groups) made.forget()
  }
  const lent = (at, size) => {
    const from = used, is_whole = ((at | size) & 3) === 0
    used += up_to_place(size)
    if (size > BY_WORDS && is_whole) {
      send()
      device.queue.writeBuffer(ring, from, d.memory.buffer, at, size)
      sure = Math.min(sure, from >>> 2)
    } else if (is_whole) {
      const u32 = d.see().u32
      let first = Infinity, last = 0
      for (let to = from >>> 2, i = at >>> 2, end = i + (size >>> 2); i < end; i++, to++) {
        const value = u32[i]
        if (to < sure && staged_words[to] === value) continue
        staged_words[to] = value
        if (first > to) first = to
        last = to + 1
      }
      if (last > 0) changed(first << 2, last << 2)
    } else {
      staged.set(d.bytes(at, size), from)
      changed(from, from + size + 3 & ~3)
    }
    return from
  }
  const facts_at = at => d.bytes(d.see().u32[(at >>> 2) + 2], 14)
  const FILTERS = ["nearest", "linear", "linear"], samplers = []
  const KINDS = [undefined, "depth", "uint"]
  const READERS = [[16, " near: sampler;", "non-filtering"], [17, " even: sampler;", "filtering"], [SHADED, " shaded: sampler_comparison;", "comparison"]]
  const code_of = at => {
    const u32 = d.see().u32, i = at >>> 2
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
    if (paints) plan.push({ side: 0, word: 32, binding: CANVAS })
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
  const watch = (made, at) => {
    const u32 = d.see().u32, i = at >>> 2, place = facts_at(at)[2]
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
  const kernel_of = at => {
    const u32 = d.see().u32, i = at >>> 2, whole = u32[i + 31], code = whole ? -u32[i] : u32[i]
    const paints = u32[i + 32] === 0 ? "" : d.objects[u32[i + 33]].format, all = paints ? kernels_on[FORMATS.indexOf(paints)] : kernels
    const known = all.get(code)
    if (known) return known
    const readers = [0, 0, 0], made = laid_out(entries(at, 0, 4, readers), [facts_at(at)], readers, paints)
    made.pipeline = device.createComputePipeline({ layout: made.whole, compute: { module: translated(at, paints), entryPoint: "main", constants: { whole } } })
    watch(made, at)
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
    const u32 = d.see().u32, first = u32[at >>> 2], second = u32[by >>> 2], kind = how | (depth_of === null ? 0 : depth_of === FORMATS[3] ? 2 : 1) << 7 | samples << 9 | (drawn_on ? FORMATS.indexOf(drawn_on) + 1 : 9) << 13, wide = kind + all_beside * 2 ** 17, mode = how >> 5 & 3
    let all = painters.get(first)
    if (!all) painters.set(first, all = new Map())
    let kinds = all.get(second)
    if (!kinds) all.set(second, kinds = new Map())
    const known = kinds.get(wide)
    if (known) return known
    const points = facts_at(at), colors = second === 0 ? null : facts_at(by)
    const readers = [0, 0, 0], all_of = entries(at, 0, 1, readers)
    if (colors) all_of.push(...entries(by, 1, 2, readers))
    const made = laid_out(all_of, colors ? [points, colors] : [points], readers)
    made.pipeline = device.createRenderPipeline({
      layout: made.whole,
      vertex: { module: translated(at), entryPoint: "main" },
      fragment: colors ? { module: translated(by), entryPoint: "main", targets: [drawn_on, ...beside].map(format => ({ format, blend: UNMIXED.has(format) ? undefined : BLENDS[how >> 2 & 3] })) } : undefined,
      primitive: { topology: SHAPES[how & 3], cullMode: how >> 4 & 1 ? "back" : "none" },
      multisample: { count: samples },
      depthStencil: depth_of ? { format: depth_of, depthWriteEnabled: mode === 0, depthCompare: mode === 2 ? "always" : "less" } : undefined,
    })
    watch(made, colors ? by : at)
    kinds.set(wide, made)
    return made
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
  const give = (made, at, by) => {
    const u32 = d.see().u32, { plan, given } = made, first = at >>> 2, second = by >>> 2
    let room = 0, words = 0, hash = 0
    for (let i = 0; i < plan.length; i++) {
      const place = (plan[i].side === 0 ? first : second) + plan[i].word
      if (u32[place] !== 2) room += up_to_place(u32[place + 2])
    }
    for (let i = 0; i < given.length; i++) room += up_to_place(u32[(given[i] === 0 ? first : second) + 6])
    if (room > 0) reserve(room)
    for (let i = 0; i < plan.length; i++) {
      const place = (plan[i].side === 0 ? first : second) + plan[i].word
      if (u32[place] === 2) {
        wanted[words++] = d.objects[u32[place + 1]].name_here ??= ++names
        wanted[words++] = 0
      } else {
        wanted[words++] = lent(u32[place + 1], u32[place + 2])
        wanted[words++] = up_to_place(u32[place + 2])
      }
    }
    for (let i = 0; i < given.length; i++) {
      const side = given[i] === 0 ? first : second
      offsets[i] = lent(u32[side + 5], u32[side + 6])
    }
    for (let i = 0; i < words; i++) {
      hash = Math.imul(hash ^ wanted[i], 0x9e3779b1)
      hash ^= hash >>> 15
    }
    hash &= 0x3fffffff
    let group = made.known(hash, words)
    if (group === null) made.keep(hash, words, group = group_of(made, [first, second]))
    if (current !== made) {
      current = made
      pass.setPipeline(made.pipeline)
    }
    pass.setBindGroup(0, group, offsets, 0, given.length)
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
    queueMicrotask(submit_soon)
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
  const paints = (at, by, how) => {
    const made = painter_of(at, by, how)
    give(made, at, by)
    looks_at(made)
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
        d.most_wide = found.limits.maxTextureDimension2D
        d.refit?.()
        d.wake(ticket, 1)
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
      submit()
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
      submit()
      const object = d.take(handle)
      if (pass) leaving.push(object)
      else object.destroy()
    },
    gpu_texture(width, height, at, size) {
      const made = ready().createTexture({ size: [width, height], format: "rgba8unorm", usage: PICTURE })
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
      checked(ticket, async () => device.createBindGroup({
        layout: d.objects[pipeline].getBindGroupLayout(group),
        entries: handles.map((h, binding) => {
          const object = d.objects[h]
          return { binding, resource: object instanceof GPUBuffer ? { buffer: object } : object instanceof GPUTexture ? object.createView() : object }
        }),
      }))
    },
    gpu_begin(red, green, blue, alpha, count, deepens) {
      ready()
      samples = count
      drawn_on = format
      beside = []
      all_beside = 0
      depth_of = deepens ? "depth24plus" : null
      const target = context.getCurrentTexture().createView(), clear = color.clearValue
      clear[0] = red
      clear[1] = green
      clear[2] = blue
      clear[3] = alpha
      color.view = samples > 1 ? kept(multis, format, samples) : target
      color.resolveTarget = samples > 1 ? target : undefined
      color.storeOp = samples > 1 ? "discard" : "store"
      color.loadOp = "clear"
      if (deepens) deep.view = kept(depths, "depth24plus", samples)
      deep.depthStoreOp = "discard"
      picture.colorAttachments = one_color
      picture.depthStencilAttachment = deepens ? deep : undefined
      current = null
      pass = recorded().beginRenderPass(picture)
    },
    gpu_begin_in(to, count, deeper, at, how) {
      ready()
      samples = 1
      const { u32 } = d.see(), first = to >>> 2, clear = new Float64Array(d.memory.buffer, at >>> 0, 4), into = skies[count] ??= Array.from({ length: count }, () => ({ view: null, storeOp: "store", clearValue: sky, loadOp: "load" }))
      for (let i = 0; i < 4; i++) sky[i] = clear[i]
      drawn_on = count === 0 ? "" : d.objects[u32[first]].format
      beside = []
      all_beside = 0
      for (let i = 0; i < count; i++) {
        const texture = d.objects[u32[first + i]]
        into[i].view = view_of(texture)
        into[i].loadOp = how & 1 ? "clear" : "load"
        if (i === 0) continue
        beside.push(texture.format)
        all_beside = all_beside * 8 + FORMATS.indexOf(texture.format) + 1
      }
      depth_of = deeper === 0 ? null : d.objects[deeper].format
      if (deeper !== 0) deep.view = view_of(d.objects[deeper])
      deep.depthStoreOp = how & 2 ? "store" : "discard"
      picture.colorAttachments = into
      picture.depthStencilAttachment = deeper === 0 ? undefined : deep
      current = null
      pass = recorded().beginRenderPass(picture)
    },
    gpu_begin_computing() {
      recorded()
      is_computing = true
    },
    gpu_pipeline(pipeline) {
      if (is_computing) computing()
      current = null
      pass.setPipeline(d.objects[pipeline])
    },
    gpu_bindings(group, bindings) {
      if (is_computing) computing()
      pass.setBindGroup(group, d.objects[bindings])
    },
    gpu_vertices(slot, buffer) {
      pass.setVertexBuffer(slot, d.objects[buffer])
    },
    gpu_indices(buffer) {
      pass.setIndexBuffer(d.objects[buffer], "uint32")
    },
    gpu_draw(vertices, instances, first_vertex, first_instance) {
      pass.draw(vertices, instances, first_vertex, first_instance)
    },
    gpu_draw_indexed(indices, instances, first_index, base, first_instance) {
      pass.drawIndexed(indices, instances, first_index, base, first_instance)
    },
    gpu_dispatch(x, y, z) {
      computing()
      pass.dispatchWorkgroups(x, y, z)
    },
    gpu_run(at, across, down) {
      const made = kernel_of(at)
      computing()
      give(made, at, at)
      looks_at(made)
      pass.dispatchWorkgroups(across, down)
    },
    gpu_paint(at, by, how, vertices, instances) {
      paints(at, by, how)
      pass.draw(vertices, instances)
    },
    gpu_paint_told(at, by, how, indices, draws, count) {
      paints(at, by, how)
      pass.setIndexBuffer(d.objects[indices], "uint32")
      for (let i = 0; i < count; i++) pass.drawIndexedIndirect(d.objects[draws], 4 + i * 24)
    },
    gpu_end() {
      pass?.end()
      pass = null
      is_computing = false
      if (!is_late) return
      is_late = false
      queueMicrotask(submit_soon)
    },
    gpu_picture(width, height, kind, painted) {
      return d.put(ready().createTexture({ size: [width, height], format: FORMATS[kind], usage: PICTURE | 1 | (painted ? 8 : 0) }))
    },
    gpu_read_picture(handle, ticket) {
      const texture = d.objects[handle], { width, height } = texture, bytesPerRow = width * BYTES[texture.format] + 255 & -256
      const copy = device.createBuffer({ size: bytesPerRow * height, usage: READS_BACK })
      recorded().copyTextureToBuffer({ texture }, { buffer: copy, bytesPerRow }, [width, height])
      submit(true)
      brought(copy, ticket, () => copy)
    },
    gpu_take_picture(copy, at, row, height) {
      const buffer = d.take(copy), from = new Uint8Array(buffer.getMappedRange()), each = from.length / height, to = d.bytes(at, row * height)
      for (let y = 0; y < height; y++) to.set(from.subarray(y * each, y * each + row), y * row)
      buffer.destroy()
    },
    async gpu_wait(behind, ticket) {
      if (behind === 0) look_now()
      submit()
      behind_us.push(ready().queue.onSubmittedWorkDone())
      try {
        while (behind_us.length > behind) await behind_us.shift()
        if (behind === 0) await asked
        d.wake(ticket, stopped ? fail(stopped) : 1)
      } catch (problem) {
        d.wake(ticket, fail(await is_lost(problem)))
      }
    },
    gpu_zero(buffer) {
      between().clearBuffer(d.objects[buffer])
    },
    gpu_copy(from, to, size) {
      between().copyBufferToBuffer(d.objects[from], 0, d.objects[to], 0, size)
    },
  }
}
