const gpu = d => {
  let device, context, format, commands, pass, multi, depth, patches, said = encoder.encode("")
  const COPIES = 12, READS_BACK = 9, DRAWN_ON = 16, PICTURE = 22, GIVEN = 192 | 8, WATCHED = 128 | 12
  const PLACE = 256, SLOTS = 256, NONE = 255
  const PATCH = 64
  const PATCHES = `@group(0) @binding(0) var<storage, read_write> all: array<u32>;
@group(0) @binding(1) var<storage> given: array<u32>;
@compute @workgroup_size(1) fn main() {
  all[given[0]] = (all[given[0]] & ~given[1]) | given[2];
}`
  const pipelines = new Map(), pages = [], idle = [], dying = []
  let stopped = null, reads = 0, drawn, samplers, watched = [], kernels = 0, names = 0, staged = new Uint8Array(1 << 16), used = 0, ring, asked = Promise.resolve()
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
  const kept = (old, wanted, use, samples) => {
    const { width, height } = context.canvas
    if (old && old.width === width && old.height === height && old.sampleCount === samples) return old
    old?.destroy()
    return device.createTexture({ size: [width, height], format: wanted, usage: use, sampleCount: samples })
  }
  const ready = () => {
    if (device) return device
    throw new Panic("the GPU is used before it is open: `Gpu.open()?` comes first")
  }
  const submit = () => {
    if (!commands || pass) return
    if (used > 0) device.queue.writeBuffer(ring, 0, staged, 0, used + 3 & ~3)
    const looks = watched.length > 0 ? look_after() : null
    device.queue.submit([commands.finish()])
    commands = undefined
    used = 0
    if (looks) {
      asked = Promise.all([asked, looks()])
      asked.catch(() => {})
    }
  }
  const look_after = () => {
    const found = watched, size = pages.length * SLOTS * PLACE
    const at = idle.findIndex(b => b.size === size)
    const copy = at >= 0 ? idle.splice(at, 1)[0] : device.createBuffer({ size, usage: READS_BACK })
    pages.forEach((page, i) => {
      commands.copyBufferToBuffer(page, 0, copy, i * SLOTS * PLACE, SLOTS * PLACE)
      commands.clearBuffer(page)
    })
    watched = []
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
      idle.push(copy)
    }
  }
  const lent = (at, size, room = Math.max(size, 4)) => {
    const from = used + PLACE - 1 & -PLACE, end = from + room
    if (end > staged.length || !ring) {
      if (end > staged.length) {
        const more = new Uint8Array(2 ** Math.ceil(Math.log2(end + 4)))
        more.set(staged.subarray(0, used))
        staged = more
      }
      const old = ring
      ring = device.createBuffer({ size: staged.length, usage: GIVEN })
      if (old && used > 0) device.queue.writeBuffer(old, 0, staged, 0, used + 3 & ~3)
    }
    staged.set(d.bytes(at, size), from)
    used = end
    return from
  }
  const told = at => {
    const [code, length, facts, troubles, lines, given, bytes, ...places] = d.see().u32.subarray(at >>> 2, (at >>> 2) + 31)
    return { code, length, facts: d.bytes(facts, 13), troubles, lines, given, bytes, places }
  }
  const entries = (facts, side, visibility) => {
    const all = []
    for (let i = 0; i < facts[3]; i++) if (facts[5 + i] > 0) all.push({ binding: side * 4 + i, visibility, buffer: { type: facts[5 + i] === 1 ? "read-only-storage" : "storage" } })
    for (let i = 0; i < facts[4]; i++) all.push({ binding: 8 + side * 4 + i, visibility, texture: {} })
    if (facts[1] !== NONE) all.push({ binding: 18 + side, visibility, buffer: { type: "uniform", hasDynamicOffset: true } })
    if (facts[2] !== NONE) all.push({ binding: 7, visibility, buffer: { type: "storage" } })
    return all
  }
  const laid_out = all => {
    const visibility = all.reduce((v, e) => e.texture ? v | e.visibility : v, 0)
    if (visibility > 0) for (const binding of [16, 17]) all.push({ binding, visibility, sampler: {} })
    const layout = device.createBindGroupLayout({ entries: all })
    return { layout, reads: visibility > 0, groups: new Map(), whole: device.createPipelineLayout({ bindGroupLayouts: [layout] }) }
  }
  const translated = t => device.createShaderModule({ code: d.text(t.code, t.length) })
  const kernel_of = t => {
    const known = pipelines.get(t.code)
    if (known) return known
    const made = laid_out(entries(t.facts, 0, 4))
    made.pipeline = device.createComputePipeline({ layout: made.whole, compute: { module: translated(t), entryPoint: "main" } })
    if (t.facts[2] !== NONE) {
      made.slot = kernels++
      made.troubles = d.text(t.troubles, t.lines)
      if (made.slot >= pages.length * SLOTS) pages.push(device.createBuffer({ size: SLOTS * PLACE, usage: WATCHED }))
    }
    pipelines.set(t.code, made)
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
  const SHAPES = ["triangle-list", "triangle-strip", "line-list", "point-list"]
  const painter_of = (points, colors, how) => {
    const key = `${points.code} ${colors.code} ${how} ${drawn.samples} ${drawn.has_depth}`
    const known = pipelines.get(key)
    if (known) return known
    const made = laid_out([...entries(points.facts, 0, 1), ...entries(colors.facts, 1, 2)])
    made.pipeline = device.createRenderPipeline({
      layout: made.whole,
      vertex: { module: translated(points), entryPoint: "main" },
      fragment: { module: translated(colors), entryPoint: "main", targets: [{ format, blend: BLENDS[how >> 2 & 3] }] },
      primitive: { topology: SHAPES[how & 3], cullMode: how >> 4 ? "back" : "none" },
      multisample: { count: drawn.samples },
      depthStencil: drawn.has_depth ? { format: "depth24plus", depthWriteEnabled: true, depthCompare: "less" } : undefined,
    })
    pipelines.set(key, made)
    return made
  }
  const give = (made, sides) => {
    const offsets = [], all = []
    let key = ""
    sides.forEach(({ facts, places, given, bytes }, side) => {
      const buffers = facts[3]
      for (let i = 0; i < buffers + facts[4]; i++) {
        if (i < buffers && facts[5 + i] === 0) continue
        const binding = side * 4 + (i < buffers ? i : 8 + i - buffers)
        const [holder, first, size] = places.slice(i * 3, i * 3 + 3)
        if (holder === 2) {
          const object = d.objects[first]
          key += ` ${object.name_here ??= ++names}`
          all.push([binding, () => object instanceof GPUTexture ? object.createView() : { buffer: object }])
        } else {
          const offset = lent(first, size)
          key = null
          all.push([binding, () => ({ buffer: ring, offset, size: Math.max(size + 3 & ~3, 4) })])
        }
      }
      if (facts[1] !== NONE) {
        const size = bytes + 15 & ~15
        offsets.push(lent(given, bytes, size))
        all.push([18 + side, () => ({ buffer: ring, size })])
      }
      if (facts[2] !== NONE) {
        const { slot } = made
        all.push([7, () => ({ buffer: pages[Math.floor(slot / SLOTS)], offset: slot % SLOTS * PLACE, size: 4 })])
      }
    })
    if (key !== null) {
      key += ` ${ring ? ring.name_here ??= ++names : 0}`
      const known = made.groups.get(key)
      if (known) return pass.setBindGroup(0, known, offsets)
    }
    if (made.reads) {
      samplers ??= ["nearest", "linear"].map(f => device.createSampler({ magFilter: f, minFilter: f }))
      samplers.forEach((sampler, i) => all.push([16 + i, () => sampler]))
    }
    const group = device.createBindGroup({ layout: made.layout, entries: all.map(([binding, resource]) => ({ binding, resource: resource() })) })
    if (key !== null) {
      if (made.groups.size > 500) made.groups.clear()
      made.groups.set(key, group)
    }
    pass.setBindGroup(0, group, offsets)
  }
  const recorded = () => {
    if (commands) return commands
    queueMicrotask(submit)
    return commands = ready().createCommandEncoder()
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
      let found
      try {
        if (!globalThis.isSecureContext) throw new Error("a browser gives WebGPU only to pages from https or localhost")
        if (!navigator.gpu) throw new Error("this browser has no WebGPU, a current Chrome, Edge, Safari or Firefox has it")
        const adapter = await navigator.gpu.requestAdapter({ powerPreference: "high-performance" })
        if (!adapter) throw new Error("the browser finds none that it may use: turn on graphics acceleration in its settings, chrome://gpu says what is missing; without a window or a GPU Chrome needs --enable-unsafe-webgpu --use-webgpu-adapter=swiftshader --use-angle=swiftshader")
        const { maxStorageBufferBindingSize, maxBufferSize, maxTextureDimension2D } = adapter.limits
        found = await adapter.requestDevice({ requiredLimits: { maxStorageBufferBindingSize, maxBufferSize, maxTextureDimension2D } })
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
        d.most_wide = maxTextureDimension2D
        d.refit?.()
        d.wake(ticket, 1)
      } catch (problem) {
        found?.destroy()
        d.wake(ticket, fail(problem))
      }
    },
    gpu_problem(at) {
      if (at !== 0) d.bytes(at, said.length).set(said)
      return said.length
    },
    gpu_buffer(size, kind, at, length) {
      const uses = kind | COPIES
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
      submit()
      reads++
      Promise.all([copy.mapAsync(1), asked]).then(() => d.wake(ticket, stopped ? fail(stopped) : d.put({ copy, skipped })), async problem => d.wake(ticket, fail(await is_lost(problem)))).finally(() => reads--)
    },
    gpu_take(handle, at, size) {
      const { copy, skipped } = d.take(handle)
      d.bytes(at, size).set(new Uint8Array(copy.getMappedRange(), skipped, size))
      copy.destroy()
    },
    gpu_destroy(handle) {
      submit()
      const object = d.take(handle)
      if (pass) dying.push(object)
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
    gpu_begin(red, green, blue, alpha, samples, has_depth) {
      ready()
      drawn = { samples, has_depth }
      const target = context.getCurrentTexture().createView()
      const clearValue = [red, green, blue, alpha]
      if (samples > 1) multi = kept(multi, format, DRAWN_ON, samples)
      const color = samples > 1 ? { view: multi.createView(), resolveTarget: target, storeOp: "discard" } : { view: target, storeOp: "store" }
      const settings = { colorAttachments: [{ ...color, clearValue, loadOp: "clear" }] }
      if (has_depth) {
        depth = kept(depth, "depth24plus", DRAWN_ON, samples)
        settings.depthStencilAttachment = { view: depth.createView(), depthClearValue: 1, depthLoadOp: "clear", depthStoreOp: "discard" }
      }
      pass = recorded().beginRenderPass(settings)
    },
    gpu_begin_computing() {
      pass = recorded().beginComputePass()
    },
    gpu_pipeline(pipeline) {
      pass.setPipeline(d.objects[pipeline])
    },
    gpu_bindings(group, bindings) {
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
      pass.dispatchWorkgroups(x, y, z)
    },
    gpu_run(at, across, down) {
      const t = told(at), made = kernel_of(t)
      pass.setPipeline(made.pipeline)
      give(made, [t])
      if (made.troubles !== undefined && !made.is_watched) {
        made.is_watched = true
        watched.push(made)
      }
      pass.dispatchWorkgroups(across, down)
    },
    gpu_paint(at, by, how, vertices, instances) {
      const points = told(at), colors = told(by), made = painter_of(points, colors, how)
      pass.setPipeline(made.pipeline)
      give(made, [points, colors])
      pass.draw(vertices, instances)
    },
    gpu_end() {
      pass.end()
      pass = null
      if (dying.length > 0) {
        submit()
        for (const object of dying.splice(0)) object.destroy()
      }
    },
  }
}
