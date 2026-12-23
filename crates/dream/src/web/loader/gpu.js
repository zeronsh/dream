const gpu = d => {
  let device, context, format, commands, pass, multi, depth, lost = null, said = encoder.encode("")
  const COPIES = 12, READS_BACK = 9, DRAWN_ON = 16, PICTURE = 22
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
    device.queue.submit([commands.finish()])
    commands = undefined
  }
  const recorded = () => {
    if (commands) return commands
    queueMicrotask(submit)
    return commands = ready().createCommandEncoder()
  }
  return {
    async gpu_open(screen, ticket) {
      try {
        if (!globalThis.isSecureContext) throw new Error("a browser gives WebGPU only to pages from https or localhost")
        if (!navigator.gpu) throw new Error("this browser has no WebGPU, a current Chrome, Edge, Safari or Firefox has it")
        const adapter = await navigator.gpu.requestAdapter({ powerPreference: "high-performance" })
        if (!adapter) throw new Error("the browser finds none that it may use: turn on graphics acceleration in its settings, chrome://gpu says what is missing; without a window or a GPU Chrome needs --enable-unsafe-webgpu --use-webgpu-adapter=swiftshader --use-angle=swiftshader")
        const { maxStorageBufferBindingSize, maxBufferSize } = adapter.limits
        device = await adapter.requestDevice({ requiredLimits: { maxStorageBufferBindingSize, maxBufferSize } })
        device.lost.then(info => {
          if (info.reason === "destroyed") return
          lost = info.message || "the GPU was lost"
          console.error(lost)
        })
        device.addEventListener("uncapturederror", ({ error }) => {
          console.error(error.message)
          d.stop(new Panic(error.message))
        })
        const canvas = d.objects[screen]
        context = canvas.getContext("webgpu")
        if (!context) throw new Error("the canvas is already used for drawing without the GPU")
        format = navigator.gpu.getPreferredCanvasFormat()
        context.configure({ device, format, alphaMode: "opaque" })
        d.wake(ticket, 1)
      } catch (problem) {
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
      device.queue.writeBuffer(d.objects[buffer], offset, d.memory.buffer, at >>> 0, size)
    },
    gpu_read(buffer, offset, size, ticket) {
      const copy = device.createBuffer({ size, usage: READS_BACK })
      recorded().copyBufferToBuffer(d.objects[buffer], offset, copy, 0, size)
      submit()
      copy.mapAsync(1).then(() => d.wake(ticket, d.put(copy)), problem => d.wake(ticket, fail(problem)))
    },
    gpu_take(copy, at, size) {
      const buffer = d.take(copy)
      d.bytes(at, size).set(new Uint8Array(buffer.getMappedRange(0, size)))
      buffer.destroy()
    },
    gpu_destroy(handle) {
      submit()
      d.take(handle).destroy()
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
    gpu_end() {
      pass.end()
      pass = null
    },
  }
}
