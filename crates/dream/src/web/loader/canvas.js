const COLORS = new Map()
const css = color => {
  let text = COLORS.get(color)
  if (text === undefined) {
    if (COLORS.size > 4096) COLORS.clear()
    COLORS.set(color, text = "#" + (color >>> 0).toString(16).padStart(8, "0"))
  }
  return text
}
const TAU = 2 * Math.PI
const DISC_WORDS = 4

const layer = (d, under) => {
  const over = document.createElement("canvas")
  Object.assign(over.style, { position: "absolute", pointerEvents: "none", margin: 0 })
  const place = (name, size) => {
    const wanted = `${size}px`
    if (over.style[name] !== wanted) over.style[name] = wanted
  }
  d.lay = () => {
    place("left", under.offsetLeft)
    place("top", under.offsetTop)
    place("width", under.clientWidth)
    place("height", under.clientHeight)
    if (over.width === under.width && over.height === under.height) return
    d.sizes++
    over.width = under.width
    over.height = under.height
  }
  d.lay()
  under.after(over)
  return over
}

const ALIGNED = ["left", "center", "right"]

const canvas = d => {
  let written_on = null, written_size = 0, sizes = 0
  const write_in = (c, size) => {
    if (c === written_on && size === written_size && sizes === d.sizes) return
    written_on = c
    written_size = size
    sizes = d.sizes
    c.font = `${size}px system-ui, sans-serif`
  }
  return {
    canvas_open(handle) {
      const under = d.objects[handle]
      const context = under.getContext("2d") ?? layer(d, under).getContext("2d")
      return context ? d.put(context) : 0
    },
    canvas_clear(h, color) {
      const c = d.objects[h]
      written_on = null
      c.setTransform(1, 0, 0, 1, 0, 0)
      c.globalCompositeOperation = "copy"
      c.fillStyle = css(color)
      c.fillRect(0, 0, c.canvas.width, c.canvas.height)
      c.globalCompositeOperation = "source-over"
    },
    canvas_rect(h, x, y, width, height, color) {
      const c = d.objects[h]
      c.fillStyle = css(color)
      c.fillRect(x, y, width, height)
    },
    canvas_round(h, x, y, width, height, radius, color) {
      const c = d.objects[h]
      c.fillStyle = css(color)
      c.beginPath()
      c.roundRect(x, y, width, height, radius)
      c.fill()
    },
    canvas_disc(h, x, y, radius, color) {
      const c = d.objects[h]
      c.fillStyle = css(color)
      c.beginPath()
      c.arc(x, y, radius, 0, TAU)
      c.fill()
    },
    canvas_discs(h, at, count) {
      const c = d.objects[h], { f32, u32 } = d.see()
      for (let i = at >>> 2, end = i + count * DISC_WORDS; i < end; i += DISC_WORDS) {
        c.fillStyle = css(u32[i + 3])
        c.beginPath()
        c.arc(f32[i], f32[i + 1], f32[i + 2], 0, TAU)
        c.fill()
      }
    },
    canvas_line(h, x, y, to_x, to_y, width, color) {
      const c = d.objects[h]
      c.strokeStyle = css(color)
      c.lineWidth = width
      c.lineCap = "round"
      c.beginPath()
      c.moveTo(x, y)
      c.lineTo(to_x, to_y)
      c.stroke()
    },
    canvas_shape(h, at, count, color, width) {
      const c = d.objects[h], f32 = d.see().f32
      c.beginPath()
      for (let i = at >>> 2, end = i + count * 2; i < end; i += 2) c.lineTo(f32[i], f32[i + 1])
      if (width > 0) {
        c.strokeStyle = css(color)
        c.lineWidth = width
        c.lineJoin = "round"
        c.stroke()
      } else {
        c.fillStyle = css(color)
        c.fill()
      }
    },
    canvas_text(h, at, length, x, y, size, color, align) {
      const c = d.objects[h]
      c.fillStyle = css(color)
      write_in(c, size)
      c.textAlign = ALIGNED[align]
      c.fillText(d.text(at, length), x, y)
    },
    canvas_text_width(h, at, length, size) {
      const c = d.objects[h]
      write_in(c, size)
      return c.measureText(d.text(at, length)).width
    },
    canvas_picture(h, at, width, height, x, y) {
      const bytes = d.bytes(at, width * height * 4)
      d.objects[h].putImageData(new ImageData(new Uint8ClampedArray(bytes), width, height), x, y)
    },
  }
}
