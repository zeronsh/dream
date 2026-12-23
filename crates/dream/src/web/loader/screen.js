const KEYS = "Escape Backspace Tab Enter Space ArrowLeft ArrowRight ArrowUp ArrowDown ShiftLeft ShiftRight ControlLeft ControlRight AltLeft AltRight MetaLeft MetaRight KeyA KeyB KeyC KeyD KeyE KeyF KeyG KeyH KeyI KeyJ KeyK KeyL KeyM KeyN KeyO KeyP KeyQ KeyR KeyS KeyT KeyU KeyV KeyW KeyX KeyY KeyZ Digit0 Digit1 Digit2 Digit3 Digit4 Digit5 Digit6 Digit7 Digit8 Digit9 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 Insert Delete Home End PageUp PageDown CapsLock Minus Equal BracketLeft BracketRight Backslash Semicolon Quote Backquote Comma Period Slash".split(" ")
const KEY_NUMBERS = new Map(KEYS.map((name, i) => [name, i + 1]))
const MOVED = 1, PRESSED = 2, RELEASED = 3, LEFT = 4, WHEEL = 5, KEY_DOWN = 6, KEY_UP = 7, TYPED = 8, FOCUS_LOST = 9
const POINTER_KINDS = { mouse: 0, touch: 1, pen: 2 }
const EVENT_WORDS = 8
const MOST_EVENTS = 4096

const screen = d => {
  let queue = new Float64Array(MOST_EVENTS * EVENT_WORDS)
  let count = 0, opened = 0
  const note = (kind, a, b, x, y, z, w, time) => {
    if (count === MOST_EVENTS) return
    queue.set([kind, a, b, x, y, z, w, time], count++ * EVENT_WORDS)
  }
  const fit = canvas => {
    const ratio = globalThis.devicePixelRatio || 1
    const width = Math.max(1, Math.round(canvas.clientWidth * ratio)), height = Math.max(1, Math.round(canvas.clientHeight * ratio))
    if (canvas.width !== width) canvas.width = width
    if (canvas.height !== height) canvas.height = height
    return ratio
  }
  const pointer = kind => e => {
    const canvas = e.currentTarget, box = canvas.getBoundingClientRect()
    const x = (e.clientX - box.left) * canvas.width / box.width, y = (e.clientY - box.top) * canvas.height / box.height
    note(kind, e.pointerId, (POINTER_KINDS[e.pointerType] ?? 0) << 8 | Math.max(0, e.button), x, y, e.pressure, e.buttons, e.timeStamp)
  }
  const listen = canvas => {
    const on = (target, name, handler, options) => target.addEventListener(name, handler, options)
    on(canvas, "pointermove", pointer(MOVED))
    on(canvas, "pointerdown", e => { canvas.focus({ preventScroll: true }); canvas.setPointerCapture(e.pointerId); pointer(PRESSED)(e) })
    on(canvas, "pointerup", pointer(RELEASED))
    on(canvas, "pointercancel", pointer(RELEASED))
    on(canvas, "pointerleave", pointer(LEFT))
    on(canvas, "contextmenu", e => e.preventDefault())
    on(canvas, "wheel", e => {
      const scale = e.deltaMode === 1 ? 16 : e.deltaMode === 2 ? canvas.clientHeight : 1
      note(WHEEL, 0, 0, e.deltaX * scale, e.deltaY * scale, 0, 0, e.timeStamp)
      e.preventDefault()
    }, { passive: false })
    on(canvas, "keydown", e => {
      const key = KEY_NUMBERS.get(e.code) ?? 0
      note(KEY_DOWN, key, e.repeat ? 1 : 0, 0, 0, 0, 0, e.timeStamp)
      if (e.ctrlKey || e.metaKey || e.altKey) return
      if ([...e.key].length === 1) note(TYPED, e.key.codePointAt(0), 0, 0, 0, 0, 0, e.timeStamp)
      if (!/^F\d+$/.test(e.code)) e.preventDefault()
    })
    on(canvas, "keyup", e => note(KEY_UP, KEY_NUMBERS.get(e.code) ?? 0, 0, 0, 0, 0, 0, e.timeStamp))
    on(canvas, "blur", e => note(FOCUS_LOST, 0, 0, 0, 0, 0, 0, e.timeStamp))
  }
  return {
    screen_open() {
      if (opened) return opened
      let canvas = d.canvas ?? document.querySelector("canvas")
      if (!canvas) document.body.append(canvas = document.createElement("canvas"))
      if (!canvas.hasAttribute("tabindex")) {
        canvas.tabIndex = 0
        canvas.style.outline = "none"
      }
      fit(canvas)
      listen(canvas)
      canvas.focus({ preventScroll: true })
      return opened = d.put(canvas)
    },
    screen_frame(handle, ticket) {
      requestAnimationFrame(() => {
        fit(d.objects[handle])
        d.wake(ticket)
      })
    },
    screen_size(handle, at) {
      const canvas = d.objects[handle], ratio = fit(canvas)
      const f64 = d.see().f64, i = at >>> 3
      f64[i] = canvas.width
      f64[i + 1] = canvas.height
      f64[i + 2] = ratio
    },
    screen_pad(player, at) {
      const pad = navigator.getGamepads?.()[player]
      if (!pad) return 0
      const f64 = d.see().f64, i = at >>> 3
      for (let k = 0; k < 4; k++) f64[i + k] = Math.abs(pad.axes[k] ?? 0) < 0.08 ? 0 : pad.axes[k]
      f64[i + 4] = pad.buttons[6]?.value ?? 0
      f64[i + 5] = pad.buttons[7]?.value ?? 0
      f64[i + 6] = pad.buttons.slice(0, 16).reduce((all, b, k) => all + (b.pressed ? 2 ** k : 0), 0)
      return 1
    },
    screen_events(at, most) {
      const given = Math.min(count, most)
      d.see().f64.set(queue.subarray(0, given * EVENT_WORDS), at >>> 3)
      queue.copyWithin(0, given * EVENT_WORDS, count * EVENT_WORDS)
      count -= given
      return given
    },
    screen_title(at, length) {
      document.title = d.text(at, length)
    },
    screen_cursor(handle, at, length) {
      d.objects[handle].style.cursor = d.text(at, length)
    },
  }
}
