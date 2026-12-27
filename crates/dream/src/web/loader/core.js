const decoder = new TextDecoder("utf-8", { ignoreBOM: true })
const MOST_WAIT = 2 ** 31 - 1

export class Panic extends Error {
  name = "Panic"
}

export class Failure extends Error {
  name = "Failure"
}

const lists = { 1: Uint8Array, 2: Int8Array, 3: Uint16Array, 4: Int16Array, 5: Uint32Array, 6: Int32Array, 7: BigUint64Array, 8: BigInt64Array, 9: Float32Array, 10: Float64Array }
const encoder = new TextEncoder()
const PAGE = 65536
const MOST_MEMORY = 65535 * PAGE

class Program {
  objects = [null]
  free = []
  said = ["", "", ""]
  readers = [null, new TextDecoder("utf-8", { ignoreBOM: true }), new TextDecoder("utf-8", { ignoreBOM: true })]
  timer = 0
  due = Infinity
  ended = null
  broken = null
  room = 0
  used = 0
  room_end = 0
  lent = 0
  given = undefined
  failure = null
  left = null
  problem = null
  answers = new Map()
  endings = []
  most_wide = Infinity
  refit = null
  sizes = 0
  lay = null
  at_leaving = null

  constructor(given) {
    this.canvas = given.canvas ?? null
    this.tell = given.say ?? ((text, is_error) => (is_error ? console.error : console.log)(text))
    this.args = encoder.encode(["page", ...(given.args ?? [])].map(arg => arg + "\0").join(""))
    this.done = new Promise((ended, failed) => { this.end = ended; this.fail = failed })
    this.done.catch(() => {})
  }
  attach(instance) {
    this.exports = instance.exports
    this.memory = instance.exports.memory
    this.table = instance.exports.table
    this.look()
  }
  look() {
    const all = this.memory.buffer
    this.u8 = new Uint8Array(all)
    this.i32 = new Int32Array(all)
    this.u32 = new Uint32Array(all)
    this.f32 = new Float32Array(all)
    this.f64 = new Float64Array(all)
  }
  see() {
    if (this.u8.byteLength === 0) this.look()
    return this
  }
  bytes(at, count) {
    return this.see().u8.subarray(at >>> 0, (at >>> 0) + count)
  }
  text(at, count) {
    const all = this.see().u8
    if (count > 12) {
      const part = all.subarray(at >>> 0, (at >>> 0) + count)
      if (count > 64) return decoder.decode(part)
      for (let i = 0; i < count; i++) if (part[i] > 127) return decoder.decode(part)
      return String.fromCharCode.apply(null, part)
    }
    let out = ""
    for (let i = at >>> 0, end = i + count; i < end; i++) {
      const byte = all[i]
      if (byte > 127) return decoder.decode(all.subarray(at >>> 0, end))
      out += String.fromCharCode(byte)
    }
    return out
  }
  put(object) {
    const handle = this.free.pop() ?? this.objects.length
    this.objects[handle] = object
    return handle
  }
  drop(handle) {
    if (handle === 0) return
    this.objects[handle] = null
    this.free.push(handle)
  }
  take(handle) {
    const object = this.objects[handle]
    this.drop(handle)
    return object
  }
  grow(pages) {
    if (this.see().u8.byteLength + pages * PAGE > MOST_MEMORY) throw new RangeError("the memory of the program is full")
    return this.memory.grow(pages) * PAGE
  }
  lend(bytes) {
    let at = Math.ceil(this.used / 16) * 16
    if (at + bytes > this.room_end) {
      const pages = Math.ceil(Math.max(bytes, 2 * (this.room_end - this.room), PAGE) / PAGE)
      this.room = at = this.grow(pages)
      this.room_end = at + pages * PAGE
    }
    this.used = at + bytes
    return at
  }
  lend_text(text) {
    text = String(text)
    const most = text.length
    if (most <= 256) {
      const at = this.lend(most), all = this.see().u8
      let i = 0
      for (; i < most; i++) {
        const unit = text.charCodeAt(i)
        if (unit > 127) break
        all[at + i] = unit
      }
      if (i === most) {
        this.lent = most
        return at
      }
    }
    const at = this.lend(3 * most)
    this.lent = encoder.encodeInto(text, this.bytes(at, 3 * most)).written
    this.used = at + this.lent
    return at
  }
  lend_list(List, values) {
    const at = this.lend(values.length * List.BYTES_PER_ELEMENT)
    new List(this.memory.buffer, at, values.length).set(values)
    return at
  }
  give_back(List, at, values) {
    const now = new List(this.memory.buffer, at, values.length)
    if (ArrayBuffer.isView(values)) values.set(now)
    else for (let i = 0; i < now.length; i++) values[i] = now[i]
  }
  list(List, at, count) {
    return new List(this.memory.buffer, at >>> 0, count)
  }
  back(room, used) {
    this.used = this.room === room ? used : this.room
  }
  leave() {
    if (this.failure !== null) throw this.left = new Failure(this.failure)
  }
  taken() {
    const given = this.given
    this.given = undefined
    return given
  }
  tried(work) {
    this.problem = null
    try {
      return this.still(work())
    } catch (problem) {
      this.still()
      this.problem = problem ?? new Error("nothing was thrown")
      return 0
    }
  }
  still(value) {
    if (this.broken !== null) throw this.broken
    return value
  }
  back_in(at, ...given) {
    this.still()
    try {
      return this.table.get(at)(...given)
    } catch (problem) {
      throw this.breaks(problem)
    }
  }
  while_lent(work) {
    const turn = { is_over: false }
    try {
      return work(turn)
    } finally {
      turn.is_over = true
    }
  }
  lent_out(turn, name, work) {
    let runs = false
    return (...given) => {
      if (turn.is_over) throw new Error(`\`${name}\` was called after the function that it was given to had returned: a function of the program can be called only until then`)
      if (runs) throw new Error(`\`${name}\` was called while it still runs`)
      this.still()
      const { room, used } = this
      runs = true
      try {
        return work(...given)
      } finally {
        runs = false
        this.back(room, used)
        this.left_program()
      }
    }
  }
  later(ticket, tells, work) {
    const wake = (value, problem) => {
      if (this.ended) return
      this.answers.set(ticket, { value, problem })
      this.wake(ticket)
      this.answers.delete(ticket)
    }
    const failed = problem => {
      if (!tells) return this.call(() => { throw problem })
      wake(0, problem ?? new Error("nothing was thrown"))
    }
    new Promise(ended => ended(work())).then(value => wake(value, null), failed)
  }
  answered(ticket) {
    const { value, problem } = this.answers.get(ticket) ?? { value: 0, problem: new Error("the wait was cancelled") }
    this.answers.delete(ticket)
    this.problem = problem
    return value
  }
  call(work) {
    if (this.ended) return
    try {
      return work()
    } catch (problem) {
      this.ends(problem)
    }
  }
  left_program() {
    if (this.at_leaving === null) return
    try {
      this.at_leaving()
    } catch (problem) {
      this.ends(problem)
    }
  }
  ends(problem) {
    this.stop(problem)
    if (!(problem instanceof Exit)) throw problem
  }
  breaks_off(problem) {
    try {
      this.ends(problem)
    } finally {
      this.left_program()
    }
  }
  breaks(problem) {
    if (problem !== this.left) {
      this.stop(problem)
      this.broken ??= problem
    }
    this.left = null
    return problem
  }
  stop(problem) {
    problem ??= new Error("nothing was thrown")
    if (!(problem instanceof Exit)) this.broken ??= problem
    if (this.ended) return
    this.ended = problem
    clearTimeout(this.timer)
    this.flush()
    for (const ending of this.endings) ending()
    if (problem instanceof Exit) this.end(problem.code)
    else this.fail(problem)
  }
  wake(ticket, value = 0) {
    if (this.ended) return
    try {
      this.exports.wake(ticket, value)
      this.at_leaving?.()
    } catch (problem) {
      this.breaks_off(problem)
    }
  }
  ring = () => {
    this.due = Infinity
    if (this.ended) return
    try {
      this.exports.resume()
    } catch (problem) {
      this.ends(problem)
    } finally {
      this.left_program()
    }
  }
  ring_at(moment) {
    if (moment >= this.due - 0.5) return
    clearTimeout(this.timer)
    this.due = moment
    this.timer = setTimeout(this.ring, Math.min(MOST_WAIT, Math.max(0, Math.ceil(moment - performance.now()))))
  }
  say(channel, text) {
    const all = (this.said[channel] + text).split("\n")
    this.said[channel] = all.pop()
    if (all.length > 0) this.tell(all.join("\n"), channel === 2)
  }
  flush() {
    for (const channel of [1, 2]) if (this.said[channel] !== "") this.say(channel, "\n")
  }
}

class Exit extends Error {
  constructor(code) {
    super(`the program ended with ${code}`)
    this.code = code
  }
}

const core = d => ({
  panic(at, count) {
    throw new Panic(d.text(at, count))
  },
  write(channel, at, count) {
    d.say(channel, d.readers[channel].decode(d.bytes(at, count), { stream: true }))
    d.still()
  },
  exit(code) {
    throw new Exit(code)
  },
  args(at, most) {
    if (d.args.length <= most) d.bytes(at, d.args.length).set(d.args)
    return d.args.length
  },
  now: () => performance.now(),
  wall: () => Date.now(),
  random(at, count) {
    for (let done = 0; done < count; done += 65536) crypto.getRandomValues(d.bytes(at + done, Math.min(65536, count - done)))
  },
  wake_at(moment) {
    d.ring_at(moment)
  },
  drop(handle) {
    d.drop(handle)
  },
  give(at, count, kind) {
    d.given = kind === 0 ? d.text(at, count) : d.list(lists[kind], at, count).slice()
  },
  failed(at, count) {
    d.failure = d.text(at, count)
  },
  thrown: () => d.problem === null ? 0 : 1,
  problem(at, most) {
    const text = String(d.problem?.message ?? d.problem ?? "")
    return encoder.encodeInto(text, d.bytes(at, most)).written
  },
  answer: ticket => Number(d.answered(ticket) ?? 0),
  answer_wide: ticket => BigInt.asIntN(64, BigInt(d.answered(ticket) ?? 0)),
})
