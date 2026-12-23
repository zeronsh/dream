const decoder = new TextDecoder()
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

class Program {
  objects = [null]
  free = []
  said = ["", "", ""]
  readers = [null, new TextDecoder(), new TextDecoder()]
  timer = 0
  running = 0
  ended = null
  broken = null
  room = 0
  used = 0
  room_end = 0
  lent = 0
  given = undefined
  failure = null
  problem = null
  answers = new Map()

  constructor(given) {
    this.canvas = given.canvas ?? null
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
    if (this.u8.buffer !== this.memory.buffer) this.look()
    return this
  }
  bytes(at, count) {
    return this.see().u8.subarray(at >>> 0, (at >>> 0) + count)
  }
  text(at, count) {
    const all = this.see().u8
    if (count > 24) return decoder.decode(all.subarray(at >>> 0, (at >>> 0) + count))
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
  lend(bytes) {
    let at = this.used + 15 & -16
    if (at + bytes > this.room_end) {
      const pages = Math.ceil(Math.max(bytes, 2 * (this.room_end - this.room), PAGE) / PAGE)
      this.room = at = this.memory.grow(pages) * PAGE
      this.room_end = at + pages * PAGE
    }
    this.used = at + bytes
    return at
  }
  lend_text(text) {
    text = String(text)
    const most = text.length
    if (most <= 24) {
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
  enter(work) {
    if (this.broken) throw this.broken
    const { room, used, failure } = this
    this.failure = null
    this.running++
    try {
      return work()
    } catch (problem) {
      throw this.breaks(problem)
    } finally {
      this.running--
      this.failure = failure
      this.used = this.room === room ? used : this.room
    }
  }
  leave() {
    if (this.failure !== null) throw new Failure(this.failure)
  }
  taken() {
    const given = this.given
    this.given = undefined
    return given
  }
  tried(work) {
    this.problem = null
    try {
      return work()
    } catch (problem) {
      this.problem = problem ?? new Error("nothing was thrown")
      return 0
    }
  }
  later(ticket, tells, work) {
    const done = value => {
      this.answers.set(ticket, { value, problem: null })
      this.wake(ticket, typeof value === "bigint" ? 0 : Number(value ?? 0) | 0)
    }
    const failed = problem => {
      if (!tells) return this.call(() => { throw problem })
      this.answers.set(ticket, { value: 0, problem: problem ?? new Error("nothing was thrown") })
      this.wake(ticket, 0)
    }
    new Promise(ended => ended(work())).then(done, failed)
  }
  call(work) {
    if (this.ended) return
    this.running++
    try {
      return work()
    } catch (problem) {
      this.stop(problem)
      if (!(problem instanceof Exit)) throw problem
    } finally {
      this.running--
    }
  }
  breaks(problem) {
    if (!(problem instanceof Failure)) this.stop(problem)
    return problem
  }
  stop(problem) {
    if (!(problem instanceof Exit)) this.broken ??= problem
    if (this.ended) return
    this.ended = problem
    clearTimeout(this.timer)
    this.flush()
    if (problem instanceof Exit) this.end(problem.code)
    else this.fail(problem)
  }
  wake(ticket, value = 0) {
    this.call(() => this.exports.wake(ticket, value))
  }
  say(channel, text) {
    const all = (this.said[channel] + text).split("\n")
    this.said[channel] = all.pop()
    if (all.length > 0) (channel === 2 ? console.error : console.log)(all.join("\n"))
  }
  flush() {
    for (const channel of [1, 2]) if (this.said[channel] !== "") this.say(channel, "\n")
  }
}

class Exit {
  constructor(code) {
    this.code = code
  }
}

const core = d => ({
  panic(at, count) {
    throw new Panic(d.text(at, count))
  },
  write(channel, at, count) {
    d.say(channel, d.readers[channel].decode(d.bytes(at, count), { stream: true }))
  },
  exit(code) {
    throw new Exit(code)
  },
  now: () => performance.now(),
  wall: () => Date.now(),
  random(at, count) {
    for (let done = 0; done < count; done += 65536) crypto.getRandomValues(d.bytes(at + done, Math.min(65536, count - done)))
  },
  wake_at(moment) {
    clearTimeout(d.timer)
    if (moment < 0) return
    d.timer = setTimeout(() => d.call(() => d.exports.resume()), Math.min(MOST_WAIT, Math.max(0, Math.ceil(moment - performance.now()))))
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
  answer(ticket) {
    const { value, problem } = d.answers.get(ticket) ?? { value: 0, problem: null }
    d.answers.delete(ticket)
    d.problem = problem
    return Number(value ?? 0)
  },
})
