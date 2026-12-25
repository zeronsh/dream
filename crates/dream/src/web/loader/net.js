const MOST_WAITING = 1 << 26
const FULL = 1 << 20

const EACH = 64

const net = d => {
  const open = new Set()
  addEventListener("pagehide", () => {
    for (const socket of [...open]) {
      socket.wire.close()
      over(socket, 1001)
    }
  })
  d.endings.push(() => {
    for (const { wire } of open) wire.close()
  })
  const weight = data => (typeof data === "string" ? data.length : data.byteLength) + EACH
  const next = socket => {
    if (socket.count === 0) return socket.state === 2 ? -2 : -1
    const data = socket.waiting[socket.first]
    if (typeof data !== "string") return data.byteLength * 2
    socket.text ??= encoder.encode(data)
    return socket.text.length * 2 + 1
  }
  const heard = socket => {
    const ticket = socket.ticket
    socket.ticket = null
    if (ticket !== null) d.wake(ticket, next(socket))
  }
  const answered = answer => {
    const ticket = answer.ticket
    answer.ticket = null
    if (ticket !== null) d.wake(ticket)
  }
  const over = (socket, code) => {
    if (socket.state === 2) return
    socket.state = 2
    socket.code = code
    open.delete(socket)
    queueMicrotask(() => heard(socket))
  }
  const keep = (socket, data) => {
    const { waiting, first, count } = socket, room = waiting.length
    if (count === room) {
      for (let i = 0; i < first; i++) waiting.push(waiting[i])
      for (let i = first; i < room; i++) waiting.push(null)
    }
    waiting[first + count & waiting.length - 1] = data
    socket.count++
    socket.size += weight(data)
  }
  return {
    net_socket(at, count, protocol, protocol_count) {
      const socket = { wire: null, ticket: null, waiting: [null, null, null, null], first: 0, count: 0, size: 0, text: null, code: 1006, state: 0 }
      try {
        const name = d.text(protocol, protocol_count)
        const wire = socket.wire = new WebSocket(new URL(d.text(at, count), location.href), name === "" ? [] : [name])
        wire.binaryType = "arraybuffer"
        open.add(socket)
        wire.onopen = () => {
          if (socket.state !== 0) return
          socket.state = 1
          heard(socket)
        }
        wire.onclose = ({ code }) => over(socket, code)
        wire.onmessage = ({ data }) => {
          if (socket.state === 2 || d.ended) return
          if (socket.size + weight(data) > MOST_WAITING) {
            wire.close()
            return over(socket, 1009)
          }
          keep(socket, data)
          heard(socket)
        }
      } catch {
        over(socket, 1006)
      }
      return d.put(socket)
    },
    net_state: handle => d.objects[handle].state,
    net_code: handle => d.objects[handle].code,
    net_next: handle => next(d.objects[handle]),
    net_wait(handle, ticket) {
      const socket = d.objects[handle]
      socket.ticket = ticket
      if (socket.count > 0 || socket.state === 2) queueMicrotask(() => heard(socket))
    },
    net_take(handle, at, size) {
      const socket = d.objects[handle], { waiting, first } = socket, data = waiting[first]
      const bytes = socket.text ?? new Uint8Array(data)
      if (bytes.length !== size) throw new Panic("a message has another size")
      d.bytes(at, size).set(bytes)
      socket.text = waiting[first] = null
      socket.first = first + 1 & waiting.length - 1
      socket.count--
      socket.size -= weight(data)
    },
    net_send(handle, at, count, is_text) {
      const { wire, state } = d.objects[handle]
      if (state !== 1 || wire.readyState !== 1) return -1
      wire.send(is_text ? d.text(at, count) : d.bytes(at, count))
      return wire.bufferedAmount > FULL ? 1 : 0
    },
    net_sent(handle, ticket) {
      const { wire } = d.objects[handle]
      const look = () => {
        if (wire.readyState === 1 && wire.bufferedAmount > FULL / 2) setTimeout(look, 4)
        else d.wake(ticket)
      }
      setTimeout(look, 0)
    },
    net_close(handle, code, at, count) {
      const socket = d.objects[handle]
      if (socket.state === 2 || !socket.wire) return
      if (code === 1000 || code >= 3000 && code < 5000) socket.wire.close(code, d.text(at, count))
      else socket.wire.close()
    },
    net_drop(handle) {
      const socket = d.take(handle)
      open.delete(socket)
      socket.ticket = null
      socket.state = 2
      socket.wire?.close()
    },
    net_fetch(at, count, head, head_count, body, body_count, most) {
      const [method, ...lines] = d.text(head, head_count).split("\n")
      const headers = lines.map(line => [line.slice(0, line.indexOf(":")), line.slice(line.indexOf(":") + 1)])
      const stop = new AbortController()
      const answer = { stop, ticket: null, state: 0, head: null, body: null }
      const load = async () => {
        const options = { method, headers, signal: stop.signal }
        if (body_count > 0) options.body = d.bytes(body, body_count).slice()
        const reply = await fetch(new URL(d.text(at, count), location.href), options)
        const parts = [], reader = reply.body?.getReader()
        let size = 0
        for (let part; reader && !(part = await reader.read()).done;) {
          size += part.value.length
          if (size > most) {
            stop.abort()
            answer.state = 3
            return
          }
          parts.push(part.value)
        }
        const all = answer.body = new Uint8Array(size)
        let end = 0
        for (const part of parts) {
          all.set(part, end)
          end += part.length
        }
        const fields = [...reply.headers].filter(([name]) => !/^(content-length|content-encoding|transfer-encoding)$/.test(name))
        answer.head = encoder.encode(`HTTP/1.1 ${reply.status} \r\n${fields.map(([name, value]) => `${name}: ${value}\r\n`).join("")}content-length: ${size}\r\n\r\n`)
        answer.state = 1
      }
      load().catch(() => {
        answer.state ||= 2
      }).then(() => answered(answer))
      return d.put(answer)
    },
    net_answer_wait(handle, ticket) {
      const answer = d.objects[handle]
      answer.ticket = ticket
      if (answer.state !== 0) queueMicrotask(() => answered(answer))
    },
    net_answer(handle, which) {
      const answer = d.objects[handle]
      return which === 0 ? answer.state : (which === 1 ? answer.head : answer.body).length
    },
    net_answer_take(handle, which, at) {
      const { head, body } = d.objects[handle]
      const from = which === 1 ? head : body
      d.bytes(at, from.length).set(from)
    },
    net_answer_drop(handle) {
      const answer = d.take(handle)
      answer.ticket = null
      answer.stop.abort()
    },
    net_address(at, most) {
      const text = encoder.encode(location.origin === "null" ? "" : location.origin)
      if (text.length <= most) d.bytes(at, text.length).set(text)
      return text.length
    },
  }
}
