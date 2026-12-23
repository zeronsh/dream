const MOST_WAITING = 1 << 26
const FULL = 1 << 20

const net = d => {
  const open = new Set()
  addEventListener("pagehide", () => {
    for (const socket of [...open]) socket.leave()
  })
  const heard = socket => {
    const ticket = socket.ticket
    socket.ticket = null
    if (ticket !== null) d.wake(ticket)
  }
  return {
    net_socket(at, count, protocol, protocol_count) {
      const socket = { wire: null, ticket: null, waiting: [], size: 0, code: 1006, state: 0 }
      const over = code => {
        if (socket.state === 2) return
        socket.state = 2
        socket.code = code
        open.delete(socket)
        queueMicrotask(() => heard(socket))
      }
      try {
        const name = d.text(protocol, protocol_count)
        const wire = socket.wire = new WebSocket(new URL(d.text(at, count), location.href), name === "" ? [] : [name])
        wire.binaryType = "arraybuffer"
        open.add(socket)
        socket.leave = () => {
          wire.close()
          over(1001)
        }
        wire.onopen = () => {
          socket.state = 1
          heard(socket)
        }
        wire.onclose = ({ code }) => over(code)
        wire.onmessage = ({ data }) => {
          const is_text = typeof data === "string"
          const bytes = is_text ? encoder.encode(data) : new Uint8Array(data)
          if (socket.size + bytes.length > MOST_WAITING) {
            wire.close()
            return over(1009)
          }
          socket.size += bytes.length
          socket.waiting.push({ is_text, bytes })
          heard(socket)
        }
      } catch {
        over(1006)
      }
      return d.put(socket)
    },
    net_state: handle => d.objects[handle].state,
    net_code: handle => d.objects[handle].code,
    net_next(handle) {
      const { waiting, state } = d.objects[handle]
      if (waiting.length === 0) return state === 2 ? -2 : -1
      return waiting[0].bytes.length * 2 + (waiting[0].is_text ? 1 : 0)
    },
    net_wait(handle, ticket) {
      const socket = d.objects[handle]
      socket.ticket = ticket
      if (socket.waiting.length > 0 || socket.state === 2) queueMicrotask(() => heard(socket))
    },
    net_take(handle, at) {
      const socket = d.objects[handle]
      const { bytes } = socket.waiting.shift()
      socket.size -= bytes.length
      d.bytes(at, bytes.length).set(bytes)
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
      }).then(() => heard(answer))
      return d.put(answer)
    },
    net_answer_wait(handle, ticket) {
      const answer = d.objects[handle]
      answer.ticket = ticket
      if (answer.state !== 0) queueMicrotask(() => heard(answer))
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
