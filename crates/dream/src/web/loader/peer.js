const MOST_KEPT = 1 << 24, EACH_KEPT = 64

const peer = d => {
  const open = new Set()
  d.endings.push(() => {
    for (const one of open) one.wire.close()
  })
  const heard = one => {
    const ticket = one.ticket
    one.ticket = null
    if (ticket !== null) d.wake(ticket)
  }
  const soon = (one, ticket) => {
    one.ticket = ticket
    if (!one.asks_state && one.waiting.length > one.first || one.state === 1 && one.asks_state || one.state === 2) queueMicrotask(() => heard(one))
  }
  const whole = async wire => {
    if (wire.iceGatheringState !== "complete") await new Promise(done => {
      wire.onicegatheringstatechange = () => wire.iceGatheringState === "complete" && done()
    })
    return wire.localDescription.sdp
  }
  const works = (handle, ticket, work) => {
    const one = d.objects[handle]
    work(one.wire).then(text => {
      one.text = encoder.encode(text ?? "")
      d.wake(ticket, 1)
    }, problem => {
      one.text = encoder.encode(String(problem?.message ?? problem))
      d.wake(ticket, 0)
    })
  }
  const kept = one => {
    open.add(one)
    return d.put(one)
  }
  const fresh = wire => ({ wire, state: 0, asks_state: false, ticket: null, waiting: [], first: 0, size: 0, text: new Uint8Array(0) })
  const ends = one => {
    if (one.state === 2) return
    one.state = 2
    heard(one)
  }
  const opens = one => {
    one.state = 1
    if (one.asks_state) heard(one)
  }
  const arrives = (one, bytes, is_sure) => {
    if (one.state === 2 || d.ended) return
    if (one.size + bytes.length + EACH_KEPT > MOST_KEPT) {
      if (is_sure) one.wire.close(), ends(one)
      return
    }
    one.size += bytes.length + EACH_KEPT
    one.waiting.push(bytes)
    if (!one.asks_state) heard(one)
  }
  const each = async (from, work) => {
    const reader = from.getReader()
    for (let part; !(part = await reader.read()).done;) work(part.value)
  }
  const cut = (one, most) => {
    let kept = new Uint8Array(4), filled = 0, is_head = true
    return part => {
      while (part.length > 0 && one.state !== 2) {
        const count = Math.min(part.length, kept.length - filled)
        kept.set(part.subarray(0, count), filled)
        part = part.subarray(count)
        filled += count
        if (filled < kept.length) return
        const size = is_head ? new DataView(kept.buffer).getUint32(0, true) : 0
        if (size > most) return one.wire.close(), ends(one)
        if (!is_head || size === 0) arrives(one, is_head ? new Uint8Array(0) : kept, true)
        is_head = size === 0
        kept = new Uint8Array(is_head ? 4 : size)
        filled = 0
      }
    }
  }
  const lane = (into, is_framed) => {
    const writer = into.getWriter()
    const channel = {
      readyState: "open",
      bufferedAmount: 0,
      send(bytes) {
        const part = new Uint8Array(bytes.length + (is_framed ? 4 : 0))
        if (is_framed) new DataView(part.buffer).setUint32(0, bytes.length, true)
        part.set(bytes, part.length - bytes.length)
        channel.bufferedAmount += part.length
        writer.write(part).then(() => { channel.bufferedAmount -= part.length }, () => { channel.readyState = "closed" })
      },
    }
    return channel
  }
  return {
    peer_open(at, count) {
      const servers = d.text(at, count)
      const wire = new RTCPeerConnection({ iceServers: servers === "" ? [] : servers.split("\n").map(urls => ({ urls })) })
      const one = fresh(wire), over = () => ends(one)
      one.channels = [["sure", { ordered: true }], ["fast", { ordered: false, maxRetransmits: 0 }]].map(([name, options], id) => {
        const channel = wire.createDataChannel(name, { ...options, negotiated: true, id })
        channel.binaryType = "arraybuffer"
        channel.onopen = () => {
          if (one.state !== 0 || one.channels.some(c => c.readyState !== "open")) return
          opens(one)
        }
        channel.onmessage = ({ data }) => arrives(one, new Uint8Array(data), id === 0)
        channel.onclose = over
        return channel
      })
      wire.onconnectionstatechange = () => {
        if (wire.connectionState === "failed" || wire.connectionState === "closed") over()
      }
      return kept(one)
    },
    peer_reach(at, count, hash, hash_count) {
      const one = fresh({ close() {} })
      one.channels = []
      const reach = async () => {
        const options = hash_count === 0 ? {} : { serverCertificateHashes: [{ algorithm: "sha-256", value: d.bytes(hash, hash_count).slice() }] }
        const wire = one.wire = new WebTransport(new URL(d.text(at, count), location.href), options)
        wire.closed.then(() => ends(one), () => ends(one))
        await wire.ready
        const stream = await wire.createBidirectionalStream(), { datagrams } = wire
        one.channels = [lane(stream.writable, true), lane(datagrams.createWritable?.() ?? datagrams.writable, false)]
        opens(one)
        await Promise.all([each(stream.readable, cut(one, MOST_KEPT)), each(datagrams.readable, bytes => arrives(one, bytes, false))])
        ends(one)
      }
      reach().catch(() => queueMicrotask(() => ends(one)))
      return kept(one)
    },
    peer_offer(handle, ticket) {
      works(handle, ticket, async wire => {
        await wire.setLocalDescription(await wire.createOffer())
        return whole(wire)
      })
    },
    peer_answer(handle, at, count, ticket) {
      const sdp = d.text(at, count)
      works(handle, ticket, async wire => {
        await wire.setRemoteDescription({ type: "offer", sdp })
        await wire.setLocalDescription(await wire.createAnswer())
        return whole(wire)
      })
    },
    peer_accept(handle, at, count, ticket) {
      const sdp = d.text(at, count)
      works(handle, ticket, wire => wire.setRemoteDescription({ type: "answer", sdp }))
    },
    peer_text(handle, at) {
      const { text } = d.objects[handle]
      if (at !== 0) d.bytes(at, text.length).set(text)
      return text.length
    },
    peer_wait(handle, asks_state, ticket) {
      const one = d.objects[handle]
      one.asks_state = asks_state !== 0
      soon(one, ticket)
    },
    peer_state: handle => d.objects[handle].state,
    peer_next(handle) {
      const { waiting, first, state } = d.objects[handle]
      return waiting.length > first ? waiting[first].length : state === 2 ? -2 : -1
    },
    peer_take(handle, at) {
      const one = d.objects[handle], { waiting } = one, bytes = waiting[one.first]
      waiting[one.first++] = null
      if (one.first === waiting.length || one.first > 1000 && 2 * one.first > waiting.length) {
        waiting.splice(0, one.first)
        one.first = 0
      }
      one.size -= bytes.length + EACH_KEPT
      d.bytes(at, bytes.length).set(bytes)
    },
    peer_send(handle, channel, at, count) {
      const one = d.objects[handle], wire = one.channels[channel]
      if (one.state !== 1 || wire?.readyState !== "open" || wire.bufferedAmount > MOST_KEPT) return 0
      try {
        wire.send(d.bytes(at, count))
        return 1
      } catch {
        return 0
      }
    },
    peer_drop(handle) {
      const one = d.take(handle)
      open.delete(one)
      one.ticket = null
      one.state = 2
      one.wire.close()
    },
  }
}
