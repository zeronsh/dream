const store = d => {
  let found = new Uint8Array(0)
  return {
    store_find(at, count) {
      let text = null
      try {
        text = localStorage.getItem(d.text(at, count))
      } catch {}
      if (text === null) return -1
      found = encoder.encode(text)
      return found.length
    },
    store_take(at, room) {
      d.bytes(at, room).set(found.subarray(0, room))
    },
    store_put(at, count, value, size) {
      try {
        localStorage.setItem(d.text(at, count), d.text(value, size))
        return 1
      } catch {
        return 0
      }
    },
    store_remove(at, count) {
      try {
        localStorage.removeItem(d.text(at, count))
      } catch {}
    },
  }
}
