const WAVES = ["sine", "triangle", "square", "sawtooth"]
const MOST_PLAYING = 64

const sound = d => {
  let context = null, main = null, noise = null
  const playing = new Map()
  let next = 1
  const ready = () => {
    if (context) return context
    context = new AudioContext()
    main = context.createGain()
    main.connect(context.destination)
    const wake = () => {
      if (context.state === "suspended") context.resume()
    }
    for (const name of ["pointerdown", "keydown", "touchend"]) addEventListener(name, wake, { capture: true })
    return context
  }
  const connect = (source, volume, pan) => {
    const c = ready(), gain = c.createGain()
    gain.gain.value = volume
    source.connect(gain)
    if (pan === 0) gain.connect(main)
    else {
      const side = c.createStereoPanner()
      side.pan.value = Math.max(-1, Math.min(1, pan))
      gain.connect(side).connect(main)
    }
    return gain
  }
  const run = (source, seconds) => {
    if (playing.size >= MOST_PLAYING) playing.values().next().value.stop()
    const id = next++
    playing.set(id, source)
    source.onended = () => {
      playing.delete(id)
      source.disconnect()
    }
    source.start()
    if (seconds > 0) source.stop(context.currentTime + seconds)
    return id
  }
  return {
    sound_volume(volume) {
      ready()
      main.gain.setTargetAtTime(volume, context.currentTime, 0.01)
    },
    sound_tone(wave, from, to, seconds, attack, volume, pan) {
      const c = ready(), now = c.currentTime
      if (c.state === "suspended") return
      let source
      if (wave < WAVES.length) {
        source = c.createOscillator()
        source.type = WAVES[wave]
        source.frequency.setValueAtTime(Math.max(1, from), now)
        source.frequency.exponentialRampToValueAtTime(Math.max(1, to), now + seconds)
      } else {
        if (!noise) {
          noise = c.createBuffer(1, c.sampleRate, c.sampleRate)
          const all = noise.getChannelData(0)
          for (let i = 0; i < all.length; i++) all[i] = 2 * Math.random() - 1
        }
        source = c.createBufferSource()
        source.buffer = noise
        source.loop = true
        source.playbackRate.value = Math.max(0.01, from / 1000)
      }
      const gain = connect(source, 0, pan).gain
      gain.setValueAtTime(0, now)
      gain.linearRampToValueAtTime(volume, now + Math.min(attack, seconds / 2))
      gain.exponentialRampToValueAtTime(0.0001, now + seconds)
      run(source, seconds)
    },
    sound_clip(at, count, rate) {
      const buffer = ready().createBuffer(1, Math.max(1, count), rate)
      buffer.copyToChannel(d.list(Float32Array, at, count).slice(), 0)
      return d.put(buffer)
    },
    sound_decode(at, count, ticket) {
      ready().decodeAudioData(d.bytes(at, count).slice().buffer).then(buffer => d.wake(ticket, d.put(buffer)), () => d.wake(ticket, 0))
    },
    sound_play(clip, volume, pan, speed, repeats) {
      const c = ready()
      if (c.state === "suspended" && !repeats) return 0
      const source = c.createBufferSource()
      source.buffer = d.objects[clip]
      source.playbackRate.value = speed
      source.loop = repeats !== 0
      connect(source, volume, pan)
      return run(source, 0)
    },
    sound_stop(id) {
      playing.get(id)?.stop()
    },
  }
}
