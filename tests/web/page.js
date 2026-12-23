export const calls = []

export function shown(n) {
  calls.push(n)
  return true
}

export function say(text, into, numbers) {
  calls.push(text, into.length, [...numbers])
  return 0
}

export function risky(n) {
  if (n > 5) throw new Error(`läuft nicht: ${n}`)
  return n * 2
}
