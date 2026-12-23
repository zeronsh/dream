const wait = ms => new Promise(done => setTimeout(done, ms))

export const later = async (ms, answer) => {
  await wait(ms)
  return answer
}
export const wide_later = later
export const unsigned_later = answer => Promise.resolve(answer)
export const nothing_later = wait
export const fails_later = async ms => {
  await wait(ms)
  throw new Error("zu spät")
}
export const text_later = async text => {
  await wait(1)
  return text.length
}
