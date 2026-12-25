export const kept = {}
export function each_name(f) { for (let i = 0; i < 3; i++) f(i) }
export function in_the_middle(n, f, more) { return f(n, n + more, true) }
export const wide = f => f(-5n, 2n ** 64n - 1n)
export const narrow = f => f(300, -1, 70000)
export const named = f => f("grüße", "b") + f("", "x".repeat(700))
export const listed = f => { const xs = new Float64Array([1, 2, 3]); const s = f([1.5, 2.5], xs); return s + xs[0] }
export const spelled = f => f(3).length
export const doubled = f => { const got = f(4); return got[3] + got.length }
export function sorted(xs, by) { xs.sort((a, b) => by(a, b)) }
export const kept_for_later = f => { kept.f = f; f(1) }
export const inside_itself = f => { kept.f = f; f(1) }
export const once_more = () => { try { kept.f(2) } catch (problem) { kept.said = problem.message } }
export const caught = f => { try { f(1) } catch (problem) { kept.said = problem.message } }
export const shorted = f => f(-1)
export const both = f => f(2.5, 1.25)
