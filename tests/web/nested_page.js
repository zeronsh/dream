export const hooks = { calls: [] }
export const risky = n => hooks.asked(n)
export const calm = n => hooks.asked(n)
export const done = n => { hooks.calls.push(n) }
