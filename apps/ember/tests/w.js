function a(x) { let i = 0, j = 5; return [x[++i], x[++i] + i, ++i + ++i, (j = 7) + (j = 8) + j, x[++i] = i, x[i = 1] + x[i = 2] * i, x.join()]; }
console.log(JSON.stringify(a([1, 2, 3, 4, 5, 6, 7])));
function b() { let i = 1; const f = (p, q, r) => p + "," + q + "," + r; return f(++i, ++i, i = 9) + f(i = 3, i++, ++i) + f(i, ++i, i); }
console.log(b());
function c() { let i = 1, o = { v: 1 }; o.v = (o = { v: 5 }).v; let k = (i = 4) * i + (i += 2) * i; switch (i = 3) { case (i = 7, 3): return [k, i, o.v]; } }
console.log(c().join());
function d(x) { let i = 0, y; y = x[++i] = x[++i] = i; const z = [y, i, ++i < (i = 0), i < ++i, --i - (i = 5) - i]; return z.concat(x); }
console.log(d([9, 9, 9, 9]).join());
function f(o) { let p = o, q; q = p.a = p.b = (p = { a: 3 }).a; return [q, o.a, o.b, p.a, p.b]; }
console.log(f({}).join());
function g() { let s = "1"; const r = [++s, s, -s, +s]; s = "a"; return r.concat(++s, s); }
console.log(g().join());
function h(n) { let t = 0, last = 0, x = [1, 2, 3, 4, 5, 6], cur = 0, nxt = 1; while (nxt < n) { last = x[cur] = (x[cur] + 2 * (last + x[++cur] + x[++nxt])) * 0.5; t += last; } return [t, cur, nxt].concat(x); }
console.log(h(5).join());
class P { constructor() { return { own: 1 }; } } function Q() { this.z = 2; } function R() { this.z = 1; return 5; } function S() { return { z: 9 }; }
console.log(new P().own, new Q().z, new R().z, new S().z);
function T(v) { this.a = v; this.b = v + 1; } class U extends Q { constructor() { super(); this.a = 4; this.b = 6; } } function V() { this.b = 7; this.a = 8; }
let sum = 0; for (let i = 0; i < 40; i++) for (const o of [new T(i), new U(), new V(), i % 2 ? new T(1) : new V()]) { sum += o.a * 3 + o.b; o.a = i; sum += o.a; }
console.log(sum);
