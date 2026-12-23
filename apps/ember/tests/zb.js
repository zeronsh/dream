class A { m() { return 1 } n() { return 2 } }
class B extends A { m() { return 3 } }
class D { constructor() { this.q = 9 } m() { return 4 } }
function held(o, n) { let s = 0, f; for (let i = 0; i < n; i++) { f = o.m; s += f(); } return s }
console.log(held(new A, 100), held(new B, 100), held(new D, 100), held(new A, 10));
A.prototype.m = function () { return 50 };
console.log(held(new A, 10), held(new B, 10));
B.prototype.m = 7;
try { held(new B, 3) } catch (e) { console.log(e instanceof TypeError) }
delete B.prototype.m;
console.log(held(new B, 10));
function either(l, n) { let s = 0; for (let i = 0; i < n; i++) s += l[i % l.length].x; return s }
function P(x) { this.x = x }
function Q(y, x) { this.y = y; this.x = x }
function R(z, y, x) { this.z = z; this.y = y; this.x = x }
console.log(either([new P(1)], 9), either([new P(1), new Q(5, 2)], 99), either([new P(1), new Q(5, 2), new R(1, 1, 3)], 999));
const g = { get x() { return 11 } };
console.log(either([new P(1), new Q(5, 2), g], 99));
function put(l, n) { for (let i = 0; i < n; i++) l[i % l.length].x = i; return l.map(o => o.x).join() }
console.log(put([new P(1), new Q(5, 2)], 21), put([new P(1), new Q(5, 2), new R(0, 0, 0)], 50));
const kinds = [1, 1.5, "a", "ab" + 1, true, false, undefined, null, {}, [], () => 1, A, Math.max, held.bind(null), Symbol("s"), NaN, new Map, -0];
let line = "";
for (let k = 0; k < 5; k++) for (const v of kinds) line += typeof v + " " + (typeof v === "string") + (typeof v !== "number") + (typeof v == "undefined") + ";";
console.log(line);
let some = "str"; some += "ing";
console.log(typeof "a" === some, typeof undeclared, typeof A.prototype, typeof null === "object");
function is(v, C) { return v instanceof C }
const bound = A.bind(null);
const rows = [new A, new B, new D, {}, [], 1, "a", null, undefined, Object.create(null), Object.create(B.prototype), () => 1, new P(1), new Error("x"), new TypeError("y")];
for (const C of [A, B, D, P, Object, Array, Function, Error, TypeError, bound]) console.log(rows.map(v => +is(v, C)).join(""));
function W() {}
const w = new W;
console.log(is(w, W)); W.prototype = {}; console.log(is(w, W), is(new W, W));
W.prototype = 5; try { is(w, W); console.log("no") } catch (e) { console.log(e instanceof TypeError) }
W.prototype = "text"; try { is(w, W); console.log("no") } catch (e) { console.log(e instanceof TypeError) }
for (const v of [{}, 1, null, "s"]) try { is(w, v); console.log("no") } catch (e) { console.log(e instanceof TypeError) }
Object.setPrototypeOf(w, A.prototype); console.log(is(w, A));
for (const T of [Float64Array, Float32Array, Int32Array, Uint8Array, Uint8ClampedArray, Int16Array, Uint32Array]) {
  const t = new T(8);
  const v = [1, -1, 2.5, 300.7, -4.5, 1e10, NaN, Infinity];
  for (let k = 0; k < 3; k++) for (let i = 0; i < 8; i++) t[i] = v[(i + k) % 8];
  console.log(T.name, Array.from(t).join());
}
function make(n) { const l = []; for (let i = 0; i < n; i++) { let a = i, b = i * 2; const c = "k" + i; l.push(() => a++ + b + c.length) } return l }
let total = 0; for (let k = 0; k < 40; k++) for (const f of make(500)) { total += f() + f() }
console.log(total);
