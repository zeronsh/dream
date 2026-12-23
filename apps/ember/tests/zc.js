function A() {} A.prototype.x = 1;
class B { y() { return 2 } }
const arrow = () => 1;
function read(l, n) { let s = ""; for (let i = 0; i < n; i++) { const p = l[i % l.length].prototype; s += (p === undefined ? "u" : p === null ? "n" : typeof p) + (p && p.x ? p.x : "") + ","; } return s }
console.log(read([A], 5)); console.log(read([A, B, arrow, Array, {}, { prototype: 7 }, "text", 5], 16));
A.prototype = { x: 3 }; console.log(read([A], 3)); A.prototype = 9; console.log(read([A], 3)); console.log(read([B, arrow], 4));
function get(f) { let p; for (let i = 0; i < 5; i++) p = f.prototype; return p }
function L() {} console.log(get(L) === get(L), get(L).constructor === L, new L instanceof L);
function three(l) { let n = 0; for (let i = 0; i < 3000; i++) { const a = [i, l, i]; n += a.length + a[2] } return n } console.log(three(1));
function args() { return arguments.length + arguments[0] } let t = 0; for (let i = 0; i < 9000; i++) t += args(i, 1, 2) + args(i, 1, 2, 3, 4) + args(i); console.log(t);
const o1 = {}, o2 = {}; let e = ""; for (const [a, b] of [[o1, o2], [o1, o1], [o1, null], [undefined, o1], [o1, 1], ["a", o1], [[], ""], [[1], 1], [A, A], [A, B], [true, 1], [null, undefined], [{ valueOf() { return 4 } }, 4]]) for (let i = 0; i < 3; i++) e += (a == b) + "" + (a != b) + " "; console.log(e);
