class C0 {}
function f() { const o = { x: 1 }; let v = o.x += new C0(1); console.log(typeof v, v, o.x); }
f();
let d = []; for (let i = 0; i < 300; i++) d = [i, d]; console.log(String(d).length, ("" + d).length);
function deep(n) { return n == 0 ? 0 : [1].map(() => deep(n - 1))[0] + 1; } console.log(deep(100));
let runs = 0; function far() { runs++; return [1].map(far)[0]; } try { far(); } catch (e) { console.log(e instanceof RangeError, runs > 100); }
let o = {}; let t = 0; o.toString = function () { t++; return "" + this; }; try { "" + o; } catch (e) { console.log(e instanceof RangeError, t > 100); }
const show = (c, v) => { console.log(c, v); }; const spare = { a: 1, x: 5 }; const get = (v) => typeof v === "object" && v !== null ? v : spare;
show(1, typeof (NaN)); show(get(-2147483648).x, typeof Infinity); show(typeof undefined, typeof never);
function h() { const t = typeof NaN; show(t, NaN); let NaNa = 1; show(typeof NaNa); { let undefined = 5; show(typeof undefined, undefined); } } h();
