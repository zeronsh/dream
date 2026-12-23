var world = globalThis;
var shown = [];
function now() { return Date.now === fake; }
function fake() { return 42; }
var a = [];
for (var i = 0; i < 3; i++) a.push(now());
var Real = Date;
world.Date = { now: fake };
for (var i = 0; i < 3; i++) a.push(now(), Date.now === fake);
console.log(a.join(), Real === Date, world.Date === Date);
world.fresh = 5;
console.log(fresh, typeof other, world.other, "fresh" in world, "nothing" in world);
delete world.fresh;
console.log(typeof fresh, world.fresh);
world.fresh = 6;
console.log(world.fresh, fresh);
world.fresh += 1;
console.log(fresh, world.globalThis === world, world["Math"] === Math);
function m() { return Math.max(1, 2); }
console.log(m(), m());
var max = Math.max; world.Math = { max: function (a, b) { return "mine" + max(a, b); } };
console.log(m());
class A { constructor() { this.p = 5; }
  m(l) { let s = 0; l.forEach((x) => { s += x * this.p; }); return s; }
  r(l) { l.forEach((x) => { if (this.p > x) return; l.forEach((y) => { this.p += x * this.p * y; }); }); while (this.p > 5) { this.p--; } return this.p; } }
const t = new A(); console.log(t.m([1, 2, 3]), t.r([1, 6]));
try { Number.prototype.toString.call({}); } catch (e) { console.log(e instanceof TypeError); }
try { new Map([[1, 2], 3]); } catch (e) { console.log(e instanceof TypeError); }
const d = new Real(1500.7); console.log(d.getTime(), d - 500, d instanceof Real, Object.keys(d).length);
