function Base(a, b) { this.a = a; this.b = b; this.n = arguments.length; }
Base.prototype.sum = function (c, d) { return this.a + this.b + (c || 0) + (d === undefined ? 1000 : d) + arguments.length; };
function Derived() { Base.apply(this, arguments); this.k = arguments.length; }
Derived.prototype = new Base(1, 2);
Derived.prototype.sum = function () { return Base.prototype.sum.apply(this, arguments) * 2; };
Derived.prototype.one = function (x) { return Base.prototype.sum.call(this, x); };
Derived.prototype.two = function (x, y) { return Base.prototype.sum.call(this, x, y); };
Derived.prototype.none = function () { return Base.prototype.sum.call(this); };
let s = 0;
for (let i = 0; i < 50; i++) { const d = new Derived(i, i + 1, 5); s += d.sum(1, 2) + d.sum() + d.sum(3) + d.one(i) + d.two(i, 7) + d.none() + d.n + d.k; }
print(s);
function count() { "use strict"; return [arguments.length, this === undefined, arguments[0], arguments[5]].join(); }
function pass(f, t, l) { return f.apply(t, l); }
const lists = [undefined, null, [], [1], [1, 2, 3, 4, 5, 6], [, 2], new Uint8Array([9, 8]), { length: 0 }];
for (let k = 0; k < 4; k++) print(lists.map(l => pass(count, 5, l)).join(" "));
function many(n) { return pass(function () { let t = 0; for (let i = 0; i < arguments.length; i++) t += arguments[i]; return t + ":" + arguments.length; }, null, Array.from({ length: n }, (x, i) => i)); }
print(many(3), many(99), many(100), many(101), many(150), many(3));
class C { constructor() { this.x = 1; } static make() { return this === D; } }
class D extends C { }
for (const t of [count, C, Math.max, count.bind(3), C.make, { apply(a, b) { return "own" + b.length; } }]) {
  for (let i = 0; i < 3; i++) { try { print(pass(t, D, [4, 9, 2])); } catch (e) { print(e instanceof TypeError); } }
}
function via(f, a, b, c, d) { return f.call(a, b, c, d); }
for (const t of [count, C, Math.max, count.bind(3, 7), C.make]) for (let i = 0; i < 3; i++) { try { print(via(t, D, 4, 9, 2)); } catch (e) { print(e instanceof TypeError); } }
function thrower() { throw new Error("t" + arguments.length); }
function catcher(l) { try { thrower.apply(null, l); } catch (e) { return e.message; } }
for (let i = 0; i < 5; i++) print(catcher(lists[i]));
let depth = 0;
function deep() { depth++; deep.apply(this, arguments); }
try { deep(1, 2, 3); } catch (e) { print(e instanceof RangeError, depth > 100); }
function defaults(a, b = a + 1, c = arguments.length) { return a + b + c; }
for (let i = 0; i < 4; i++) print(defaults.apply(null, [i]), defaults.call(null, i, 5), defaults.apply(null, [1, 2, 3, 4]));
function rest(a, ...more) { return a + "|" + more.join(); }
for (let i = 0; i < 4; i++) print(rest.apply(null, [i, 1, 2]), rest.call(null, i), rest.call(null, i, 5, 6, 7));
const apply = Function.prototype.apply;
let calls = 0;
function f0() { return pass(count, 1, [1]); }
print(f0(), f0());
Function.prototype.apply = function (t, l) { calls++; return "mine"; };
print(f0(), f0(), calls);
Function.prototype.apply = apply;
print(f0(), calls);
