let closed = 0;
function endless(value) { return { [Symbol.iterator]() { return { next() { return { value, done: false }; }, return() { closed++; return {}; } }; } }; }
const bad = {}; Object.defineProperty(bad, 0, { get() { return "k"; } }); Object.defineProperty(bad, 1, { get() { throw new Error("one"); } });
for (const make of [() => new Map(endless(bad)), () => new Map(endless(5)), () => Object.fromEntries(endless(bad)), () => new Map(endless(undefined))]) { try { make(); } catch (e) { console.log(e.name, closed); } }
const good = {}; Object.defineProperty(good, 0, { get() { return "k"; } }); Object.defineProperty(good, 1, { get() { return "v"; } });
console.log(new Map([good]).get("k"), JSON.stringify(Object.fromEntries([good, ["a", 1]])));
const add = Set.prototype.add; let n = 0;
Set.prototype.add = function (x) { n++; if (x === 4) throw new TypeError("four"); return add.call(this, x * 2); };
console.log([...new Set([1, 2, 3])].join(), n);
try { new Set(endless(4)); } catch (e) { console.log(e.message, closed); }
Set.prototype.add = add; console.log([...new Set([1, 2, 2, 3])].join(), new Map([[1, 2], [3, 4]]).size);
class Counted extends Map { set(k, v) { return super.set(k, v + 1); } }
console.log(new Counted([["a", 1], ["b", 2]]).get("b"));
for (const v of [-1, 1.5, NaN]) try { Object.defineProperty([], "length", { value: v }); } catch (e) { console.log(e.name); }
const l = [1, 2, 3]; Object.defineProperty(l, "length", { value: 1, writable: true }); console.log(l.length, l[1]);
const d = {}; Object.defineProperty(d, "get", { get() { return () => 7; }, enumerable: true }); const o = {}; Object.defineProperty(o, "x", d); console.log(o.x);
try { Object.defineProperty({}, "x", 5); } catch (e) { console.log(e.name); }
console.log(Array.from({ get length() { return 2; }, get 0() { return "p"; }, 1: "q" }).join());
