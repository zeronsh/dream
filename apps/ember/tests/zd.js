class A { constructor(x, y) { this.x = x; this.y = y; } sum() { return this.x + this.y; } }
class B extends A { constructor(x) { super(x, 2); this.z = 3; } sum() { return super.sum() + this.z; } }
class C extends B { constructor(x, w) { super(x); this.w = w; } sum() { return super.sum() + this.w; } }
class D extends C { sum() { return super.sum() * 2; } }
class E2 extends A { f = 5; g = this.x + 1; constructor(a) { super(a, a); this.h = this.f + this.g; } }
class F extends A { constructor(a, b, c) { if (c) { super(a); } else { super(a, b); } this.c = c; } }
function run(n) { let t = 0; for (let i = 0; i < n; i++) { t += new A(i, 1).sum() + new B(i).sum() + new C(i, 1).sum() + new D(i, 2).sum(); const e = new E2(i); t += e.h + e.f + e.g; const f = new F(i, 2, i & 1); t += f.x + (f.y === undefined ? 100 : f.y); } return t; }
console.log(run(3), run(2000));
console.log(new C(1, 2) instanceof A, new D(1, 2) instanceof B, new C(1, 2).constructor === C, JSON.stringify(new D(1, 2)));
class H extends A { constructor() { try { this.x; } catch (e) { console.log(e.name); } super(1, 2); try { super(3, 4); } catch (e) { console.log(e.name); } } }
new H; new H;
class I1 extends Array { constructor(n) { super(); for (let i = 0; i < n; i++) this.push(i); } last() { return this[this.length - 1]; } }
let q = 0; for (let i = 1; i < 50; i++) q += new I1(i).last(); console.log(q, new I1(3).length);
class J extends Error { constructor(m) { super(m); this.name = "J"; } }
for (let i = 0; i < 3; i++) try { throw new J("m" + i); } catch (e) { console.log(e.name, e.message, e instanceof J, e instanceof Error); }
Object.setPrototypeOf(B, class Z { constructor(a, b) { this.zz = a + b; } });
console.log(JSON.stringify(new B(5)), JSON.stringify(new C(5, 6)), JSON.stringify(new B(6)));
function make(k) { return class extends A { constructor() { super(k, k); this.k = k; } }; }
const M = [make(1), make(2), make(3)]; let m = 0; for (let i = 0; i < 300; i++) { const o = new M[i % 3]; m += o.sum() * o.k; } console.log(m);
class N extends null { static s() { return 1; } } try { new N; } catch (e) { console.log(e.name); } console.log(N.s());
let big = []; for (let i = 0; i < 30000; i++) { big.push(new C(i, i)); if (big.length > 500) big = []; } console.log(big.length, big[big.length - 1].sum());
A.prototype.sum = function () { return 1000; }; console.log(run(20));
