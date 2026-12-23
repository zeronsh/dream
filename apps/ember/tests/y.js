function A() {} function B() {} B.prototype = new A(); class C extends B {} class D extends C {}
const list = [new A(), new B(), new C(), new D(), {}, [], null, undefined, 1, "s", Object.create(null), () => 1, A];
for (const k of [A, B, C, D, Object, Array, Function]) console.log(list.map((x) => (x instanceof k ? 1 : 0)).join(""));
const b = new B(); let n = 0; for (let i = 0; i < 9; i++) { if (i === 5) B.prototype = {}; if (b instanceof B) n++; } console.log(n, b instanceof A);
try { b instanceof {}; } catch (e) { console.log(e instanceof TypeError); }
