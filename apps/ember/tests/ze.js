let s = "";
const kept = [];
for (let i = 0; i < 2000; i++) { s += "ab"; if (i % 97 === 0) kept.push(s); }
let h = 0; for (const k of kept) { h = (h * 31 + k.length) | 0; for (let i = 0; i < k.length; i += 7) h = (h * 31 + k.charCodeAt(i)) | 0; } console.log(h, s.length);
let base = "x".repeat(150) + "y".repeat(150);
base = base + "-"; base = base + "+";
const one = base + "1", two = base + "2", three = one + "3", four = one + "4", five = base + "5555";
console.log(one.slice(295), two.slice(295), three.slice(295), four.slice(295), five.slice(295), base.slice(295), base.length, five.length);
let w = "q".repeat(300); for (let i = 0; i < 60; i++) w = w + (i % 7 === 3 ? "\u4e2d\u6587" : "n" + i);
console.log(w.length, w.slice(298, 340), w.slice(-30), w.indexOf("\u6587"));
const wide = w + "a", wider = wide + "b", other = wide + "c"; console.log(wider.slice(-5), other.slice(-5), wide.slice(-5));
const forks = []; let f = "z".repeat(260) + "0"; f += "1";
for (let i = 0; i < 200; i++) { const g = f + "g" + i; forks.push(g); if (i % 3 === 0) f = g; if (i % 5 === 0) f += f.length > 2000 ? "" : "long piece of more than twenty-four units"; }
let t = 0; for (const g of forks) { t += g.length; for (let i = 255; i < g.length; i++) t = (t * 33 + g.charCodeAt(i)) % 1000003; } console.log(t, f.length);
let parts = ""; for (let i = 0; i < 3000; i++) { parts = parts + i + ","; if (i % 500 === 0) { kept.push(parts); parts.charCodeAt(3); } } console.log(parts.length, parts.split(",").length, parts.slice(-12), kept[kept.length - 1].length);
let r = ""; for (let i = 0; i < 1000; i++) r = i % 10 + r; console.log(r.length, r.slice(0, 12), r.slice(-12));
let u = "k".repeat(400) + "a"; u += "b"; const v = u + "", x = u + u; u += "c"; console.log(v === u.slice(0, 402), x.length, x.slice(398, 406), u.slice(-4), ({ [u]: 1 })[v + "c"], v < u, v + "c" === u);
