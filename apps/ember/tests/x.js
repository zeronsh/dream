const all = [null, undefined, true, false, 0, 1, "", "a", NaN, {}, [], -0];
const row = [];
for (const v of all) {
  let s = "";
  if (v === null) s += "a"; if (v !== null) s += "b"; if (null === v) s += "c"; if (!(v === null)) s += "d";
  if (v === undefined) s += "e"; if (undefined !== v) s += "f"; if (v === true) s += "g"; if (v !== true) s += "h";
  if (v === false) s += "i"; if (false !== v) s += "j"; if (v == null) s += "k"; if (v != null) s += "l";
  if (v == undefined) s += "m"; if (undefined != v) s += "n"; if (v == true) s += "o"; if (v != false) s += "p";
  if (v == false) s += "q"; if (null == undefined) s += "r"; if (null === undefined) s += "s"; if (true === true && v !== null) s += "t";
  s += (v === null ? 1 : 2) + (v == null ? 3 : 4) + ((v === undefined) ? 5 : 6);
  let n = 0; while (n !== null && n < 3) { n++; if (n === 2 && v === null) break; } s += n;
  row.push(s);
}
console.log(row.join("\n"));
function f(undefined) { if (undefined === 5) return "shadow"; return "no"; }
console.log(f(5));
let calls = 0; const g = (v) => { calls++; return v; };
if (g(1) == true) calls += 10; if (g(null) == null) calls += 100; if (false !== g(false)) calls += 1000; if (g(0) != false) calls += 10000; if (g(2) === null || g(3) !== undefined) calls += 100000;
console.log(calls);
