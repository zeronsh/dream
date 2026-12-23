let seed = 12345;
function next(n) { seed = (Math.imul(seed, 1103515245) + 12345) & 0x7fffffff; return (seed >> 8) % n; }
function Node(id, left, right) { this.id = id; this.left = left; this.right = right; this.text = "n" + id; }
const kept = [];
for (let i = 0; i < 30000; i++) kept.push(new Node(i, null, null));
let sum = 0;
for (let turn = 0; turn < 120000; turn++) {
  const at = next(30000);
  const node = kept[at];
  if (node.id !== at) throw new Error("lost " + at);
  if (turn & 1) node.left = new Node(at + 1, node.right, null);
  else node.right = [at, "t" + turn, { at }];
  if (node.left && node.left.id !== at + 1) throw new Error("left of " + at);
  if (node.left && node.left.text !== "n" + (at + 1)) throw new Error("text of " + at);
  const r = node.right;
  if (r && (r[0] !== at || r[2].at !== at)) throw new Error("right of " + at);
  if (node.left && node.left.left) { const deep = node.left.left; if (deep[0] !== at || deep[2].at !== at) throw new Error("deep " + at); node.left.left = null; }
  if (turn % 1000 === 0) { kept[at] = new Node(at, null, null); sum += at; }
}
print(sum, kept.length);
const table = new Map();
for (let i = 0; i < 60000; i++) { table.set("k" + (i % 5000), { i, back: table.get("k" + ((i + 1) % 5000)) && null }); }
let all = 0;
table.forEach((v, k) => { if ("k" + (v.i % 5000) !== k) throw new Error(k); all += v.i; });
print(table.size, all);
let rope = "";
for (let i = 0; i < 100000; i++) { rope += i % 10; if (rope.length > 5000) rope = rope.slice(2500); }
print(rope.length, rope.slice(-12));
