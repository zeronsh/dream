import collections
import concurrent.futures
import os
import pathlib
import random
import re
import subprocess
import sys
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP", ROOT / "target/calm"))
WAYS = ("never", "everywhere", "useful")
HEAD = """struct Look { rows: [u32] }
struct Pic { rows: Vec<u32> }
enum Kind { Idle, Many(Vec<u32>), Named(String) }
struct Desk { kept: Vec<u32> = [], count: u32 = 0, names: Vec<String> = [], more: Vec<Vec<u32>> = [], kind: Kind = Kind.Idle, last: Option<String> = None, spots: [u32; 4] = [0; 4] }
fn pic(n: u32) -> Pic needs Alloc { Pic { rows: [n; 500] } }
fn list(l: [u32]) -> Vec<Vec<u32>> needs Alloc { [l.to_vec(), [l[0]; 10]] }
fn twice(run: fn(u32)) { run(1)
 run(2) }
fn at(mut d: Desk, i: usize) -> mut Vec<u32> { d.more[i % d.more.len] }
fn peek(d: Desk) -> [u32] from d { d.kept }
trait Acts { fn act(mut self, l: Look) -> u32 needs Alloc
 fn quiet(mut self, n: u32) }
impl Acts for Desk { fn act(mut self, l: Look) -> u32 needs Alloc { ACT
 self.count }
 fn quiet(mut self, n: u32) { self.count +%= n } }
fn general<T: Acts>(mut t: T, l: Look) -> u32 needs Alloc { t.quiet(3)
 t.act(l) }
"""
END = """fn show(desk: Desk, sum: u64) needs Alloc, Out {
    var s = sum
    for t in desk.names { s = s *% 31 +% t.len as u64
        for b in t.bytes() { s = s *% 33 +% b as u64 } }
    for t in desk.more { for x in t { s = s *% 31 +% x as u64 } }
    for x in desk.kept { s = s *% 31 +% x as u64 }
    let kind = match desk.kind { Kind.Idle => "idle", Kind.Many(v) => "{v[0]} {v[v.len - 1]}", Kind.Named(t) => "{t}" }
    let last = if desk.last is Some(t) { "{t}" } else { "none" }
    Out.println("{s} {desk.count} {desk.kept.len} {desk.names.len} {desk.more.len} {kind} {last}")
}
fn main() needs Alloc, Out {
PROV    var sum = 0u64
    var desk = Desk { kept: [1; 10], more: [[1, 5], [2, 3]] }
    for k in 0..90usize { desk.names.push("name number {k} of the desk") }
    for k in 0..60u32 { desk.more.push([k; 40]) }
    for r in 0..300u32 {
        let p = pic(r)
        let q = list(p.rows)
        LOOP
        if r % 100 == 7 { show(desk, sum +% q[1][2] as u64) }
    }
    show(desk, sum)
}
"""
CALM = [
    'desk.count +%= x[0][1]',
    'desk.names.pop()',
    'desk.names.truncate(40)',
    'desk.more.truncate(30)',
    'desk.kept.sort()',
    'if desk.kept.len > 2 { desk.kept.swap(0, 1) }',
    'for mut v in mut desk.kept { v +%= l.rows[1] }',
    'twice(|n| { desk.count +%= n + x[1][1] })',
    'desk.spots[2] = l.rows[2]',
    'desk.quiet(l.rows[1])',
    'desk.count +%= peek(desk).len as u32',
    'if desk.kind is Kind.Many(v) { desk.count +%= v.len as u32 }',
    'for t in desk.names { sum +%= t.len as u32 }',
    'if desk.names.len > 9 { let t = desk.names.remove(3)\n  sum +%= t.len as u32 }',
    'if desk.count % 97 == 5 { desk.names.clear() }',
    'for mut m in mut desk.more { if m.len > 1 { m[1] = l.rows[3] } }',
    'if desk.more.len > 5 { let m = desk.more.swap_remove(2)\n  sum +%= m[0] }',
    'let text = "{desk.count} and {desk.names.len}"\n sum +%= text.len as u32',
]
WILD = [
    'desk.names.push("kept {l.rows[0]} long enough to lie in memory")',
    'desk.more.push(x[1].to_vec())',
    'desk.kept.push(x[0][0])',
    'desk.kind = Kind.Many(l.rows[..20].to_vec())',
    'desk.last = Some("last {l.rows[1]} long enough to lie in memory")',
    'desk.kind = Kind.Named("named {l.rows[2]} so that it lies in memory")',
    'twice(|n| { desk.more.push([n; 12]) })',
    'swap(mut at(mut desk, 1), mut x[1])',
    'if desk.more.len > 0 { at(mut desk, 2).push(l.rows[0]) }',
    'at(mut desk, 0) = [l.rows[0]; 15]',
    'let m = mut desk.names\n m.push("through {l.rows[0]} a name of its own")',
    'for mut m in mut desk.more { if m.len < 5 { m.push(l.rows[0]) } }',
    'desk.more = move x\n x = list(l.rows)',
    'let old = replace(mut desk.names, ["fresh {l.rows[0]} and long enough to be there"])\n sum +%= old.len as u32',
    'x[1].push(3)\n desk.kept = x[1].to_vec()',
    'sum +%= general(mut desk, Look { rows: l.rows })',
    'match desk.kind { Kind.Many(mut v) => { v.push(x[0][1]) }\n _ => {} }',
]


def body(r, below, wild):
    out = []
    for _ in range(r.randint(1, 4)):
        said = r.choice(WILD if r.random() < wild else CALM)
        if r.random() < 0.2:
            said = f"if l.rows[0] % {r.randint(2, 9)} == {r.randint(0, 1)} {{ {said} }}"
        out.append(said)
        if below and r.random() < 0.7:
            out.append(f"sum +%= f{r.randint(0, below - 1)}(l, mut desk)")
    return "\n ".join(out)


def program(seed):
    r = random.Random(seed)
    wild = r.choice([0, 0, 0.1, 0.3])
    act = r.choice([
        "self.count +%= l.rows[0]", "self.names.pop()", "self.more.push(l.rows[..7].to_vec())" if wild else "self.count +%= 1",
        'self.last = Some("act {l.rows[3]} long enough to be there")' if wild else "self.kept.sort()",
    ])
    text, count = HEAD.replace("ACT", act), r.randint(1, 4)
    for i in range(count):
        text += f"fn f{i}(l: Look, mut desk: Desk) -> u32 needs Alloc {{ var x = list(l.rows)\n var sum = 0u32\n {body(r, i, wild)}\n let y = list(l.rows)\n sum +% y[1][1] +% x.len as u32 }}\n"
    call = "sum = sum *% 31 +% f{}(Look {{ rows: p.rows }}, mut desk) as u64"
    turn = [call.format(count - 1)]
    if r.random() < 0.3:
        turn.append(call.format(0))
    if r.random() < 0.3:
        turn.insert(0, "if r % 3 == 1 { continue }")
    if r.random() < 0.3:
        turn.append("desk.quiet(q[0][0])")
    given = r.choice(["", "", "", "    provide Alloc = Arena {}\n", "    provide Alloc = Heap {}\n", "    provide Alloc = Arena.new(100)\n"])
    return text + END.replace("PROV", given).replace("LOOP", "\n        ".join(turn))


def judge(seed):
    path = KEEP / f"{seed}.dream"
    path.write_text(program(seed))
    said = []
    for way in WAYS:
        made = path.with_suffix(f".{way}")
        built = subprocess.run([DREAM, "build", str(path), "-o", str(made)], env=dict(os.environ, DREAM_RETURNS=way), capture_output=True, text=True)
        if built.returncode:
            return seed, "refused", re.sub(r"\s+", " ", built.stdout + built.stderr)[:300]
        try:
            ran = subprocess.run([str(made)], capture_output=True, text=True, timeout=60)
        except subprocess.TimeoutExpired:
            return seed, "failed", f"{way}: does not end"
        made.unlink()
        said.append((ran.returncode, ran.stdout))
        if said[-1] != said[0] or ran.returncode:
            return seed, "failed", f"{way}: exit {ran.returncode} against {said[0][0]} {ran.stderr[-200:]}"
    path.unlink()
    return seed, "agreed", ""


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: calm.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    KEEP.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        results = list(pool.map(judge, range(first, first + count)))
    print(", ".join(f"{n} {said}" for said, n in collections.Counter(x[1] for x in results).most_common()))
    for seed, said, more in [x for x in results if x[1] != "agreed"][:12]:
        print(f"{KEEP / f'{seed}.dream'}: {said}, {more}")
    sys.exit(any(x[1] == "failed" for x in results))


if __name__ == "__main__":
    main()
