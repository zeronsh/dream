import concurrent.futures as cf
import os
import pathlib
import random
import subprocess
import sys
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
COUNTED = """@trusted
use std.alloc.{Alloc, Heap}
use std.refs.Ref

pub struct Counted { pub heap: Heap, pub open: Ref<usize> }
impl Alloc for Counted {
    fn alloc(mut self, size: usize, align: usize) -> ptr<u8> { self.open.set(self.open.get() + size); self.heap.alloc(size, align) }
    fn grow(mut self, p: ptr<u8>, old: usize, new: usize, align: usize) -> ptr<u8> { self.open.set(self.open.get() + new - old); self.heap.grow(p, old, new, align) }
    fn free(mut self, p: ptr<u8>, size: usize, align: usize) { self.open.set(self.open.get() - size); self.heap.free(p, size, align) }
    fn alloc_zeroed(mut self, size: usize, align: usize) -> ptr<u8> { self.open.set(self.open.get() + size); self.heap.alloc_zeroed(size, align) }
}
"""
PROVIDE = {
    "Heap": "provide Alloc = Heap {}",
    "Arena": "provide Alloc = Arena {}",
    "own": "provide Alloc = Heap {}\n    let open = Ref.new(0)\n    provide Alloc = Counted { heap: Heap {}, open: open }",
    "arena in heap": "provide Alloc = Heap {}\n    provide Alloc = Arena {}",
    "main's": "",
    "shared heap": "provide Alloc = SharedHeap {}",
    "shared arena": "provide Alloc = SharedArena.new()",
}
HEAPS = ["Heap", "own", "Heap", "Arena", "shared heap", "main's", "Heap", "arena in heap", "shared arena"]
WAYS = ["fn", "method", "generic", "closure", "once", "handed", "task", "trait", "returned", "loop", "given"]
SIZES = [0, 1, 7, 300, 9001, 9001, 20011, 70001]
CALLS = 12
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or ROOT / "target/moved_in")

HEAD = """use std.alloc.{Alloc, Arena, Heap, SharedArena, SharedHeap}
use std.box.Box
use std.map.{Map, Set}
use std.refs.Ref
use std.task.TaskIo

struct Big { all: [u64; 700], n: usize }
struct Rec { a: Vec<usize>, name: String, n: usize }
struct Nest { r: Rec, more: Vec<String>, b: Box<usize> }
enum Shape { Empty, One(Vec<usize>), Two(String, Vec<usize>) }
struct Own<T> { v: T }
trait Eaten { fn eaten(move self) -> usize needs Alloc }
"""

KINDS = {
    "vec": ("Vec<usize>", "(0..n).collect()", "{ var t: usize = 0; for x in v { t += x }; t }", "{ var t: usize = 0; for x in v.iter() { t += x }; t }"),
    "bytes": ("Vec<u8>", "(0..n).map(|i| (i % 251) as u8).collect()", "{ var t: usize = 0; for x in v { t += x as usize }; t }", "{ var t: usize = 0; for x in v.iter() { t += x as usize }; t }"),
    "string": ("String", "{ var s = String.new(); for i in 0..n { s.push('a') }; s }", "{ var t: usize = 0; for b in v.bytes() { t += b as usize }; t }", "v.len + v.starts_with(\"a\") as usize"),
    "strings": ("Vec<String>", "(0..n / 8).map(|i| \"text {i}\".to_string()).collect()", "{ var t: usize = 0; for s in v { t += s.len }; t }", "{ var t: usize = 0; for s in v.iter() { t += s.len }; t }"),
    "nested": ("Vec<Vec<usize>>", "[(0..n).collect(), (0..3).collect(), []]", "{ var t: usize = 0; for x in v { for y in x { t += y } }; t }", "{ var t: usize = 0; for x in v.iter() { t += x.len }; t }"),
    "box": ("Box<usize>", "Box.new(n)", "v.unbox()", "v.contents()"),
    "big": ("Box<Big>", "Box.new(Big { all: [n as u64; 700], n: n })", "{ let b = v.unbox(); b.n + b.all[n0(b.n)] as usize }", "v.contents().n + v.contents().all[699] as usize"),
    "boxed": ("Box<Vec<usize>>", "Box.new((0..n).collect())", "{ var t: usize = 0; for x in v.unbox() { t += x }; t }", "v.contents().len"),
    "map": ("Map<usize, usize>", "{ var m: Map<usize, usize> = Map.new(); for i in 0..n / 4 { m.insert(i, i * 2) }; m }", "{ var t: usize = 0; for (a, b) in v { t += a + b }; t }", "{ var t: usize = v.len; for b in v.values() { t += b }; t }"),
    "names": ("Map<String, String>", "{ var m: Map<String, String> = Map.new(); for i in 0..n / 16 { m.insert(\"k{i}\".to_string(), \"v{i}\".to_string()) }; m }", "{ var t: usize = 0; for (a, b) in v { t += a.len + b.len }; t }", "v.len + v.contains(\"k1\") as usize"),
    "record": ("Rec", "Rec { a: (0..n).collect(), name: \"rec {n}\".to_string(), n: n }", "{ var t: usize = v.n + v.name.len; for x in v.a { t += x }; t }", "v.a.len + v.name.len + v.n"),
    "deep": ("Nest", "Nest { r: Rec { a: (0..n).collect(), name: \"x\".to_string(), n: 3 }, more: [\"p\".to_string(), \"q\".to_string()], b: Box.new(n) }", "{ var t: usize = v.b.unbox() + v.more.len; for x in v.r.a { t += x }; t }", "v.r.a.len + v.more.len + v.b.contents()"),
    "shape": ("Shape", "if n % 2 == 0 { Shape.Two(\"two\".to_string(), (0..n).collect()) } else { Shape.One((0..n).collect()) }", "match v { Shape.Empty => 0, Shape.One(a) => { var t: usize = 0; for x in a { t += x }; t }, Shape.Two(s, a) => { var t = s.len; for x in a { t += x }; t } }", "match v { Shape.Empty => 0, Shape.One(a) => a.len, Shape.Two(s, a) => s.len + a.len }"),
    "maybe": ("Option<Vec<usize>>", "if n > 0 { Some((0..n).collect()) } else { None }", "{ var t: usize = 0; if v is Some(a) { for x in a { t += x } }; t }", "if v is Some(a) { a.len } else { 5 }"),
    "pair": ("(String, Vec<usize>)", "(\"pair\".to_string(), (0..n).collect())", "{ let (s, a) = v; var t = s.len; for x in a { t += x }; t }", "v.0.len + v.1.len"),
}

def program(seed):
    rng, heap = random.Random(seed), HEAPS[seed % len(HEAPS)]
    parts, calls = [], []
    for k in range(CALLS):
        at = seed * CALLS + k
        kind = list(KINDS)[at % len(KINDS)]
        ty, make, eat, look = KINDS[kind]
        n = rng.choice(SIZES)
        if kind in ("strings", "names", "map") and n > 9001:
            n = 9001
        body = rng.choice([eat, eat, eat, look, "7", "{ let k = %s; drop_it(move v); k }" % look, "{ let a = %s; a + again%d(move v) }" % (look, k)])
        if "again" in body:
            parts.append(f"@noinline\nfn again{k}(move v: {ty}) -> usize {'needs Alloc ' if 'unbox' in eat else ''}{{ {eat} }}\n")
        extra = ""
        if rng.random() < 0.25:
            extra = "let w: Vec<usize> = (0..%d).collect(); " % rng.choice([3, 9000])
            body = f"{{ let a = {body}; a + w.len }}"
        shared = "shared " if heap.startswith("shared") else ""
        inline = rng.choice(["@noinline\n", "@noinline\n", ""])
        way = WAYS[(at + at // len(KINDS)) % len(WAYS)]
        made = f"make{k}({n})"
        parts.append(f"@noinline\nfn make{k}(n: usize) -> {ty} needs Alloc {{ {make} }}\n")
        needs = "needs Alloc " if extra or "unbox" in body or "again" in body or rng.random() < 0.3 else ""
        head = f"{needs}{{ {extra}{body} }}\n"
        eats = f"{inline}fn eats{k}(move v: {ty}) -> usize {head}"
        if way == "fn":
            parts.append(eats)
            call = f"eats{k}({made})"
        elif way == "loop":
            parts.append(eats)
            call = f"{{ var t: usize = 0; for i in 0..3 {{ t += eats{k}({made}) }}; t }}"
        elif way == "given":
            parts.append(eats)
            parts.append(f"@noinline\nfn given{k}(move v: {ty}) -> usize {needs} {{ eats{k}(move v) }}\n")
            call = f"given{k}({made})"
        elif way == "returned":
            parts.append(eats)
            parts.append(f"@noinline\nfn back{k}(move v: {ty}) -> {ty} {{ v }}\n")
            call = f"eats{k}(back{k}({made}))"
        elif way == "method":
            parts.append(f"struct M{k} {{ v: {ty} }}\nimpl M{k} {{\n    {inline.strip()}\n    fn eats(move self) -> usize {needs}{{ var v = move self.v; {extra}{body} }}\n}}\n")
            call = f"M{k} {{ v: {made} }}.eats()"
        elif way == "trait":
            parts.append(f"struct T{k} {{ v: {ty} }}\nimpl Eaten for T{k} {{ fn eaten(move self) -> usize needs Alloc {{ var v = move self.v; {extra}{body} }} }}\n@noinline\nfn eaten{k}<T: Eaten>(move t: T) -> usize needs Alloc {{ t.eaten() }}\n")
            call = f"eaten{k}(T{k} {{ v: {made} }})"
        elif way == "generic":
            parts.append(eats)
            parts.append(f"@noinline\nfn out{k}<T>(move o: Own<T>) -> T {{ o.v }}\n")
            call = f"eats{k}(out{k}(Own {{ v: {made} }}))"
        elif way == "closure":
            parts.append(eats)
            parts.append(f"@noinline\nfn takes{k}(f: fn(move {ty}) -> usize, move v: {ty}) -> usize {{ f(move v) }}\n")
            call = f"takes{k}(|move v| eats{k}(move v), {made})"
        elif way == "once":
            parts.append(eats)
            parts.append(f"@noinline\nfn runs{k}(f: once fn() -> usize) -> usize {{ f() }}\n")
            call = f"{{ let v = {made}; runs{k}(|| eats{k}(move v)) }}"
        elif way == "handed":
            parts.append(eats)
            call = f"{{ var all: Vec<{ty}> = [{made}, {made}]; var t: usize = 0; while all.pop() is Some(v) {{ t += eats{k}(move v) }}; t }}"
        else:
            parts.append(eats)
            call = f"{{ let v = {made}; var t: usize = 0; provide Io = TaskIo {{}}; Io.scope(|mut s| {{ s.spawn(|| {{ t += eats{k}(move v) }}) }}); t }}"
        here = rng.random() < 0.5
        own = PROVIDE[heap].replace("\n    ", "; ") + "; " if here and PROVIDE[heap] else ""
        parts.append(f"@noinline\nfn run{k}() -> usize {'' if own else f'needs {shared}Alloc '}{{ {own}{call} }}\n")
        calls.append((f"{kind} {way} {n}", f"run{k}()"))
    helpers = "fn n0(n: usize) -> usize { n % 700 }\n@noinline\nfn drop_it<T>(move v: T) {}\n"
    lines = "\n".join(f'    Out.println("{name}: {{{call}}}")' for name, call in calls)
    return ("use moved_in_counted.Counted\n" if heap == "own" else "") + HEAD + helpers + "".join(parts) + f"fn main() needs Out, Alloc {{\n    {PROVIDE[heap]}\n{lines}\n}}\n"


def main():
    first, count = int(sys.argv[1]), int(sys.argv[2])
    dream = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
    runs = [([dream, "run", "-O"], "always"), ([dream, "run", "--interp"], "always")]
    if os.environ.get("OLD"):
        runs.append(([os.environ["OLD"], "run", "--interp"], None))
    KEEP.mkdir(parents=True, exist_ok=True)
    (KEEP / "moved_in_counted.dream").write_text(COUNTED)

    def one(seed):
        heap = HEAPS[seed % len(HEAPS)]
        file = KEEP / f"moved_in_{seed}.dream"
        file.write_text(program(seed))
        told = []
        for run, closes in runs:
            env = dict(os.environ, NO_COLOR="1", **({"DREAM_CLOSES": closes} if closes else {}))
            r = subprocess.run([*run, "--no-cache", str(file)], capture_output=True, text=True, env=env, timeout=600)
            told.append((r.returncode, r.stdout, r.stderr))
        return seed, heap, file, told

    wrong = 0
    with cf.ThreadPoolExecutor(int(os.environ.get("JOBS") or os.cpu_count())) as pool:
        for seed, heap, file, told in pool.map(one, range(first, first + count)):
            if told[0][0] == 0 and all(t[:2] == told[0][:2] for t in told):
                file.unlink()
                continue
            wrong += 1
            print("DIFFERENT", heap, file)
            for (run, _), t in zip(runs, told):
                print("  ", run[2], t[0], t[2][-400:])
    print(f"{count} programs of {CALLS} calls, {wrong} differ")
    sys.exit(wrong > 0)


main()
