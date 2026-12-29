import concurrent.futures
import os
import pathlib
import random
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or "/tmp/dream-nobody-waits")
JOBS = int(os.environ.get("JOBS") or 6)
SEEDS_OF_A_PART = 3

PRELUDE = """@trusted

use std.alloc.SharedHeap
use std.sync.Atomic
use std.task.{Cancelled, TaskIo, SendError}
use std.cores.{Cores, FakeCores}
use std.sim.{World, each_seed}
use std.orders.every_order
use std.time.millis

struct Counting { inner: SharedHeap = SharedHeap {}, live: view Atomic<i64> }
impl Counting { fn new(live: view Atomic<i64>) -> Counting { Counting { live } } }
impl Alloc for Counting {
    fn alloc(self, size: usize, align: usize) -> ptr<u8> { if size > 0 { self.live.add(1) }; self.inner.alloc(size, align) }
    fn alloc_zeroed(self, size: usize, align: usize) -> ptr<u8> { if size > 0 { self.live.add(1) }; self.inner.alloc_zeroed(size, align) }
    fn grow(self, p: ptr<u8>, old: usize, new: usize, align: usize) -> ptr<u8> { if old == 0 { self.live.add(1) }; self.inner.grow(p, old, new, align) }
    fn free(self, p: ptr<u8>, size: usize, align: usize) { if size > 0 { self.live.add(-1) }; self.inner.free(p, size, align) }
}

struct Two { a: String, l: Vec<String> }
enum Bad { Told { why: String, all: Vec<String> }, Held(Two), Small(u32) }
enum Seen { Here(str), Both(str, String) }

@noinline
fn text(i: usize) -> String needs Alloc { "{i} is a text that has a block of its own" }
@noinline
fn told(i: usize) -> Bad needs Alloc {
    if i % 4 == 0 { return Small(i as u32) }
    if i % 4 == 1 { return Held(Two { a: text(i), l: [text(i + 1)] }) }
    Told { why: text(i), all: [text(i + 1), text(i + 2)] }
}
@noinline
fn measure(b: Bad) -> usize {
    match b {
        Told { why, all } => { var n = seen(why); for x in all { n += seen(x) }; n }
        Held(t) => { var n = seen(t.a); for x in t.l { n += seen(x) }; n }
        Small(n) => n as usize
    }
}
@noinline
fn seen(s: str) -> usize { if !s.contains("is a text") { panic("damaged: {s}") }; s.len }
@noinline
fn sees(t: str, i: usize) -> String fails Seen from t needs Alloc {
    if i % 3 == 0 { fail Here(t) }
    if i % 3 == 1 { fail Both(t, text(i)) }
    text(i)
}
"""


class Program:
    def __init__(self, r):
        self.r, self.nodes, self.n = r, [], 0

    def pause(self):
        return self.r.choice(["", "", "Io.yield()?\n", "Io.yield()?\n", "Io.yield()?\nIo.yield()?\n", f"Io.sleep(millis({self.r.randrange(4)}))?\n"])

    def number(self):
        return f"k * {self.r.randrange(1, 7)} + {self.r.randrange(9)}"

    def leaf(self):
        r = self.r
        how = r.randrange(6)
        kept = r.choice(["", "", f"let kept = text({self.number()})\n"])
        use = "_ = seen(kept)\n" if kept and r.random() < .6 else ""
        ends = r.choice([f"text({self.number()})", f"text({self.number()})", f"fail told({self.number()})", f"if ({self.number()}) % 2 == 0 {{ fail told({self.number()}) }}\ntext({self.number()})", f'"{{text({self.number()})}} twice"', f"if ({self.number()}) % 3 == 0 {{ fail told(k) }}\ntext(k)"])
        return f"{self.pause()}{kept}{self.pause()}{use}{ends}"

    def body(self, depth):
        if depth <= 0 or self.r.random() < .35:
            return "if k == 9999 { fail told(k) }\nif k == 9998 { fail Cancelled }\n" + self.leaf()
        return f"{self.pause()}{self.node(depth - 1)}(k + {self.r.randrange(5)})?"

    def node(self, depth):
        r = self.r
        self.n += 1
        me = self.n
        name = f"n{me}"
        a, b = self.body(depth), self.body(depth)
        kind = r.choice(["race", "race", "both", "both", "within", "scope", "scope", "each", "each", "race_each", "send", "send_race", "view", "map"])
        caught = r.random() < .5
        def ends(call, ok):
            if not caught:
                return f"let v = {call}?\n{ok}"
            return (f"let r = try {call}\nmatch move r {{\nOk(v) => {ok}\nErr(Cancelled) => fail Cancelled\n"
                    "Err(Told { why, all }) => { var n = seen(why); for x in all { n += seen(x) }; text(n) }\n"
                    "Err(Held(t)) => { var n = seen(t.a); for x in t.l { n += seen(x) }; text(n) }\nErr(Small(n)) => text(n as usize)\n}")
        if kind == "race":
            code = ends(f"Io.race(|| {{ {a} }}, || {{ {b} }})", "text(seen(v))")
        elif kind == "both":
            code = ends(f"Io.both(|| {{ {a} }}, || {{ {b} }})", "text(seen(v.0) + seen(v.1))")
        elif kind == "within":
            code = ends(f"Io.within(millis({r.randrange(1, 4)}), || {{ {a} }})", "if v is Some(s) { text(seen(s)) } else { text(1) }")
        elif kind == "race_each":
            code = ends(f"Io.race_each([k, k + 1, k + 2], |k| {{ {a} }})", "text(seen(v))")
        elif kind == "each":
            use = r.choice(["_ = ", "let s = "])
            code = ends(f"Io.each([k, k + 1, k + 2].iter(), {r.randrange(1, 4)}, |k| {{ let s = one{me}(k)?\n_ = seen(s) }})", "text(2)")
            self.nodes.append(f"fn one{me}(k: usize) -> String needs shared Alloc, Io fails Bad, Cancelled {{\n{a}\n}}")
        elif kind == "map":
            self.nodes.append(f"fn one{me}(k: usize) -> String needs shared Alloc, Io fails Bad, Cancelled {{\n{a}\n}}")
            code = ends(f"Io.map([k, k + 1, k + 2], {r.randrange(1, 4)}, |k| one{me}(k)?)", "{ var n = 0usize; for x in v { n += seen(x) }; text(n) }")
        elif kind == "scope":
            tasks = "".join(f"tasks.spawn(|| {{ _ = one{me}(k + {i})? }})\n{self.pause()}" for i in range(r.randrange(1, 4)))
            self.nodes.append(f"fn one{me}(k: usize) -> String needs shared Alloc, Io fails Bad, Cancelled {{\n{a}\n}}")
            self.nodes.append(f"fn two{me}(k: usize) -> String needs shared Alloc, Io fails Bad, Cancelled {{\n{b}\n}}")
            last = r.choice([f"two{me}(k)?", "text(k)"])
            code = ends(f"Io.scope(|mut tasks| {{\n{tasks}{last}\n}})", "text(seen(v))")
        elif kind == "view":
            code = f"let t = text(k)\nvar n = 0usize\nlet r = try Io.race(|| {{ sees(t, {self.number()})? }}, || {{ sees(t, {self.number()})? }})\nmatch r {{\nOk(v) => {{ n += seen(v) }}\nErr(Here(s)) => {{ n += seen(s) }}\nErr(Both(s, m)) => {{ n += seen(s) + seen(m) }}\n}}\nn += seen(t)\ntext(n)"
        else:
            room = r.randrange(1, 3)
            count = r.randrange(1, 4)
            value = r.choice(["String", "String", "Vec<String>"])
            make = lambda e: f"text({e})" if value == "String" else f"[text({e}), text({e})]"
            look = "n += seen(x)" if value == "String" else "for y in x { n += seen(y) }"
            sends = f"for i in 0..{count}usize {{ {r.choice(['', 'Io.yield()?' + chr(10)])}c.send({make('i')}) else {{}} }}"
            if kind == "send_race":
                sends = f"_ = try Io.race(|| {{ {sends}\n1usize }}, || {{ Io.yield()?\n{self.pause()}2usize }})"
            first = r.choice(["", "c.close()\n", "Io.yield()?\nc.close()\n"])
            code = f"let c = Channel<{value}>.new({room})\nvar n = 0usize\n_ = try Io.both(|| {{ {sends} }}, || {{\n{self.pause()}if c.receive_now() is Some(x) {{ {look} }}\n{first}{self.pause()}c.close()\n}})\nc.close()\nwhile c.receive_now() is Some(x) {{ {look} }}\ntext(n)"
        self.nodes.append(f"fn {name}(k: usize) -> String needs shared Alloc, Io fails Bad, Cancelled {{\n{code}\n}}")
        return name

    def whole(self):
        top = self.node(self.r.randrange(0, 4))
        run = lambda io, k: (f"provide Alloc = Arena {{}}\nlet book = Atomic.new(0i64)\n{{ provide Alloc = Counting.new(book)\nprovide Io = {io}\n"
                             f"go({k}) }}\nexpect book.load() == 0\n")
        base = PRELUDE + "\n".join(self.nodes) + f"\nfn go(k: usize) needs shared Alloc, Io {{ let r = try {top}(k)\nif r is Ok(s) {{ _ = seen(s) }} }}\n"
        tasks = base + f'test "in turn" {{\nfor k in 0..12usize {{ {run("TaskIo.with_fake_time()", "k")} }}\n}}\n'
        cores = base + f'test "by chance" {{\neach_seed(150, |w| {{ {run("FakeCores.by_chance(3, w.dice())", "w.seed() as usize % 1000")} }})\n}}\n'
        cores += f'test "on cores" {{\nfor k in 0..12usize {{ {run("Cores.with_fake_time(3)", "k")} }}\n}}\n'
        orders = base + f'test "orders" {{\nevery_order(|| {{ {run("TaskIo.new()", self.r.randrange(12))} }})\n}}\n'
        return {"tasks": tasks, "cores": cores, "orders": orders}


def ran(args, more=None):
    env = {**os.environ, "NO_COLOR": "1", "DREAM_VERIFY": "1", "DREAM_ORDERS_AT_MOST": "20000", **(more or {})}
    try:
        done = subprocess.run([DREAM, *args], capture_output=True, text=True, timeout=120, env=env, errors="replace")
        return done.returncode, done.stdout + done.stderr
    except subprocess.TimeoutExpired:
        return 124, "too slow"


def look_at(seed):
    found = []
    for kind, text in Program(random.Random(seed)).whole().items():
        file = KEEP / f"{kind}_{seed}.dream"
        file.write_text(text)
        ways = {"tasks": [["test"], ["test", "-O"], ["test", "--interp"]], "cores": [["test"], ["test", "-O"]], "orders": [["test", "--orders=5"]]}[kind]
        good = True
        for way in ways:
            for closes in ("always", "never"):
                code, said = ran([*way, "--no-cache", str(file)], {"DREAM_CLOSES": closes})
                if code == 0:
                    found.append(("fine", kind))
                    continue
                named = code != 0 and "expect book" in said.replace("expected book", "expect book") and "W0526" in ran(["check", "--leaks", "--accept-assume", str(file)])[1]
                good = False
                word = "named" if named else "refused" if "error E0" in said or "error: " in said else "slow" if code == 124 else "many" if "orders" in said and "at most" in said or "more than" in said else "WRONG"
                found.append((word, kind, seed, " ".join(way), closes, said[:700]))
                break
            if not good:
                break
        if good:
            file.unlink()
    return found


def main():
    if os.environ.get("PART"):
        first, count = SEEDS_OF_A_PART * int(os.environ["PART"].split("/")[0]), SEEDS_OF_A_PART
    else:
        first, count = int(sys.argv[1]), int(sys.argv[2])
    KEEP.mkdir(parents=True, exist_ok=True)
    count_of = {}
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for found in pool.map(look_at, range(first, first + count)):
            for x in found:
                count_of[x[:2]] = count_of.get(x[:2], 0) + 1
                if x[0] == "WRONG" or os.environ.get("SHOW") == x[0]:
                    print(*x, sep=" | ", flush=True)
    print(count_of)
    sys.exit(any(k[0] == "WRONG" for k in count_of))


if __name__ == "__main__":
    main()
