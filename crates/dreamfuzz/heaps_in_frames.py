import collections
import concurrent.futures as cf
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile

os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-heaps-in-frames-"))
LONGEST = 120
HEAD = """use std.alloc.{Arena, Heap, SharedHeap}
use std.cores.Cores
use std.task.TaskIo
use std.time.millis
struct Bad { by: usize }
@noinline
fn list(n: usize, k: usize) -> Vec<usize> needs Alloc { var v: Vec<usize> = []; for i in 0..n { v.push(k +% i) }; v }
@noinline
fn exact(n: usize, k: usize) -> Vec<usize> needs Alloc { var v: Vec<usize> = Vec.with_capacity(n); for i in 0..n { v.push(k +% i) }; v }
@noinline
fn bytes(n: usize, k: usize) -> Vec<u8> needs Alloc { [k as u8; n] }
@noinline
fn whole(v: [usize], n: usize, k: usize) -> usize { if v.len != n { return 7000001 }; var bad = 0usize; for i in 0..n { bad += (v[i] != k +% i) as usize }; if bad == 0 { 1 } else { 7000003 + bad } }
@noinline
fn whole_bytes(v: [u8], n: usize, k: usize) -> usize { if v.len != n { return 7000001 }; var bad = 0usize; for b in v { bad += (b != k as u8) as usize }; if bad == 0 { 1 } else { 7000003 + bad } }
@noinline
fn spoils(n: usize) -> usize { var room = [n; 700]; for i in 1..room.len { room[i] = room[i - 1] ^ i * 0x9E37 }; room[n % 700] }
struct Pair { a: Vec<usize>, t: String }
struct Holds<I> { before: [usize; 9], it: I }
@noinline
fn walked<I: Iter<usize>>(move it: I) -> usize { var held = Holds { before: [7; 9], move it }; let first = held.it.next() else { 50 }; spoils(first); var s = first; for x in mut held.it { s = s *% 31 +% x; spoils(x % 700) }; s }
@noinline
fn runs(f: fn(usize) -> usize, k: usize) -> usize { f(k) +% f(k + 1) }
"""
SIZES = [0, 1, 1, 2, 3, 4, 5, 7, 8, 11, 12, 15, 16, 23, 24, 31, 32, 39, 40, 46, 47, 48, 49, 50, 63, 64, 65, 100, 127, 128, 129, 300, 1000, 9000]


class Maker:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.n = 0
        self.fns = []
        self.used = collections.Counter()

    def name(self, p):
        self.n += 1
        return f"{p}{self.n}"

    def size(self):
        return self.r.choice(SIZES)

    def key(self, ks):
        k = self.r.choice(ks)
        return f"({k} *% {self.r.randint(1, 9)} +% {self.r.randint(0, 999)})"

    def heap(self):
        r = self.r.random()
        self.used["heap"] += 1
        return "provide Alloc = Heap {}" if r < 0.9 else r > 0.96 and "provide Alloc = Arena(1.kib)" or "provide Alloc = SharedHeap {}" if r > 0.93 else "let h_ = Heap {}; provide Alloc = move h_"

    def look(self, lives):
        out = []
        for kind, name, n, k in lives:
            if self.r.random() < 0.8:
                out.append({"list": f"r = r *% 31 +% whole({name}, {n}, {k})", "bytes": f"r = r *% 31 +% whole_bytes({name}, {n}, {k})",
                    "text": f"r = r *% 31 +% (({name} == \"text {{{k}}} of {{{n}usize}}\") as usize)", "pair": f"r = r *% 31 +% whole({name}.a, {n}, {k}) +% {name}.t.len"}[kind])
        return out

    def body(self, deep, ks, io, budget, scope="fn"):
        r, out, lives, budget = self.r, [], [], max(budget, 3)
        for _ in range(r.randint(2, max(budget, 2))):
            w = r.random()
            if w < 0.34:
                kind, v, n, k = r.choice(["list", "list", "bytes", "text", "pair"]), self.name("v"), self.size(), self.name("k")
                out.append(f"let {k} = {self.key(ks)}")
                make = {"list": f"{r.choice(['list', 'exact'])}({n}, {k})", "bytes": f"bytes({n}, {k})", "text": f"\"text {{{k}}} of {{{n}usize}}\"", "pair": f"Pair {{ a: list({n}, {k}), t: \"a {{{k} % 10}} text that is longer than what lies in place\" }}"}[kind]
                out.append(f"let {v}{': String' if kind == 'text' else ''} = {make}")
                lives.append((kind, v, n, k))
            elif w < 0.40:
                out += self.look(lives)
            elif w < 0.45:
                out.append(f"spoils(r % 700)")
            elif w < 0.51:
                v, m = self.name("w"), r.choice([1, 3, 8, 40])
                self.used["turned"] += 1
                out.append(f"var {v}: Vec<Vec<usize>> = []; for i in 0..{m}usize {{ {v}.push(list(1 + i % 7, i)) }}; for i in 0..{m * r.choice([3, 20])}usize {{ {v}[i % {m}] = list(1 + i % {r.choice([5, 50, 90])}, i) }}; for x in {v} {{ r = r *% 31 +% x.len +% whole(x, x.len, x[0]) }}")
            elif deep <= 0:
                continue
            elif w < 0.62:
                self.used["loop"] += 1
                i, turns = self.name("i"), r.randint(1, 5)
                inner = self.body(deep - 1, ks + [i], io, budget - 1, "loop")
                if r.random() < 0.8: inner = [self.heap()] + inner
                leave = r.choice(["", "", f"if {i} == {r.randint(0, 3)} {{ break }}", f"if {i} % 2 == 0 {{ continue }}", "V"])
                if leave == "V":
                    self.used["break with a value"] += 1
                    b = self.name("b")
                    out.append(f"var {i} = 0usize; let {b} = loop {{ {i} += 1; " + "; ".join(inner) + f"; if {i} > {turns} {{ break r +% {i} }} }}; r = r *% 31 +% {b}")
                else:
                    if leave: inner.insert(r.randint(min(1, len(inner)), len(inner)), leave)
                    head = f"for {i} in 0..{turns}usize {{ " if r.random() < 0.6 or "continue" in leave else f"var {i} = 0usize; while {i} < {turns} {{ {i} += 1; "
                    out.append(head + "; ".join(inner) + " }")
            elif w < 0.70:
                out.append("{ " + "; ".join([self.heap()] + self.body(deep - 1, ks, io, budget - 1, "block")) + " }")
            elif w < 0.74:
                self.used["value of a block"] += 1
                b, n = self.name("b"), self.size()
                out.append(f"let {b} = {{ " + "; ".join([self.heap()] + self.body(deep - 1, ks, io, budget - 1, "block")) + f"; r }}; let l{b} = list({n}, {b}); r = r *% 31 +% whole(l{b}, {n}, {b})")
            elif w < 0.78:
                self.used["closure here"] += 1
                c, x = self.name("c"), self.name("x")
                held = [l for l in lives if l[0] == "list"]
                use = f"r = r *% 31 +% whole({held[-1][1]}, {held[-1][2]}, {held[-1][3]}); " if held else ""
                out.append(f"let {c} = |{x}: usize| {{ var r = {x}; {use}" + "; ".join(([self.heap()] if r.random() < .8 else []) + self.body(deep - 1, [x], False, budget - 1, "closure")) + f"; r }}; r = r *% 31 +% runs({c}, {self.key(ks)})")
            elif w < 0.86 and io:
                many, k, t = r.choice([1, 3, 9]), self.name("k"), self.name("t")
                self.used["tasks"] += 1
                sleep = "Io.sleep(millis(1)) else {}"
                a, b = self.body(deep - 1, [k], r.random() < .4, budget - 1, "task"), self.body(deep - 1, [k], False, budget - 1, "task")
                heap = [self.heap()] if r.random() < .9 else []
                parts = heap + a + [sleep] * r.randint(0, 1) + b + [sleep] * r.randint(0, 1)
                live = self.name("v")
                n = self.size()
                parts = heap + [f"let {live} = list({n}, {k})"] + parts[len(heap):] + [f"r = r *% 31 +% whole({live}, {n}, {k})"]
                out.append(f"var {t} = Vec.new(); for {k} in 0..{many}usize {{ {t}.push(Io.spawn(move || {{ var r = {k}; " + "; ".join(parts) + f"; r }})) }}; for x in move {t} {{ r = r *% 31 +% Io.wait(move x) }}")
            else:
                out.append(self.call(deep, ks, io, budget))
        out += self.look(lives)
        return out

    def call(self, deep, ks, io, budget):
        r, f, arg = self.r, self.name("f"), self.key(ks)
        kind = r.choice(["plain", "plain", "deep", "early", "error", "text", "vec", "closure", "iter", "open"])
        self.used[kind] += 1
        body = lambda d=1, n=["n"], own=io: self.body(deep - d, n, own, budget - 1)
        needs = " needs Alloc" + (", Io" if io else "")
        no = r.choice(["@noinline\n", "", "@inline\n"])
        res = self.name("q")
        if kind in ("plain", "open"):
            g = "<T: Copy>" if kind == "open" else ""
            more = ", t: T" if kind == "open" else ""
            self.fns.append(f"{no}fn {f}{g}(n: usize{more}) -> usize{needs} {{ var r = n; " + "; ".join([self.heap()] + body()) + "; r }")
            return f"r = r *% 31 +% {f}({arg}{', ' + r.choice(['1u8', '2.5', '(1usize, 2u8)', '[1u64; 5]']) if more else ''})"
        if kind == "deep":
            n = r.choice([3, 20, 90]) if deep > 1 else r.choice([3, 20, 200])
            inner = self.body(0, ["n", "d"], False, budget)
            self.fns.append(f"@noinline\nfn {f}(n: usize, d: usize) -> usize{needs} {{ var r = n; {self.heap()}; let l = list(1 + (d *% 7) % 60, n); if d != 0 {{ r = r *% 31 +% {f}(n +% 1, d - 1) }}; " + "; ".join(inner) + "; r *% 31 +% whole(l, 1 + (d *% 7) % 60, n) }")
            return f"r = r *% 31 +% {f}({arg}, {n})"
        if kind == "early":
            a, b = body(), body()
            i = self.name("i")
            self.fns.append(f"{no}fn {f}(n: usize) -> usize{needs} {{ var r = n; for {i} in 0..4usize {{ " + "; ".join([self.heap()] + a) + f"; if n % 4 == {i} {{ return r +% {i} }}; " + "; ".join(b) + " }; r }")
            return f"r = r *% 31 +% {f}({arg})"
        if kind == "error":
            a, b, c = body(), body(), body()
            self.fns.append(f"{no}fn {f}(n: usize) -> usize{needs} fails Bad {{ var r = n; " + "; ".join([self.heap()] + a) + "; if n % 3 == 0 { fail Bad { by: r } }; { " + "; ".join([self.heap()] + b) + "; if n % 3 == 1 { fail Bad { by: r +% 1 } } }; " + "; ".join(c) + "; r }")
            return f"let {res} = {f}({arg}) catch {{ Bad {{ by }} => by +% 5 }}; spoils({res} % 700); r = r *% 31 +% {res}"
        if kind == "text":
            self.fns.append(f"{no}fn {f}(n: usize) -> String{needs} {{ var r = n; {{ " + "; ".join([self.heap()] + body()) + " }; spoils(n % 700); \"made {r} and {n}\" }")
            return f"let {res}: String = {f}({arg}); spoils(3); for b in {res}.bytes() {{ r = r *% 31 +% b as usize }}"
        if kind == "vec":
            n = self.size()
            i = self.name("i")
            self.fns.append(f"{no}fn {f}(n: usize) -> Vec<usize>{needs} {{ var r = n; var out: Vec<usize> = []; for {i} in 0..{n}usize {{ if {i} < 3 {{ " + "; ".join([self.heap()] + body()) + f" }}; out.push(n +% {i}) }}; spoils(r % 700); out }}")
            return f"let {res} = {f}({arg}); spoils(4); r = r *% 31 +% whole({res}, {n}, {res}.at(0) else {{ 0 }})"
        if kind == "closure":
            n = self.size()
            self.fns.append(f"{no}fn {f}(n: usize) -> move fn(usize) -> usize\n    needs Alloc\n{{ let l = list({n}, n); move |x| {{ var r = x; " + "; ".join([self.heap()] + self.body(deep - 1, ["x"], False, budget - 1)) + f"; r *% 31 +% whole(l, {n}, n) }} }}")
            return f"let {res} = {f}({arg}); spoils(5); r = r *% 31 +% runs({res}, r)"
        n = self.size()
        i = self.name("i")
        self.fns.append(f"{no}fn {f}(n: usize) -> Iter<usize> {{ var r = n; provide Alloc = Heap {{}}; let l = list({n}, n); for {i} in 0..{r.randint(1, 6)}usize {{ " + "; ".join(([self.heap()] if r.random() < .5 else []) + self.body(deep - 1, ["n", i], False, budget - 1) + [f"yield r"]) + f" }}; yield whole(l, {n}, n) }}")
        return r.choice([f"let {res} = {f}({arg}); spoils(6); r = r *% 31 +% walked(move {res})", f"for x in {f}({arg}) {{ r = r *% 31 +% x; spoils(x % 700) }}"])

    def program(self):
        r = self.r
        io = r.choice(["", "", "TaskIo.new()", "Cores.new(3)", "Cores.new(4)"])
        calls = []
        for _ in range(r.randint(2, 4)):
            calls.append(self.call(r.randint(1, 3), ["7usize"], bool(io), 5))
        first = r.choice(["provide Alloc = Heap {}", "provide Alloc = Heap {}", ""])
        if "Cores" in io: first = "provide Alloc = SharedHeap {}" if r.random() < .5 else first
        main = "fn main() needs Out, Alloc { " + "; ".join(x for x in [first, f"provide Io = {io}" if io else "", "var r = 1usize"] if x) + "\n" + "".join(f"    {{ {c} }}\n    Out.println(\"{{r}}\")\n" for c in calls) + "}\n"
        text = HEAD + "\n".join(self.fns) + "\n" + main
        return text


def text_of(seed):
    m = Maker(seed)
    t = m.program()
    return re.sub(r";( *;)+", ";", t).replace("{ ;", "{ "), m.used


WAYS = {
    "interp": (["--interp"], ""),
    "--debug, closed": (["--debug"], "always"),
    "--debug": (["--debug"], "never"),
    "-O, closed": (["-O"], "always"),
    "-O": (["-O"], "never"),
    "--small": (["--small"], "never"),
}


def ran(path, flags, closes):
    env = {**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short"}
    env.pop("DREAM_CLOSES", None)
    if closes:
        env["DREAM_CLOSES"] = closes
    exe = path.with_suffix(".exe")
    commands = [[DREAM, "run", *flags, "--no-cache", str(path)]] if "--interp" in flags else [[DREAM, "build", *flags, "--no-cache", "-j1", "-o", str(exe), str(path)], [str(exe)]]
    try:
        for command in commands:
            done = subprocess.run(command, capture_output=True, env=env, timeout=30 if "--interp" in flags else LONGEST, stdin=subprocess.DEVNULL)
            if done.returncode != 0:
                break
    except subprocess.TimeoutExpired:
        return "SLOW" if "--interp" in flags else "HANGS", b"", b""
    finally:
        exe.unlink(missing_ok=True)
    return done.returncode, done.stdout, done.stderr


def judge(seed):
    text, used = text_of(seed)
    path = KEEP / f"{seed}.dream"
    path.write_text(text)
    got = {}
    for way, (flags, closes) in WAYS.items():
        if way == "interp" and "Cores.new" in text:
            continue
        got[way] = ran(path, flags, closes)
        code = re.search(rb"error (E\d{4}[^\n]*)", got[way][2])
        if got[way][0] == 1 and code:
            path.unlink()
            return seed, "refused", code[1].decode(errors="replace")[:150], used
    seen = {g[:2] for g in got.values() if g[0] != "SLOW"}
    if len(seen) == 1 and next(iter(seen))[0] == 0:
        path.unlink()
        return seed, "agreed", "", used
    return seed, "DIFFERS", "\n".join(f"    {way}: {g[0]} {g[1][-80:]} {g[2][-300:]}" for way, g in got.items()), used


def main():
    if len(sys.argv) > 2 and sys.argv[1] == "show":
        print(text_of(int(sys.argv[2]))[0])
        return
    if len(sys.argv) < 3:
        sys.exit("usage: heaps_in_frames.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    KEEP.mkdir(parents=True, exist_ok=True)
    counts, refused, used, faults = collections.Counter(), collections.Counter(), collections.Counter(), []
    with cf.ThreadPoolExecutor(jobs) as pool:
        for seed, how, said, parts in pool.map(judge, range(first, first + count)):
            counts[how] += 1
            if how == "refused":
                refused[said] += 1
            else:
                used.update(parts.keys())
            if how == "DIFFERS":
                faults.append(f"DIFFERS: {KEEP / f'{seed}.dream'}\n{said}")
    print(f"{counts['agreed']} agreed, {counts['refused']} refused, {counts['DIFFERS']} DIFFER", *(f"; {n} times {why}" for why, n in refused.most_common(5)))
    print("programs with:", ", ".join(f"{k} {n}" for k, n in used.most_common()))
    print("\n".join(faults))
    sys.exit(counts["DIFFERS"] > 0 or counts["agreed"] < count // 2)


if __name__ == "__main__":
    main()
