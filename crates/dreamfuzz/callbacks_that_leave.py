import collections
import concurrent.futures as cf
import itertools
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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-callbacks-that-leave-"))
HEAD = """use std.alloc.{Arena, Heap}
use std.refs.Ref
struct Holds<T> { c: move fn(T), n: u32 }
struct Seen { t: str }
struct Two<T> { h: Holds<T>, m: u32 }
enum Way<T> { One(move fn(T)), None }
trait Does<T> { fn does(self, s: T) }
impl<T> Does<T> for Holds<T> { fn does(self, s: T) { (self.c)(s) } }
impl<T> Holds<T> { fn go(self, s: T) { (self.c)(s) } }
fn beside(n: u32) needs Out { provide Alloc = Arena(1.kib); let q = "qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq {n}"; Out.println(q) }
"""
WHAT = {
    "itself": ("move fn(T)", "move c", "X(Y)"),
    "in a struct": ("Holds<T>", "Holds { move c, n: 1 }", "(X.c)(Y)"),
    "in a struct, by its method": ("Holds<T>", "Holds { move c, n: 1 }", "X.go(Y)"),
    "in a struct in a struct": ("Two<T>", "Two { h: Holds { move c, n: 1 }, m: 1 }", "(X.h.c)(Y)"),
    "in a pair": ("(move fn(T), u32)", "(move c, 1)", "(X.0)(Y)"),
    "in a variant": ("Way<T>", "Way.One(move c)", "match X { Way.One(c) => c(Y), Way.None => { } }"),
    "in an option": ("(move fn(T))?", "Some(move c)", "if X is Some(c) { c(Y) }"),
    "in an array": ("[move fn(T); 1]", "[move c]", "for c in X { c(Y) }"),
    "in a list": ("Vec<move fn(T)>", "{ var l = Vec<move fn(T)>.new(); l.push(move c); l }", "(X[0])(Y)"),
}
USE = "{ provide Alloc = Arena(1.kib); CALL }"
OUT = {
    "given back": ("fn way<T>(move c: move fn(T)) -> WHAT needs Alloc { MADE }", "let g = way(CLOSURE); let s = TEXT; if true USE"),
    "given back by a method": ("struct Me { n: u32 }\nimpl Me { fn way<T>(self, move c: move fn(T)) -> WHAT needs Alloc { MADE } }", "let g = Me { n: 1 }.way(CLOSURE); let s = TEXT; if true USE"),
    "given back by two": ("fn inner<T>(move c: move fn(T)) -> WHAT needs Alloc { MADE }\nfn way<T>(move c: move fn(T)) -> WHAT needs Alloc { inner(move c) }", "let g = way(CLOSURE); let s = TEXT; if true USE"),
    "or an error": ("enum Bad { No }\nfn way<T>(move c: move fn(T), w: bool) -> WHAT needs Alloc fails Bad { if w { fail Bad.No }; MADE }", "let g = way(CLOSURE, false) else { return }; let s = TEXT; if true USE"),
    "put into a `mut`": ("fn way<T>(mut l: Vec<WHAT>, move c: move fn(T)) needs Alloc { l.push(MADE) }", "var l = Vec<WHATS>.new(); way(mut l, CLOSURE); let s = TEXT; if true USEL"),
    "put into `mut self`": ("struct Me<T> { l: Vec<WHAT> }\nimpl<T> Me<T> { fn way(mut self, move c: move fn(T)) needs Alloc { self.l.push(MADE) } }", "var m = Me<str> { l: Vec<WHATS>.new() }; m.way(CLOSURE); let s = TEXT; if true USEM"),
    "to a callback": ("fn way<T: Copy>(move c: move fn(T), s: T, by: fn(WHAT, T)) needs Alloc { by(LEND, s) }", "way(CLOSURE, TEXT, |g, s| USE)"),
    "to a method of a trait": ("trait By<T> { fn by(self, g: WHAT, s: T) }\nstruct Me { n: u32 }\nimpl By<str> for Me { fn by(self, g: WHATS, s: str) USE }\nfn way<T: Copy, B: By<T>>(b: B, move c: move fn(T), s: T) needs Alloc { b.by(LEND, s) }", "way(Me { n: 1 }, CLOSURE, TEXT)"),
    "to an object": ("trait By<T> { fn by(self, g: WHAT, s: T) }\nstruct Me { n: u32 }\nimpl By<str> for Me { fn by(self, g: WHATS, s: str) USE }\nfn way<T: Copy>(b: any By<T>, move c: move fn(T), s: T) needs Alloc { b.by(LEND, s) }", "way(Me { n: 1 }, CLOSURE, TEXT)"),
    "to a method of the value": ("trait Go { fn go_on(self, g: WHATSELF) }\nimpl Go for str { fn go_on(self, g: WHATS) { let s = self; USE } }\nfn way<T: Copy + Go>(move c: move fn(T), s: T) needs Alloc { s.go_on(LEND) }", "way(CLOSURE, TEXT)"),
    "to a service": ("service By<T> { fn by(g: WHAT, s: T) }\nstruct Me { n: u32 }\nimpl By<str> for Me { fn by(self, g: WHATS, s: str) USE }\nfn way<T: Copy>(move c: move fn(T), s: T) needs By<T>, Alloc { By.by(LEND, s) }", "provide By<str> = Me { n: 1 }; way(CLOSURE, TEXT)"),
    "as an object": ("fn way<T>(move c: move fn(T)) -> any Does<T> needs Alloc { Holds { move c, n: 1 } }", "let g = way(CLOSURE); let s = TEXT; if true { provide Alloc = Arena(1.kib); g.does(LENT) }"),
    "as an open type": ("fn way<T: Copy, F: move fn(T)>(move c: F, x: T) -> F { c(x); move c }", "let g = way(CLOSURE, TEXT); let s = TEXT; if true USE"),
    "as an open type in a struct": ("struct Of<F> { f: F }\nfn way<T: Copy, F: move fn(T)>(move c: F, x: T) -> Of<F> { c(x); Of { f: move c } }", "let of = way(CLOSURE, TEXT); let s = TEXT; if true { provide Alloc = Arena(1.kib); (of.f)(LENT) }"),
    "to nobody": ("fn way<T: Copy>(move c: move fn(T), s: T) needs Alloc { let g = MADE; CALLT }", "way(CLOSURE, TEXT)"),
    "to a closure": ("fn way<T: Copy>(move c: move fn(T), s: T) needs Alloc { let by = |g: WHAT| { CALLT }; by(LEND) }", "way(CLOSURE, TEXT)"),
    "to a closure that makes one": ("trait Dup { fn dup(self) -> Self needs Alloc }\nimpl Dup for str { fn dup(self) -> str needs Alloc { \"{self}!\" } }\nfn way<T: Copy + Dup>(move c: move fn(T), s: T) needs Alloc { provide Alloc = Arena(1.kib); let by = |g: WHAT| { CALLD }; by(LEND) }", "way(CLOSURE, TEXT)"),
    "to a function that makes one": ("trait Dup { fn dup(self) -> Self needs Alloc }\nimpl Dup for str { fn dup(self) -> str needs Alloc { \"{self}!\" } }\nfn by<T: Copy + Dup>(g: WHAT, s: T) needs Alloc { CALLD }\nfn way<T: Copy + Dup>(move c: move fn(T), s: T) needs Alloc { provide Alloc = Arena(1.kib); by(LEND, s) }", "way(CLOSURE, TEXT)"),
    "to a callback that makes one": ("trait Dup { fn dup(self) -> Self needs Alloc }\nimpl Dup for str { fn dup(self) -> str needs Alloc { \"{self}!\" } }\nfn lend<T: Copy>(move c: move fn(T), s: T, by: fn(WHAT, T)) needs Alloc { by(LEND, s) }\nfn way<T: Copy + Dup>(move c: move fn(T), s: T) needs Alloc { provide Alloc = Arena(1.kib); lend(move c, s, |g, s| { CALLD }) }", "way(CLOSURE, TEXT)"),
}
SAFE = ("to nobody", "to a closure")
KEEPS = {
    "a cell": ("let h: Ref<str> = Ref.new(\"start\")", "move |k: str| h.set(k)", "h.get()", True),
    "a cell of a pair": ("let h: Ref<(str, u32)> = Ref.new((\"start\", 1))", "move |k: str| h.set((k, 2))", "h.get().0", True),
    "a cell of a struct": ("let h: Ref<Seen> = Ref.new(Seen { t: \"start\" })", "move |k: str| h.set(Seen { t: k })", "h.get().t", True),
    "nothing": ("let h: Ref<usize> = Ref.new(0)", "move |k: str| h.set(k.len)", "h.get()", False),
    "what it was asked": ("let h: Ref<bool> = Ref.new(false)", "move |k: str| h.set(k.len > 9)", "h.get()", False),
}


def every():
    for what, out, keeps in itertools.product(WHAT, OUT, KEEPS):
        if out == "as an object" and what != "in a struct":
            continue
        if out.startswith("as an open type") and what != "itself":
            continue
        yield what, out, keeps


def program(case):
    what, out, keeps = case
    ty, made, call = WHAT[what]
    helper, use = OUT[out]
    begin, closure, seen, _ = KEEPS[keeps]
    called = lambda on, lent: call.replace("X", on).replace("Y", lent)
    body = lambda on: USE.replace("CALL", called(on, '"{s}!"'))

    def fill(x):
        x = x.replace("-> WHAT ", "-> (WHAT) ") if what == "itself" else x
        x = x.replace("USEL", body("l[0]")).replace("USEM", body("m.l[0]")).replace("USE", body("g"))
        x = x.replace("CALLT", called("g", "s")).replace("CALLD", called("g", "s.dup()")).replace("LENT", '"{s}!"')
        x = x.replace("WHATSELF", re.sub(r"\bT\b", "Self", ty)).replace("WHATS", re.sub(r"\bT\b", "str", ty)).replace("WHAT", ty)
        return x.replace("LEND", "c" if what == "itself" else made).replace("MADE", made).replace("CLOSURE", closure).replace("TEXT", '"abc and more"')
    return HEAD + fill(helper) + f'\nfn work(n: u32) needs Alloc, Out {{\n    {begin}\n    {fill(use)}\n    beside(n)\n    Out.println("|{{{seen}}}|")\n}}\nfn main() needs Out {{ provide Alloc = Heap {{}}; work(3) }}\n'


def is_wrong(case):
    return KEEPS[case[2]][3] and case[1] not in SAFE


def is_right(case):
    return not KEEPS[case[2]][3] and "makes one" not in case[1] or case[1] in SAFE


def one(job):
    i, case = job
    path = KEEP / f"{i}.dream"
    path.write_text(program(case))
    got = subprocess.run([DREAM, "run", "--interp", "--no-cache", str(path)], capture_output=True, stdin=subprocess.DEVNULL, env={**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short", "DREAM_CLOSES": "always"})
    said = (got.stdout + got.stderr).decode(errors="replace")
    codes = re.findall(r"\.dream:\d+:\d+: error (E\d+): (.*)", said)
    if codes:
        what = "refused" if all(c[0].startswith("E05") for c in codes) else "no program"
    else:
        what = "right" if re.search(r"\|(abc and more!?|12|13|true)\|", said) else "WRONG"
    if what != "no program":
        path.unlink()
    return i, case, what, " ".join(next((c for c in codes if not c[0].startswith("E05")), codes[0])) if codes else re.sub(r"\s+", " ", said)[-90:]


def main():
    all_ = list(enumerate(every()))
    random.Random(1).shuffle(all_)
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    if len(sys.argv) > 2 and sys.argv[1] == "show":
        print(program(dict(all_)[int(sys.argv[2])]))
        return
    KEEP.mkdir(parents=True, exist_ok=True)
    about = os.environ.get("ABOUT") or ""
    with cf.ThreadPoolExecutor(int(os.environ.get("JOBS") or 6)) as pool:
        found = list(pool.map(one, [x for x in all_ if about in ", ".join(x[1])][part::of]))
    print(dict(collections.Counter(("wrong " if is_wrong(x[1]) else "right " if is_right(x[1]) else "open ") + x[2] for x in found)))
    faults = [x for x in found if x[2] == "WRONG" or is_wrong(x[1]) and x[2] == "right"]
    for name, those in (("ACCEPTED OR WRONG", faults), ("right refused", [x for x in found if is_right(x[1]) and x[2] == "refused"]), ("no program", [x for x in found if x[2] == "no program"])):
        print(name, len(those), dict(collections.Counter(x[1][0] for x in those)), dict(collections.Counter(x[1][2] for x in those)))
        for what, n in collections.Counter(x[1][1] for x in those).most_common(int(os.environ.get("SHOW") or 20)):
            print("   ", n, what, [x[0] for x in those if x[1][1] == what][:3], next(x[3] for x in those if x[1][1] == what)[:170])
    sys.exit(bool(faults))


if __name__ == "__main__":
    main()
