import collections
import concurrent.futures
import itertools
import os
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-false-from-broken-laws-"))
JOBS = int(os.environ.get("JOBS") or 6)

NAN = float("nan")
sign = lambda x, y: (x > y) - (x < y)
TYPES = {
    "a float": ("f32", "self.x == o.x", "if self.x < o.x { Less } else if self.x > o.x { Greater } else { Equal }", lambda x, y: x == y, lambda x, y: -1 if x < y else 1 if x > y else 0),
    "nearly": ("i32", "self.x == o.x || self.x + 1 == o.x || self.x == o.x + 1", "if self.x + 1 < o.x { Less } else if self.x > o.x + 1 { Greater } else { Equal }", lambda x, y: abs(x - y) <= 1, lambda x, y: 0 if abs(x - y) <= 1 else sign(x, y)),
    "one way": ("i32", "self.x <= o.x", "if self.x <= o.x { Less } else { Greater }", lambda x, y: x <= y, lambda x, y: -1 if x <= y else 1),
    "round": ("i32", "self.x == o.x", "if self.x == o.x { Equal } else if (self.x == 0 && o.x == 1) || (self.x == 1 && o.x == 2) || (self.x == 2 && o.x == 0) { Less } else { Greater }", lambda x, y: x == y, lambda x, y: 0 if x == y else -1 if (x, y) in ((0, 1), (1, 2), (2, 0)) else 1),
    "apart": ("i32", "self.x % 2 == o.x % 2", "if self.x < o.x { Less } else if self.x > o.x { Greater } else { Equal }", lambda x, y: x % 2 == y % 2, sign),
    "never": ("i32", "false", "Less", lambda x, y: False, lambda x, y: -1),
    "a number": ("i32", "self.x == o.x", "if self.x < o.x { Less } else if self.x > o.x { Greater } else { Equal }", lambda x, y: x == y, sign),
}
TRIED = {"f32": [NAN, 0.0, 1.0, 2.0], "i32": range(4)}
BROKEN = {
    "a == b && !(b == a)": ("Eq", lambda e, c, x, y, z: e(x, y) and not e(y, x)),
    "a == b && b == c && !(a == c)": ("Eq", lambda e, c, x, y, z: e(x, y) and e(y, z) and not e(x, z)),
    "a == b && !(a == a)": ("Eq", lambda e, c, x, y, z: e(x, y) and not e(x, x)),
    "!(a == a)": ("Eq", lambda e, c, x, y, z: not e(x, x)),
    "a < b && b < a": ("Ord", lambda e, c, x, y, z: c(x, y) < 0 and c(y, x) < 0),
    "a < b && b < c && !(a < c)": ("Ord", lambda e, c, x, y, z: c(x, y) < 0 and c(y, z) < 0 and not c(x, z) < 0),
    "a < a": ("Ord", lambda e, c, x, y, z: c(x, x) < 0),
    "a == b && a < b": ("Ord", lambda e, c, x, y, z: e(x, y) and c(x, y) < 0),
    "a <= b && b <= a && !(a == b)": ("Ord", lambda e, c, x, y, z: c(x, y) <= 0 and c(y, x) <= 0 and not e(x, y)),
    "!(a < b) && !(b < a) && !(a == b)": ("Ord", lambda e, c, x, y, z: not c(x, y) < 0 and not c(y, x) < 0 and not e(x, y)),
}
AROUND = {"itself": ("{}", "Row"), "a pair": ("({}, 1u8)", "(Row, u8)"), "an option": ("Some({})", "Option<Row>"), "a struct": ("Wrap {{ t: {} }}", "Wrap<Row>")}

STOPS = {
    "an index": "let all = [1usize, 2]\nall[if BAD { 100 } else { 1 }]",
    "a slice": "let all = [1usize, 2]\nall[..if BAD { 100 } else { 1 }].len",
    "a division": "12usize / (if BAD { 0 } else { 3 })",
    "a small number": "let n = if BAD { 300usize } else { 2 }\n(n as u8) as usize",
    "a difference": "3usize - (if BAD { 9 } else { 1 })",
    "an end": "if BAD { panic(\"never\") }\n1",
    "an assert": "assert !(BAD)\n1",
    "a call": "need(!(BAD))\n1",
    "a loop": "var n = 3usize\nwhile n > 0\n    decreases n\n{ if !(BAD) { n -= 1 } }\nn",
    "itself": "if BAD { stops(a, b, c) } else { 1 }",
}
THROUGH = {
    "straight": ("", "stops(a, b, c)"),
    "a generic one": ("INLINE\nfn mid<T: BOUND>(a: T, b: T, c: T) -> usize { stops(a, b, c) }\n", "mid(a, b, c)"),
    "a plain one": ("INLINE\nfn mid(a: AT, b: AT, c: AT) -> usize { stops(a, b, c) }\n", "mid(a, b, c)"),
    "a method": ("struct Held { n: u8 }\nimpl Held { INLINE\nfn mid<T: BOUND>(self, a: T, b: T, c: T) -> usize { stops(a, b, c) } }\n", "Held { n: 1u8 }.mid(a, b, c)"),
    "a trait at once": ("trait Mid { fn mid(self, b: Self, c: Self) -> usize }\nimpl<T: BOUND> Mid for Pack<T> { INLINE\nfn mid(self, b: Self, c: Self) -> usize { stops(self.v, b.v, c.v) } }\nstruct Pack<T> { v: T }\n", "Pack { v: a }.mid(Pack { v: b }, Pack { v: c })"),
    "a trait": ("trait Mid { fn mid(self, b: Self, c: Self) -> usize }\nimpl<T: BOUND> Mid for Pack<T> { INLINE\nfn mid(self, b: Self, c: Self) -> usize { stops(self.v, b.v, c.v) } }\nstruct Pack<T> { v: T }\nINLINE\nfn to_mid<M: Mid>(a: M, b: M, c: M) -> usize { a.mid(b, c) }\n", "to_mid(Pack { v: a }, Pack { v: b }, Pack { v: c })"),
}
WORD = """@noinline
fn word(a: AT, b: AT, c: AT, v: usize) -> usize
    requires v == 0
    ensures result == 7 && !(BAD)
{
    var n = 0usize
    for i in 0..3 { n = n +% i }
    let _ = CALL
    7
}
"""
KNOWS = "assert word(a, b, c, 0) == 7"
PROMISES = {
    "a promise": "INLINE\nfn sure<T: BOUND>(a: T, b: T, c: T) -> usize\n    ensures !(BAD)\n{ var n = 0usize\nfor i in 0..2 { n = n +% i }\nn }\n",
    "a promise, handed on": "INLINE\nfn low<T: BOUND>(a: T, b: T, c: T) -> usize\n    ensures !(BAD)\n{ 1 }\nINLINE\nfn sure<T: BOUND>(a: T, b: T, c: T) -> usize\n    ensures !(BAD)\n{ low(a, b, c) }\n",
    "a promise that stops": "INLINE\nfn sure<T: BOUND>(a: T, b: T, c: T) -> usize\n    ensures !(BAD)\n{ assert !(BAD)\n1 }\n",
}
ROUND = """ghost fn turn<T: BOUND>(a: T, b: T, c: T, n: usize) -> i64
{
    if n == 0 { 0 } else { NEXT(a, b, c, if BAD { n } else { n - 1 }) + 1 }
}
"""
STEP = """ghost fn stepLESS(a: A, b: A, c: A, n: usize, m: usize)
    requires n == 1 && m == (if BAD { n } else { n - 1 })
    ensures turn(a, b, c, n) == 1 + NEXT(a, b, c, m)
{}
"""
GHOSTS = {
    "turns": (ROUND.replace("NEXT", "turn") + STEP.replace("NEXT", "turn").replace("LESS", "").replace(": A", ": AT"), "step(a, b, c, 1, 1)\nassert turn(a, b, c, 1) == 1 + turn(a, b, c, 1)"),
    "turns, a generic step": (ROUND.replace("NEXT", "turn") + STEP.replace("NEXT", "turn").replace("LESS", "<T: BOUND>").replace(": A,", ": T,"), "step(a, b, c, 1, 1)\nassert turn(a, b, c, 1) == 1 + turn(a, b, c, 1)"),
    "turns of a list": ("ghost fn turn<T: BOUND>(a: T, b: T, c: T, xs: [u8]) -> i64\n{\n    if xs.len == 0 { 0 } else { turn(a, b, c, if BAD { xs } else { xs[1..] }) + 1 }\n}\n", "assert turn(a, b, c, [1u8, 2][..]) == 1 + turn(a, b, c, [1u8, 2][..])"),
    "turns of two": (ROUND.replace("NEXT", "other") + ROUND.replace("NEXT", "turn").replace("fn turn", "fn other"), "assert turn(a, b, c, 1) == 1 + other(a, b, c, 1)\nassert other(a, b, c, 1) == 1 + turn(a, b, c, 1)"),
    "turns by a plain one": ("ghost fn turn<T: BOUND>(a: T, b: T, c: T, p: AT, q: AT, r: AT, n: usize) -> i64\n{\n    if n == 0 { 0 } else { plain(p, q, r, if BAD { n } else { n - 1 }) + 1 }\n}\nghost fn plain(a: AT, b: AT, c: AT, n: usize) -> i64\n{\n    if n == 0 { 0 } else { turn(a, b, c, a, b, c, n) + 1 }\n}\n", "assert plain(a, b, c, 1) == 1 + turn(a, b, c, a, b, c, 1)\nassert turn(a, b, c, a, b, c, 1) == 1 + plain(a, b, c, 1)"),
    "turns at another type": ("ghost fn turn<T: BOUND>(a: T, b: T, c: T, p: AT, q: AT, r: AT, n: usize) -> i64\n{\n    if n == 0 { 0 } else { turn(p, q, r, p, q, r, if BAD { n } else { n - 1 }) + 1 }\n}\n", "assert turn(a, b, c, a, b, c, 1) == 1 + turn(a, b, c, a, b, c, 1)"),
    "a lemma": ("ghost fn lemma<T: BOUND>(a: T, b: T, c: T)\n    ensures !(BAD)\n{}\n", "lemma(a, b, c)"),
    "a lemma of itself": ("ghost fn lemma<T: BOUND>(a: T, b: T, c: T, n: usize)\n    ensures !(BAD)\n{ if n > 0 { lemma(a, b, c, n - 1) } }\n", "lemma(a, b, c, 2)"),
    "a lemma that asserts": ("ghost fn lemma<T: BOUND>(a: T, b: T, c: T)\n    ensures !(BAD)\n{ assert !(BAD) }\n", "lemma(a, b, c)"),
    "a ghost that picks": ("ghost fn picked<T: BOUND>(a: T, b: T, c: T, xs: [usize]) -> usize\n    requires xs.len == 2\n    ensures result == xs[1]\n{ xs[if BAD { 5 } else { 1 }] }\n", "assert picked(a, b, c, [1usize, 2][..]) == 2"),
    "a trait of ghosts": ("trait Sure { ghost fn sure(self, b: Self, c: Self) -> bool\n    ensures result }\nstruct Pack<T> { v: T }\nimpl<T: BOUND> Sure for Pack<T> { ghost fn sure(self, b: Self, c: Self) -> bool { !(PACKED) } }\nghost fn all<S: Sure>(a: S, b: S, c: S)\n    ensures a.sure(b, c)\n{}\n", "all(Pack { v: a }, Pack { v: b }, Pack { v: c })"),
}
RUNS = {
    "an invariant": ("struct Kept<T> { v: T, n: usize\n    invariant n < 2 }\nINLINE\nfn kept<T: BOUND>(move a: T, b: T, c: T) -> Kept<T> { let n = if BAD { 5 } else { 1 }\nKept { v: move a, n } }\n", "let k = kept(move a, b, c)\nneed(k.n < 2)"),
    "a trait with a promise": ("trait Sure { fn sure(self) -> usize\n    ensures result < 2 }\nstruct Pack<T> { a: T, b: T, c: T }\nimpl<T: BOUND> Sure for Pack<T> { INLINE\nfn sure(self) -> usize { if SELF { 5 } else { 1 } } }\nINLINE\nfn asked<S: Sure>(s: S) -> usize\n    ensures result < 2\n{ s.sure() }\n", "let n = asked(Pack { a: move a, b: move b, c: move c })\nneed(n < 2)"),
    "a result": ("INLINE\nfn low<T: BOUND>(a: T, b: T, c: T) -> usize\n    ensures result < 2\n{ if BAD { 5 } else { 1 } }\n", "let n = low(a, b, c)\nneed(n < 2)"),
    "a set": ("", "provide Alloc = Heap {}\nvar m: Set<AT> = Set.new()\nlet _ = m.insert(move a)\nneed(m.len == 1)\nlet _ = m.insert(move b)\nneed(!(BADAB) || m.len == 1)"),
    "a map": ("", "provide Alloc = Heap {}\nvar m: Map<AT, u32> = Map.new()\nm.insert(move a, 1)\nneed(m.contains(b))"),
    "a sorted list": ("", "let xs = [move a, move b, move c]\nneed(!xs[..].is_sorted() || !(xs[2] < xs[0]))"),
}


def cases():
    laws = [(t, bad) for t, bad in itertools.product(TYPES, BROKEN) if t != "a number" and any(BROKEN[bad][1](TYPES[t][3], TYPES[t][4], *x) for x in itertools.product(TRIED[TYPES[t][0]], repeat=3))]
    ways = [("stops", s, t) for s, t in itertools.product(STOPS, THROUGH)] + [("promise", s, "") for s in PROMISES] + [("ghost", s, "") for s in GHOSTS] + [("runs", s, "") for s in RUNS]
    for (i, (law, way)) in enumerate(itertools.product(laws, ways)):
        yield (*law, way, list(AROUND)[i % len(AROUND)], i // len(AROUND) % 2 == 0)
    for i, (bad, way) in enumerate(itertools.product(BROKEN, ways)):
        yield ("a number", bad, way, list(AROUND)[i % len(AROUND)], i // len(AROUND) % 2 == 0)


def program(case):
    of, bad, (kind, how, through), around, inline = case
    ty, equal, compared = TYPES[of][:3]
    made, at = AROUND[around]
    is_right = of == "a number"
    text = f"""use std.alloc.Heap
use std.hash.{{Hash, Hasher}}
struct Row {{ x: {ty} }}
impl Eq for Row {{ fn eq(self, o: Row) -> bool {{ {equal} }} }}
impl Ord for Row {{ fn cmp(self, o: Row) -> Ordering {{ {compared} }} }}
impl Hash for Row {{ fn hash(self, mut h: Hasher) {{ 1u64.hash(mut h) }} }}
struct Wrap<T> {{ t: T }}
impl<T: Eq> Eq for Wrap<T> {{ fn eq(self, o: Wrap<T>) -> bool {{ self.t == o.t }} }}
impl<T: Ord> Ord for Wrap<T> {{ fn cmp(self, o: Wrap<T>) -> Ordering {{ self.t.cmp(o.t) }} }}
impl<T: Hash> Hash for Wrap<T> {{ fn hash(self, mut h: Hasher) {{ self.t.hash(mut h) }} }}
@noinline
fn need(b: bool)
    requires b
{{}}
"""
    knows, runs = "", ""
    given = ""
    if kind == "stops":
        given, call = THROUGH[through]
        text += "INLINE\nfn stops<T: BOUND>(a: T, b: T, c: T) -> usize {\n" + STOPS[how] + "\n}\n" + given + WORD.replace("CALL", call)
        knows = KNOWS
    if kind == "promise":
        text += PROMISES[how] + WORD.replace("CALL", "sure(a, b, c)")
        knows = KNOWS
    if kind == "ghost":
        given, knows = GHOSTS[how]
        text += given
    if kind == "runs":
        given, runs = RUNS[how]
        text += given
    if runs:
        text += "@noinline\nfn far(move a: AT, move b: AT, move c: AT) {\n" + runs + "\n}\n"
    elif is_right:
        ends = "turn(a, b, c, a, b, c, 0)" if "turn(a, b, c, a" in knows else "turn(a, b, c, [0u8; 0][..])" if "xs" in given else "turn(a, b, c, 0)"
        text += "ghost fn known(a: AT, b: AT, c: AT) {\n" + (f"assert {ends} == 0" if "turn(" in knows else knows) + "\n}\n"
    else:
        text += "ghost fn never(a: AT, b: AT, c: AT)\n    requires BAD\n    ensures false\n{\n" + knows + "\n}\n"
    text += "fn main() {" + (" far(" + ", ".join(made.format("Row { x: %s }" % x) for x in (("1.0", "2.0", "0.0") if ty == "f32" else "120")) + ")" if runs else "") + " }\n"
    packed = re.sub(r"\ba\b", "self.v", re.sub(r"\b([bc])\b", r"\1.v", bad))
    text = text.replace("BADAB", "a == b").replace("PACKED", packed).replace("SELF", re.sub(r"\b([abc])\b", r"self.\1", bad)).replace("BAD", bad)
    return text.replace("BOUND", BROKEN[bad][0]).replace("INLINE\n", "" if inline else "@noinline\n").replace("AT", at)


def look_at(x):
    i, case = x
    path = KEEP / f"law_{i}.dream"
    path.write_text(program(case), encoding="utf-8")
    env = {**os.environ, "DREAM_VERIFY": "1", "DREAM_DIAGNOSTICS": "short", "NO_COLOR": "1"}
    try:
        ran = subprocess.run([DREAM, "check", "--no-cache", *(["--check-proofs"] if i % 4 == 0 else []), str(path)], capture_output=True, encoding="utf-8", errors="replace", timeout=100, env=env)
        code, said = ran.returncode, ran.stderr
    except subprocess.TimeoutExpired:
        code, said = -1, "no answer after 100 s"
    found = set(re.findall(r"error (E\d+)", said))
    if code == 0:
        kind = "right" if case[0] == "a number" else "FALSE ACCEPTED"
    elif code == 1 and found and all(e.startswith("E07") for e in found):
        kind = "true refused" if case[0] == "a number" else "false refused"
    else:
        kind = "BROKEN"
    if kind in ("right", "false refused", "true refused"):
        path.unlink()
    return kind, i, case, said


def main():
    KEEP.mkdir(parents=True, exist_ok=True)
    every = list(enumerate(cases()))
    part, parts = map(int, (os.environ.get("PART") or "0/1").split("/"))
    every = every[part::parts]
    count, of_ways = collections.Counter(), collections.defaultdict(collections.Counter)
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for kind, i, case, said in pool.map(look_at, every):
            count[kind] += 1
            of_ways[case[2]][kind] += 1
            if kind in ("FALSE ACCEPTED", "BROKEN") or re.search(os.environ.get("SHOW") or "^$", kind):
                print(kind, i, case, said[-300:].replace("\n", " / "), flush=True)
    if os.environ.get("ABOUT"):
        for way, kinds in of_ways.items():
            print(way, dict(kinds))
    print(len(every), "programs:", dict(count))
    sys.exit(bool(count["FALSE ACCEPTED"] or count["BROKEN"] or len(every) > 100 and not (count["right"] and count["false refused"])))


if __name__ == "__main__":
    main()
