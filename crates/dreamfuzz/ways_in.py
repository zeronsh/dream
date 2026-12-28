import collections
import concurrent.futures
import itertools
import os
import pathlib
import re
import subprocess
import sys
import tempfile

os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-ways-in-"))
JOBS = int(os.environ.get("JOBS") or 6)

HEAD = """use std.refs.Ref
use std.alloc.{Arena, Heap}
struct S<T> { x: T }
struct K<T> { r: Ref<T>, l: Vec<T>, t: T }
struct W { t: str }
enum Bad { No }
trait Holds<T> { fn cell(self) -> Ref<T> from self }
trait Lists<T> { fn list(mut self) -> mut Vec<T> from self }
trait Takes<T> { fn take(mut self from s, s: T) }
trait Same { fn same(self) -> Self from self }
trait Dup { fn dup(self) -> Self from Alloc needs Alloc }
trait Make { fn make() -> Self from Alloc needs Alloc }
trait Gives<T> { fn give(self) -> T from self }
trait Makes<T> { fn made(self) -> T from Alloc needs Alloc }
trait Shows { type O  fn show(self) -> Self.O from self }
trait Builds { type P  fn build(self) -> Self.P from Alloc needs Alloc }
trait Tries<T> { fn attempt(self) -> T from self fails Bad }
impl<T: Copy> Holds<T> for K<T> { fn cell(self) -> Ref<T> { self.r } }
impl<T> Lists<T> for K<T> { fn list(mut self) -> mut Vec<T> { self.l } }
impl<T: Copy> Takes<T> for K<T> { fn take(mut self from s, s: T) { self.t = s } }
impl Same for str { fn same(self) -> str { self } }
impl Dup for str { fn dup(self) -> str needs Alloc { "{self} dup" } }
impl Make for str { fn make() -> str needs Alloc { "abc made {7u32}" } }
impl Gives<str> for W { fn give(self) -> str { self.t } }
impl Makes<str> for W { fn made(self) -> str needs Alloc { "{self.t} made" } }
impl Shows for W { type O = str  fn show(self) -> str { self.t } }
impl Builds for W { type P = str  fn build(self) -> str needs Alloc { "{self.t} built" } }
impl Tries<str> for W { fn attempt(self) -> str fails Bad { if self.t.len == 0 { fail Bad.No }; self.t } }
fn runs(f: fn()) { f() }
fn through<T: Copy>(x: T) -> T from x { x }
fn pick<T: Copy>(x: T, y: T, w: bool) -> T from (x, y) { if w { x } else { y } }
"""

PLACES = {
    "cell": ("Ref<V>", "", "c.set(E)", 'let h = Ref.new("start")', "h", "h.get()"),
    "cell in a struct": ("S<Ref<V>>", "", "c.x.set(E)", 'let h = S { x: Ref.new("start") }', "h", "h.x.get()"),
    "cells in a list": ("[Ref<V>]", "", "c[0].set(E)", 'let h = Ref.new("start")', "[h]", "h.get()"),
    "cell of a struct": ("Ref<S<V>>", "", "c.set(S { x: E })", 'let h = Ref.new(S { x: "start" })', "h", "h.get().x"),
    "cell of an option": ("Ref<V?>", "", "c.set(Some(E))", 'let h: Ref<str?> = Ref.new(Some("start"))', "h", '(h.get() else { "none" })'),
    "cell in a cell": ("Ref<Ref<V>>", "", "c.get().set(E)", 'let h = Ref.new(Ref.new("start"))', "h", "h.get().get()"),
    "cell of a trait": ("C", "Holds<V>", "c.cell().set(E)", "HOLDER", "h", "h.r.get()"),
    "itself": ("mut V", "", "c = E", 'var h = "start"', "mut h", "h"),
    "field": ("mut S<V>", "", "c.x = E", 'var h = S { x: "start" }', "mut h", "h.x"),
    "whole struct": ("mut S<V>", "", "c = S { x: E }", 'var h = S { x: "start" }', "mut h", "h.x"),
    "option": ("mut V?", "", "c = Some(E)", 'var h: str? = Some("start")', "mut h", '(h else { "none" })'),
    "tuple": ("mut (V, u8)", "", "c.0 = E", 'var h = ("start", 1u8)', "mut h", "h.0"),
    "slice": ("mut [V]", "", "c[0] = E", 'var h = ["start"]', "mut h", "h[0]"),
    "array": ("mut [V; 1]", "", "c[0] = E", 'var h = ["start"]', "mut h", "h[0]"),
    "push": ("mut Vec<V>", "", "c.push(E)", "var h: Vec<str> = []", "mut h", "h[h.len - 1]"),
    "element": ("mut Vec<V>", "", "c[0] = E", 'var h: Vec<str> = ["start"]', "mut h", "h[0]"),
    "push in a struct": ("mut S<Vec<V>>", "", "c.x.push(E)", 'var h: S<Vec<str>> = S { x: [] }', "mut h", "h.x[h.x.len - 1]"),
    "insert": ("mut Map<u32, V>", "", "c.insert(1, E)", "var h: Map<u32, str> = Map.new()", "mut h", '(h.get(1) else { "none" })'),
    "list of a trait": ("mut C", "Lists<V>", "c.list().push(E)", "HOLDER", "mut h", "h.l[h.l.len - 1]"),
    "taken by a trait": ("mut C", "Takes<V>", "c.take(E)", "HOLDER", "mut h", "h.t"),
    "self field": ("self mut", "", "self.t = E", "HOLDER", "h", "h.t"),
    "self list": ("self mut", "", "self.l.push(E)", "HOLDER", "h", "h.l[h.l.len - 1]"),
    "self cell": ("self", "", "self.r.set(E)", "HOLDER", "h", "h.r.get()"),
}
HOLDER = 'var h: K<str> = K { r: Ref.new("start"), l: ["start"], t: "start" }'

PARAM, MADE, NEVER = "param", "made", "never"
ORIGINS = {
    "parameter": (PARAM, "s: V", "", "", "s", "X", "s"),
    "element": (PARAM, "s: [V]", "", "", "s[0]", "[X]", "s"),
    "field": (PARAM, "s: S<V>", "", "", "s.x", "S { x: X }", "s"),
    "cell read": (PARAM, "s: Ref<V>", "", "", "s.get()", "CELL", "s"),
    "view": (PARAM, "s: view V", "", "", "s", "X", "s"),
    "option read": (PARAM, "s: V?, o: V", "", "", "(s else { o })", 'Some(X), "none"', "(s, o)"),
    "one of two": (PARAM, "s: V, o: V, w: bool", "", "", "(if w { s } else { o })", 'X, "none", true', "(s, o)"),
    "call": (PARAM, "s: V", "", "", "through(s)", "X", "s"),
    "call of two": (PARAM, "s: V, o: V", "", "", "pick(s, o, true)", 'X, "none"', "(s, o)"),
    "Self from self": (PARAM, "s: V", "Same", "", "s.same()", "X", "s"),
    "T from self": (PARAM, "s: G", "", "Gives<V>", "s.give()", "W { t: X }", "s"),
    "associated from self": (PARAM, "s: G", "", "Shows<O = V>", "s.show()", "W { t: X }", "s"),
    "tried": (PARAM, "s: G, o: V", "", "Tries<V>", "(s.attempt() catch { _ => o })", 'W { t: X }, "none"', "(s, o)"),
    "callback": (PARAM, "s: fn() -> V", "", "", "s()", "|| X", "s"),
    "callback of a value": (PARAM, "s: V, g: fn(V) -> V", "", "", "g(s)", "X, |k| k", "(s, g)"),
    "iterator": (PARAM, "mut s: Iter<V>, o: V", "", "", "(first(mut s) else { o })", "ITER", "(s, o)"),
    "Self from Alloc": (MADE, "s: V", "Dup", "", "s.dup()", "X", "Alloc"),
    "Self of nothing": (MADE, "s: V", "Make", "", "V.make()", "X", "Alloc"),
    "T from Alloc": (MADE, "s: G", "", "Makes<V>", "s.made()", "W { t: X }", "Alloc"),
    "associated from Alloc": (MADE, "s: G", "", "Builds<P = V>", "s.build()", "W { t: X }", "Alloc"),
    "text": (MADE, "s: str", "str", "", '"{s} text"', "X", "Alloc"),
    "function from Alloc": (MADE, "s: V", "Dup", "", "again(s)", "X", "Alloc"),
    "inner provide": (NEVER, "s: V", "Dup", "", "s.dup()", "X", "Alloc"),
    "local": (NEVER, "s: str", "str", "", "own[..]", "X", "s"),
    "local cell": (NEVER, "s: str", "str", "", "own.get()", "X", "s"),
}
BEFORE = {
    "inner provide": "provide Alloc = Arena(1.kib); ",
    "local": 'let own = "{s} own".to_string(); ',
    "local cell": 'let mine = "{s} own".to_string(); let own = Ref.new(mine[..]); ',
}
MORE = {
    "iterator": "fn first<T>(mut it: Iter<T>) -> T? from it { it.next() }\n",
    "function from Alloc": "fn again<T: Copy + Dup>(s: T) -> T from Alloc needs Alloc { s.dup() }\n",
}

WAYS = {
    "here": "DO(E)",
    "named": "let v = E; DO(v)",
    "struct": "let v = S { x: E }; DO(v.x)",
    "tuple": "let v = (1u8, E); DO(v.1)",
    "list": "let v = [E]; DO(v[0])",
    "branch": "let v = if s0 { E } else { E }; DO(v)",
    "match": "let v = match s0 { true => E, false => E }; DO(v)",
    "block": "DO({ let v = E; v })",
    "loop value": "let v = loop { break E }; DO(v)",
    "each of a loop": "for v in [E] { DO(v) }",
    "iterator chain": "for v in [E].iter().map(|k| through(k)) { DO(v) }",
    "later": "let v: V; v = E; DO(v)",
    "changed": "var v = E; v = through(v); DO(v)",
    "closure": "let g = || { DO(E) }; g()",
    "closure run by another": "runs(|| { DO(E) })",
    "closure gives": "let g = || E; DO(g())",
    "function": "low(C, E)",
    "two functions": "mid(C, E)",
    "closure argument": "let into = |k: V| { DO(k) }; into(E)",
}
BY_DESIGN = {"closure argument"}
TOLD = ["right", "both", "other", "none"]
NOT_YET = [
    "Lock: it takes only types that own what they hold",
    "channel and task: what is sent stays until another task takes it; shared_out.py and received.py ask for these",
    "memory of a service: no `from` names a service; texts_of_services.py asks for these",
    "trait object (`any Trait`) as the holder or the origin; dynamic.py makes them, without the wrong caller",
    "generator: what is yielded; iterators.py asks for it",
    "raw memory in trusted code",
]


def names(open_):
    for place, origin, way, told in itertools.product(PLACES, ORIGINS, WAYS, TOLD):
        kind, _, bound, *_ = ORIGINS[origin]
        if open_ and bound == "str":
            continue
        if kind == NEVER and told == "both":
            continue
        if way in ("function", "two functions") and place.startswith("self"):
            continue
        yield place, origin, way, told, open_


def cases():
    return list(names(True)) + list(names(False))


def program(case, ends):
    place, origin, way, told, open_ = case
    ty, holds, store, setup, given, read = PLACES[place]
    kind, params, bound, of, value, arg, link = ORIGINS[origin]
    v = "T" if open_ else "str"
    says = {"right": link, "both": f"({link.strip('()')}, Alloc)" if kind == PARAM else "(s, Alloc)", "other": "Alloc" if kind == PARAM else "s", "none": ""}[told]
    says = says and " from " + says
    generics = [f"T: Copy{' + ' + bound if bound else ''}"] if open_ else []
    more = [f"G: {of}"] if of else []
    if holds:
        more.append(f"C: {holds}")
    fill = lambda t: re.sub(r"\bV\b", v, t)
    before = BEFORE.get(origin, "")
    body = WAYS[way]
    low = ""
    is_mut = ty.startswith("mut ")
    if "C, E" in body:
        head = [f"T: Copy"] if open_ else []
        head += [f"C: {holds}"] if holds else []
        head = f"<{', '.join(head)}>" if head else ""
        c = ("mut c: " if is_mut else "c: ") + ty.removeprefix("mut ")
        low = fill(f"fn low{head}({c} from e, e: V) needs Alloc {{ {store.replace('E', 'e')} }}\n")
        low += fill(f"fn mid{head}({c} from e, e: V) needs Alloc {{ low({'mut ' if is_mut else ''}c, e) }}\n")
        body = body.replace("C, E", ("mut c, " if is_mut else "c, ") + "E")
    body = re.sub(r"DO\((.*?)\)(?=$| \}|;)", lambda m: store.replace("E", m[1]), body) if "DO" in body else body
    body = fill(re.sub(r"\bE\b", lambda _: value, body)).replace("s0", "(1u32 == 1)")
    if place.startswith("self"):
        me = "mut self" if "mut" in ty else "self"
        inner = f"<{', '.join(more)}>" if more else ""
        fn = f"impl{'<' + generics[0] + '>' if open_ else ''} K<{v}> {{ fn t{inner}({me}{says}, {fill(params)}) needs Alloc {{ {before}{body} }} }}\n"
        call = "h.t(ARG)"
        fn = fill(fn)
    else:
        every = generics + more
        every = f"<{', '.join(every)}>" if every else ""
        c = ("mut c: " if is_mut else "c: ") + ty.removeprefix("mut ")
        fn = fill(f"fn t{every}({c}{says}, {params}) needs Alloc {{ {before}{body} }}\n")
        call = f"t({given}, ARG)"
    setup = HOLDER if setup == "HOLDER" else setup
    text = 'let x: str = "abc and more {n}"'
    first = {"CELL": "let r = Ref.new(x); ", "ITER": "let one = [x]; var all = one.iter().map(|k| k); "}.get(arg, "")
    call = first + call.replace("ARG", arg.replace("CELL", "r").replace("ITER", 'mut all, "none"').replace("X", "x"))
    junk = '{ provide Alloc = Arena(1.kib); let q = "qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq {n}"; Out.println(q) }; let z = "zzzzzzzzzzzzzzzzz {n}".to_string()'
    if not ends:
        work = f"{text}; {setup}; {call}"
    elif kind == PARAM:
        work = f'{setup}; {{ let own = "abc and more {{n}}".to_string(); let x = own[..]; {call} }}'
    else:
        work = f"{text}; {setup}; {{ provide Alloc = Arena(1.kib); {call} }}"
    return HEAD + MORE.get(origin, "") + low + fn + f"fn work(n: u32) needs Alloc, Out {{ {work}; {junk}; let seen = {read}; Out.println(\"|{{seen}} {{z}}\") }}\nfn main() needs Out {{ provide Alloc = Heap {{}}; work(3) }}\n"


def run(text, name, how):
    path = KEEP / name
    path.write_text(text)
    got = subprocess.run([DREAM, *how, str(path)], capture_output=True, stdin=subprocess.DEVNULL, env={**os.environ, "NO_COLOR": "1"})
    path.unlink()
    said = (got.stdout + got.stderr).decode(errors="replace")
    codes = re.findall(r"\.dream:\d+:\d+: error (E\d+): (.*)", said)
    if codes:
        is_borrow = all(c[0].startswith("E05") for c in codes)
        return ("refused" if is_borrow else "no program"), " ".join(codes[0]), codes
    if "|abc " in said and "zzzz 3" in said:
        return "right", "", []
    return "wrong", said[-160:], []


def one(job):
    i, case = job
    good = run(program(case, False), f"{i}-good.dream", ["run", "--interp", "--no-cache"])
    bad = run(program(case, True), f"{i}-bad.dream", ["run", "--interp", "--no-cache"]) if good[0] != "no program" else good
    return i, case, good, bad


def main():
    every = cases()
    if len(sys.argv) > 2 and sys.argv[1] == "show":
        print(program(every[int(sys.argv[2])], len(sys.argv) > 3))
        return
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    jobs = [(i, c) for i, c in enumerate(every) if i % of == part]
    KEEP.mkdir(parents=True, exist_ok=True)
    seen, open_ones, broken, refused = collections.Counter(), [], [], []
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for i, case, good, bad in pool.map(one, jobs):
            place, origin, way, told, _ = case
            kind = ORIGINS[origin][0]
            seen["combinations"] += 1
            if good[0] == "no program":
                seen["no program"] += 1
                broken.append((i, case, good[1]))
                continue
            seen["ends too early", bad[0]] += 1
            seen[told if kind != NEVER else "never right", good[0]] += 1
            if bad[0] != "refused":
                open_ones.append((i, case, bad[0], bad[1]))
            if good[0] == "wrong" or kind == NEVER and good[0] != "refused":
                open_ones.append((i, case, good[0], good[1]))
            elif told in ("right", "both") and kind != NEVER and good[0] == "refused" and way not in BY_DESIGN:
                refused.append((i, case, good[1]))
    print(dict(seen))
    print("places", len(PLACES), "origins", len(ORIGINS), "ways", len(WAYS), "said", len(TOLD))
    for line in NOT_YET:
        print("not made here:", line)
    show = int(os.environ.get("SHOW") or 10)
    for title, all_ in (("OPEN", open_ones), ("BROKEN", broken), ("RIGHT BUT REFUSED", refused)):
        print(title, len(all_))
        for at, what in enumerate(("place", "origin", "way", "said", "open type")):
            print("   ", what, collections.Counter(x[1][at] for x in all_).most_common(30))
        if title != "OPEN":
            why = collections.defaultdict(list)
            for x in all_:
                why[re.sub(r"`[^`]*`", "..", x[-1])[:110]].append(x)
            for w, xs in sorted(why.items(), key=lambda x: -len(x[1]))[:show]:
                print("   ", len(xs), w, [(x[0], x[1][:4]) for x in xs[:2]])
        else:
            for x in all_[:show]:
                print("   ", *x)
    sys.exit(bool(open_ones or broken))


if __name__ == "__main__":
    main()
