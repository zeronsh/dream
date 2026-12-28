import collections
import concurrent.futures as cf
import os
import pathlib
import re
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-ways-a-callback-travels-"))
HEAD = """use std.alloc.{Arena, SharedHeap}
use std.cores.Cores
use std.refs.Ref
use std.box.Box
use std.lock.Lock
use std.task.Channel
struct Own { v: str, c: Ref<str> }
struct Seen { t: str, n: u32 }
@noinline fn cut(s: str) -> String needs Alloc { "{s}!" }
@noinline fn look(s: str) -> str { if s.len == 13 { "whole" } else { "none" } }
fn first(s: str) -> str { s }
trait Adds { fn adds(self) }
impl Adds for Own { fn adds(self) { self.c.set("x") } }
fn stores<T: Copy>(x: T) -> (move fn(mut Option<T>, T)) { move |mut l: Option<T>, k: T| { l = Some(k) } }
fn gives<T: Copy>(x: T) -> (move fn(T) -> T) { move |k: T| k }
fn looks<T: Copy>(x: T) -> (move fn(mut Option<T>, T)) { move |mut l: Option<T>, k: T| { l = None } }
macro same(input: Tokens) -> Code { quote { $input } }
"""
LENT = {
    "put into a cell": ("move fn(str)", "move |k: str| c.set(k)", "G(a)", "c.get()", True),
    "put into a cell of a struct": ("move fn(str)", "move |k: str| d.set(Seen { t: k, n: 1 })", "G(a)", "d.get().t", True),
    "put into a `mut`": ("move fn(mut Option<str>, str)", "move |mut l: Option<str>, k: str| { l = Some(k) }", "G(mut m, a)", 'm.or("none")', True),
    "put into a `mut`, as it says": ("move fn(mut l: Option<str> from k, k: str)", "move |mut l: Option<str>, k: str| { l = Some(k) }", "G(mut m, a)", 'm.or("none")', True),
    "given back": ("move fn(str) -> str", "move |k: str| k", "l = G(a)", "l", True),
    "given back, said not to be": ("move fn(str) -> str from ()", "move |k: str| k", "l = G(a)", "l", True),
    "one of two given back": ("move fn(j: str, k: str) -> str from j", "move |j: str, k: str| k", 'l = G("none", a)', "l", True),
    "given back in an option": ("move fn(str) -> Option<str>", "move |k: str| Some(k)", 'l = G(a).or("none")', "l", True),
    "put into the cell beside it": ("move fn(Own)", "move |o: Own| o.c.set(o.v)", "G(Own { v: a, c })", "c.get()", True),
    "a cell into a cell": ("move fn(Ref<str>)", "move |o: Ref<str>| c.set(o.get())", "G(Ref.new(a))", "c.get()", True),
    "put into a `mut`, by an open function": ("move fn(mut Option<str>, str)", 'stores("")', "G(mut m, a)", 'm.or("none")', True),
    "given back, by an open function": ("move fn(str) -> str", 'gives("")', "l = G(a)", "l", True),
    "looked at, by an open function": ("move fn(mut Option<str>, str)", 'looks("")', "G(mut m, a)", 'm.or("none")', False),
    "looked at": ("move fn(str)", "move |k: str| s.set(k.len)", "G(a)", "SIZE", False),
    "looked at, a `mut`": ("move fn(mut Option<str>, str)", "move |mut l: Option<str>, k: str| { if k.len > 99 { l = None } }", "G(mut m, a)", 'm.or("none")', False),
    "not given back": ("move fn(str) -> str from ()", 'move |k: str| if k.len > 99 { "" } else { "none" }', "l = G(a)", "l", False),
}
TOOK = {
    "a view of a text": ("move fn() -> str", "move || v", "G()", True),
    "a view, said not to be one": ("move fn() -> str from ()", "move || v", "G()", True),
    "a view that it looks at": ("move fn() -> usize", "move || look(v).len", '{ let n = G(); if n == 5 { "abc and more!" } else { "late" } }', True),
    "a struct with a view": ("move fn() -> str", "move || w.t", "G()", True),
    "a cell with a view": ("move fn() -> str", "move || r.get()", "G()", True),
    "a text of its own": ("move fn() -> usize", "move || look(o).len", '{ let n = G(); if n == 5 { "abc and more!" } else { "late" } }', None),
    "a callback with a view": ("move fn() -> str", "move || q()", "G()", True),
    "a number": ("move fn() -> usize", "move || u", '{ let n = G(); if n == 13 { "abc and more!" } else { "late" } }', None),
    "a text that lasts": ("move fn() -> str", "move || z", "G()", None),
}
INSIDE = {
    "a channel": ("fn puts<T: Copy>(ch: Channel<OPEN>, x: T) needs shared Alloc, Io { ch.send(CL) else {} }", "let ch: Channel<TYPE> = Channel.new(2); puts(ch, \"\")", "GET(ch.receive_now())"),
    "a new channel": ("fn puts<T: Copy>(x: T) -> Channel<OPEN> needs shared Alloc, Io { let ch: Channel<OPEN> = Channel.new(2); ch.send(CL) else {}; ch }", "let ch = puts(\"\")", "GET(ch.receive_now())"),
    "a list": ("fn puts<T: Copy>(mut l: Vec<OPEN>, x: T) needs Alloc { l.push(CL) }", "var g = Vec<TYPE>.new(); puts(mut g, \"\")", "(g[0])"),
    "a task": ("fn puts<T: Copy>(x: T) -> (OPEN) needs shared Alloc, Io { Io.wait(Io.spawn(|| { let y: OPEN = CL; y })) }", "let g = puts(\"\")", "g"),
    "an object": ("trait Gives<T> { fn gives(self) -> (OPEN) needs Alloc }\nstruct Me { n: u32 }\nimpl<T: Copy> Gives<T> for Me { fn gives(self) -> (OPEN) needs Alloc { CL } }", "let o: any Gives<str> = Me { n: 1 }; let g = o.gives()", "g"),
    "a service": ("service Gives<T> { fn gives() -> (OPEN) needs Alloc }\nstruct Me { n: u32 }\nimpl<T: Copy> Gives<T> for Me { fn gives(self) -> (OPEN) needs Alloc { CL } }", "provide Gives<str> = Me { n: 1 }; let g = Gives<str>.gives()", "g"),
    "an error": ("enum Told<T> { Of(OPEN), Other(T) }\nfn puts<T: Copy>(x: T) -> u32 needs Alloc fails Told<T> { fail Told<T>.Of(CL) }", "var o: Option<TYPE> = None; let _ = puts<str>(\"\") catch { Told.Of(x) => { o = Some(move x); 0 }, Told.Other(_) => 1 }; let g = o else { return }", "g"),
    "a generator": ("fn puts<T: Copy>(x: T) -> Iter<OPEN> { yield CL }", "let g = puts(\"\").next() else { return }", "g"),
    "a box": ("fn puts<T: Copy>(x: T) -> Box<OPEN> needs Alloc { Box.new(CL) }", "let b = puts(\"\")", "(b.contents())"),
    "a map": ("fn puts<T: Copy>(x: T) -> Map<u32, OPEN> needs Alloc { var m: Map<u32, OPEN> = Map.new(); m.insert(1, CL); m }", "var k = puts(\"\"); let g = k.remove(1) else { return }", "g"),
    "a macro": ("fn puts<T: Copy>(x: T) -> (OPEN) needs Alloc { same! { CL } }", "let g = puts(\"\")", "g"),
}
OF_AN_OPEN_TYPE = {
    "put into a `mut`": ("move fn(mut Option<T>, T)", "move |mut l: Option<T>, k: T| { l = Some(k) }", "G(mut m, a)", 'm.or("none")', True),
    "given back": ("move fn(T) -> T", "move |k: T| k", "l = G(a)", "l", True),
    "one of two given back": ("move fn(T, T) -> T", "move |j: T, k: T| k", 'l = G("", a)', "l", True),
    "given back in an option": ("move fn(T) -> Option<T>", "move |k: T| Some(k)", 'l = G(a).or("none")', "l", True),
    "a cell into a `mut`": ("move fn(mut Option<T>, Ref<T>)", "move |mut l: Option<T>, k: Ref<T>| { l = Some(k.get()) }", "G(mut m, Ref.new(a))", 'm.or("none")', True),
    "looked at": ("move fn(mut Option<T>, T)", "move |mut l: Option<T>, k: T| { l = None }", "G(mut m, a)", 'm.or("none")', False),
}
CORES = {
    "a cell of its own thread": ("move fn()", "move || e.set(e.get() + 1)", True),
    "a struct with a cell": ("move fn()", "move || o.c.set(\"x\")", True),
    "a callback with a cell": ("move fn()", "move || q()", True),
    "an object with a cell": ("move fn()", "move || y.adds()", True),
    "a number": ("move fn()", "move || { let _ = u + 1 }", False),
}
WAYS = {
    "itself": ("", "let g: TYPE = CL", None, "g"),
    "a `var`": ("", "var g: Option<TYPE> = None", "g = Some(CL)", "GONE(g)"),
    "a list": ("", "var g = Vec<TYPE>.new()", "g.push(CL)", "(g[0])"),
    "a list of pairs": ("", "var g = Vec<(u32, TYPE)>.new()", "g.push((1, CL))", "(g[0].1)"),
    "a map": ("", "var g: Map<u32, TYPE> = Map.new()", "g.insert(1, CL)", "GONE(g.remove(1))"),
    "a channel": ("", "let ch: Channel<TYPE> = Channel.new(2)", "ch.send(CL) else { return }", "GET(ch.receive_now())"),
    "a channel of structs": ("struct Has { f: TYPE, n: u32 }", "let ch: Channel<Has> = Channel.new(2)", "ch.send(Has { f: CL, n: 1 }) else { return }", "GET(ch.receive_now()).f"),
    "a channel handed on": ("fn puts(ch: Channel<TYPE>, move f: TYPE) needs shared Alloc, Io { ch.send(move f) else {} }", "let ch: Channel<TYPE> = Channel.new(2)", "puts(ch, CL)", "GET(ch.receive_now())"),
    "a channel handed on by an open function": ("fn puts<F>(ch: Channel<F>, move f: F) needs shared Alloc, Io { ch.send(move f) else {} }", "let ch: Channel<TYPE> = Channel.new(2)", "puts(ch, CL)", "GET(ch.receive_now())"),
    "a lock": ("", "let k: Lock<Option<TYPE>> = Lock.new(None)", "k.change(|mut x| { x = Some(CL) })", "GET(k.end())"),
    "a lock of a list": ("", "let k: Lock<Vec<TYPE>> = Lock.new([])", "k.change(|mut x| { x.push(CL) })", "GET(k.end().pop())"),
    "a box": ("", "var g: Option<Box<TYPE>> = None", "g = Some(Box.new(CL))", "(BOXED(g))"),
    "a result of a task": ("", "let g: TYPE = Io.wait(Io.spawn(|| CL))", None, "g"),
    "a result of a task, later": ("", "var g: Option<TYPE> = None", "g = Some(Io.wait(Io.spawn(|| CL)))", "GONE(g)"),
    "a result of one of two tasks": ("", "var g: Option<TYPE> = None", "{ let (x, _) = Io.both(|| { let y: TYPE = CL; y }, || 3); g = Some(move x) }", "GONE(g)"),
    "of what a scope waits for": ("", "var g: Option<TYPE> = None", "{ g = Some(Io.scope(|mut ts| { let y: TYPE = CL; y })) }", "GONE(g)"),
    "of an object": ("trait Gives { fn gives(move self) -> (TYPE) }\nstruct Me { f: TYPE }\nimpl Gives for Me { fn gives(move self) -> (TYPE) { move self.f } }", "var g: Option<TYPE> = None", "{ g = Some((Me { f: CL }).gives()) }", "GONE(g)"),
    "in an object": ("trait Calls { fn calls(self, by: fn(TYPE)) }\nstruct Me { f: TYPE }\nimpl Calls for Me { fn calls(self, by: fn(TYPE)) { by(self.f) } }", "var g: Vec<any Calls> = []", "g.push(Me { f: CL })", "BY(g[0].calls)"),
    "in an object that owns": ("trait Calls: Owned { fn calls(self, by: fn(TYPE)) }\nstruct Me { f: TYPE }\nimpl Calls for Me { fn calls(self, by: fn(TYPE)) { by(self.f) } }", "var g: Vec<any Calls> = []", "g.push(Me { f: CL })", "BY(g[0].calls)"),
    "in a service": ("service Calls { fn calls(by: fn(TYPE)) }\nstruct Me { f: TYPE }\nimpl Calls for Me { fn calls(self, by: fn(TYPE)) { by(self.f) } }", "provide Calls = Me { f: CL }", None, "BY(Calls.calls)"),
    "kept by a service": ("service Calls { fn puts(move f: TYPE) needs shared Alloc, Io\n fn calls(by: fn(TYPE)) needs Io }\nstruct Me { ch: Channel<TYPE> }\nimpl Calls for Me { fn puts(self, move f: TYPE) needs shared Alloc, Io { self.ch.send(move f) else {} }\n fn calls(self, by: fn(TYPE)) needs Io { let f = self.ch.receive_now() else { return }; by(f) } }", "provide Calls = Me { ch: Channel.new(2) }", "Calls.puts(CL)", "BY(Calls.calls)"),
    "through a service": ("service Gives { fn gives(move f: TYPE) -> (TYPE) }\nstruct Me { n: u32 }\nimpl Gives for Me { fn gives(self, move f: TYPE) -> (TYPE) { move f } }", "provide Gives = Me { n: 1 }\n    var g: Option<TYPE> = None", "g = Some(Gives.gives(CL))", "GONE(g)"),
    "through a service of a type": ("service Gives<F> { fn gives(move f: F) -> F }\nstruct Me { n: u32 }\nimpl<F> Gives<F> for Me { fn gives(self, move f: F) -> F { move f } }", "provide Gives<TYPE> = Me { n: 1 }\n    var g: Option<TYPE> = None", "g = Some(Gives<TYPE>.gives(CL))", "GONE(g)"),
    "through an object": ("trait Gives { fn gives(self, move f: TYPE) -> (TYPE) }\nstruct Me { n: u32 }\nimpl Gives for Me { fn gives(self, move f: TYPE) -> (TYPE) { move f } }", "let by: any Gives = Me { n: 1 }\n    var g: Option<TYPE> = None", "g = Some(by.gives(CL))", "GONE(g)"),
    "through an object of a type": ("trait Gives<F> { fn gives(self, move f: F) -> F }\nstruct Me { n: u32 }\nimpl<F> Gives<F> for Me { fn gives(self, move f: F) -> F { move f } }", "let by: any Gives<TYPE> = Me { n: 1 }\n    var g: Option<TYPE> = None", "g = Some(by.gives(CL))", "GONE(g)"),
    "written by a macro": ("", "var g: Option<TYPE> = None", "g = Some(same! { CL })", "GONE(g)"),
    "of a generator": ("fn all(move f: TYPE) -> Iter<TYPE> { yield move f }", "var g: Option<TYPE> = None", "g = all(CL).next()", "GONE(g)"),
    "in an error": ("enum Told { Of(TYPE) }\nfn breaks(move f: TYPE) -> u32 fails Told { fail Told.Of(move f) }", "var g: Option<TYPE> = None", "{ let _ = breaks(CL) catch { Told.Of(x) => { g = Some(move x); 0 } } }", "GONE(g)"),
    "through an open function": ("fn on<F>(move f: F) -> F { move f }", "var g: Option<TYPE> = None", "g = Some(on(CL))", "GONE(g)"),
    "called in a task": ("", "let g: TYPE = CL", None, "TASK(g)"),
}


def called(way, ty, use):
    return called_as(WAYS[way][3], use)


def called_as(got, use):
    if m := re.fullmatch(r"BY\((.*)\)", got):
        return f"{m[1]}(|g| {{ {use.replace('G(', 'g(', 1)} }})"
    if m := re.fullmatch(r"GONE\((.*)\)", got):
        return f"{{ let g = {m[1]} else {{ return }}; {use.replace('G(', 'g(', 1)} }}"
    if m := re.fullmatch(r"GET\((.*)\)(\.f)?", got):
        return f"{{ let g = {m[1]} else {{ return }}; {use.replace('G(', '(g' + (m[2] or '') + ')(', 1)} }}"
    if m := re.fullmatch(r"\(BOXED\((.*)\)\)", got):
        return f"{{ let g = {m[1]} else {{ return }}; {use.replace('G(', '(g.contents())(', 1)} }}"
    if m := re.fullmatch(r"TASK\((.*)\)", got):
        return f"Io.wait(Io.spawn(|| {{ {use.replace('G(', m[1] + '(', 1)} }}))"
    return use.replace("G(", got.removeprefix("BARE") + "(", 1)


def program(case):
    family, name, way, where = case
    if family == "inside":
        ty, closure, use, seen, _ = OF_AN_OPEN_TYPE[name]
        put = lambda x: re.sub(r"\bCL\b", lambda _: closure, x.replace("OPEN", f"({ty})").replace("TYPE", "(" + re.sub(r"\bT\b", "str", ty) + ")"))
        a = 'let a = "abc and more!"' if where == "lasting" else 'let a = cut("abc and more")'
        top, begin, got = INSIDE[way]
        got = got if got.startswith("GET") else "BARE" + got
        lines = ["var m: Option<str> = None", 'var l = "none"', put(begin), f"if n > 0 {{ provide Alloc = Arena(1.kib); {a}; {called_as(got, use)} }}", 'let j = cut("qqqqqqqqqqqq")', f'Out.println("|{{{seen}}}|{{j.len}}")']
        lines = [x for x in lines if x not in ("var m: Option<str> = None", 'var l = "none"') or re.search(rf"\b{x.split()[1].rstrip(':')}\b", use + seen)]
        body = "\n    ".join(lines)
        return HEAD + put(top) + f"\nfn work(n: u32) needs shared Alloc, Out, Io {{\n    {body}\n}}\nfn main() needs Out, Io {{ provide Alloc = SharedHeap {{}}; work(3) }}\n"
    ty, closure, use, *_ = (LENT if family == "lent" else TOOK if family == "took" else CORES)[name]
    top, begin, put, _ = WAYS[way]
    top, begin, put = (re.sub(r"\bCL\b", lambda _: closure, re.sub(r"\bTYPE\b", lambda _: f"({ty})" , x or "")) for x in (top, begin, put))
    lines = ['let c: Ref<str> = Ref.new("none")', 'let d: Ref<Seen> = Ref.new(Seen { t: "none", n: 1 })', "let s: Ref<usize> = Ref.new(0)", "var m: Option<str> = None", 'var l = "none"']
    lines = [x for x in lines if re.search(rf"\b{x.split()[1].rstrip(':')}\b", closure + use + ((LENT[name][3]) if family == "lent" else ""))] if family == "lent" else []
    arena = "provide Alloc = Arena(1.kib); " if where != "a local" else ""
    if family == "lent":
        seen = LENT[name][3].replace("SIZE", 'if s.get() == 13 { "none" } else { "late" }')
        a = 'let a = "abc and more!"' if where == "lasting" else 'let a = cut("abc and more")'
        lines += [begin, put, f"if n > 0 {{ {arena}{a}; {called(way, ty, use)} }}"]
        lines += ['let j = cut("qqqqqqqqqqqq")', f'Out.println("|{{{seen}}}|{{j.len}}")']
    elif family == "cores":
        held = {"e": "let e: Ref<usize> = Ref.new(0)", "o": 'let o = Own { v: "", c: Ref.new("") }', "q": "let e: Ref<usize> = Ref.new(0); let q: move fn() = move || e.set(e.get() + 1)", "y": 'let y: any Adds = Own { v: "", c: Ref.new("") }', "u": "let u = n"}
        lines += [held[re.search(r"\b([eoqyu])\b", closure.removeprefix("move ||"))[1]], begin, put, called(way, ty, "{ Io.both(|| { for i in 0..9 { G() } }, || { for i in 0..9 { cut(\"x\") } }) }"), 'Out.println("|none|13")']
    else:
        a = 'let a = "abc and more!"' if where == "lasting" else 'let a = cut("abc and more")'
        holds = {"v": "let v: str = a", "w": "let w = Seen { t: a, n: 1 }", "r": "let r: Ref<str> = Ref.new(a)", "o": "let o = cut(\"abc and more\")", "q": "let v: str = a; let q: move fn() -> str = move || v", "u": "let u = a.len", "z": 'let z = "abc and more!"'}
        held = holds[re.search(r"\b([vwroquz])\b", closure.removeprefix("move ||"))[1]]
        shown = f"let j = cut(\"qqqqqqqqqqqq\")"
        inner = f"{arena}{a}; {held}; {put or begin}"
        if put:
            lines += [begin, f"if n > 0 {{ {inner} }}", shown, called(way, ty, f"{{ let x = {use}; Out.println(\"|{{x}}|{{j.len}}\") }}")]
        else:
            return None
    body = "\n    ".join(x for x in lines if x)
    io = "provide Io = Cores.new(2); " if family == "cores" else ""
    return HEAD + top + f"\nfn work(n: u32) needs shared Alloc, Out, Io {{\n    {body}\n}}\nfn main() needs Out, Io {{ provide Alloc = SharedHeap {{}}; {io}work(3) }}\n"


def is_wrong(case):
    family, name, way, where = case
    if where == "lasting":
        return False
    if family == "inside":
        return OF_AN_OPEN_TYPE[name][4]
    if family == "cores":
        return CORES[name][2]
    if family == "lent":
        return LENT[name][4]
    return TOOK[name][3] if TOOK[name][3] is not None else where == "an Arena"


def every():
    for name in OF_AN_OPEN_TYPE:
        for way in INSIDE:
            for where in ("an Arena", "lasting"):
                yield "inside", name, way, where
    for family, facts in (("lent", LENT), ("took", TOOK), ("cores", CORES)):
        for name in facts:
            for way in WAYS:
                if family == "took" and WAYS[way][2] is None:
                    continue
                for where in ("an Arena", "a local", "lasting") if family == "took" else ("an Arena",) if family == "cores" else ("an Arena", "lasting"):
                    yield family, name, way, where


def one(job):
    i, case = job
    path = KEEP / f"{i}.dream"
    path.write_text(program(case))
    got = subprocess.run([DREAM, "run", "--debug" if case[0] == "cores" else "--interp", "--no-cache", str(path)], capture_output=True, stdin=subprocess.DEVNULL, env={"DREAM_CLOSES": "always", **os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short"})
    said = (got.stdout + got.stderr).decode(errors="replace")
    codes = re.findall(r"\.dream:\d+:\d+: error (E\d+): (.*)", said)
    if codes:
        others = [c for c in codes if c[0][:3] != "E05" and c[0] not in ("E0308", "E0240", "E0235")]
        return i, case, "no program" if others else "refused", " ".join((others or codes)[0])
    good = re.search(r"\|(abc and more!|none)\|13", said)
    return i, case, "right" if good else "WRONG", re.sub(r"\s+", " ", said)[-110:]


def main():
    all_ = list(enumerate(every()))
    if len(sys.argv) > 2 and sys.argv[1] == "show":
        print(program(dict(all_)[int(sys.argv[2])]))
        return
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    KEEP.mkdir(parents=True, exist_ok=True)
    alone = KEEP / "head.dream"
    alone.write_text(HEAD + "fn main() { }\n")
    got = subprocess.run([DREAM, "check", "--no-cache", str(alone)], capture_output=True, stdin=subprocess.DEVNULL)
    if got.returncode:
        sys.exit("what all programs begin with is refused: " + (got.stdout + got.stderr).decode())
    about = os.environ.get("ABOUT") or ""
    with cf.ThreadPoolExecutor(int(os.environ.get("JOBS") or 6)) as pool:
        found = list(pool.map(one, [x for x in all_ if about in ", ".join(x[1])][part::of]))
    kinds, ways = collections.defaultdict(list), collections.defaultdict(collections.Counter)
    for i, case, got, why in found:
        wrong = is_wrong(case)
        kind = "WRONG" if got == "WRONG" else got if got == "no program" else ("wrong " if wrong else "right ") + ("refused" if got == "refused" else "accepted")
        kinds[kind.upper() if kind == "wrong accepted" else kind].append((i, case, why))
        ways[case[2]][got] += 1
    print({k: len(v) for k, v in kinds.items()})
    if os.environ.get("BY_WAY"):
        for way, n in ways.items():
            print("  ", way, dict(n))
    for kind in ("WRONG", "WRONG ACCEPTED", "right refused", "no program"):
        groups = collections.defaultdict(list)
        for i, case, why in kinds[kind]:
            groups[case[0], case[1] if "WRONG" in kind else re.sub(r"`[^`]*`", "..", why)[:90]].append((i, case, why))
        for what, those in sorted(groups.items(), key=lambda g: -len(g[1]))[:int(os.environ.get("SHOW") or 20)]:
            print("  ", kind, len(those), *what, "|", those[0][0], *those[0][1][1:], "|", those[0][2][:170])
    sys.exit(bool(kinds["WRONG"] or kinds["WRONG ACCEPTED"]))


if __name__ == "__main__":
    main()
