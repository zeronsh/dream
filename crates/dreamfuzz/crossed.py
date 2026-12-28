import collections
import concurrent.futures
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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-crossed-"))
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug --release --small --interp").split()
CASES = 40

HEAD = """use std.alloc.{Arena, Heap}
use std.lock.Lock
use std.mem.{replace, swap}
use std.refs.Ref
use std.task.TaskIo
use std.time.millis

service Log {
    fn say(k: u32)
    fn all() -> u64
}
struct Said { all: u64 }
impl Log for Said {
    fn say(mut self, k: u32) { self.all = self.all *% 1000003 +% k as u64 +% 1 }
    fn all(self) -> u64 { self.all }
}
enum Bad { Odd(String), Even }
@derive(Clone)
struct Part { name: String, all: Vec<String>, n: u32 }
struct Hold<T> { x: T }
struct Both<T, U> { a: T, b: U }
enum Side<T> { L(T), R(T), No }
struct Word { s: String }
struct Named { s: str, n: u32 }
@lends(get)
struct Kept<T: Owned> { value: T }
impl<T: Owned> Kept<T> { fn get(self) -> view T { self.value } }
trait Give { type Out
    fn give(move self) -> Self.Out }
impl<T> Give for Hold<T> { type Out = T
    fn give(move self) -> T { move self.x } }
trait To<T> { fn to(move self) -> T }
impl<T> To<T> for Hold<T> { fn to(move self) -> T { move self.x } }
trait Itself { fn itself(move self) -> Self }
impl Itself for String { fn itself(move self) -> String { self } }
trait Shows { type Out
    fn show(self) -> Self.Out from self }
impl Shows for String { type Out = str
    fn show(self) -> str { self } }
impl Shows for Word { type Out = str
    fn show(self) -> str { self.s } }
trait Same { fn same_view(self) -> Self from self }
impl Same for str { fn same_view(self) -> str { self } }
impl Same for Named { fn same_view(self) -> Named { Named { s: self.s, n: self.n } } }
impl Add for Word { fn add(self, other: Word) -> Word needs Alloc { if other.s.len > 0 { Word { s: self.s.clone() } } else { Word { s: other.s.clone() } } } }
impl Eq for Word { fn eq(self, other: Word) -> bool { self.s == other.s } }
impl<T> Hold<T> {
    fn edit(mut self) -> mut T { self.x }
    fn seen(self) -> view T { self.x }
}

fn text(k: u32) -> String needs Alloc, Log { Log.say(k); "text number {k} is long enough" }
fn three(k: u32) -> Vec<String> needs Alloc, Log { Log.say(k); ["{k} first of a list", "{k} second of a list", "{k} third of a list"] }
fn part(k: u32) -> Part needs Alloc, Log { Log.say(k); Part { name: "{k} is the name of a part", all: ["{k} one of a part", "{k} two of a part"], n: k } }
fn maybe(k: u32) -> String? needs Alloc, Log { Log.say(k); if k % 4 == 0 { None } else { Some("maybe number {k} is there") } }
trait Turn<A, B> { fn turn(self, move a: A) -> B }
struct Plainly {}
impl<A> Turn<A, A> for Plainly { fn turn(self, move a: A) -> A { a } }
trait Feed<T> { fn feed(mut self, move x: T)
    fn back(move self) -> T }
impl<T> Feed<T> for Hold<T> { fn feed(mut self, move x: T) { self.x = move x }
    fn back(move self) -> T { move self.x } }
fn through<T, G: To<T>>(move g: G) -> T { turned(move g) }
fn equal<T, G: Give<Out = T>>(move g: G) -> T { g.give() }
fn turnit<A, B, F: Turn<A, B>>(f: F, move a: A) -> B { f.turn(move a) }
fn fed<T, G: Feed<T>>(move g: G, move x: T) -> T { var g = move g; g.feed(move x); g.back() }
fn put_in<T, G: To<T>>(move g: G, mut l: Vec<T>) needs Alloc { l.push(g.to()) }
fn set_to<T, G: To<T>>(move g: G, mut into: T) { into = g.to() }
fn held<T, G: To<T>>(move g: G) -> Hold<T> { Hold { x: g.to() } }
fn perhaps<T, G: To<T>>(move g: G) -> T? { Some(g.to()) }
fn k_(no: bool) -> u32 { if no { 0 } else { 2 } }
fn same<T>(move x: T) -> T { x }
fn first_of<T, U>(move x: T, move y: U) -> T { x }
fn second_of<T, U>(move x: T, move y: U) -> U { y }
fn side<T>(move x: T, no: bool) -> Side<T> { if no { L(move x) } else { R(move x) } }
fn ok<T>(move x: T, no: bool) -> T fails Bad needs Alloc { if no { fail Odd("a text of an error".to_string()) }; x }
fn never<T>(move x: T) -> T fails Bad needs Alloc { fail Odd("a text of an error".to_string()) }
fn odd(move s: String) -> String fails Bad { fail Odd(move s) }
fn none_of<T>(move x: T) -> T? { None }
fn put<T>(mut into: T, move x: T) { into = move x }
fn given<G: Give>(move g: G) -> G.Out { g.give() }
fn turned<T, G: To<T>>(move g: G) -> T { g.to() }
fn run<T>(f: fn() -> T) -> T { f() }
fn once_run<T>(f: once fn() -> T) -> T { f() }
fn kept_run<T>(move f: move fn() -> T needs Alloc, Log) -> T needs Alloc, Log { f() }
fn one<T>(move x: T) -> Iter<T> { yield move x }
fn view_of(x: str) -> str { x }
fn out_of<T: Shows>(x: T) -> T.Out { x.show() }
fn same_of<T: Same>(x: T) -> T { x.same_view() }
fn set<T: Copy>(c: Ref<T> from x, x: T) { c.set(x) }
fn stir() -> usize needs Alloc {
    let l: Vec<String> = ["stirred memory number {701u32}", "stirred memory {702u32}", "s {703u32}"]
    let m = [7u32; 9]
    l.len + m.len
}
fn see(s: str) -> u64 { var n = 7u64; for b in s.bytes() { n = n *% 1000003 +% b as u64 }; n }
trait Seen { fn see_all(self) -> u64 }
impl Seen for String { fn see_all(self) -> u64 { see(self) } }
impl Seen for Vec<String> { fn see_all(self) -> u64 { var n = self.len as u64; for s in self { n = n *% 31 +% see(s) }; n } }
impl Seen for Part { fn see_all(self) -> u64 { see(self.name) *% 31 +% self.all.see_all() *% 31 +% self.n as u64 } }
impl Seen for Option<String> { fn see_all(self) -> u64 { match self { Some(s) => see(s), None => 5 } } }
"""

WIDE = (1 << 64) - 1
TYPES = {"S": "String", "V": "Vec<String>", "P": "Part", "O": "String?"}


def see(s):
    n = 7
    for b in s.encode():
        n = (n * 1000003 + b) & WIDE
    return n


def see_all(ty, v):
    if ty == "S":
        return see(v)
    if ty == "V":
        n = len(v)
        for s in v:
            n = (n * 31 + see(s)) & WIDE
        return n
    if ty == "P":
        return (see(v[0]) * 31 + see_all("V", v[1]) * 31 + v[2]) & WIDE
    return 5 if v is None else see(v)


MAKER = {
    "S": ("text", lambda k: f"text number {k} is long enough"),
    "V": ("three", lambda k: [f"{k} first of a list", f"{k} second of a list", f"{k} third of a list"]),
    "P": ("part", lambda k: (f"{k} is the name of a part", [f"{k} one of a part", f"{k} two of a part"], k)),
    "O": ("maybe", lambda k: None if k % 4 == 0 else f"maybe number {k} is there"),
}


def end_of(code, i):
    depth, text = 0, False
    while i < len(code):
        c = code[i]
        if text:
            i += c == "\\"
            text = c != '"'
        elif c == '"':
            text = True
        elif c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif c == ";" and depth == 0:
            return i
        if depth < 0:
            return None
        i += 1
    return None


def later(r, code, names):
    for n in names:
        for key in ("let", "var"):
            head = f"{key} {n} = "
            at = code.find(head)
            if at < 0 or r.random() < 0.6:
                continue
            end = end_of(code, at)
            value = code[at + len(head):end] if end else ""
            if not end or " else " in value and not value.startswith("(") or "'" in value:
                continue
            put = r.choice(["{n} = {e}", "if no {{ {n} = {e} }} else {{ {n} = {e} }}", "match k_(no) {{ 0 | 1 => {n} = {e}, _ => {n} = {e} }}", "if !no {{ {n} = {e} }} else {{ return }}"][:3])
            code = code[:at] + f"{key} {n}; " + put.format(n=n, e=value) + code[end:]
    return code


class Maker:
    def __init__(self, r):
        self.r, self.k, self.names, self.used = r, 0, 0, []

    def name(self):
        self.names += 1
        return f"u{self.names}"

    def base(self, ty):
        self.k += 1
        k, (call, value) = self.k, MAKER[ty]

        def model(log):
            log.append(k)
            return value(k)
        return f"{call}({k})", model


def fresh(m, ty):
    code, model = m.base(ty)
    return code, model


def ways(ty):
    out = {}

    def way(name, only=None, closure=False, leaves=False, fails=False, task=False):
        def add(f):
            if only is None or ty in only:
                out[name] = (f, closure, leaves, fails, task)
            return f
        return add
    T = TYPES[ty]

    def plain(name, text, others=(), before=False, unmade=0, **k):
        def f(m, x, model):
            u, v = m.name(), m.name()
            more = [fresh(m, ty) for _ in range(others)] if isinstance(others, int) else [fresh(m, t) for t in others]
            lazy = [fresh(m, ty) for _ in range(unmade)]
            code = text.replace("$X", x).replace("$T", T)
            for i, (c, _) in enumerate(more):
                code = code.replace(f"$A{i}", c)
            for i, (c, _) in enumerate(lazy):
                code = code.replace(f"$N{i}", c)
            code = re.sub(r"\$u", u, re.sub(r"\$v", v, code))
            code = later(m.r, code, (u, v))

            def run(log):
                if before:
                    [o(log) for _, o in more]
                    return model(log)
                got = model(log)
                [o(log) for _, o in more]
                return got
            return code, run
        way(name, **k)(f)
    any_ = [ty]
    plain("same", "same($X)")
    plain("field", "{ let $u = Hold { x: $X }; move $u.x }")
    plain("part of two", "{ let $u = Both { a: $X, b: $A0 }; move $u.a }", 1)
    plain("part of two, later", "{ let $u = Both { a: $A0, b: $X }; move $u.b }", 1, before=True)
    plain("part of a pair", "{ let $u = ($X, $A0); move $u.0 }", ("S",))
    plain("part of a part", "{ let $u = Both { a: ($A0, Hold { x: $X }), b: $A1 }; move $u.a.1.x }", ("V", "S"), before=None) if False else None
    plain("let pattern", "{ let Both { a: $u, .. } = Both { a: $X, b: $A0 }; $u }", 1)
    plain("let pair", "{ let ($u, $v) = ($X, $A0); $u }", ("P",))
    plain("match or", "match side($X, no) { L($u) | R($u) => $u, No => $N0 }", unmade=1)
    plain("match guard", "match side($X, no) { L($u) | R($u) if no => $N0, L($u) | R($u) => $u, No => $N1 }", unmade=2)
    plain("match two", "match (Both { a: side($X, no), b: $A0 }) { Both { a: L($u), .. } => $u, Both { a: R($u), b: $v } => { let _ = $v.see_all(); $u }, _ => $N0 }", 1, unmade=1)
    plain("if", "if no { $N0 } else { $X }", unmade=1)
    plain("if is", "if side($X, no) is L($u) | R($u) { $u } else { $N0 }", unmade=1)
    plain("loop", "loop { if no { break $N0 }; break $X }", unmade=1)
    plain("loop in a loop", "'$u: loop { loop { if no { break }; break '$u $X } }")
    plain("loop with a rest", "loop { let $u = $X; let $v = $A0; if no { continue }; break $u }", 1)
    plain("else", "(ok($X, no) else { $N0 })", unmade=1)
    plain("failed else", "(never($A0) else { $X })", 1, before=True)
    plain("catch", "(ok($X, no) catch { Odd(_) => $N0, Even => $N1 })", unmade=2)
    plain("failed catch", "(never($A0) catch { Odd($v) if no => $N0, _ => $X })", 1, before=True, unmade=1)
    plain("text of an error", "(odd($X) catch { Odd($u) => $u, Even => $N0 })", unmade=1, only="S")
    plain("question", "ok($X, no)?", fails=True)
    plain("question beside", "first_of($X, ok($A0, no)?)", 1, fails=True)
    plain("failed beside", "first_of($X, (never($A0) else { $A1 }))", 2)
    plain("some else", "(Some($X) else { $N0 })", unmade=1)
    plain("none else", "(none_of($A0) else { $X })", 1, before=True)
    plain("some is", "if Some($X) is Some($u) { $u } else { $N0 }", unmade=1)
    plain("let else", "{ let Some($u) = Some($X) else { return }; $u }", leaves=True)
    plain("let else pattern", "{ let L($u) | R($u) = side($X, no) else { return }; $u }", leaves=True)
    plain("try", "match try ok($X, no) { Ok($u) => $u, Err(_) => $N0 }", unmade=1)
    plain("pop", "{ var $u: Vec<$T> = [$X]; $u.pop() else { $N0 } }", unmade=1)
    plain("list pattern", "{ let $u: Vec<$T> = [$X, $A0]; if move $u is [$v, ..] { $v } else { $N0 } }", 1, unmade=1)
    plain("list or", "{ let $u: Vec<$T> = [$X, $A0]; match move $u { [$v] | [$v, _] => $v, _ => $N0 } }", 1, unmade=1)
    plain("list rest", "{ let $u: Vec<$T> = [$A0, $X]; match move $u { [_, _, ..$v, _] => $N0, [_, $v] => $v, _ => $N1 } }", 1, before=True, unmade=2)
    plain("for", "{ var $u: $T? = None; for $v in one($X) { $u = Some(move $v) }; $u else { $N0 } }", unmade=1)
    plain("next", "{ var $u = one($X); $u.next() else { $N0 } }", unmade=1)
    plain("map", "{ var $u: Map<u32, $T> = Map.new(); $u.insert(3, $X); $u.remove(3) else { $N0 } }", unmade=1)
    plain("assign", "{ var $u = $A0; $u = $X; $u }", 1, before=True)
    plain("assign one way", "{ var $u = $A0; if !no { $u = $X }; $u }", 1, before=True)
    plain("assign later", "{ let $u: $T; if no { $u = $N0 } else { $u = $X }; $u }", unmade=1)
    plain("put", "{ var $u = $A0; put(mut $u, $X); $u }", 1, before=True)
    plain("assign a call", "{ var $u = Hold { x: $A0 }; $u.edit() = $X; move $u.x }", 1, before=True)
    plain("assign an element", "{ var $u: Vec<$T> = [$A0, $A1]; $u[1] = $X; $u.pop() else { $N0 } }", 2, before=True, unmade=1)
    plain("assign a part", "{ var $u = Both { a: $A0, b: $A1 }; $u.a = $X; move $u.a }", 2, before=True)
    plain("moved and new", "{ var $u = Both { a: $A0, b: 3u32 }; let $v = move $u.a; $u.a = $X; let _ = $v.see_all(); move $u.a }", 1, before=True)
    plain("replace", "{ var $u = $X; replace(mut $u, $A0) }", 1)
    plain("swap", "{ var $u = $X; var $v = $A0; swap(mut $u, mut $v); $v }", 1)
    plain("name in a part", "{ let $u = Part { name: $X, ..$A0 }; move $u.name }", ("P",), only="S")
    plain("list in a part", "{ let $u = Part { all: $X, ..$A0 }; move $u.all }", ("P",), only="V")
    plain("part anew", "{ let $u = $X; Part { n: $u.n, ..move $u } }", only="P")
    plain("part anew by name", "{ let $u = $X; let Part { name, all, n } = move $u; Part { all: move all, n, name: move name } }", only="P")
    plain("part and name", "{ let $u = $X; let $v = Part { name: $u.name.clone(), ..$A0 }; Part { name: move $v.name, all: move $u.all, n: $u.n } }", ("P",), only="P")
    plain("give", "Hold { x: $X }.give()")
    plain("given", "given(Hold { x: $X })")
    plain("turned", "{ let $u: $T = turned(Hold { x: $X }); $u }")
    plain("turned in a loop", "loop { break turned(Hold { x: $X }) }")
    plain("turned in a for", "{ var $u = $A0; for _ in 0..1u32 { $u = turned(Hold { x: $X }) }; $u }", 1, before=True)
    plain("turned out of a for", "{ let $u = { var $v: $T? = None; for _ in 0..1u32 { $v = Some(through(Hold { x: $X })); break }; $v }; $u else { $N0 } }", unmade=1)
    plain("through", "through(Hold { x: $X })")
    plain("equal", "loop { break equal(Hold { x: $X }) }")
    plain("turnit", "{ let $u: $T = turnit(Plainly {}, $X); $u }")
    plain("turnit in a loop", "loop { let $u: $T = turnit(Plainly {}, $X); break $u }")
    plain("fed", "loop { break fed(Hold { x: $A0 }, $X) }", 1, before=True)
    plain("put in", "{ var $u: Vec<$T> = []; for _ in 0..1u32 { put_in(Hold { x: $X }, mut $u) }; $u.pop() else { $N0 } }", unmade=1)
    plain("set to", "{ var $u = $A0; for _ in 0..1u32 { set_to(Hold { x: $X }, mut $u) }; $u }", 1, before=True)
    plain("held", "loop { break held(Hold { x: $X }).x }")
    plain("perhaps", "loop { break (perhaps(Hold { x: $X }) else { $N0 }) }", unmade=1)
    plain("itself", "$X.itself()", only="S")
    plain("clone", "$X.clone()")
    plain("clone of a field", "Hold { x: $X }.x.clone()")
    plain("clone of what is seen", "Hold { x: $X }.seen().clone()")
    plain("clone of a view", "{ let $u = $X; let $v = $u; $v.clone() }")
    plain("clone of a choice", "{ let $u = $X; let $v = $A0; (if no { $v } else { $u }).clone() }", 1)
    plain("lent clone", "Kept { value: $X }.clone()")
    plain("operator", "{ let $u = Word { s: $X } + Word { s: $A0 }; move $u.s }", 1, only="S")
    plain("operator in a condition", "{ let $u = Word { s: $X }; if $u == (Word { s: $A0 }) { $N0 } else { move $u.s } }", 1, unmade=1, only="S")
    plain("inner arena", "{ let $u = $X; let $v = { provide Alloc = Arena(1.kib); $A0.see_all() }; if $v == 0 { $N0 } else { $u } }", 1, unmade=1)
    plain("inner heap", "{ let $u = $X; { provide Alloc = Heap {}; let $v = $A0; let _ = $v.see_all() + $u.see_all() % 2 }; $u }", 1) if False else None
    plain("inner heap", "{ let $u = $X; { provide Alloc = Heap {}; let $v = $A0; let _ = $v.see_all() }; $u }", 1)
    plain("defer", "{ defer { let _ = stir() }; $X }")
    plain("lock", "{ let $u = Lock.new($X); $u.end() }")
    plain("closure", "(move || $X)()", closure=True)
    plain("run", "run(|| $X)", closure=True)
    plain("run once", "once_run(|| $X)", closure=True)
    plain("closure takes", "{ let $u = $X; let $v = move || move $u; $v() }")
    plain("closure takes a part", "{ let $u = Both { a: $X, b: $A0 }; once_run(move || move $u.a) }", 1)
    plain("closure sets", "{ var $u = $A0; run(|| { $u = $X }); $u }", 1, before=True, closure=True)
    plain("both tasks", "{ let ($u, $v) = Io.both(|| $X, || $A0); $u }", 1, closure=True, task=True)
    plain("within", "((Io.within(millis(5), || $X) else { None }) else { $N0 })", unmade=1, closure=True, task=True)
    plain("channel", "{ let $u: Channel<$T> = Channel.new(1); $u.send($X) else { return }; $u.receive() else { None } else { $N0 } }", unmade=1, leaves=True, task=True)
    for a, (av, _) in VIEWS.items():
        plain(f"view {a}", "{ let $u = $X; " + av.replace("$W", "$u") + ".to_string() }", only="S")
    return out


VIEWS = {
    "slice": ("$W[..]", 0),
    "function": ("view_of($W)", 0),
    "own type": ("out_of(Word { s: $W.to_string() }).to_string()", 0),
    "named": ("Named { s: $W, n: 1 }.s", 0),
    "same": ("same_of(Named { s: $W, n: 1 }).s", 0),
    "if": ("(if no { \"\" } else { $W[..] })", 0),
    "some": ("(Some($W[..]) else { \"\" })", 0),
    "loop": ("(loop { break $W[..] })", 0),
    "list": ("[$W[..], \"b\"][0]", 0),
    "closure": ("(|x: str| x)($W)", 0),
    "itself": ("same_of($W[..])", 0),
    "out": ("out_of($W)", 0),
}
WAYS = {ty: ways(ty) for ty in TYPES}


def case(r, depth, forced=None):
    m = Maker(r)
    ty = r.choice(list(TYPES)) if forced is None else forced[0]
    code, model = m.base(ty)
    names = []
    must = forced[1] if forced else [None] * depth
    needs = [False, False]
    for want in must:
        options = [n for n, (f, closure, leaves, fails, task) in WAYS[ty].items() if want is None or n == want]
        if any(needs):
            options = [n for n in options if not WAYS[ty][n][1]]
        if not options:
            return None
        n = r.choice(options)
        f, closure, leaves, fails, task = WAYS[ty][n]
        code, model = f(m, code, model)
        needs = [needs[0] or leaves, needs[1] or fails]
        names.append(n)
    return ty, code, model, names


ENDS = {
    "let": "let got = $X; let _ = stir(); expect got.see_all() == $V",
    "used": "expect $X.see_all() == $V",
    "argument": "expect Hold { x: $X }.x.see_all() == $V",
    "pushed": "var got: Vec<$T> = []; got.push($X); let _ = stir(); expect got[0].see_all() == $V",
    "assigned": "var got: $T? = None; got = Some($X); let _ = stir(); if got is Some(x) { expect x.see_all() == $V } else { expect no }",
    "in a function": None,
}


def written(i, r, made):
    ty, code, model, names = made
    log = []
    value = see_all(ty, model(log))
    said = 0
    for k in log:
        said = (said * 1000003 + k + 1) & WIDE
    end = r.choice(list(ENDS))
    line = f"fn case{i}(no: bool) needs Alloc, Log, Io fails Bad {{ " 
    if end == "in a function":
        out = f"fn made{i}(no: bool) -> {TYPES[ty]} needs Alloc, Log, Io fails Bad {{ {code} }}"
        if "return }" in code:
            return written(i, r, made)
        line = out + "; " + line if False else line
        body = f"let got = made{i}(no)?; let _ = stir(); expect got.see_all() == {value}"
        text = [out, line + body + f"; expect Log.all() == {said} }}"]
    else:
        body = ENDS[end].replace("$X", code).replace("$V", str(value)).replace("$T", TYPES[ty])
        text = ["", line + body + f"; expect Log.all() == {said} }}"]
    return text, " > ".join(names) + f" | {ty} {end}"


def test(i, title):
    title = title.replace('"', "'")
    return f"test \"{i} {title}\" {{ provide Alloc = Heap {{}}; provide Log = Said {{ all: 0 }}; provide Io = TaskIo.with_fake_time(); case{i}(false) catch {{ Odd(_) => {{ expect 1 == 2 }}, Even => {{ expect 1 == 2 }} }} }}"


def batch(job):
    seed, count, depth, forced = job
    r = random.Random(seed)
    head = "\n".join("@noinline " + l if l.startswith("fn ") and r.random() < (0.4 if seed % 2 else 0) else l for l in HEAD.rstrip("\n").split("\n"))
    lines, titles = [head], {}
    start = head.count("\n") + 1
    made = []
    for i in range(count):
        c = case(r, depth if depth else r.choice([2, 2, 3, 3, 4]), forced[i] if forced else None)
        if c is None:
            continue
        text, title = written(i, r, c)
        made.append((i, text, title))
    path = KEEP / f"{seed}.dream"
    refused = {}
    for _ in range(6):
        out, at = lines[:], {}
        n = start
        for i, text, title in made:
            if i in refused:
                continue
            for t in text:
                out.append(t)
                n += 1
                at[n] = i
        out += [test(i, title) for i, _, title in made if i not in refused]
        path.write_text("\n".join(out) + "\nfn main() {}\n")
        done = subprocess.run([DREAM, "check", "--no-cache", str(path)], capture_output=True, text=True, errors="replace", env={**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "text"})
        said = done.stdout + done.stderr
        if done.returncode == 0:
            break
        found = {}
        for b in re.split(r"(?m)^(?=error\[|error:|warning)", said):
            g = re.match(r"error(?:\[(E\d+)\])?: (.*)\n +--> \S+\.dream:(\d+):", b)
            if g and int(g[3]) in at:
                found.setdefault(at[int(g[3])], f"{g[1]} {g[2]}")
        if not found:
            return seed, {i: t for i, _, t in made}, refused, [("", f"cannot be checked: {path}\n{said[-1500:]}")]
        refused.update(found)
    faults = []
    for mode in MODES:
        done = subprocess.run([DREAM, "test", "--no-cache", *([] if mode == "--debug" else [mode]), str(path)], capture_output=True, text=True, errors="replace", env={**os.environ, "NO_COLOR": "1"})
        said = done.stdout + done.stderr
        failed = re.findall(r"(?m)^FAILED (.*(?:\n  .*)*)", said)
        if done.returncode != 0 and not failed:
            failed = [f"{path} ended with {done.returncode}: {said[-800:]}"]
        faults += [(mode, f) for f in failed]
    names = {i: title for i, _, title in made}
    if not faults:
        path.unlink()
    return seed, names, refused, faults


def main():
    singles = len(sys.argv) > 1 and sys.argv[1] == "single"
    if singles:
        every = [(ty, [n]) for ty in WAYS for n in WAYS[ty]]
        jobs = [(k, len(every[k:k + CASES]), 1, every[k:k + CASES]) for k in range(0, len(every), CASES)]
    else:
        first, count = int(sys.argv[1]), int(sys.argv[2])
        jobs = [(s, CASES, None, None) for s in range(first, first + count)]
    seen, why, faults = collections.Counter(), collections.Counter(), []
    of = {}
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS") or 6)) as pool:
        for seed, names, refused, bad in pool.map(batch, jobs):
            seen["cases"] += len(names)
            seen["refused"] += len(refused)
            for i, w in refused.items():
                w = re.sub(r"`[^`]*`", "..", w)[:110]
                why[w] += 1
                of.setdefault(w, []).append(f"{seed}/{i} {names[i]}")
            faults += [(seed, *b) for b in bad]
    print(dict(seen), len(faults), "faults")
    for w, n in why.most_common(30 if not singles else 200):
        print(n, w, *(["\n      " + x for x in of[w][:3 if not singles else 9]]))
    left = [f for f in faults if "never given back" in f[2] and "expect" not in f[2] and "twice" not in f[2]]
    worse = [f for f in faults if f not in left and not (f[1] == "--interp" and any(g[0] == f[0] and g[2].startswith(f[2].split("\n")[0] + "\n") for g in left))]
    print(len(left), "leave memory behind,", len(worse), "are worse")
    for f in worse[:20]:
        print("WORSE", f[0], f[1], f[2][:900])
    ways_left = collections.Counter(w for f in left for w in set(re.sub(r"^\d+ | \|.*", "", f[2].split("\n")[0]).split(" > ")))
    print("ways in what is left behind:", ways_left.most_common(12))
    for f in left[:int(os.environ.get("SHOW") or 12)]:
        print("LEFT", f[0], f[1], f[2][:300])
    sys.exit(bool(faults))


if __name__ == "__main__":
    main()
