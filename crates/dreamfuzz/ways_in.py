import collections
import concurrent.futures
import itertools
import json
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
fn alike<T>(x: T) -> T from x { x }
fn put<T: Copy>(mut c: T from e, e: T) { c = e }
fn through<T: Copy>(x: T) -> T from x { x }
fn pick<T: Copy>(x: T, y: T, w: bool) -> T from (x, y) { if w { x } else { y } }
"""

EXTRA = """use std.io.OsOut
use std.lock.Lock
use std.task.{Cancelled, Channel, Task, TaskIo, Tasks}
use std.thread.{Threads, threads}
struct Q<T> { q: Channel<T> }
struct Board { t: str }
service Names { fn name() -> str from self }
impl Names for Board { fn name(self) -> str { self.t } }
trait Sends<T> { fn way(self) -> view Channel<T> from self }
impl<T> Sends<T> for Q<T> { fn way(self) -> view Channel<T> { self.q } }
fn note(t: str) needs Out { Out.println("|{t}") }
fn tell(t: str) { provide Out = OsOut {}; Out.println("|{t}") }
struct B<T> { o: any Gives<T> }
trait Gets<T> { fn get(self) -> T }
trait Each<T> { fn each(self, f: fn(T)) }
trait Fills<T> { fn fill(self, mut x: T from self) }
trait Outer<T> { fn inner(self) -> view any Gives<T> from self }
impl Gets<str> for W { fn get(self) -> str { self.t } }
impl Each<str> for W { fn each(self, f: fn(str)) { f(self.t) } }
impl Fills<str> for W { fn fill(self, mut x: str from self) { x = self.t } }
impl<T> Outer<T> for B<T> { fn inner(self) -> view any Gives<T> { self.o } }
fn asked<T: Copy>(o: any Gives<T>) -> T from o { o.give() }
fn unsaid<T: Copy>(o: any Gets<T>) -> T { o.get() }
fn filled<T: Copy>(o: any Fills<T>, k: T from o) -> T from (o, k) { var r = k; o.fill(mut r); r }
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
OLD_PLACES = len(PLACES)
CHANNEL, TAKEN = "let h: Channel<str> = Channel.new(4)", '(h.receive_now() else { "none" })'
PLACES |= {
    "cell of an object": ("any Holds<V>", "", "c.cell().set(E)", "HOLDER", "h", "h.r.get()"),
    "list of an object": ("mut any Lists<V>", "", "c.list().push(E)", "HOLDER", "mut h", "h.l[h.l.len - 1]"),
    "taken by an object": ("mut any Takes<V>", "", "c.take(E)", "HOLDER", "mut h", "h.t"),
    "channel": ("Channel<V>", "", "c.send(E) else {}", CHANNEL, "h", TAKEN),
    "channel in a struct": ("S<Channel<V>>", "", "c.x.send(E) else {}", "let h: S<Channel<str>> = S { x: Channel.new(4) }", "h", TAKEN.replace("h.", "h.x.")),
    "channel of a trait": ("C", "Sends<V>", "c.way().send(E) else {}", "let h: Q<str> = Q { q: Channel.new(4) }", "h", TAKEN.replace("h.", "h.q.")),
    "own text": ("mut String", "", "c = (E).to_string()", 'var h = "start".to_string()', "mut h", "h"),
    "list of own texts": ("mut Vec<String>", "", "c.push((E).to_string())", "var h: Vec<String> = []", "mut h", "h[h.len - 1]"),
    "channel of own texts": ("Channel<String>", "", "c.send((E).to_string()) else {}", CHANNEL.replace("str", "String"), "h", TAKEN.replace('"none"', '"none".to_string()')),
    "lock": ("Lock<String>", "", "c.change(|mut p| { p = (E).to_string() })", 'let h = Lock.new("start".to_string())', "h", "h.read(|p| p.clone())"),
    "lock of a list": ("Lock<Vec<String>>", "", "c.change(|mut p| { p.push((E).to_string()) })", 'let l: Vec<String> = ["start".to_string()]; let h = Lock.new(move l)', "h", "h.read(|p| p[p.len - 1].clone())"),
    "tasks": ("mut Tasks<Cancelled>", "", "c.spawn(|| note(E))", "", "mut h", '"-"'),
    "list of tasks": ("mut Vec<Task<(), Cancelled>>", "", "c.push(Io.spawn(|| note(E)))", "var h: Vec<Task<(), Cancelled>> = []", "mut h", '{ for t in move h { Io.wait(move t) else {} }; "-" }'),
    "list of tasks with results": ("mut Vec<Task<V, Cancelled>>", "", "c.push(Io.spawn(|| E))", "var h: Vec<Task<str, Cancelled>> = []", "mut h", '{ var o = "none"; for t in move h { o = Io.wait(move t) else { "none" } }; o }'),
    "callback that keeps it": ("fn(V)", "", "c(E)", 'var h = "start"', "|k| { h = k }", "h"),
    "callback that stores it": ("fn(V)", "", "c(E)", "var h: Vec<str> = []", "|k| { h.push(k) }", "h[h.len - 1]"),
    "callback that puts it in a cell": ("fn(V)", "", "c(E)", 'let h = Ref.new("start")', "|k| { h.set(k) }", "h.get()"),
    "callback that fills": ("fn(mut V)", "", "{ var q = E; c(mut q) }", 'var h = "start"', "|mut k| { h = k }", "h"),
    "threads": ("mut Threads<never>", "", "c.start(|| tell(E))", "", "mut h", '"-"'),
}
COPIES = {"own text", "list of own texts", "channel of own texts", "lock", "lock of a list"}
ONLY_OPEN = {"object shows"}
RUNNING = {"tasks", "threads"}
SPAWNED = RUNNING | {"list of tasks", "list of tasks with results"}
ONLY_TEXT = COPIES | RUNNING | {"list of tasks"}
LENT = {"cell of a trait", "self cell", "cell of an object", "channel", "channel in a struct", "channel of a trait", "channel of own texts", "lock", "lock of a list"}
HOLDER = 'var h: K<str> = K { r: Ref.new("start"), l: ["start"], t: "start" }'

PARAM, MADE, NEVER, SERVICE = "param", "made", "never", "service"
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
OLD_ORIGINS = len(ORIGINS)
ORIGINS |= {
    "object from self": (PARAM, "s: any Gives<V>", "", "", "s.give()", "W { t: X }", "s"),
    "object from Alloc": (MADE, "s: any Makes<V>", "", "", "s.made()", "W { t: X }", "Alloc"),
    "object unsaid": (PARAM, "s: any Gets<V>", "", "", "s.get()", "W { t: X }", "s"),
    "object associated": (PARAM, "s: any Shows<O = V>", "", "", "s.show()", "W { t: X }", "s"),
    "object tried": (PARAM, "s: any Tries<V>, o: V", "", "", "(s.attempt() catch { _ => o })", 'W { t: X }, "none"', "(s, o)"),
    "object in a struct": (PARAM, "s: S<any Gives<V>>", "", "", "s.x.give()", "S { x: W { t: X } }", "s"),
    "object in a list": (PARAM, "s: [any Gives<V>]", "", "", "s[0].give()", "OBJECTS", "s"),
    "object of an object": (PARAM, "s: any Outer<V>", "", "", "s.inner().give()", "B { o: W { t: X } }", "s"),
    "object shows": (PARAM, "s: any Each<V>", "", "", "e", "W { t: X }", "s"),
    "object handed on": (PARAM, "s: any Gives<V>", "", "", "asked(s)", "W { t: X }", "s"),
    "object handed on unsaid": (PARAM, "s: any Gets<V>", "", "", "unsaid(s)", "W { t: X }", "s"),
    "object that fills": (PARAM, "s: any Fills<V>, o: V", "", "", "filled(s, o)", 'W { t: X }, "none"', "(s, o)"),
    "bound as an object": (PARAM, "s: G", "", "Gives<V>", "asked(s)", "W { t: X }", "s"),
    "yielded": (PARAM, "s: V, o: V", "", "", "(each(s).next() else { o })", 'X, "none"', "(s, o)"),
    "yielded from Alloc": (MADE, "s: str", "str", "", '(texts(s).next() else { "none" })', "X", "Alloc"),
    "received": (PARAM, "s: Channel<V>, o: V", "", "", "(s.receive_now() else { o })", 'QUEUE, "none"', "(s, o)"),
    "result of a task": (PARAM, "s: V", "", "", "Io.wait(Io.spawn(|| s))", "X", "s"),
    "in a lock": (NEVER, "s: str", "str", "", "held[..]", "X", "s"),
    "service": (SERVICE, "s: str", "str", "", "Names.name()", '"other"', "s"),
}
AROUND = {"object shows": "s.each(|e| { BODY })", "in a lock": "gate.read(|held| { BODY })"}
BEFORE = {
    "in a lock": 'let gate = Lock.new("{s} own".to_string()); ',
    "inner provide": "provide Alloc = Arena(1.kib); ",
    "local": 'let own = "{s} own".to_string(); ',
    "local cell": 'let mine = "{s} own".to_string(); let own = Ref.new(mine[..]); ',
}
MORE = {
    "yielded": "fn each<T: Copy>(s: T) -> Iter<T> from s { yield s }\n",
    "yielded from Alloc": 'fn texts(s: str) -> Iter<str> from Alloc needs Alloc { yield "{s} made" }\n',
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
SHOWN = {
    "block": ("", "({ c })"),
    "named": ("let d = c; ", "d"),
    "branch": ("", "(if (1u32 == 1) { c } else { c })"),
    "match": ("", "(match (1u32 == 1) { true => c, false => c })"),
    "struct": ("let d = S { x: c }; ", "d.x"),
    "tuple": ("let (d, _) = (c, 1u8); ", "d"),
    "list": ("let d = [c]; ", "d[0]"),
    "given back": ("", "alike(c)"),
    "closure gives": ("let d = || c; ", "d()"),
    "loop value": ("", "(loop { break c })"),
    "later": ("let d: Y; d = c; ", "d"),
    "slice": ("", "c[..]"),
    "slice named": ("let d = c[..]; ", "d"),
}
OLD_WAYS = len(WAYS)
WAYS |= {
    "task": "Io.scope(|mut tasks| { tasks.spawn(|| { DO(E) }) })",
    "task that is waited for": "let k = Io.spawn(|| { DO(E) }); Io.wait(move k)",
    "function that yields": "for _ in fills(C, E) { }",
}
ONLY_COPIES = {"struct", "tuple", "list", "given back", "later"}
FOUND = {
    "place named": ("let d = P; ", "d"),
    "place given back": ("", "alike(P)"),
    "place in a struct": ("let d = S { x: P }; ", "d.x"),
    "place of a loop": ("for d in [P] { ", "d"),
    "place of an iterator": ("for d in [P].iter().map(|k| k) { ", "d"),
    "place by match": ("match P { d => { ", "d"),
}
CHANGED = {
    "named": ("let d = mut c; ", "d"),
    "place named": ("let d = mut P; ", "d"),
    "place of a trait named": ("let d = mut P; ", "d"),
}
FILLED = {
    "put": "put(mut P, E)",
    "replace": "let _ = replace(mut P, E)",
    "swap": "var o = E; swap(mut P, mut o)",
}
AIMED_WAYS = ["task", "here", "named", "each of a loop", "closure", "closure gives", "function", "two functions"]
CALLS = ("function", "two functions", "function that yields")
BY_DESIGN = {"closure argument"}
SHOWS_ITS_CALLER = {p for p, x in PLACES.items() if x[0].startswith("fn(")}
TOLD = ["right", "both", "other", "none"]
NOT_YET = [
    "Lock and Once of a type that borrows: the type rules it out",
    "what a service lends as an open T, and a cell that a service hands out: texts_of_services.py",
    "raw memory in trusted code",
]


def parts(place):
    return re.match(r"(.*?)(\.set\(.*|\.send\(.*|\.change\(.*|\.spawn\(.*|\.start\(.*|\.push\(.*|\.insert\(.*|\.take\(.*| = .*)$", PLACES[place][2]).groups()


def targets(place):
    ty = PLACES[place][0]
    if ty.startswith("fn("):
        return
    found, rest = parts(place)
    if not ty.startswith("mut ") and ty != "self mut":
        lent = place in LENT
        yield from (("shown", t) for t in SHOWN if (not t.startswith("slice") or place == "cells in a list") and not (lent and t in ONLY_COPIES))
        yield from (("found", t) for t in FOUND if found != "c" and (place not in LENT or "channel" not in place or t in ("place named", "place by match")))
    else:
        yield "changed", "named"
        if found not in ("c", "self"):
            yield "changed", "place of a trait named" if "()" in found else "place named"
        if rest.startswith(" = "):
            yield from (("filled", t) for t in FILLED if t != "put" or place not in COPIES)


def aimed(store, place, target, ty):
    if not target:
        return store
    kind, name = target
    root = "self" if place.startswith("self") else "c"
    word = lambda new, t: re.sub(rf"\b{root}\b", lambda _: new, t)
    found, rest = parts(place)
    if kind == "filled":
        return "{ " + FILLED[name].replace("P", found).replace("E", rest.removeprefix(" = ")) + " }"
    before, new = {"shown": SHOWN, "found": FOUND, "changed": CHANGED}[kind][name]
    if "P" in before + new:
        done = before.replace("P", found) + new.replace("P", found) + (rest if store.endswith(rest) else "")
    else:
        done = word(root, before).replace(" c", " " + root).replace("[c]", f"[{root}]").replace("(c,", f"({root},").replace("Y", "K<V>" if ty.startswith("self") else ty) + word(re.sub(r"\bc\b", root, new), store)
    return "{ " + done + " }" * (1 + before.count("{ ") - before.count(" }"))


def names(open_):
    for place, origin, way, told in itertools.product(PLACES, ORIGINS, WAYS, TOLD):
        if is_made(place, origin, way, told, open_):
            yield place, origin, way, told, open_, None
    for place in PLACES:
        for target, origin, way, told in itertools.product(list(targets(place)), ORIGINS, AIMED_WAYS, ["right", "other", "none"]):
            by_function = way in CALLS
            if is_made(place, origin, way, told, open_) and not (by_function and target[0] in ("found", "filled") or by_function and target[1].startswith("place")):
                yield place, origin, way, told, open_, target


def is_made(place, origin, way, told, open_):
    kind, bound = kind_of(place, origin), ORIGINS[origin][2]
    if not open_ and origin in ONLY_OPEN or origin == "result of a task" and place in ("lock", "lock of a list") or origin == "in a lock" and way == "task that is waited for":
        return False
    return not (open_ and (bound == "str" or place in ONLY_TEXT) or kind == NEVER and told == "both" or place in SPAWNED and way in ("task", "function that yields") or way in CALLS and place.startswith("self"))


def cases():
    old = [set(list(d)[:n]) for d, n in ((PLACES, OLD_PLACES), (ORIGINS, OLD_ORIGINS), (WAYS, OLD_WAYS))]
    is_new = lambda c: any(x not in o for x, o in zip(c, old))
    return sorted([*names(True), *names(False)], key=lambda c: (is_new(c), c[5] is not None))


def kind_of(place, origin):
    kind = ORIGINS[origin][0]
    return MADE if place in COPIES and origin != "inner provide" else kind


def needs_of(place, origin, way):
    needs = ["Alloc"]
    if "channel" in place or place in SPAWNED - {"threads"} or origin in ("received", "result of a task") or "task" in way:
        needs.append("Io")
    if place in ("tasks", "list of tasks"):
        needs.append("Out")
    if origin == "service":
        needs.append("Names")
    return needs


def program(case, ends):
    place, origin, way, told, open_, target = case
    ty, holds, store, setup, given, read = PLACES[place]
    needs = needs_of(place, origin, way)
    is_extra = len(needs) > 1 or place in list(PLACES)[OLD_PLACES:] or origin in list(ORIGINS)[OLD_ORIGINS:] or way in list(WAYS)[OLD_WAYS:]
    kind, params, bound, of, value, arg, link = ORIGINS[origin]
    kind = kind_of(place, origin)
    link = "Alloc" if kind == MADE else link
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
        said = "(e, Alloc)" if place in COPIES else "e"
        low = fill(f"fn low{head}({c} from {said}, e: V) needs Alloc {{ {store.replace('E', 'e')} }}\n")
        low += fill(f"fn mid{head}({c} from {said}, e: V) needs Alloc {{ low({'mut ' if is_mut else ''}c, e) }}\n")
        low += fill(f"fn fills{head}({c} from {said}, e: V) -> Iter<u32> needs Alloc {{ {store.replace('E', 'e')}; yield 1 }}\n") if way == "function that yields" else ""
        given_on = "mut c" if is_mut else "c"
        name, end = ("fills", " { }") if way == "function that yields" else (body.split("(")[0], "")
        begin = "for _ in " if end else ""
        body = f"{begin}{name}({given_on}, E){end}" if not target else "{ " + (CHANGED if is_mut else SHOWN)[target[1]][0].replace("Y", ty) + f"{name}({'mut ' if is_mut else ''}{(CHANGED if is_mut else SHOWN)[target[1]][1]}, E)" + " }"
    body = re.sub(r"DO\((.*?)\)(?=$| \}|;)", lambda m: aimed(store, place, target, ty).replace("E", m[1]), body) if "DO" in body else body
    body = fill(re.sub(r"\bE\b", lambda _: value, body)).replace("s0", "(1u32 == 1)")
    body = AROUND.get(origin, "BODY").replace("BODY", body)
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
    if origin == "service":
        call = "provide Names = Board { t: x }; " + call
    first = {"QUEUE": "let q: Channel<str> = Channel.new(4); q.send(x) else {}; ", "CELL": "let r = Ref.new(x); ", "OBJECTS": "let all: [any Gives<str>; 1] = [W { t: x }]; ", "ITER": "let one = [x]; var all = one.iter().map(|k| k); "}.get(arg.split(",")[0], "")
    call = first + call.replace("ARG", arg.replace("QUEUE", "q").replace("CELL", "r").replace("OBJECTS", "all").replace("ITER", 'mut all, "none"').replace("X", "x"))
    junk = '{ provide Alloc = Arena(1.kib); let q = "qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq {n}"; Out.println(q) }; let z = "zzzzzzzzzzzzzzzzz {n}".to_string()'
    if not ends:
        work = f"{text}; {setup}; {call}"
    elif kind in (PARAM, SERVICE):
        work = f'{setup}; {{ let own = "abc and more {{n}}".to_string(); let x = own[..]; {call} }}'
    else:
        work = f"{text}; {setup}; {{ provide Alloc = Arena(1.kib); {call} }}"
    if place in RUNNING:
        begin = f"{text}; " if not ends or kind == MADE else ""
        if not ends:
            kept, calls = kept_outside(call, fill(params))
            begin, work = begin + kept, f"{text}; {kept}{setup}; {calls}"
        work = begin + f"{'threads' if place == 'threads' else 'Io.scope'}(|mut h| {{ {work.removeprefix(begin).removeprefix('; ')}; {junk} }}){'' if place == 'threads' else ' else {}'}; let z = \"zzzz {{n}}\".to_string()"
        junk = "{}"
    whole = HEAD + (EXTRA if is_extra else "") + MORE.get(origin, "") + low + fn
    has_io = "Io" in needs or "receive_now" in read
    io, start = (", Io", "provide Io = TaskIo.new(); ") if has_io else ("", "")
    if len(needs) > 1:
        at = len(HEAD) + (len(EXTRA) if is_extra else 0) + len(MORE.get(origin, ""))
        whole = whole[:at] + whole[at:].replace("needs Alloc {", "needs " + ", ".join(needs) + " {")
    return whole + f"fn work(n: u32) needs Alloc, Out{io} {{ {work}; {junk}; let seen = {read}; Out.println(\"|{{seen}} {{z}}\") }}\nfn main() needs Out {{ provide Alloc = Heap {{}}; {start}work(3) }}\n"


def has_to_be_refused(case, why):
    place, origin, way = case[:3]
    if place not in RUNNING:
        return False
    shares_a_variable = way == "changed"
    is_of_one_thread = why.startswith(("E0514", "E0518"))
    is_not_said = why.startswith("E0505 this stores a view from ") and kind_of(place, origin) == MADE
    runs_alone = origin in ("callback", "callback of a value", "iterator")
    ends_with_its_statement = origin == "text" and way in CALLS
    return shares_a_variable or is_of_one_thread or is_not_said or runs_alone or ends_with_its_statement


def kept_outside(call, params):
    types = [q.split(": ", 1)[1] for q in re.findall(r"(?:<[^<>]*(?:<[^<>]*>[^<>]*)*>|\([^()]*\)|[^,])+", params)]
    before, at, given = call.rpartition("t(mut h, ")
    names, kept = [], before.replace("provide Names = Board { t: x }; ", "")
    for one in re.findall(r"(?:\{[^{}]*(?:\{[^{}]*\}[^{}]*)*\}|\[[^\]]*\]|\"[^\"]*\"|[^,])+", given.removesuffix(")")):
        one = one.strip()
        if one[0] == "[" or re.match(r"[A-Z]\w* \{|\|\|", one):
            kept += f"let given{len(names)}{': ' + types[len(names)] if 'any ' in types[len(names)] else ''} = {one}; "
            one = f"given{len(names)}"
        names.append(one)
    return kept, before[len(kept.split("let given")[0]):] + at + ", ".join(names) + ")"


def run(text, name, how):
    path = KEEP / name
    path.write_text(text)
    got = subprocess.run([DREAM, *how, str(path)], capture_output=True, stdin=subprocess.DEVNULL, env={**os.environ, "NO_COLOR": "1", "DREAM_CLOSES": "always"})
    path.unlink()
    said = (got.stdout + got.stderr).decode(errors="replace")
    codes = re.findall(r"\.dream:\d+:\d+: error (E\d+): (.*)", said)
    if codes:
        is_borrow = all(c[0].startswith("E05") or c[0] == "E0208" for c in codes)
        return ("refused" if is_borrow else "no program"), " ".join(codes[0]), codes
    if "|abc " in said and "zzzz 3" in said:
        return "right", "", []
    return "wrong", said[-160:], []


def one(job):
    i, case = job
    how = ["run", "--debug" if case[0] == "threads" else "--interp", "--no-cache"]
    good = run(program(case, False), f"{i}-good.dream", how)
    bad = run(program(case, True), f"{i}-bad.dream", how) if good[0] != "no program" else good
    return i, case, good, bad


def main():
    every = cases()
    if len(sys.argv) > 2 and sys.argv[1] == "show":
        print(program(every[int(sys.argv[2])], len(sys.argv) > 3))
        return
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    jobs = [(i, c) for i, c in enumerate(every) if i % of == part and (c[5] or not os.environ.get("AIMED")) and c[0] in (os.environ.get("ONLY_AT") or c[0]) and (os.environ.get("ABOUT") or "") in f"{c[0]}, {c[1]}, {c[2]}"]
    KEEP.mkdir(parents=True, exist_ok=True)
    seen, open_ones, broken, refused = collections.Counter(), [], [], []
    all_seen = []
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for i, case, good, bad in pool.map(one, jobs):
            place, origin, way, told, open_, _ = case
            kind = kind_of(place, origin)
            seen["combinations"] += 1
            all_seen.append((i, case, good[0], good[1], bad[0]))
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
            elif told in ("right", "both") and kind not in (NEVER, SERVICE) and good[0] == "refused" and way not in BY_DESIGN and (open_ or place not in SHOWS_ITS_CALLER):
                if has_to_be_refused(case, good[1]):
                    seen["has to be refused"] += 1
                else:
                    refused.append((i, case, good[1]))
    if os.environ.get("KEEP_ALL"):
        json.dump(all_seen, open(os.environ["KEEP_ALL"], "w"))
    print(dict(seen))
    print("places", len(PLACES), "origins", len(ORIGINS), "ways", len(WAYS), "said", len(TOLD))
    for line in NOT_YET:
        print("not made here:", line)
    show = int(os.environ.get("SHOW") or 10)
    for title, all_ in (("OPEN", open_ones), ("BROKEN", broken), ("RIGHT BUT REFUSED", refused)):
        print(title, len(all_))
        for at, what in enumerate(("place", "origin", "way", "said", "open type", "target")):
            print("   ", what, collections.Counter(str(x[1][at]) for x in all_).most_common(30))
        if title != "OPEN":
            why = collections.defaultdict(list)
            for x in all_:
                why[re.sub(r"`[^`]*`", "..", x[-1])[:110]].append(x)
            for w, xs in sorted(why.items(), key=lambda x: -len(x[1]))[:show]:
                print("   ", len(xs), w, [(x[0], x[1][:4], x[1][5]) for x in xs[:2]])
        else:
            for x in all_[:show]:
                print("   ", *x)
    sys.exit(bool(open_ones or broken))


if __name__ == "__main__":
    main()
