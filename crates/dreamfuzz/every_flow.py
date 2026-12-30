import itertools
import os
import re
import zlib

import what_tasks_show as base

OWN = """@trusted
use std.alloc.{Alloc, Heap}

pub struct Marked { pub heap: Heap, pub id: usize }

impl Marked {
    fn check(self, p: ptr<u8>, front: usize, size: usize) {
        let first = p.at(p.address() - front).cast<usize>()
        if first.load() != self.id { panic("a block of {first.load()} given to {self.id}") }
        if first.add(1).load() != size { panic("a block of {first.add(1).load()} bytes given back as {size}") }
    }
}

impl Alloc for Marked {
    fn alloc(mut self, size: usize, align: usize) -> ptr<u8> {
        let front = align.max(16)
        let p = self.heap.alloc(size + front, front)
        p.cast<usize>().store(self.id)
        p.cast<usize>().add(1).store(size)
        p.add(front)
    }
    fn grow(mut self, p: ptr<u8>, old: usize, new: usize, align: usize) -> ptr<u8> {
        let front = align.max(16)
        self.check(p, front, old)
        let q = self.heap.grow(p.at(p.address() - front), old + front, new + front, front)
        q.cast<usize>().add(1).store(new)
        q.add(front)
    }
    fn free(mut self, p: ptr<u8>, size: usize, align: usize) {
        let front = align.max(16)
        self.check(p, front, size)
        p.at(p.address() - front).cast<usize>().store(0)
        self.heap.free(p.at(p.address() - front), size + front, front)
    }
    fn alloc_zeroed(mut self, size: usize, align: usize) -> ptr<u8> {
        let front = align.max(16)
        let p = self.heap.alloc_zeroed(size + front, front)
        p.cast<usize>().store(self.id)
        p.cast<usize>().add(1).store(size)
        p.add(front)
    }
}
"""

GENERIC = """use marked.Marked
use std.alloc.{Arena, Heap}
use std.lock.Lock
use std.refs.Ref
use std.task.{Io, TaskIo}

const SAID: str = "a text of its own: 7"
struct Of { t: str, n: usize }
struct Two { own: String, t: str }
struct Hold<T> { x: T }
struct Sure<T> { f: move fn() -> T }
struct Plain {}
enum Carries<T> { With(T) }
trait Named { fn name(self) -> str }
impl Named for Of { fn name(self) -> str { self.t } }
impl Named for Two { fn name(self) -> str { self.t } }
@noinline fn one() -> usize { 1 }
@noinline fn text(n: usize) -> String needs Alloc { "a text of its own: {n}" }
@noinline fn noise()
    needs Alloc
{
    var all: Vec<String> = []
    for i in 0..12usize { all.push("################ {i}") }
    for i in 0..6usize { all.push("############################ {i}") }
    assert all.len == 18
}
fn never<T>() -> T { panic("none") }
fn same<T>(move x: T) -> T { x }
@noinline fn same_far<T>(move x: T) -> T { x }
fn out_of<T>(move w: Hold<T>) -> T { w.x }
fn lent<T>(f: fn() -> T) -> T { f() }
fn by_name<T>(move f: move fn() -> T) -> T { f() }
fn called<T, E>(f: fn() -> T fails E) -> T fails E { f()? }
fn failing<T>(move x: T) -> T fails Carries<T> { fail Carries.With(move x) }
fn through<T>(move x: T) -> T fails Carries<T> { failing(move x)? }
fn fill<T>(mut o: Option<T> from x, move x: T) { o = Some(move x) }
fn filled<T>(f: fn(mut Option<T>)) -> T { var o: Option<T> = None; f(mut o); (move o) else { panic("none") } }
fn none_of<T>() -> Option<T> { None }
fn each_once<T>(move x: T) -> Iter<T> { yield move x }
fn mapped<T, U>(move x: T, f: once fn(move T) -> U) -> U { f(move x) }
trait Gives<T> { fn give(move self) -> T }
impl<T> Gives<T> for Hold<T> { fn give(move self) -> T { self.x } }
fn by_a_giver<T, G: Gives<T>>(move g: G) -> T { g.give() }
trait Shows<T> { fn show(self) -> T }
impl<T: Copy> Shows<T> for Hold<T> { fn show(self) -> T { self.x } }
fn by_any<T>(g: any Shows<T>) -> T { g.show() }
trait Fails<T> { fn refuse(move self) -> T fails Carries<T> }
impl<T> Fails<T> for Hold<T> { fn refuse(move self) -> T fails Carries<T> { fail Carries.With(move self.x) } }
fn by_a_refusal<T, G: Fails<T>>(move g: G) -> T fails Carries<T> { g.refuse()? }
trait Keeps<T> { fn keep(mut self from x, move x: T) }
impl<T> Keeps<T> for Hold<Option<T>> { fn keep(mut self from x, move x: T) { self.x = Some(move x) } }
fn kept_by<T, K: Keeps<T>>(mut k: K from x, move x: T) { k.keep(move x) }
fn kept_by_any<T>(mut k: any Keeps<T> from x, move x: T) { k.keep(move x) }
trait Fills<T> { fn put_in(self, mut o: Option<T> from x, move x: T) }
impl<T> Fills<T> for Plain { fn put_in(self, mut o: Option<T> from x, move x: T) { o = Some(move x) } }
trait Makes<T> { fn make(self) -> T needs Alloc }
fn by_a_maker<T, M: Makes<T>>(m: M) -> T needs Alloc { m.make() }
fn by_any_maker<T>(m: any Makes<T>) -> T needs Alloc { m.make() }
"""
OF_A_TYPE = """service Room_W { fn give() -> T; fn refuse() -> T fails Carries<T> }
impl Room_W for Hold<T> { fn give(self) -> T { self.x } fn refuse(self) -> T fails Carries<T> { fail Carries.With(move self.x) } }
"""
MADE_OF_A_TYPE = """service Shop_W { fn make() -> T needs Alloc; fn refuse() -> T needs Alloc fails Carries<T> }
impl Shop_W for Plain { fn make(self) -> T needs Alloc { MAKE } fn refuse(self) -> T needs Alloc fails Carries<T> { fail Carries.With(MAKE) } }
impl Makes<T> for Plain { fn make(self) -> T needs Alloc { MAKE } }
fn makes_W() -> T needs Alloc { MAKE }
"""
SAYS = 'R == SAID'
CONTENTS = {
    "a view": ("let t = text(7)", "t[..]", "str", SAYS),
    "a view of an array": ("let p = [6u64, 7]", "p[..]", "[u64]", "R[one()] == 7"),
    "a view in a struct": ("let t = text(7)", "Of { t: t[..], n: 1 }", "Of", SAYS.replace("R", "R.t")),
    "a view and an owner": ("let t = text(7)", "Two { own: text(8), t: t[..] }", "Two", SAYS.replace("R", "R.t")),
    "a list of views": ("let t = text(7)", "[t[..]].to_vec()", "Vec<str>", SAYS.replace("R", "R[0]")),
    "a closure over a view": ("let t = text(7); let v = t[..]", "{ let g: move fn() -> str = move || v; g }", "move fn() -> str", SAYS.replace("R", "R()")),
    "a view behind any": ("let t = text(7)", "{ let g: any Named = Of { t: t[..], n: 1 }; g }", "any Named", SAYS.replace("R", "R.name()")),
    "a view in a set list of pairs": ("let t = text(7)", "(1usize, t[..])", "(usize, str)", SAYS.replace("R", "R.1")),
    "a new text": ("", "text(7)", "String", SAYS),
    "a new cell": ("", "Ref.new(7u64)", "Ref<u64>", "R.get() == 7"),
    "a new list": ("", "{ let l: Vec<String> = [text(8), text(7)]; l }", "Vec<String>", SAYS.replace("R", "R[1]")),
    "a closure that owns": ("", "{ let u = text(7); let g: move fn() -> usize = move || u.len; g }", "move fn() -> usize", "R() == SAID.len"),
    "a map": ("", "{ var m: Map<usize, String> = Map.new(); m.insert(7, text(7)); m }", "Map<usize, String>", "(R.get(7) is Some(y) && y == SAID)"),
}
COPIED = {"a view", "a view of an array", "a view in a struct", "a view in a set list of pairs", "a new cell"}
NEW = {"a new text", "a new cell", "a new list", "a closure that owns", "a map"}
NONE = 'panic("none")'
TAKE = lambda o: f"{{ if {o} is Some(x) {{ x }} else {{ {NONE} }} }}"
FROM = {
    "itself": ("", "V"),
    "a name": ("let a = V", "move a"),
    "a field": ("let w = Hold { x: V }", "out_of(move w)"),
    "a field, copied": ("let w = Hold { x: V }", "w.x"),
    "an element": ("var l: Vec<T> = [V]", "l.remove(0)"),
    "an element, copied": ("let l: Vec<T> = [V]", "l[0]"),
    "a list in turn": ("let l: Vec<T> = [V]", "{ var o: Option<T> = None; for x in move l { o = Some(move x) }; (move o) else { NONE } }"),
    "a pair": ("", "{ let (_, b) = (1usize, V); b }"),
    "a map": ("var m: Map<usize, T> = Map.new(); m.insert(1, V)", "(m.remove(1) else { NONE })"),
    "a function": ("", "same(V)"),
    "a function far away": ("", "same_far(V)"),
    "a method of a trait": ("", "by_a_giver(Hold { x: V })"),
    "a method of any": ("let g: any Shows<T> = Hold { x: V }", "g.show()"),
    "any, lent": ("let w = Hold { x: V }", "by_any(w)"),
    "a service": ("provide Room_W = Hold { x: V }", "Room_W.give()"),
    "a service that makes": ("provide Shop_W = Plain {}", "Shop_W.make()"),
    "an error of a service that makes": ("provide Shop_W = Plain {}", "(Shop_W.refuse() catch { Carries.With(x) => x })"),
    "a trait that makes": ("", "by_a_maker<T, Plain>(Plain {})"),
    "any that makes": ("let g: any Makes<T> = Plain {}", "by_any_maker(g)"),
    "a function that makes": ("", "makes_W()"),
    "an error of a service": ("provide Room_W = Hold { x: V }", "(Room_W.refuse() catch { Carries.With(x) => x })"),
    "a callback of a service": ("provide Asks_W = Plain {}", "Asks_W.ask(|| V)"),
    "an error of a callback of a service": ("provide Asks_W = Plain {}", "(Asks_W.refuse(|| V) catch { Carries.With(x) => x })"),
    "an error of a trait": ("", "(by_a_refusal(Hold { x: V }) catch { Carries.With(x) => x })"),
    "an error": ("", "(failing(V) catch { Carries.With(x) => x })"),
    "an error through ?": ("", "(match try through(V) { Err(Carries.With(x)) => x, Ok(_) => NONE })"),
    "an error of a callback": ("", "(called(|| { if one() == 1 { fail Carries.With(V) }; never<T>() }) catch { Carries.With(x) => x })"),
    "an error of a task": ("", "(Io.wait(Io.spawn(|| { if one() == 1 { fail Carries.With(V) }; never<T>() })) catch { Carries.With(x) => x })"),
    "a callback": ("", "lent(|| V)"),
    "a callback by its name": ("let f = || V", "f()"),
    "what a callback fills": ("", "filled(|mut given| { given = Some(V) })"),
    "a kept closure": ("let k: Sure<T> = Sure { f: move || V }", "(k.f)()"),
    "a kept closure, lent": ("let f: move fn() -> T = move || V", "by_name(move f)"),
    "a closure over it": ("let a = V", "by_name(move || a)"),
    "a task": ("", "Io.wait(Io.spawn(|| V))"),
    "both": ("", "Io.both(|| V, || 1usize).0"),
    "race": ("", "Io.race(|| V, || V)"),
    "a channel": ("let c: Channel<T> = Channel.new(1); try c.send(V)", TAKE("(c.receive() else { None })")),
    "a cell": ("let c: Ref<T> = Ref.new(V)", "c.get()"),
    "a lock": ("let c = Lock.new(V)", "(move c).end()"),
    "an iterator": ("", "{ var o: Option<T> = None; for x in each_once(V) { o = Some(move x) }; (move o) else { NONE } }"),
    "map of an option": ("", "(Some(1usize).map(|_| V) else { NONE })"),
    "else": ("", "(none_of<T>() else { V })"),
    "take": ("var o = Some(V)", "(o.take() else { NONE })"),
    "replace": ("var o = Some(V)", "(replace(mut o, None) else { NONE })"),
    "swap": ("var o = Some(V); var q: Option<T> = None; swap(mut o, mut q)", "((move q) else { NONE })"),
    "a mut parameter": ("var o: Option<T> = None; fill(mut o, V)", "((move o) else { NONE })"),
    "what a callback is given": ("", "mapped(V, |move x| x)"),
}
WAYS = {
    "straight": "X",
    "if": f"(if one() == 1 {{ X }} else {{ {NONE} }})",
    "else": f"(if one() == 2 {{ {NONE} }} else {{ X }})",
    "match": f"(match one() {{ 1 => X, _ => {NONE} }})",
    "break": "loop { break X }",
    "a block": "{ let y = X; y }",
    "a loop in a loop": "loop { let y = loop { break X }; break y }",
    "an option": f"(match Some(X) {{ Some(y) => y, None => {NONE} }})",
}
O = "var out: Option<T> = None"
IN = "out is Some(r) && LOOK(r)"
INTO = {
    "a variable": (O, "{ SET; out = Some(X) }", IN),
    "a block": ("", "let r = { SET; X }", "LOOK(r)"),
    "a block, in an option": ("", "let out = { SET; Some(X) }", IN),
    "a loop": ("", "let r = loop { SET; break X }", "LOOK(r)"),
    "a branch": ("", "let r = if one() == 1 { SET; X } else { NONE }", "LOOK(r)"),
    "a match": ("", "let r = match one() { 1 => { SET; X }, _ => NONE }", "LOOK(r)"),
    "else": ("", "let r = none_of<T>() else { SET; X }", "LOOK(r)"),
    "catch": ("", "let r = (failing<usize>(3) catch { Carries.With(_) => { SET; let y = X; if one() == 1 { out = Some(move y) }; 1usize } })", IN),
    "a closure": ("", "let f = || { SET; X }; let r = f()", "LOOK(r)"),
    "a callback": ("", "let r = lent(|| { SET; X })", "LOOK(r)"),
    "a kept closure": ("", "let r = by_name(move || { SET; X })", "LOOK(r)"),
    "a return": ("", "let r = lent(|| { SET; if one() == 1 { return X }; NONE })", "LOOK(r)"),
    "an error of a callback": ("", "let r = called(|| { SET; if one() == 1 { fail Carries.With(X) }; never<T>() }) catch { Carries.With(x) => x }", "LOOK(r)"),
    "an error through ?": ("", "let r = match try called(|| { called(|| { SET; if one() == 1 { fail Carries.With(X) }; 1usize })? }) { Err(Carries.With(x)) => x, Ok(_) => NONE }", "LOOK(r)"),
    "an error that ? hands on": ("", "let r = called(|| { SET; let y: T = failing(X)?; y }) catch { Carries.With(x) => x }", "LOOK(r)"),
    "an error of a task": ("", "let r = Io.wait(Io.spawn(|| { SET; if one() == 1 { fail Carries.With(X) }; never<T>() })) catch { Carries.With(x) => x }", "LOOK(r)"),
    "a task": ("", "let r = Io.wait(Io.spawn(|| { SET; X }))", "LOOK(r)"),
    "both": ("", "let (r, _) = Io.both(|| { SET; X }, || 1usize)", "LOOK(r)"),
    "what a task fills": (O, "Io.both(|| { SET; out = Some(X) }, || {})", IN),
    "what a callback fills": (O, "lent(|| { SET; out = Some(X) })", IN),
    "what a closure outside fills": (O, "{ let feed = |move x: T| { out = Some(move x) }; { SET; feed(X) } }", IN),
    "a callback's mut": ("", "let r = filled(|mut own| { SET; own = Some(X) })", "LOOK(r)"),
    "a mut parameter": (O, "{ SET; fill(mut out, X) }", IN),
    "a field": ("var out: Hold<Option<T>> = Hold { x: None }", "{ SET; out.x = Some(X) }", IN.replace("out", "out.x")),
    "an element": ("var out: Vec<Option<T>> = [None]", "{ SET; out[0] = Some(X) }", IN.replace("out", "out[0]")),
    "pushed": ("var out: Vec<T> = []", "{ SET; out.push(X) }", "LOOK(out[0])"),
    "a map": ("var out: Map<usize, T> = Map.new()", "{ SET; out.insert(1, X) }", "out.get(1) is Some(r) && LOOK(r)"),
    "a method that keeps": ("var out: Hold<Option<T>> = Hold { x: None }", "{ SET; out.keep(X) }", IN.replace("out", "out.x")),
    "a trait that keeps": ("var out: Hold<Option<T>> = Hold { x: None }", "{ SET; kept_by(mut out, X) }", IN.replace("out", "out.x")),
    "any that keeps": ("var out: Hold<Option<T>> = Hold { x: None }", "{ SET; kept_by_any(mut out, X) }", IN.replace("out", "out.x")),
    "a trait that fills": (O, "{ SET; Plain {}.put_in(mut out, X) }", IN),
    "any that fills": (O, "{ SET; let g: any Fills<T> = Plain {}; g.put_in(mut out, X) }", IN),
    "a cell": ("let out: Ref<Option<T>> = Ref.new(None)", "{ SET; out.set(Some(X)) }", IN.replace("out", "out.get()")),
    "a lock": ("let out: Lock<Option<T>> = Lock.new(None)", "{ SET; out.change(|mut own| { own = Some(X) }) }", "out.read(|o| o is Some(r) && LOOK(r))"),
    "a channel": ("let out: Channel<T> = Channel.new(1)", "{ SET; try out.send(X) }", "(out.receive() else { None }) is Some(r) && LOOK(r)"),
    "a service that keeps": ("provide Shelf_W = Hold { x: None }", "{ SET; Shelf_W.keep(X) }", "Shelf_W.take() is Some(r) && LOOK(r)"),
    "a service that fills": ("provide Asks_W = Plain {}; " + O, "{ SET; Asks_W.put_in(mut out, X) }", IN),
    "a callback given to a service": ("provide Asks_W = Plain {}", "let r = Asks_W.ask(|| { SET; X })", "LOOK(r)"),
    "an error of a callback given to a service": ("provide Asks_W = Plain {}", "let r = Asks_W.refuse(|| { SET; X }) catch { Carries.With(x) => x }", "LOOK(r)"),
    "swap": (O, "{ SET; var q = Some(X); swap(mut out, mut q) }", IN),
    "replace": (O, "{ SET; let _ = replace(mut out, Some(X)) }", IN),
    "a kept closure's own": ("var out: Option<Sure<T>> = None", "{ SET; let a = X; out = Some(Sure { f: move || a }) }", "out is Some(k) && { let r = (k.f)(); LOOK(r) }"),
    "a function": ("fn FN() -> T needs Alloc, Io { SET; X }", "let r = FN()", "LOOK(r)"),
    "an early return": ("fn FN() -> T needs Alloc, Io { SET; if one() == 1 { return X }; NONE }", "let r = FN()", "LOOK(r)"),
    "an error of a function": ("fn FN() -> usize needs Alloc, Io fails Carries<T> { SET; if one() == 1 { fail Carries.With(X) }; 1 }", "let r = match try FN() { Err(Carries.With(x)) => x, Ok(_) => NONE }", "LOOK(r)"),
    "? of a function": ("fn FN() -> T needs Alloc, Io fails Carries<T> { SET; failing(X)? }", "let r = FN() catch { Carries.With(x) => x }", "LOOK(r)"),
    "yielded": ("fn FN() -> Iter<T> needs Alloc { SET; yield X }", "var out: Option<T> = None; for x in FN() { out = Some(move x) }", IN),
    "a mut parameter of a function": ("fn FN(mut out: Option<T>) needs Alloc, Io { SET; out = Some(X) }", "var out: Option<T> = None; FN(mut out)", IN),
    "a method of a trait": ("struct S_FN {} trait T_FN { fn give(self) -> T needs Alloc, Io } impl T_FN for S_FN { fn give(self) -> T needs Alloc, Io { SET; X } }", "let g: any T_FN = S_FN {}; let r = g.give()", "LOOK(r)"),
    "an error of a trait": ("struct S_FN {} trait T_FN { fn give(self) -> usize needs Alloc, Io fails Carries<T> } impl T_FN for S_FN { fn give(self) -> usize needs Alloc, Io fails Carries<T> { SET; if one() == 1 { fail Carries.With(X) }; 1 } }", "let g: any T_FN = S_FN {}; let r = match try g.give() { Err(Carries.With(x)) => x, Ok(_) => NONE }", "LOOK(r)"),
    "a method of a service": ("struct S_FN {} service T_FN { fn give() -> T needs Alloc, Io } impl T_FN for S_FN { fn give(self) -> T needs Alloc, Io { SET; X } }", "provide T_FN = S_FN {}; let r = T_FN.give()", "LOOK(r)"),
    "an error of a service": ("struct S_FN {} service T_FN { fn give() -> usize needs Alloc, Io fails Carries<T> } impl T_FN for S_FN { fn give(self) -> usize needs Alloc, Io fails Carries<T> { SET; if one() == 1 { fail Carries.With(X) }; 1 } }", "provide T_FN = S_FN {}; let r = match try T_FN.give() { Err(Carries.With(x)) => x, Ok(_) => NONE }", "LOOK(r)"),
}
ENDS = {
    "an arena": ("", "provide Alloc = Arena {}; "),
    "a heap": ("", "provide Alloc = Heap {}; "),
    "a block": ("", ""),
    "an arena after the owner": ("OWNER", "provide Alloc = Arena {}; "),
    "a block after the owner": ("OWNER", ""),
    "an arena after all": ("ALL", "provide Alloc = Arena {}; "),
}
MAKERS = {"a service that makes", "an error of a service that makes", "a trait that makes", "any that makes", "a function that makes"}
SHELVES = """service Shelf_W { fn keep(move x: T); fn take() -> Option<T> }
impl Shelf_W for Hold<Option<T>> { fn keep(mut self, move x: T) { self.x = Some(move x) } fn take(mut self) -> Option<T> { replace(mut self.x, None) } }
"""
ASKS = """service Asks_W { fn ask(f: fn() -> T) -> T; fn refuse(f: fn() -> T) -> T fails Carries<T>; fn put_in(mut o: Option<T> from x, move x: T) }
impl Asks_W for Plain { fn ask(self, f: fn() -> T) -> T { f() } fn refuse(self, f: fn() -> T) -> T fails Carries<T> { fail Carries.With(f()) } fn put_in(self, mut o: Option<T> from x, move x: T) { o = Some(move x) } }
"""
TYPES = [c[2] for c in CONTENTS.values()]


def written(text, t):
    if t.startswith("move fn"):
        text = re.sub(r"-> T(?= needs| fails)", "-> (T)", text)
    return re.sub(r"\bT\b", lambda _: t, re.sub(r"_W\b", f"_{TYPES.index(t)}", text))


HEAD = GENERIC + "".join(written(SHELVES + ASKS, t) for t in TYPES) + "".join(
    written(OF_A_TYPE, t) if name in COPIED - {"a new cell"} else written(MADE_OF_A_TYPE.replace("MAKE", make), t) if name in NEW else ""
    for name, (_, make, t, _) in CONTENTS.items()
)


UNDER = {"TaskIo": "provide Alloc = Heap {}; provide Io = TaskIo {}", "Marked": "provide Alloc = Marked { heap: Heap {}, id: 1 }; provide Io = TaskIo {}"}


def cases():
    only = os.environ.get("CASES_WITH") or ""
    n = 0
    for content, end, source, into in itertools.product(CONTENTS, ENDS, FROM, INTO):
        n += 1
        if "FN" in INTO[into][0] and "after" in end:
            continue
        if source in MAKERS and content not in NEW or source in ("a service", "an error of a service") and content not in COPIED - {"a new cell"}:
            continue
        if (source.endswith("copied") or source in ("a cell", "a method of any", "any, lent") or into == "a cell") and content not in COPIED:
            continue
        if not CONTENTS[content][0] and "after the owner" in end:
            continue
        if "lock" in (into[2:], source[2:]) and content not in NEW - {"a new cell"}:
            continue
        if into == "a kept closure's own" and content not in COPIED or into == "a kept closure" and "of a service" in source:
            continue
        if into == "a lock" and ("task" in source or source in ("both", "race")):
            continue
        for under in base.UNDER:
            case = (into, source, content, end, list(WAYS)[(n * 7 + n // 53) % len(WAYS)], under)
            if re.search(only, " | ".join(case)):
                yield case


def parts(case):
    into, source, content, end, way, under = case
    owner, value, t, seen = CONTENTS[content]
    before, x = FROM[source]
    kept, provide = ENDS[end]
    if under == "Marked":
        provide = re.sub(r"(Arena|Heap) \{\}", "Marked { heap: Heap {}, id: 2 }", provide)
    before, x = [re.sub(r"\bV\b", lambda _: value, y.replace("NONE", NONE)) for y in (before, x)]
    x = WAYS[way].replace("X", x)
    inner = [y for y in (owner, before) if y]
    first = []
    if kept:
        first, inner = (inner, []) if kept == "ALL" else (inner[:1], inner[1:])
    name = "f" + f"{zlib.crc32(repr(case).encode()):x}"
    decl, put, look = INTO[into]
    text = put.replace("SET; ", provide + "".join(s + "; " for s in inner)).replace("NONE", NONE)
    text = re.sub(r"\bX\b", lambda _: x, text)
    fn = ""
    if "FN" in decl:
        fn = decl.replace("SET; ", provide + "".join(s + "; " for s in inner)).replace("NONE", NONE)
        fn, decl = re.sub(r"\bX\b", lambda _: x, fn), ""
    text = "".join(s + "; " for s in [*first, decl] if s) + text
    look = re.sub(r"LOOK\((.*?)\)(?=$|\)| \})", lambda m: seen.replace("R", m[1], 1), look)
    if into == "catch":
        text = O + "; " + text
    fn, text = [re.sub(r"FN\b", name, written(s, t)) for s in (fn, f"{text}; noise(); let ok = {written(look, t)}")]
    return fn, text


def body(case):
    return parts(case)[1]


def line(i, case):
    fn, text = parts(case)
    return f'{fn} test "m{i}" {{ {base.UNDER[case[-1]]}; {text}; expect ok }}'


LENT_ONCE = {"what a closure outside fills"}
KEPT = {"a kept closure", "a kept closure, lent"}


def is_expected(case):
    into, source, content, end, way, _ = case
    is_made_there = end == "an arena after all" and FROM[source][0] != "" and source not in MAKERS
    if into == "a kept closure's own" and "arena" in end or into in ("pushed", "a map") and "arena" in end:
        return False
    if content in NEW:
        return end == "a block" or is_made_there
    if content in ("a list of views", "a view and an owner", "a closure over a view", "a view behind any"):
        return end == "a block after the owner" or is_made_there
    return "after" in end


class Silent:
    def __contains__(self, text):
        _, source, content, end, _, _ = text.split(" | ")
        return source in MAKERS and content == "a new cell" and end == "a block"


def is_fine(case):
    into, source, content, end, way, _ = case
    if content not in COPIED and "arena" in end and into in ("any that fills", "a service that fills") or content == "a view behind any" and into == "a callback's mut":
        return False
    if "channel" in (into[2:], source[2:]) or into in ("a cell", *LENT_ONCE) or "service" in source or source in KEPT or content == "a closure that owns" and "task" in source:
        return False
    if "arena" in end and (source in ("a cell", "a lock") or into == "a lock" or source == "a closure over it"):
        return False
    return is_expected(case)


base.UNDER, base.HEAD, base.cases, base.body, base.is_fine, base.is_expected, base.line, base.SILENT = UNDER, HEAD, cases, body, is_fine, is_expected, line, Silent()
base.ACCEPTS = {under: ["--accept-assume"] for under in UNDER}
base.NO_PROGRAM = "E(0[0-4]|0500|0512|0517)"
if __name__ == "__main__":
    base.KEEP.mkdir(parents=True, exist_ok=True)
    (base.KEEP / "marked.dream").write_text(OWN)
    base.main()
