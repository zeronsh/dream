import itertools
import os
import re

import what_tasks_show as base

HEAD = """use std.alloc.{Arena, Heap}
use std.mem.replace
use std.refs.Ref
use std.task.{Io, TaskIo}
struct Has { a: String, b: String }
struct Shown { part: str, n: usize }
struct Holds<F> { c: F }
fn text(n: usize) -> String needs Alloc { "text number {n}".to_string() }
fn told(t: str) -> usize { if t.starts_with("text number") { t.len } else { 0 } }
fn churn(n: usize) needs Alloc { let a = "zzzz zzzzzz {n}".to_string(); let b = "zzzz zzzzzz {n}".to_string(); assert a.len == b.len }
fn called<R>(move f: move fn() -> R, w: fn(R) -> usize) -> usize { let r = f(); w(r) }
fn passed<R>(move f: move fn() -> R, w: fn(R) -> usize) -> usize { called(move f, w) }
fn called_twice<R>(move f: move fn() -> R, w: fn(R) -> usize) -> usize { let a = f(); let b = f(); let n = w(a); w(b) + n * 0 }
fn in_a_struct<R>(move f: move fn() -> R, w: fn(R) -> usize) -> usize { let h = Holds { c: move f }; let r = (h.c)(); w(r) }
fn once_moved<R>(move f: (once fn() -> R), w: fn(R) -> usize) -> usize { let r = f(); w(r) }
fn lent_once<R>(f: once fn() -> R, w: fn(R) -> usize) -> usize { let r = f(); w(r) }
fn lent_many<R>(f: fn() -> R, w: fn(R) -> usize) -> usize { let r = f(); w(r) }
fn lent_box<R>(f: move fn() -> R, w: fn(R) -> usize) -> usize { let r = f(); w(r) }
fn second<R>(w: fn(R) -> usize, move f: move fn() -> R) -> usize { w(f()) }
fn two_readers<R>(move f: move fn() -> R, w: fn(R) -> usize, v: fn(R) -> usize) -> usize { let r = f(); v(f()) * 0 + w(r) }
fn mapped<R, Q>(move f: move fn() -> R, w: fn(R) -> Q) -> Q from w { w(f()) }
fn mapped_by_name<R, Q>(move f: move fn() -> R, w: fn(R) -> Q) -> Q from w { let g = move f; let r = g(); let q = w(r); q }
fn mapped_plain<R, Q>(move f: move fn() -> R, w: fn(R) -> Q) -> Q { w(f()) }
fn handed_out<R>(move f: move fn() -> R, w: fn(move (move fn() -> R)) -> usize) -> usize { w(move f) }
fn boxed<R>(move f: move fn() -> R) -> (move fn() -> R) from f { move f }
fn called_on<R>(r: R, w: fn(R) -> usize) -> usize { w(r) }
fn put_in<T>(mut l: Vec<T>, move x: T) needs Alloc { l.push(move x) }
fn by(f: once fn() -> usize) -> usize { f() }
impl<R> Holds<move fn() -> R> { fn shows(self, w: fn(R) -> usize) -> usize { w((self.c)()) } }
service Keep { fn put(t: str) }
struct Keeps { at: Ref<usize> }
impl Keep for Keeps { fn put(self, t: str) { self.at.set(t.len) } }
"""
TAKES = {
    "a text beside": ("let t = text(k); let w = text(k + 1)", "", "w"),
    "a text that it reads": ("let t = text(k); let w = text(k + 1)", "_ = t.len; ", "w"),
    "a field": ("let h = Has { a: text(k), b: text(k + 1) }", "", "h.b"),
    "an item": ("let l: Vec<String> = [text(k), text(k + 1)]", "_ = l.len; ", "l[1]"),
}
GIVES = {
    "a view": ("W[..]", "told(r)", "str", '""'),
    "a part of a view": ("W[0..11]", "told(r) + 2", "str", '""'),
    "a struct": ("Shown { part: W[..], n: 1 }", "told(r.part)", "Shown", 'Shown { part: "", n: 1 }'),
    "an option": ("Some(W[..])", 'told((r else { "" }))', "Option<str>", "None"),
    "a pair": ("(W[..], 1usize)", "told(r.0)", "(str, usize)", '("", 1usize)'),
    "two views": ("(W[..], W[0..11])", "told(r.0) + told(r.1) * 0", "(str, str)", '("", "")'),
    "a list": ("[W[..], W[..]].to_vec()", "told(r[1])", "Vec<str>", "[]"),
    "a number": ("told(W)", "r", "usize", "0usize"),
}
READS = {
    "reads": ("", "|r| LOOK", "0"),
    "reads, by names": ("", "|r| { let m = LOOK; let q = m; q }", "0"),
    "reads, and a number": ("let c = k", "|r| (LOOK) + c * 0", "0"),
    "reads, and a text": ("let c = text(k)", "|r| (LOOK) + c.len * 0", "0"),
    "reads, and a list": ("let c = [text(k)]", "|r| (LOOK) + c[0].len * 0", "0"),
    "reads, and makes a text": ("", "|r| { let u = text(k); (LOOK) + u.len * 0 }", "0"),
    "a list of its own": ("", "|r| { var own: Vec<TYPE> = []; own.push(MOVED); let r = own[0]; LOOK }", "0"),
    "keeps in a name": ("var kept: TYPE = NONE", "|r| { kept = MOVED; 13 }", "{ let r = kept; 13 - (LOOK) }"),
    "keeps by names": ("var kept: TYPE = NONE", "|r| { let q = MOVED; let z = q; kept = z; 13 }", "{ let r = kept; 13 - (LOOK) }"),
    "keeps in an option": ("var kept: Option<TYPE> = None", "|r| { kept = Some(MOVED); 13 }", "(if kept is Some(r) { 13 - (LOOK) } else { 99 })"),
    "keeps in a list": ("var kept: Vec<TYPE> = []", "|r| { kept.push(MOVED); 13 }", "{ let r = kept[0]; 13 - (LOOK) }"),
    "keeps in a field": ("var kept = Holds { c: Some(NONE) }", "|r| { kept.c = Some(MOVED); 13 }", "(if kept.c is Some(r) { 13 - (LOOK) } else { 99 })"),
    "keeps in a cell": ("let kept: Ref<Option<TYPE>> = Ref.new(None)", "|r| { kept.set(Some(MOVED)); 13 }", "(if kept.get() is Some(r) { 13 - (LOOK) } else { 99 })"),
    "keeps by replacing": ("var kept: TYPE = NONE", "|r| { _ = replace(mut kept, MOVED); 13 }", "{ let r = kept; 13 - (LOOK) }"),
    "keeps by a function": ("var kept: Vec<TYPE> = []", "|r| { put_in(mut kept, MOVED); 13 }", "{ let r = kept[0]; 13 - (LOOK) }"),
    "keeps by a closure": ("var kept: TYPE = NONE", "|r| { _ = by(|| { kept = MOVED; 1 }); 13 }", "{ let r = kept; 13 - (LOOK) }"),
    "tells a service": ("let at = Ref.new(0usize); provide Keep = Keeps { at: at }", '|r| { Keep.put("abc"); LOOK }', "at.get() * 0"),
}
CALLS = {
    "called": "called(move f, READ)",
    "passed": "passed(move f, READ)",
    "called twice": "called_twice(move f, READ)",
    "in a struct there": "in_a_struct(move f, READ)",
    "once": "once_moved(move f, READ)",
    "lent once": "lent_once(f, READ)",
    "lent": "lent_many(f, READ)",
    "a box lent": "lent_box(f, READ)",
    "second": "second(READ, move f)",
    "two readers": "two_readers(move f, READ, READ)",
    "mapped": "mapped(move f, READ)",
    "mapped, plain": "mapped_plain(move f, READ)",
    "handed out": "handed_out(move f, |move g| called_on(g(), READ))",
    "written": "called(CLOSURE, READ)",
    "written, lent": "lent_box(CLOSURE, READ)",
    "written, second": "second(READ, CLOSURE)",
    "written, mapped": "mapped(CLOSURE, READ)",
    "written, a method": "Holds { c: boxed(CLOSURE) }.shows(READ)",
    "in a struct": "{ let h = Holds { c: boxed(CLOSURE) }; h.shows(READ) }",
    "in a list": "{ let l = [Holds { c: boxed(CLOSURE) }]; l[0].shows(READ) }",
}
WHERE = {
    "one block": "{ let v = { let f = CLOSURE; HAS; let q = CALL; churn(k); q + (LATER) }; churn(k); n += v }",
    "its value": "{ let f = CLOSURE; HAS; n += CALL + (LATER); churn(k) }",
    "a block": "{ HAS; let v = { let f = CLOSURE; let q = CALL; churn(k); q + (LATER) * 0 }; churn(k); n += v + (LATER) }",
    "a loop": "{ HAS; for i in 0..2usize { TAKEN; { let f = CLOSURE; let q = CALL; churn(k); n += q } }; churn(k); n -= 13; n += (LATER) }",
    "below a Heap": "{ HAS; let v = { let f = CLOSURE; let q = { provide Alloc = Heap {}; CALL }; churn(k); q }; churn(k); n += v + (LATER) }",
    "below an Arena": "{ provide Alloc = Arena {}; HAS; let v = { let f = CLOSURE; let q = CALL; churn(k); q }; churn(k); n += v + (LATER) }",
}
GOES_ON = {
    "gives it on": "{ let r = { let f = CLOSURE; mapped(move f, |x| x) }; churn(k); n += LOOK }",
    "gives it on, by names there": "{ let r = { let f = CLOSURE; mapped_by_name(move f, |x| x) }; churn(k); n += LOOK }",
    "gives it on, plain": "{ let r = { let f = CLOSURE; mapped_plain(move f, |x| x) }; churn(k); n += LOOK }",
    "gives it on, by a name": "{ let r = { let f = CLOSURE; let q = mapped(move f, |x| x); q }; churn(k); n += LOOK }",
    "gives it on, in an option": "{ let o = { let f = CLOSURE; mapped(move f, |x| Some(x)) }; churn(k); if o is Some(r) { n += LOOK } }",
    "gives it on, written": "{ let r = mapped(CLOSURE, |x| x); churn(k); n += LOOK }",
    "gives it on, assigned": "{ var r: TYPE = NONE; { let f = CLOSURE; r = mapped(move f, |x| x) }; churn(k); n += LOOK }",
    "gives it on, broken out": "{ let r = loop { let f = CLOSURE; break mapped(move f, |x| x) }; churn(k); n += LOOK }",
    "gives it on, below": "{ let f = CLOSURE; let r = mapped(move f, |x| x); churn(k); n += LOOK }",
}


GOES_THROUGH_A_BOX = ("a box lent", "written, lent", "handed out", "written, a method", "in a struct", "in a list")


class StaysForNow:
    def __contains__(self, case):
        reads, call, where = case.split(" | ")[2:5]
        return not reads.startswith("reads") or where not in ("one block", "its value", "a block", "a loop") or call in GOES_THROUGH_A_BOX


def cases():
    only = os.environ.get("CASES_WITH") or ""
    ways = list(itertools.product(READS, CALLS, WHERE)) + [(way, "", "") for way in GOES_ON]
    for (reads, call, where), gives, takes in itertools.product(ways, GIVES, TAKES):
        case = (takes, gives, reads, call, where, "TaskIo")
        if re.search(only, " | ".join(case)):
            yield case


def body(case):
    takes, gives, reads, call, where, _ = case
    taken, before, rest = TAKES[takes]
    value, look, kind, none = GIVES[gives]
    has, read, later = READS.get(reads, ("", "", "0"))
    text = GOES_ON.get(reads) or WHERE[where].replace("CALL", CALLS[call]).replace("HAS", has or "let c = 0").replace("READ", read).replace("LATER", later)
    if where and not re.search(r"\bf\b", CALLS[call]):
        text = text.replace("let f = CLOSURE; ", "")
    text = text.replace("CLOSURE", f"move || {{ {before}{value.replace('W', rest)} }}").replace("TAKEN", taken)
    text = text.replace("MOVED", "move r" if kind == "Vec<str>" else "r").replace("TYPE", kind).replace("NONE", none).replace("LOOK", look)
    return f"var n = 0usize; for k in 0..3usize {{ {taken}; {text} }}; let ok = n == 39"


base.HEAD, base.cases, base.body, base.is_fine = HEAD, cases, body, lambda case: False
base.NAMED = StaysForNow()
if __name__ == "__main__":
    base.main()
