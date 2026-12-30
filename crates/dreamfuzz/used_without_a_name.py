import hashlib
import itertools
import os
import re

import what_tasks_show as base

HEAD = """use std.alloc.{Arena, Heap, SharedHeap}
use std.cores.Cores
use std.task.{Io, TaskIo}
use std.time.millis

@noinline fn text(n: usize) -> String needs Alloc { "a text of its own: {n}" }
@noinline fn noise()
    needs Alloc
{
    var all: Vec<String> = []
    for i in 0..12usize { all.push("################ {i}") }
    for i in 0..6usize { all.push("############################ {i}") }
    assert all.len == 18
}
@noinline fn one() -> usize { 1 }
struct Wide { a: usize, b: usize, c: usize, d: usize, name: String }
struct Holds<F> { f: F, name: String }
impl<F> Holds<F> { fn handed(move self) -> F { let Holds { f, name: _ } = move self; f } }
trait Gives { fn give<F>(self, move f: F) -> F }
impl Gives for usize { fn give<F>(self, move f: F) -> F { f } }
fn same<T>(move x: T) -> T { x }
fn hold<F>(move f: F) -> Holds<F> needs Alloc { Holds { f: move f, name: text(3) } }
fn eaten_text(move t: String) -> usize { t.len }
fn seen_text(t: String) -> usize { t.len }
fn eaten_wide(move t: Wide) -> usize { t.name.len + t.a }
fn seen_wide(t: Wide) -> usize { t.name.len + t.a }
fn eaten_list(move t: Vec<String>) -> usize { t.len + t[0].len }
fn seen_list(t: Vec<String>) -> usize { t.len + t[0].len }
fn eaten_job(move t: move fn() -> usize) -> usize { t() }
fn seen_job(t: move fn() -> usize) -> usize { t() }
fn once(f: once fn() -> usize) -> usize { f() }
fn maybe(f: once fn() -> usize, c: bool) -> usize { if c { f() } else { 20 } }
fn beside(f: once fn() -> usize, move s: String) -> usize { f() + s.len }
fn onto(f: once fn() -> usize) -> usize { once(f) }
fn gives<R>(f: once fn() -> R) -> R { f() }
fn keeps<T>(move x: T) -> usize { 20 }
fn sees<T>(x: T) -> usize { 20 }
fn bad(c: bool) -> usize
    fails usize
{
    if c { fail 20 }
    0
}
fn caught(f: once fn() -> usize fails usize) -> usize { match try f() { Ok(n) => n, Err(n) => n } }
fn fails_on(f: once fn() -> usize fails usize) -> usize fails usize { f()? }
fn with_one(f: once fn() -> usize, n: usize) -> usize { f() + n }
fn nothing(c: bool) -> Option<usize> { if c { None } else { Some(0) } }
service Runs { fn run(f: once fn() -> usize) -> usize; fn may(f: once fn() -> usize, c: bool) -> usize }
struct Plain {}
impl Runs for Plain {
    fn run(self, f: once fn() -> usize) -> usize { f() }
    fn may(self, f: once fn() -> usize, c: bool) -> usize { if c { f() } else { 20 } }
}
trait Does { fn does(self, f: once fn() -> usize, c: bool) -> usize }
impl Does for usize { fn does(self, f: once fn() -> usize, c: bool) -> usize { if c { f() } else { self } } }
"""
OWNERS = {
    "text": "let t = text(7)",
    "wide": "let t = Wide { a: 0, b: 1, c: 2, d: 3, name: text(7) }",
    "list": "let t: Vec<String> = [\"{one()} a text on its own\"]",
    "job": "let u = text(7); let t: move fn() -> usize = move || u.len",
}
FAILING = "(match try R { Ok(n) => n, Err(n) => n })"
BODIES = {
    "used up": ("eaten_W(move t)", "20", "R"),
    "only read": ("seen_W(t)", "20", "R"),
    "one used up, one read": ("eaten_W(move t) + q.len", "40", "R"),
    "one used up, a var read": ("eaten_W(move t) + w.len", "40", "R"),
    "one used up, a var changed": ("{ w.push_str(\"!\"); eaten_W(move t) + w.len }", "41", "R"),
    "one used up, a var filled again": ("{ let v = move w; w = text(5); eaten_W(move t) + v.len }", "40", "R"),
    "a var not on this way": ("if one() == 2 { eaten_W(move t) + eaten_text(move w) } else { w.len }", "20", "R"),
    "both used up": ("eaten_W(move t) + eaten_text(move q)", "40", "R"),
    "one changed": ("{ var v = move q; v.push_str(\"!\"); eaten_W(move t) + v.len }", "41", "R"),
    "on this way": ("if one() == 1 { eaten_W(move t) } else { 7 }", "20", "R"),
    "not on this way": ("if one() == 2 { eaten_W(move t) } else { 20 }", "20", "R"),
    "one of two ways": ("if one() == 2 { eaten_W(move t) } else { eaten_text(move q) }", "20", "R"),
    "to a name": ("{ let v = move t; seen_W(v) }", "20", "R"),
    "through a function": ("eaten_W(same(move t))", "20", "R"),
    "fails before that": ("{ if one() == 1 { fail 20usize }; eaten_W(move t) }", "20", FAILING),
    "may fail before that": ("{ if one() == 2 { fail 30usize }; eaten_W(move t) }", "20", FAILING),
    "gives it": ("same(move t)", "20", "eaten_W(R)"),
    "gives it in a pair": ("(move t, q.len)", "40", "{ let (x, n) = R; eaten_W(move x) + n }"),
    "gives a new text": ("text(eaten_W(move t))", "21", "eaten_text(R)"),
    "gives a closure": ("{ let g: move fn() -> usize = move || seen_W(t); g }", "20", "R()"),
    "a closure in it": ("{ let g = move || eaten_W(move t); g() }", "20", "R"),
    "an unnamed one in it": ("same(move || eaten_W(move t))()", "20", "R"),
    "a named one in it": ("k()", "20", "R"),
    "one in a struct in it": ("(j.f)()", "20", "R"),
}
FORMS = {
    "written there": "(F)",
    "of a function": "same(F)",
    "of two functions": "same(same(F))",
    "of a field": "hold(F).f",
    "of a struct written there": "Holds { f: F, name: text(4) }.f",
    "of a pair": "(F, text(4)).0",
    "of a pair of a function": "same((text(4), F)).1",
    "of an option": "(Some(F) else { panic(\"none\") })",
    "of a match": "(match same(Some(F)) { Some(f) => f, None => panic(\"none\") })",
    "of an if": "(if one() == 1 { same(F) } else { panic(\"none\") })",
    "of a block": "{ noise(); same(F) }",
    "of a block with a name": "{ let f = F; f }",
    "of a method": "hold(F).handed()",
    "of a method of a trait": "3usize.give(F)",
}
CALLED = {
    "called": "(C)()",
    "waited for": "Io.wait(Io.spawn(C))",
    "within": "(match try Io.within(millis(100000), C) { Ok(Some(x)) => x, _ => panic(\"lost\") })",
    "both": "(Io.both(C, || 1usize).0)",
    "race": "(match try Io.race(C, || { Io.sleep(millis(900000))?; panic(\"never\") }) { Ok(x) => x, _ => panic(\"lost\") })",
    "to a generic": "gives(C)",
    "once, with its errors": "fails_on(C)",
}
NUMBERS = {
    "named and called": "{ let f = C; f() }",
    "once": "once(C)",
    "once, on this way": "maybe(C, one() == 1)",
    "once, not on this way": "maybe(C, one() == 2)",
    "once, beside a text": "(beside(C, text(7)) - 20)",
    "once, handed on": "onto(C)",
    "a service": "Runs.run(C)",
    "a service, not on this way": "Runs.may(C, one() == 2)",
    "a method of a trait": "20usize.does(C, one() == 1)",
    "a method of a trait, not on this way": "20usize.does(C, one() == 2)",
    "thrown away": "{ _ = C; 20usize }",
    "bound and never used": "{ let _f = C; 20usize }",
    "taken and never called": "keeps(C)",
    "shown and never called": "sees(C)",
    "an argument breaks": "loop { break (CN)(if one() == 1 { break 20 } else { 0 }) }",
    "an argument may break": "loop { break (CN)(if one() == 2 { break 20 } else { 0 }) }",
    "an argument has nothing": "loop { break (CN)(nothing(true) else { break 20 }) }",
    "an argument fails": "caught(|| (CN)(bad(true)?))",
    "an argument may fail": "caught(|| (CN)(bad(false)?))",
    "an argument beside it fails": "caught(|| with_one(C, bad(true)?))",
    "an argument beside it may fail": "caught(|| with_one(C, bad(false)?))",
    "an argument beside it breaks": "loop { break with_one(C, if one() == 1 { break 20 } else { 0 }) }",
}
UNRUN = {"once, not on this way", "a service, not on this way", "a method of a trait, not on this way", "thrown away", "bound and never used", "taken and never called", "shown and never called", "an argument breaks", "an argument has nothing", "an argument fails", "an argument beside it fails", "an argument beside it breaks"}
WHERE = {
    "here": "OWNER; let r = USE",
    "in each turn": "var r = 0usize; for i in 0..3usize { OWNER; let x = USE; r = if i == 0 || r == x { x } else { 0 } }",
    "in a heap": "let r = { provide Alloc = Heap {}; OWNER; USE }",
    "under an inner heap": "OWNER; let r = { provide Alloc = Heap {}; USE }",
    "in an arena": "let r = { provide Alloc = Arena {}; OWNER; USE }",
    "under an inner arena": "OWNER; let r = { provide Alloc = Arena {}; USE }",
    "in a closure": "let r = same(move || { OWNER; USE })()",
    "in a closure that got it": "OWNER; let r = same(move || USE)()",
    "in a task": "let r = Io.wait(Io.spawn(move || { OWNER; USE }))",
}
UNDER = {
    "Heap": "provide Alloc = Heap {}; provide Io = TaskIo {}",
    "SharedHeap": "provide Alloc = SharedHeap {}; provide Io = TaskIo {}",
    "Arena": "provide Alloc = Arena {}; provide Io = TaskIo {}",
    "of the test": "provide Io = TaskIo {}",
    "Cores": "provide Alloc = SharedHeap {}; provide Io = Cores.new(2)",
}


def cases():
    only, one_in = os.environ.get("CASES_WITH") or "", int(os.environ.get("ONE_IN") or 100)
    for owner, body, form, move, use, where, under in itertools.product(OWNERS, BODIES, FORMS, ["move ||", "||"], [*CALLED, *NUMBERS], WHERE, UNDER):
        if use in NUMBERS and BODIES[body][2] != "R":
            continue
        if (use == "once, with its errors") > (BODIES[body][2] == FAILING):
            continue
        case = (owner, body, form, move, use, where, under)
        if re.search(only, " | ".join(case)) and int(hashlib.md5(" | ".join(case).encode()).hexdigest()[:8], 16) % one_in == int(os.environ.get("SEED") or 0) % one_in:
            yield case


def body(case):
    owner, kind, form, move, use, where, _ = case
    inner, says, seen = BODIES[kind]
    before = "let q = text(7); " + OWNERS[owner]
    if "a var" in kind:
        before = "var w = text(one()); w.push_str(\"\"); " + before
    if kind == "a named one in it":
        before += "; let k = MOVE eaten_W(move t)"
    if kind == "one in a struct in it":
        before += "; let j = Holds { f: MOVE eaten_W(move t), name: text(5) }"
    closure, with_one = f"{move} {inner}", f"{move[:-1]}n: usize| ({inner}) + n"
    made = FORMS[form]
    used = CALLED.get(use) or NUMBERS[use]
    used = used.replace("CN", made.replace("F", with_one, 1) if "F" in made else made)
    used = re.sub(r"\bC\b", lambda _: re.sub(r"\bF\b", lambda _: closure, made), used)
    if use in CALLED:
        used = seen.replace("R", used, 1)
    text = WHERE[where].replace("OWNER", before).replace("USE", used).replace("MOVE", move).replace("_W(", f"_{owner}(")
    return text + f"; noise(); let ok = r == {20 if use in UNRUN else says}"


base.HEAD, base.cases, base.body, base.UNDER, base.is_fine, base.SILENT = HEAD, cases, body, UNDER, lambda case: False, None
base.line = lambda i, case: f'test "m{i}" {{ {UNDER[case[-1]]}; provide Runs = Plain {{}}; {body(case)}; expect ok }}'
if __name__ == "__main__":
    base.main()
