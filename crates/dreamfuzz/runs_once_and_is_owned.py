import itertools
import os
import re

import what_tasks_show as base

KIND = os.environ.get("KIND") or "once fn"

HEAD = """use std.alloc.{Alloc, Heap}
use std.collections.Deque
use std.mem
use std.task.{Channel, Io, Task, TaskIo}
use std.time.millis

struct Has { all: Vec<u64>, n: u64 }
struct Of { t: str, n: usize }
struct Open<T> { v: T, n: u8 }
enum Way<T> { This(T), Nothing }
struct Job<T> { f: KIND() -> T, n: u64 }
impl<T> Job<T> { fn run(move self) -> T { (self.f)() } }
fn same<T>(move x: T) -> T { x }
fn put<T>(mut l: Vec<T>, move x: T) needs Alloc { l.push(move x) }
fn of_way<T>(move x: Way<T>) -> T { match move x { This(v) => v, Nothing => panic("none") } }
struct Bad {}
fn bad(n: u64) -> usize fails Bad { if n == 1 { fail Bad {} }; 1 }
fn none<T>() -> T { panic("none") }
fn owned() -> Vec<u64> needs Alloc { [6u64, 7].to_vec() }
fn text() -> String needs Alloc { "a text of its own: {owned().len}" }
@noinline fn over(n: u64) -> bool needs Alloc { let a = [n; 2].to_vec(); let b = "{n} is written where something ended"; a[1] == n && b.len > 9 }
""".replace("KIND", KIND)
SAYS = 'R == "a text of its own: 2"'
GIVES = {
    "its text": ("let p = text()", "", "", "String", "p", SAYS, "takes"),
    "its list": ("let p = owned()", "", "", "Vec<u64>", "p", "R.len == 2 && R[1] == 7", "takes"),
    "a part of a struct": ("let p = Has { all: owned(), n: 1 }", "", "", "Vec<u64>", "p.all", "R.len == 2 && R[1] == 7", "takes"),
    "its box": ("let p = Box.new(7u64)", "", "", "Box<u64>", "p", "R.contents() == 7", "takes"),
    "one of two": ("let p = text(); let q = owned()", "", "", "String", "{ _ = q.len; p }", SAYS, "takes"),
    "both of two": ("let p = text(); let q = owned()", "", "", "(String, Vec<u64>)", "(move p, move q)", "R.0.len == 20 && R.1[1] == 7", "takes"),
    "its text on one way": ("let p = text(); let q = owned()", "", "", "String", "if q.len == 2 { p } else { \"{q.len}\" }", SAYS, "takes"),
    "its text on the other way": ("let p = text(); let q = owned()", "", "", "String", "if q.len != 2 { p } else { \"{q.len} left\" }", "R == \"2 left\"", "takes"),
    "a length, and drops it": ("let p = owned()", "", "", "usize", "{ let l = move p; l.len }", "R == 2", "takes"),
    "a length": ("let p = owned()", "", "", "usize", "p.len", "R == 2", ""),
    "a clone": ("let p = text()", "", "", "String", "p.clone()", SAYS, ""),
    "nothing": ("let p = text()", "", "", "()", "{ _ = p.len }", "R == ()", ""),
    "a number": ("let p = 7u64", "", "", "u64", "p", "R == 7", ""),
    "a number of nobody": ("", "", "", "u64", "7u64", "R == 7", ""),
    "a big number": ("let p = [7u64; 5]", "", "", "u64", "p[4]", "R == 7", ""),
    "what it is given": ("let p = owned()", "x: String", "text()", "String", "{ _ = p.len; x }", SAYS, ""),
    "a look at what it is given": ("let p = owned(); let z = text()", "x: str", "z", "str", "{ _ = p.len; x[..4] }", "R == \"a te\"", ""),
    "a look around it": ("let z = text(); let p = z[..4]", "", "", "str", "p", "R == \"a te\"", ""),
    "an own job": ("let p = text(); let j: once fn() -> String = move || p", "", "", "String", "j()", SAYS, "takes"),
    "an own job for later": ("let p = text(); let j: once fn() -> String = move || p", "", "", "once fn() -> String", "j", "R().len == 20", "takes"),
    "an own job that never runs": ("let p = text(); let j: once fn() -> String = move || p", "", "", "usize", "{ _ = move j; 2 }", "R == 2", ""),
    "a look at its list": ("let p = owned()", "", "", "[u64]", "p[..]", "R[1] == 7", "shows"),
    "a look at its text": ("let p = text()", "", "", "str", "p[..4]", "R == \"a te\"", "shows"),
    "a look at its numbers": ("let p = [6u64, 7]", "", "", "[u64]", "p[..]", "R[1] == 7", "shows"),
    "a struct with a look at its text": ("let p = text()", "", "", "Of", "Of { t: p[..4], n: 1 }", "R.t == \"a te\"", "shows"),
    "an option with a look at its text": ("let p = text()", "", "", "str?", "Some(p[..4])", "(R else { \"\" }) == \"a te\"", "shows"),
}
MADE = {
    "here": ("", "move |X| B"),
    "a name": ("let g: F = move |X| B", "move g"),
    "a move fn": ("let g: M = move |X| B", "move g"),
    "a function gives it": ("", "same<F>(move |X| B)"),
    "a block gives it": ("", "{ let n = 1; move |X| B }"),
    "a way gives it": ("", "(if over(1) { move |X| B } else { move |X| none() })"),
    "below an inner Alloc": ("var h: Option<F> = None; { provide Alloc = Heap {}; let k: F = move |X| B; h = Some(move k) }", "(h else { panic(\"none\") })"),
}
HELD = {
    "a name": ("let f: F = IT", "f"),
    "a struct": ("let s = One { f: IT, n: 1 }", "(s.f)"),
    "an open struct": ("let s: Open<F> = Open { v: IT, n: 1 }", "(s.v)"),
    "a pair": ("let s: (F, u8) = (IT, 1)", "(s.0)"),
    "an option": ("let o: Option<F> = Some(IT); let f = o else { panic(\"none\") }", "f"),
    "an option, taken": ("var o: Option<F> = Some(IT); let f = o.take() else { panic(\"none\") }", "f"),
    "an enum": ("let w: Way<F> = Way.This(IT); let f = of_way(move w)", "f"),
    "a list": ("var l: Vec<F> = [IT]; let f = l.pop() else { panic(\"none\") }", "f"),
    "a list, pushed": ("var l: Vec<F> = []; l.push(IT); let f = l.pop() else { panic(\"none\") }", "f"),
    "a list by an open function": ("var l: Vec<F> = []; put(mut l, IT); let f = l.remove(0)", "f"),
    "a list of structs": ("var l: Vec<One> = []; l.push(One { f: IT, n: 1 }); let s = l.pop() else { panic(\"none\") }", "(s.f)"),
    "a map": ("var l: Map<u8, F> = Map.new(); l.insert(1, IT); let f = l.remove(1) else { panic(\"none\") }", "f"),
    "a deque": ("var l: Deque<F> = Deque.new(); l.push_back(IT); let f = l.pop_front() else { panic(\"none\") }", "f"),
    "a box": ("let b: Box<F> = Box.new(IT); let f = b.unbox()", "f"),
    "mem.replace": ("var f: F = move |X| none(); _ = mem.replace(mut f, IT)", "f"),
    "a var written again": ("var f: F = move |X| none(); f = IT", "f"),
    "a function of the type": ("let f: F = through(IT)", "f"),
    "a channel": ("provide Io = TaskIo {}; let c: Channel<F> = Channel.new(4); c.send(IT) catch { _ => panic(\"none\") }; let f = c.receive_now() else { panic(\"none\") }", "f"),
}
ENDS = {
    "called": "let a = CALL(ARGS); let u = over(4); let ok = u && LOOK",
    "never called": "let ok = over(4)",
    "dropped": "_ = move CALL; let ok = over(4)",
    "called on a way": "var ok = true; if over(4) { let a = CALL(ARGS); ok = over(5) && LOOK }",
    "not called on a way": "var ok = true; if !over(4) { let a = CALL(ARGS); ok = over(5) && LOOK }",
    "lent, and called": "let a = lent(CALL ALSO); let u = over(4); let ok = u && LOOK",
    "lent, and not called": "let ok = lent_idle(CALL) == 1 && over(4)",
    "lent, and called on a way": "let o = lent_way(CALL, true ALSO); let u = over(4); var ok = false; if o is Some(a) { ok = u && LOOK }",
    "lent, and not called on a way": "let o = lent_way(CALL, false ALSO); let ok = o is None && over(4)",
    "lent on": "let a = lent_on(CALL ALSO); let u = over(4); let ok = u && LOOK",
    "given, and called": "let a = given(move CALL ALSO); let u = over(4); let ok = u && LOOK",
    "given, and not called": "let ok = given_idle(move CALL) == 1 && over(4)",
    "given, and called on a way": "let o = given_way(move CALL, true ALSO); let u = over(4); var ok = false; if o is Some(a) { ok = u && LOOK }",
    "given, and not called on a way": "let o = given_way(move CALL, false ALSO); let ok = o is None && over(4)",
    "given as a type of its own": "let a = open(move CALL ALSO); let u = over(4); let ok = u && LOOK",
    "given as a type of its own, not called": "let ok = open_idle(move CALL) == 1 && over(4)",
    "inside a closure": "let h = move || CALL(ARGS); let a = h(); let u = over(4); let ok = u && LOOK",
    "by a struct": "let j = Job { f: move CALL, n: 1 }; let a = j.run(); let u = over(4); let ok = u && LOOK",
    "by a loop": "let l: Vec<F> = [move CALL]; var ok = false; for g in move l { let a = g(ARGS); ok = over(4) && LOOK }",
    "by a loop that breaks": "let l: Vec<F> = [move CALL, move |X| none()]; var ok = false; for g in move l { let a = g(ARGS); ok = over(4) && LOOK; break }",
    "a task": "IO let a = Io.wait(Io.spawn(CALL)); let u = over(4); let ok = u && LOOK",
    "a task that is cancelled at once": "IO let t = Io.spawn(CALL); Io.cancel(t); let a = Io.wait(move t); let ok = over(4) && LOOK",
    "a task that is cancelled before the call": "IO let g = move CALL; let t = Io.spawn(|| { Io.sleep(millis(50))?; g() }); try Io.sleep(millis(1)); Io.cancel(t); let ok = (try Io.wait(move t)) is Err(_) && over(4)",
    "a task of a scope": "IO var ok = false; Io.scope(|mut all| { all.spawn(|| { let a = CALL(ARGS); ok = LOOK }) }); ok = ok && over(4)",
    "lent to who may run it twice": "let a = often(CALL ALSO); let u = over(4); let ok = u && LOOK",
    "seen by who may run it twice": "let a = seen_often(CALL ALSO); let u = over(4); let ok = u && LOOK",
    "cancelled inside its run": "IO let g = move CALL; let t = Io.spawn(|| { let a = g(); Io.sleep(millis(50))?; a }); try Io.sleep(millis(1)); Io.cancel(t); let ok = (try Io.wait(move t)) is Err(_) && over(4)",
    "beside what fails": "let ok = (try beside(move CALL, 1)) is Err(_) && over(4)",
}
FNS = [
    ("lent", "fn lent(f: F ALSOP) -> RET { f(ARGP) }"),
    ("lent_idle", "fn lent_idle(f: F) -> usize { 1 }"),
    ("lent_way", "fn lent_way(f: F, b: bool ALSOP) -> Option<RET> { if b { Some(f(ARGP)) } else { None } }"),
    ("lent_on", "fn lent(f: F ALSOP) -> RET { f(ARGP) } fn lent_on(f: F ALSOP) -> RET { lent(f ALSOQ) }"),
    ("often", "fn often(f: G ALSOP) -> RET { _ = f(ARGP); f(ARGP) }"),
    ("seen_often", "fn seen_often(f: view (F) ALSOP) -> RET { f(ARGP) }"),
    ("given", "fn given(move f: F ALSOP) -> RET { f(ARGP) }"),
    ("given_idle", "fn given_idle(move f: F) -> usize { 1 }"),
    ("given_way", "fn given_way(move f: F, b: bool ALSOP) -> Option<RET> { if b { Some(f(ARGP)) } else { None } }"),
    ("open", "fn open<K: F>(move f: K ALSOP) -> RET { f(ARGP) }"),
    ("open_idle", "fn open_idle<K: F>(move f: K) -> usize { 1 }"),
    ("beside", "fn beside(move f: F, n: u64) -> usize fails Bad { let k = bad(n)?; _ = move f; k }"),
    ("through", "fn through(move f: F) -> F { f }"),
    ("One", "struct One { f: F, n: u64 }"),
]
IN = ("a test", "a function", "an open function")
UNDER = ("Heap",)


def cases():
    only, without = os.environ.get("CASES_WITH") or "", os.environ.get("CASES_WITHOUT") or "^$"
    whole = os.environ.get("WHOLE")
    for case in itertools.product(GIVES, itertools.product(MADE, HELD), ENDS, IN, UNDER):
        gives, (made, held), ends, in_, under = case
        params = GIVES[gives][1]
        if KIND != "once fn" and GIVES[gives][6]:
            continue
        if not whole and made != "here" and held not in ("a name", "a list"):
            continue
        if params and ("task" in ends or ends in ("by a struct", "cancelled inside its run")):
            continue
        text = " | ".join((gives, f"{made}, {held}", ends, in_, under))
        if re.search(only, text) and not re.search(without, text):
            yield gives, f"{made}, {held}", ends, in_, under


def parts(case):
    gives, way, ends, _, _ = case
    made, held = way.split(", ", 1)
    return GIVES[gives], MADE[made], HELD[held], ENDS[ends]


def body(case):
    (make, params, args, ret, does, right, _), (before, it), (hold, call), ends = parts(case)
    text = "; ".join(p for p in (make, before, hold, ends) if p)
    io = "" if "provide Io" in text else "provide Io = TaskIo {};"
    text = re.sub(r"\bLOOK\b", lambda _: "(" + re.sub(r"\bR\b", "a", right) + ")", text)
    text = re.sub(r"\bIT\b", lambda _: it, text)
    text = re.sub(r"\bCALL\b", lambda _: call, text)
    text = re.sub(r"\bB\b", lambda _: does, text)
    text = re.sub(r"\bIO\b", lambda _: io, text)
    text = re.sub(r"\bX\b", lambda _: re.sub(r":.*", "", params), text)
    if ret.startswith("once fn"):
        text = text.replace("if o is Some(a)", "if move o is Some(a)")
    text = text.replace(" ALSO", f", {args}" if args else "")
    return re.sub(r"\bARGS\b", lambda _: args, text)


def line(i, case):
    params, ret = GIVES[case[0]][1], GIVES[case[0]][3]
    text, own = body(case), ""
    for name, made in FNS:
        if re.search(rf"\b{name}\b", text):
            own += made.replace(" ALSOP", f", move {params}" if "String" in params else f", {params}" if params else "").replace(" ALSOQ", (", move x" if "String" in params else ", x") if params else "").replace("ARGP", ("move x" if "String" in params else "x") if params else "").replace("RET", ret) + " "
    if case[3] == "a test":
        text = f'{own}test "m{i}" {{ provide Alloc = Heap {{}}; {text}; expect ok }}'
    else:
        of, has, gives = ("<Y: Copy>", "y: Y", "1u8") if case[3] == "an open function" else ("", "", "")
        text = f'{own}fn p{i}{of}({has}) -> bool needs Alloc {{ {text}; ok }} test "m{i}" {{ provide Alloc = Heap {{}}; expect p{i}({gives}) }}'
    kind = params.replace("x: ", "move " if "String" in params else "")
    text = re.sub(r"\bF\b", f"{KIND}({kind}) -> {ret}", text)
    text = re.sub(r"\bM\b", f"move fn({kind}) -> {ret}", text)
    text = re.sub(r"\bG\b", f"fn({kind}) -> {ret}", text)
    return re.sub(rf"\b({'|'.join(n for n, _ in FNS)})\b(?!\()|\b({'|'.join(n for n, _ in FNS)})(?=\()", lambda m: f"{m[1] or m[2]}{i}", text)


def is_expected(case):
    (_, _, _, _, _, _, how), _, _, _ = parts(case)
    if KIND == "once fn" and case[2].endswith("may run it twice"):
        return False
    return how != "shows" and not (how == "takes" and case[1].startswith("a move fn")) and not (case[1].startswith("below an inner Alloc") and case[0] != "a number of nobody") and not (case[0] == "a look around it" and "a channel" in case[1])


def is_fine(case):
    return is_expected(case)


base.HEAD, base.cases, base.body, base.line = HEAD, cases, body, line
base.UNDER = {"Heap": ""}
base.is_fine, base.is_expected = is_fine, is_expected
if __name__ == "__main__":
    base.main()
