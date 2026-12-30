import itertools
import os
import re

import what_tasks_show as base

HEAD = """use std.alloc.{Alloc, Heap}
use std.collections.Deque
use std.mem
use std.task.{Channel, Io, TaskIo}

struct Has { all: Vec<u64>, n: u64 }
struct Any<T> { v: T }
impl<T> Any<T> { fn of(move v: T) -> Any<T> { Any { v: move v } } fn set(mut self, move x: T) { self.v = move x } }
enum Way<T> { This(T), Nothing }
struct Beside<T> { v: T, n: u8 }
trait Takes<T> { fn takes(mut self, move x: T) needs Alloc }
impl<T> Takes<T> for Vec<T> { fn takes(mut self, move x: T) needs Alloc { self.push(move x) } }
fn by_trait<T, L: Takes<T>>(mut l: L, move x: T) needs Alloc { l.takes(move x) }
fn of_struct<T>(move x: Beside<T>) -> T { x.v }
fn of_pair<T>(move x: (T, u8)) -> T { x.0 }
fn of_way<T>(move x: Way<T>) -> T { match move x { This(v) => v, Nothing => panic("none") } }
fn put<T>(mut l: Vec<T>, move x: T) needs Alloc { l.push(move x) }
fn put_through<T>(mut l: Vec<T>, move x: T) needs Alloc { put(mut l, move x) }
fn same<T>(move x: T) -> T { x }
fn maybe<T>(move x: T?) -> T { match move x { Some(v) => v, None => panic("none") } }
fn first<T, U>(move x: T, move y: U) -> T { x }
fn run_once<T>(move f: once fn() -> T) -> T { f() }
fn eaten(move l: Vec<u64>) -> usize { l.len }
fn none<T>() -> T { panic("none") }
fn owned() -> Vec<u64> needs Alloc { [6u64, 7].to_vec() }
fn text() -> String needs Alloc { "a text of its own: {owned().len}" }
@noinline fn over(n: u64) -> bool needs Alloc { let a = [n; 2].to_vec(); let b = "{n} is written where something ended"; a[1] == n && b.len > 9 }
"""
GIVES = {
    "a list": ("Vec<u64>", "let p = owned()", "p", "R.len == 2 && R[1] == 7", True),
    "a field": ("Vec<u64>", "let p = Has { all: owned(), n: 1 }", "p.all", "R.len == 2 && R[1] == 7", True),
    "a text": ("String", "let p = text()", "p", "R == \"a text of its own: 2\"", True),
    "a struct": ("Has", "let p = Has { all: owned(), n: 1 }", "p", "R.all[1] == 7", True),
    "a box": ("Box<u64>", "let p = Box.new(7u64)", "p", "R.contents() == 7", True),
    "a list on a way": ("Vec<u64>", "let p = owned(); let q = p.len", "(if q == 2 { p } else { [] })", "R.len == 2 && R[1] == 7", True),
    "a list in a pair": ("(Vec<u64>, u64)", "let p = owned()", "(move p, 1)", "R.0[1] == 7", True),
    "a part by a pattern": ("Vec<u64>", "let p = (owned(), 1u64)", "{ let (l, _) = move p; l }", "R.len == 2 && R[1] == 7", True),
    "an option": ("Option<Vec<u64>>", "let p = Some(owned())", "p", "(R else { [] }).len == 2", True),
    "what is dropped": ("usize", "let p = owned()", "{ _ = move p; 2 }", "R == 2", False),
    "what a function uses up": ("usize", "let p = owned()", "eaten(move p)", "R == 2", True),
    "what a loop uses up": ("usize", "let p = owned()", "{ var n = 0usize; for x in move p { n += 1 }; n }", "R == 2", True),
    "a clone": ("Vec<u64>", "let p = owned()", "p.clone()", "R.len == 2 && R[1] == 7", False),
    "a view": ("[u64]", "let p = owned()", "p[..]", "R.len == 2 && R[1] == 7", False),
    "a list that is used up": ("usize", "let p = owned()", "{ let l = same(move p); l.len }", "R == 2", True),
    "a list of its own": ("Vec<u64>", "let p = owned()", "p.to_vec()", "R.len == 2 && R[1] == 7", False),
    "a length": ("usize", "let p = owned()", "p.len", "R == 2", False),
    "a number": ("u64", "let p = 7u64", "p", "R == 7", False),
}
WAYS = {
    "push": ("var l: Vec<F> = []; l.push(IT)", "l[0]"),
    "insert": ("var l: Vec<F> = []; l.insert(0, IT)", "l[0]"),
    "an open function": ("var l: Vec<F> = []; put(mut l, IT)", "l[0]"),
    "an open function of an open one": ("var l: Vec<F> = []; put_through(mut l, IT)", "l[0]"),
    "a function for it": ("var l: Vec<F> = []; put_f(mut l, IT)", "l[0]"),
    "given and back": ("let f: F = same(IT)", "f"),
    "given and back, with its type": ("let f = same<F>(IT)", "f"),
    "given and back twice": ("let f: F = same(same(IT))", "f"),
    "beside another": ("let f: F = first(IT, 1u8)", "f"),
    "as a maybe": ("let f: F = maybe(Some(IT))", "f"),
    "Box.new": ("let b: Box<F> = Box.new(IT)", "b.contents()"),
    "a function of a type": ("let g: Any<F> = Any.of(IT)", "g.v"),
    "by a closure": ("let back = |move x: F| x; let f = back(IT)", "f"),
    "a method of an open type": ("var g: Any<F> = Any { v: move || none() }; g.set(IT)", "g.v"),
    "a trait's method": ("var l: Vec<F> = []; l.takes(IT)", "l[0]"),
    "a trait's method, open": ("var l: Vec<F> = []; by_trait<F, Vec<F>>(mut l, IT)", "l[0]"),
    "a map": ("var l: Map<u8, F> = Map.new(); l.insert(1, IT)", "(l.get(1) else { panic(\"none\") })"),
    "a deque": ("var l: Deque<F> = Deque.new(); l.push_back(IT); let f = l.pop_front() else { panic(\"none\") }", "f"),
    "a struct that is given": ("let f: F = of_struct(Beside { v: IT, n: 1 })", "f"),
    "a pair that is given": ("let f: F = of_pair((IT, 1))", "f"),
    "an enum that is given": ("let f: F = of_way(Way.This(IT))", "f"),
    "an enum": ("let w: Way<F> = Way.This(IT); let f: F = of_way(move w)", "f"),
    "a pair and push": ("var l: Vec<(F, u8)> = []; l.push((IT, 1))", "l[0].0"),
    "a struct and push": ("var l: Vec<Beside<F>> = []; l.push(Beside { v: IT, n: 1 })", "l[0].v"),
    "a channel": ("provide Io = TaskIo {}; let c: Channel<F> = Channel.new(4); c.send(IT) catch { _ => panic(\"none\") }; let f = c.receive_now() else { panic(\"none\") }", "f"),
    "a service": ("provide Keeps = Same {}; let f = Keeps.keep(IT)", "f"),
    "a name": ("let f: F = IT", "f"),
    "a list": ("let l: Vec<F> = [IT]", "l[0]"),
    "a struct": ("let s = One { f: IT }", "s.f"),
    "an open struct": ("let s: Any<F> = Any { v: IT }", "s.v"),
    "an option": ("let o: Option<F> = Some(IT); let f: F = match move o { Some(v) => v, None => panic(\"none\") }", "f"),
    "a pair": ("let q: (F, u8) = (IT, 1)", "q.0"),
    "a name and push": ("var l: Vec<F> = []; let f = IT; l.push(move f)", "l[0]"),
    "a block and push": ("var l: Vec<F> = []; l.push({ let n = 1; IT })", "l[0]"),
    "a way and push": ("var l: Vec<F> = []; l.push(if over(1) { IT } else { none() })", "l[0]"),
    "replace": ("var f: F = move || none(); _ = mem.replace(mut f, IT)", "f"),
}
ONCE = {
    "a function that runs it once": "let a = run_once(IT)",
    "a task": "provide Io = TaskIo {}; let a = Io.wait(Io.spawn(IT))",
    "itself, through an open function": "let f = same(IT); let a = f()",
    "itself, by a name": "let f = IT; let a = f()",
    "itself, in an open struct": "let g = Any { v: IT }; let a = (g.v)()",
}
OWN = {
    "a function for it": "fn put_f(mut l: Vec<F>, move x: F) needs Alloc { l.push(move x) } ",
    "a struct": "struct One { f: F } ",
    "a service": "service Keeps { fn keep(move f: F) -> F } struct Same {} impl Keeps for Same { fn keep(self, move f: F) -> F { f } } ",
}
CALLS = {
    "runs once": "let u = over(4); let ok = u && LOOKa",
    "called twice": "let a = CALL(); let o = over(3); let b = CALL(); let u = over(4); let ok = o && u && LOOKa && LOOKb",
    "called once": "let a = CALL(); let u = over(4); let ok = u && LOOKa",
    "called in turns": "var ok = true; for i in 0..3u64 { let a = CALL(); ok = ok && over(i) && LOOKa }",
    "walked": "WALK",
    "never called": "let ok = over(4)",
}
IN = ("a test", "a function", "an open function")


def cases():
    only = os.environ.get("CASES_WITH") or ""
    for case in itertools.product(GIVES, WAYS, list(CALLS)[1:], IN, ("Heap",)):
        if case[2] == "walked" and (case[1] == "a service" or WAYS[case[1]][1] != "f" and "l: Vec<F>" not in WAYS[case[1]][0]):
            continue
        if case[:2] != ("a view", "a channel") and re.search(only, " | ".join(case)):
            yield case
    for gives, way, in_ in itertools.product(GIVES, ONCE, IN):
        case = (gives, way, "runs once", in_, "Heap")
        if re.search(only, " | ".join(case)):
            yield case


def body(case):
    gives, way, calls, _, _ = case
    _, make, given, right, _ = GIVES[gives]
    if way in ONCE:
        does, call = ONCE[way], "f"
    else:
        does, call = WAYS[way]
    if calls == "walked":
        if "l: Vec<F>" not in does:
            does += "; var l: Vec<F> = []; l.push(move f)"
        after = f"var out: Vec<{GIVES[gives][0]}> = []; for g in move l {{ out.push(g()) }}; let o = over(3); let ok = o && {re.sub(r'%sR%s' % (chr(92) + 'b', chr(92) + 'b'), 'out[0]', right)}"
        return re.sub(r"\bIT\b", lambda _: "move || " + given, f"{make}; {does}; {after}")
    text = f"{make}; {does}; {CALLS[calls]}".replace("CALL", f"({call})")
    text = re.sub(r"LOOK(\w)", lambda m: "(" + re.sub(r"\bR\b", m[1], right) + ")", text)
    return re.sub(r"\bIT\b", lambda _: "move || " + given, text)


def line(i, case):
    text, own = body(case), OWN.get(case[1], "")
    if case[3] == "a test":
        text = f'{own}test "m{i}" {{ provide Alloc = Heap {{}}; {text}; expect ok }}'
    else:
        of, has, gives = ("<X: Copy>", "x: X", "1u8") if case[3] == "an open function" else ("", "", "")
        text = f'{own}fn p{i}{of}({has}) -> bool needs Alloc {{ {text}; ok }} test "m{i}" {{ provide Alloc = Heap {{}}; expect p{i}({gives}) }}'
    text = re.sub(r"\bF\b", f"(move fn() -> {GIVES[case[0]][0]})", text)
    return re.sub(r"\b(put_f|One|Keeps|Same)\b", lambda m: f"{m[1]}{i}", text)


def is_expected(case):
    return case[1] in ONCE or not GIVES[case[0]][4]


base.HEAD, base.cases, base.body, base.line = HEAD, cases, body, line
base.UNDER = {"Heap": ""}
base.is_fine = base.is_expected = is_expected
if __name__ == "__main__":
    base.main()
