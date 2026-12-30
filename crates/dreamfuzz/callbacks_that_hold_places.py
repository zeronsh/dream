import itertools
import os
import re

import what_tasks_show as base

HEAD = """use std.alloc.{Heap, SharedHeap}
use std.cores.Cores
use std.task.{Io, TaskIo}
use std.time.millis

struct Flat { n: u64, all: [u64; 2] }
struct Floats { x: f32, y: f32 }
struct Many { all: [f32; 2], n: f32 }
struct Named { name: Vec<u8>, all: [u64; 2] }
struct Deep { n: usize, of: Flat, more: Option<Named> }
struct Shows { all: [u64], n: usize }
struct Keeps<T> { f: move fn(usize) -> T }
struct Holds<F> { f: F, n: usize }
@noinline fn deep(n: u64) -> u64 {
    var a = [n; 700]
    for i in 0..700usize { a[i] = a[i] *% 7 +% i as u64 }
    a.iter().fold(1u64, |s, x| s *% 31 +% x)
}
@noinline fn over(n: u64) -> bool { deep(n) != 0 && deep(n +% 1) != 0 }
@noinline fn same(a: [u64], x: u64, y: u64) -> bool { a.len == 2 && a[0] == x && a[1] == y }
@noinline fn sum(a: [u64]) -> u64 { a[0] * 10 + a[1] }
@noinline fn one() -> usize { 1 }
@noinline fn flat_of(p: Flat) -> view Flat { p }
@noinline fn floats_of(p: Floats) -> view Floats { p }
@noinline fn part_of(p: Flat) -> [u64] { p.all[..] }
@noinline fn of_option(p: Option<Named>) -> [u64] { match p { Some(a) => a.all[..], None => [][..] } }
@noinline fn call<U>(f: fn() -> U) -> U { f() }
fn near<U>(f: fn() -> U) -> U { f() }
@noinline fn once<U>(f: once fn() -> U) -> U { f() }
@noinline fn any<U>(move f: fn() -> U) -> U { f() }
@noinline fn own<U>(move f: move fn() -> U) -> U { f() }
@noinline fn change<U>(mut f: fn() -> U) -> U { f() }
@noinline fn call_with<U>(f: fn(usize) -> U) -> U { f(1) }
@noinline fn choose<U>(f: fn() -> U, g: fn() -> U) -> U { if one() == 1 { f() } else { g() } }
@noinline fn open<U, F: move fn() -> U>(move f: F) -> U { f() }
"""

THROUGH = {
    "called": "body(1)",
    "in a named closure": "let g = || body(1); g()",
    "in a closure that is called at once": "(|| body(1))()",
    "in a closure": "call(|| body(1))",
    "in a closure, near": "near(|| body(1))",
    "in a named closure that is lent": "let g = || body(1); call(g)",
    "in two closures": "call(|| call(|| body(1)))",
    "in three closures": "call(|| near(|| call(|| body(1))))",
    "in a closure with a name for the result": "call(|| { let r = body(1); r })",
    "in a closure on a way": "call(|| if one() == 1 { body(1) } else { body(2) })",
    "in a closure in turns": "call(|| { for i in 0..3usize { if i == 2 { return body(i) } }; body(0) })",
    "in one of two closures": "choose(|| body(1), || body(2))",
    "in an open one": "open(|| body(1))",
    "in a once closure": "once(|| body(1))",
    "in a closure that is used up": "any(|| body(1))",
    "in a closure with a number": "let n = one(); call(|| body(n))",
    "in a closure that changes": "var n = 0usize; let r = change(mut || { n += 1; body(n) }); assert n == 1; r",
    "handed on": "call_with(body)",
    "handed on as a closure": "call_with(|i| body(i))",
    "handed on, then in a closure": "call_with(|i| call(|| body(i)))",
    "over an option": "Some(1usize).map(body) else { panic(\"none\") }",
    "over an option in a closure": "Some(1usize).map(|i| body(i)) else { panic(\"none\") }",
    "over a list": "[1usize].iter().map(body).next() else { panic(\"none\") }",
    "over a list in a closure": "[1usize].iter().map(|i| body(i)).next() else { panic(\"none\") }",
    "over a list, in turns": "for r in [1usize].iter().map(|i| body(i)) { return r }; panic(\"none\")",
    "over a list with a filter": "[1usize, 2].iter().filter(|i| i == 2).map(|i| body(i)).next() else { panic(\"none\") }",
    "in a fold": "[1usize].iter().fold(None, |_, i| Some(body(i))) else { panic(\"none\") }",
    "in a struct": "let h = Holds { f: || body(1), n: 1 }; (h.f)()",
    "in a struct with a parameter": "let k = Holds { f: |i: usize| body(i), n: 1 }; (k.f)(1)",
    "in a list of closures": "let all = [|| body(1)]; all[0]()",
    "in a pair": "let p = (|| body(1), 3usize); (p.0)()",
    "in an option of a closure": "let o = Some(|| body(1)); if o is Some(f) { return f() }; panic(\"none\")",
    "in a list that grows": "let all: Vec<U> = [1usize].iter().map(|i| body(i)).collect(); for r in move all { return r }; panic(\"none\")",
    "by a closure that is given": "let make = || || body(1); make()()",
    "in a scope": "Io.scope(|mut s| { s.spawn(|| {}); body(1) })",
    "both": "Io.both(|| body(1), || 1usize).0",
    "race": "Io.race(|| body(1), || { try Io.sleep(millis(900000)); body(2) }) else { panic(\"none\") }",
    "map": "var l = Io.map([1usize], 1, |i| body(i)) else { panic(\"none\") }; for r in move l { return r }; panic(\"none\")",
    "race each": "Io.race_each([1usize], |i| body(i)) else { panic(\"none\") }",
    "waited": "Io.wait(Io.spawn(|| body(1)))",
}
HOLDS = {
    "an array": ("let p = [X, Y]", "p[..]", "[u64]", "same(R, X, Y)"),
    "a part of an array": ("let p = [9u64, X, Y]", "p[1..]", "[u64]", "same(R, X, Y)"),
    "a word": ("let p = [X]", "p[..]", "[u64]", "R.len == 1 && R[0] == X"),
    "bytes": ("let p = [1u8, 2, X as u8]", "p[..]", "[u8]", "R.len == 3 && R[2] == X as u8"),
    "two floats": ("let p = [X as f32, Y as f32]", "p[..]", "[f32]", "R.len == 2 && R[0] == X as f32 && R[1] == Y as f32"),
    "four floats": ("let p = [1.0f32, 2.0, X as f32, Y as f32]", "p[..]", "[f32]", "R.len == 4 && R[2] == X as f32 && R[3] == Y as f32"),
    "two doubles": ("let p = [X as f64, Y as f64]", "p[..]", "[f64]", "R.len == 2 && R[0] == X as f64 && R[1] == Y as f64"),
    "a struct of floats": ("let p = Floats { x: X as f32, y: Y as f32 }", "floats_of(p)", "view Floats", "R.x == X as f32 && R.y == Y as f32"),
    "floats in a struct": ("let p = Many { all: [X as f32, Y as f32], n: 1.0 }", "p.all[..]", "[f32]", "R.len == 2 && R[0] == X as f32 && R[1] == Y as f32"),
    "4 KB": ("let p = [X; 512]", "p[..]", "[u64]", "R.len == 512 && R[511] == X && R[0] == X"),
    "a field": ("let p = Flat { n: 1, all: [X, Y] }", "p.all[..]", "[u64]", "same(R, X, Y)"),
    "a field by a function": ("let p = Flat { n: 1, all: [X, Y] }", "part_of(p)", "[u64]", "same(R, X, Y)"),
    "a struct": ("let p = Flat { n: X, all: [X, Y] }", "flat_of(p)", "view Flat", "R.n == X && same(R.all[..], X, Y)"),
    "a deep one": ("let p = Deep { n: 1, of: Flat { n: 2, all: [X, Y] }, more: None }", "p.of.all[..]", "[u64]", "same(R, X, Y)"),
    "a pair": ("let p = (3u8, [X, Y])", "p.1[..]", "[u64]", "same(R, X, Y)"),
    "an option": ("let p = Some(Named { name: [], all: [X, Y] })", "of_option(p)", "[u64]", "same(R, X, Y)"),
    "an option in a struct": ("let p = Deep { n: 1, of: Flat { n: 2, all: [0, 0] }, more: Some(Named { name: [], all: [X, Y] }) }", "(match p.more { Some(a) => a.all[..], None => p.of.all[..] })", "[u64]", "same(R, X, Y)"),
    "one of two by if": ("let p = [X, Y]; let q = [3u64, 4]", "(if one() == 1 { p[..] } else { q[..] })", "[u64]", "same(R, X, Y)"),
    "the other of two by if": ("let q = [X, Y]; let p = [3u64, 4]", "(if one() == 2 { p[..] } else { q[..] })", "[u64]", "same(R, X, Y)"),
    "one of two by match": ("let p = [X, Y]; let q = [3u64, 4]", "(match one() { 1 => p[..], _ => q[..] })", "[u64]", "same(R, X, Y)"),
    "a var": ("var p = [3u64, 4]; p[0] = X; p[1] = Y", "p[..]", "[u64]", "same(R, X, Y)"),
    "a closure": ("let q = [X, Y]; let p = move || q[..]", "p()", "[u64]", "same(R, X, Y)"),
    "a closure in a struct": ("let q = [X, Y]; let p = Holds { f: move || q[..], n: 1 }", "(p.f)()", "[u64]", "same(R, X, Y)"),
    "a closure of a closure": ("let q = [X, Y]; let o = move || q[..]; let p = move || o()", "p()", "[u64]", "same(R, X, Y)"),
    "a view of an array": ("let q = [X, Y]; let p = q[..]", "p", "[u64]", "same(R, X, Y)"),
    "a word by value": ("let p = X", "p", "u64", "R == X"),
}
GIVES = {
    "the view": ("V", "V", "R"),
    "an option": ("Some(V)", "Option<V>", "(R else { panic(\"none\") })"),
    "a struct": ("Shows { all: V, n: 1 }", "Shows", "R.all"),
    "a pair": ("(1usize, V)", "(usize, V)", "R.1"),
    "a number": ("sum(V)", "u64", "NUMBER"),
    "a copy": ("V.to_vec()", "Vec<u64>", "R"),
    "a closure": ("|| V", None, "R()"),
    "a closure of its own": ("{ let v = V; move || v }", None, "R()"),
}
MADE = {
    "move": "WAY(move |_| INNER)",
    "look": "WAY(|_| INNER)",
    "a name": "{ let f = move |_: usize| INNER; WAY(f) }",
    "a name that stays": ("let fN = move |_: usize| INNER", "WAY(fN)"),
    "boxed": ("let fN: move fn(usize) -> T = move |_| INNER", "WAY(fN)"),
    "kept in a struct": ("let kN = Keeps { f: move |_| INNER }", "WAY(kN.f)"),
    "in a closure around it": "WAY(move |i| (move |_: usize| INNER)(i))",
    "in two functions": "TWICE(move |_| INNER)",
    "one that changes": "{ var n = 0usize; WAY(mut move |_| { n += 1; INNER }) }",
    "one that changes, by a name": ("var fN = move |_: usize| INNER", "WAY(mut fN)"),
    "that counts": "{ var n = 0usize; WAY(move |_| { let m = n; INNER }) }",
    "in an iterator that is kept": ("var itN = ITER(move |_| INNER)", "(itN.next() else { panic(\"none\") })"),
    "in an iterator with a name": ("let fN = move |_: usize| INNER; var itN = ITER(fN)", "(itN.next() else { panic(\"none\") })"),
    "in a closure that is given back at once": ("let gN = { INNERS; let b = move |_: usize| INNER; let h = || b(1); move || h() }", "gN()"),
    "in two closures that are given back at once": ("let gN = { INNERS; let b = move |_: usize| INNER; let h = || b(1); let k = || h(); move || k() }", "gN()"),
    "in a closure that a function gives back": ("let gN = backN(X, Y)", "gN()"),
    "in a closure that is given back": ("let gN = LATER(move |_| INNER)", "gN()"),
    "in a closure that is given back, by a name": ("let fN = move |_: usize| INNER; let gN = LATER(fN)", "gN()"),
}


def cases():
    only = os.environ.get("ONLY") or ""
    for through, holds, made in itertools.product(THROUGH, HOLDS, MADE):
        if any(w in str(MADE[made]) for w in ("ITER", "LATER", "move || h()", "backN", "move || k()")) and through not in ("called", "in a closure", "in a closure that is called at once", "in two closures"):
            continue
        for gives in GIVES:
            if gives not in ("the view", "a number") and holds not in ("an array", "a field", "an option", "a closure", "a word"):
                continue
            if gives in ("a number", "a copy") and "same(R, X, Y)" != HOLDS[holds][3]:
                continue
            if "backN" in str(MADE[made]) and gives not in ("a number", "a copy"):
                continue
            if gives == "a struct" and HOLDS[holds][2] != "[u64]" or GIVES[gives][1] is None and made in ("boxed", "kept in a struct"):
                continue
            case = (through, holds, made, gives, "TaskIo")
            if re.search(only, " | ".join(case)):
                yield case


def line(i, case):
    through, holds, made, gives, _ = case
    way = f"way{i}"
    text = THROUGH[through]
    needs = " needs Io, Alloc"
    head = f"@noinline @overlapping fn {way}<U>(body: fn(usize) -> U) -> U{needs} {{ {text} }} "
    head += f"@noinline @overlapping fn twice{i}<U>(body: fn(usize) -> U) -> U{needs} {{ {way}(|i| body(i)) }} " if "TWICE" in str(MADE[made]) else ""
    if "ITER" in str(MADE[made]):
        head = f"@noinline fn iter{i}<U>(body: fn(usize) -> U) -> Iter<U> {{ for i in 1..3usize {{ yield {text.replace('body(1)', 'body(i)')} }} }} "
    if "LATER" in str(MADE[made]):
        head = f"@noinline fn later{i}<U, B: move fn(usize) -> U>(body: B) -> (move fn() -> U) needs Alloc {{ let h = || {text}; move || h() }} "
    if "WAY(mut" in str(MADE[made]):
        head = head.replace("(body: fn", "(mut body: fn").replace("|| body(1)", "mut || body(1)")
    make, view, kind, seen = HOLDS[holds]
    if "backN" in str(MADE[made]):
        inside = {"called": "let h = || b(1); move || h()", "in two closures": "let h = || b(1); let k = || h(); move || call(k)"}.get(through, "let h = || call(|| b(1)); move || h()")
        head = f"@noinline fn back{i}(x: u64, y: u64) -> (move fn() -> {GIVES[gives][1]}) needs Alloc {{ {re.sub(r'(?<![.0-9])X', 'x', re.sub('Y', 'y', make))}; let b = move |_: usize| {GIVES[gives][0].replace('V', view)}; {inside} }} "
    inner, whole, out = GIVES[gives]
    whole = (whole or "").replace("V", kind)
    inner = inner.replace("V", view)
    runs = MADE[made]
    before, run = runs if isinstance(runs, tuple) else ("", runs)
    before, run = [w.replace("INNERS; ", "").replace("INNER", "INN").replace("WAY", way).replace("TWICE", f"twice{i}").replace("ITER", f"iter{i}").replace("LATER", f"later{i}").replace("-> T", "-> " + whole) for w in (before, run)]

    def part(k, x, y):
        name = lambda t: re.sub(r"\b([pqo])\b", lambda m: f"{m[1]}{k}", t)
        value = lambda t: re.sub(r"\bX\b", x, re.sub(r"\bY\b", y, t))
        own = lambda t: value(t).replace("INN", name(inner)).replace("backN", f"back{i}").replace("fN", f"f{k}").replace("gN", f"g{k}").replace("kN", f"k{k}").replace("itN", f"it{k}")
        text = value(name(make)) + "; " + (own(before) + "; " if before else "") + f"let r{k} = {own(run)}"
        return text, f"r{k} == {x} * 10 + {y}" if gives == "a number" else value(seen).replace("R", out.replace("R", f"r{k}"))

    (a, see_a), (b, see_b) = part(1, "7u64", "8u64"), part(2, "5u64", "6u64")
    return head + f'fn p{i}() -> bool needs Io, Alloc {{ {a}; let o1 = over(3); {b}; let o2 = over(9); o1 && o2 && {see_a} && {see_b} }} test "m{i}" {{ {base.UNDER["TaskIo"]}; expect p{i}() }}'


base.HEAD, base.cases, base.line, base.body = HEAD, cases, line, lambda case: line(0, case)
base.is_fine = lambda c: False
if __name__ == "__main__":
    base.main()
