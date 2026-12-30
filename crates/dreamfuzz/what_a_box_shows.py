import itertools
import os
import re

import what_tasks_show as base

HEAD = """use std.alloc.{Alloc, Heap}

struct Flat { n: u64, all: [u64; 2] }
struct Kept<T> { l: Vec<move fn() -> T> }
struct Sure<T> { f: move fn() -> T, n: usize }
@noinline fn deep(n: u64) -> u64 {
    var a = [n; 300]
    for i in 0..300usize { a[i] = a[i] *% 7 +% i as u64 }
    a.iter().fold(1u64, |s, x| s *% 31 +% x)
}
@noinline fn over(n: u64) -> bool needs Alloc {
    let a = [n; 2].to_vec()
    let b = "{n} is written where something ended"
    let c = [n; 4].to_vec()
    deep(n) != 0 && a[1] == n && b.len > 9 && c[3] == n
}
@noinline fn one() -> usize { 1 }
@noinline fn text(n: u64) -> String needs Alloc { "a text of its own: {n}" }
@noinline fn same(a: [u64], x: u64, y: u64) -> bool { a.len == 2 && a[0] == x && a[1] == y }
fn all_given<T>(move l: Vec<move fn() -> T>) -> Vec<T> needs Alloc { var out: Vec<T> = []; for f in move l { out.push(f()) }; out }
fn all_lent<T>(l: Vec<move fn() -> T>) -> Vec<T> needs Alloc { var out: Vec<T> = []; for f in l { out.push(f()) }; out }
fn all_there<T>(move l: Vec<Option<move fn() -> T>>) -> Vec<T> needs Alloc { var out: Vec<T> = []; for f in move l { if f is Some(g) { out.push(g()) } }; out }
@noinline fn past<T>(move l: Vec<move fn() -> T>) -> usize { l.len }
@noinline fn dropped<T>(move x: T) -> usize { 1 }
fn given<T>(move f: move fn() -> T) -> T { f() }
fn opened<T, F: move fn() -> T>(move f: F) -> T { f() }
fn lent<T>(f: fn() -> T) -> T { f() }
fn of_struct<T>(move s: Sure<T>) -> T { (s.f)() }
fn of_pair<T>(move s: (move fn() -> T, usize)) -> T { (s.0)() }
fn of_option<T>(move s: Option<move fn() -> T>) -> T { match move s { Some(f) => f(), None => panic("none") } }
fn of_array<T>(move s: [move fn() -> T; 1]) -> T { (s[0])() }
fn together<T>(move f: move fn() -> T, n: u64) -> T needs Alloc { let own = "{n} and more of it"; let r = f(); assert own.len > 3; r }
"""
TOOK = {
    "an array": ("let p = [6u64, 7]", "p[..]", "[u64]", "same(R, 6, 7)"),
    "a part of an array": ("let p = [5u64, 6, 7]", "p[1..]", "[u64]", "same(R, 6, 7)"),
    "bytes": ("let p = [6u8, 7]", "p[..]", "[u8]", "R.len == 2 && R[0] == 6 && R[1] == 7"),
    "an array in a struct": ("let p = Flat { n: 1, all: [6, 7] }", "p.all[..]", "[u64]", "same(R, 6, 7)"),
    "an array of arrays": ("let p = [[1u64, 2], [6, 7]]", "p[one()][..]", "[u64]", "same(R, 6, 7)"),
    "one of two arrays": ("let p = [6u64, 7]; let q = [8u64, 9]", "(if one() == 1 { p[..] } else { q[..] })", "[u64]", "same(R, 6, 7)"),
    "an array beside a text": ("let p = [6u64, 7]; let q = text(7)", "(if q.len == 20 { p[..] } else { p[1..] })", "[u64]", "same(R, 6, 7)"),
    "an array of literals": ("let p = [\"six\", \"seven\"]", "p[..]", "[str]", "R.len == 2 && R[1] == \"seven\""),
    "an option of a view": ("let p = [6u64, 7]", "Some(p[..])", "Option<[u64]>", "same(R else { panic(\"none\") }, 6, 7)"),
    "a String": ("let p = text(7)", "p[..]", "str", "R == \"a text of its own: 7\""),
    "a Vec": ("let p: Vec<u64> = [6, 7]", "p[..]", "[u64]", "same(R, 6, 7)"),
    "an array of texts": ("let p = [text(1), text(7)]", "p[1][..]", "str", "R == \"a text of its own: 7\""),
    "a number": ("let p = 6u64", "p + 1", "u64", "R == 7"),
    "a list of its own": ("let p = [6u64, 7]", "p.to_vec()", "Vec<u64>", "same(R[..], 6, 7)"),
}
WAYS = {
    "a list to a function": ("let all = all_given([F])", "all[0]"),
    "a list with a name to a function": ("let l: Vec<move fn() -> T> = [F]; let all = all_given(move l)", "all[0]"),
    "a list that is lent": ("let l: Vec<move fn() -> T> = [F]; let all = all_lent(l)", "all[0]"),
    "a list, by its place": ("let l: Vec<move fn() -> T> = [F]; let r = l[0]()", "r"),
    "a list that is filled, to a function": ("var l: Vec<move fn() -> T> = []; l.push(F); let all = all_given(move l)", "all[0]"),
    "a loop here": ("var l: Vec<move fn() -> T> = []; l.push(F); var out: Vec<T> = []; for f in move l { out.push(f()) }", "out[0]"),
    "a loop here, lent": ("var l: Vec<move fn() -> T> = []; l.push(F); var out: Vec<T> = []; for f in l { out.push(f()) }", "out[0]"),
    "a loop here over a list that is written": ("let l: Vec<move fn() -> T> = [F]; var out: Vec<T> = []; for f in l { out.push(f()) }", "out[0]"),
    "a list that is filled on a way": ("var l: Vec<move fn() -> T> = []; if one() == 1 { l.push(F) }; let all = all_given(move l)", "all[0]"),
    "a list that is filled in a block": ("var l: Vec<move fn() -> T> = []; { l.push(F); assert over(6) }; let all = all_given(move l)", "all[0]"),
    "a list that is filled in turns": ("var l: Vec<move fn() -> T> = []; for i in 0..2u64 { l.push(F); assert over(i) }; let all = all_given(move l)", "all[0]"),
    "a list that is filled twice": ("var l: Vec<move fn() -> T> = []; l.push(F); let first = l[0](); l.push(move || first); let all = all_given(move l)", "all[1]"),
    "a list that is handed on, on a way": ("var l: Vec<move fn() -> T> = []; l.push(F); let all = if one() == 1 { all_given(move l) } else { all_lent(l) }", "all[0]"),
    "a list that is looked at and dropped by a function": ("var l: Vec<move fn() -> T> = []; l.push(F); let r = l[0](); let n = past(move l); assert n == 1; assert over(6)", "r"),
    "a list that is looked at and dropped by an open function": ("let l: Vec<move fn() -> T> = [F]; let r = l[0](); let n = dropped(move l); assert n == 1; assert over(6)", "r"),
    "a list that is looked at and refilled": ("var l: Vec<move fn() -> T> = []; l.push(F); let r = l[0](); l = []; assert over(6)", "r"),
    "a list that is looked at and emptied": ("var l: Vec<move fn() -> T> = []; l.push(F); let r = l[0](); l.clear(); assert over(6)", "r"),
    "a list whose last is taken": ("var l: Vec<move fn() -> T> = []; l.push(F); let f = l.pop() else { panic(\"none\") }; let r = given(move f)", "r"),
    "a loop here that leaves": ("var l: Vec<move fn() -> T> = []; l.push(F); var out: Vec<T> = []; for f in move l { out.push(f()); if one() == 1 { break } }; assert over(6)", "out[0]"),
    "a loop here that hands on": ("var l: Vec<move fn() -> T> = []; l.push(F); var out: Vec<T> = []; for f in move l { out.push(given(move f)) }; assert over(6)", "out[0]"),
    "two loops here": ("var l: Vec<move fn() -> T> = []; l.push(F); var n = 0usize; for f in l { let r = f(); n += 1 }; var out: Vec<T> = []; for f in move l { out.push(f()) }; assert n == 1", "out[0]"),
    "a list of options": ("var l: Vec<Option<move fn() -> T>> = []; l.push(Some(F)); let all = all_there(move l)", "all[0]"),
    "a list that is moved to another name": ("var l: Vec<move fn() -> T> = []; l.push(F); let m = move l; let all = all_given(move m)", "all[0]"),
    "a list in a struct": ("var s: Kept<T> = Kept { l: [] }; s.l.push(F); let all = all_given(move s.l)", "all[0]"),
    "a name": ("let f = F; let r = f()", "r"),
    "a name with a type": ("let f: move fn() -> T = F; let r = f()", "r"),
    "straight": ("let r = given(F)", "r"),
    "straight, open": ("let r = opened(F)", "r"),
    "straight, beside a text": ("let r = together(F, 3)", "r"),
    "a name, handed on": ("let f = F; let r = given(move f)", "r"),
    "a name, lent": ("let f = F; let r = lent(f)", "r"),
    "a struct": ("let r = of_struct(Sure { f: F, n: 1 })", "r"),
    "a pair": ("let r = of_pair((F, 1))", "r"),
    "an option": ("let r = of_option(Some(F))", "r"),
    "an array": ("let r = of_array([F])", "r"),
    "a struct here": ("let s = Sure { f: F, n: 1 }; let r = (s.f)()", "r"),
    "a pair here": ("let s: (move fn() -> T, usize) = (F, 1); let r = (s.0)()", "r"),
    "on a way": ("let all = if one() == 1 { all_given([F]) } else { [] }", "all[0]"),
}
WHERE = {
    "here": "TOOK; WAY; let o = over(3); let ok = o && LOOK",
    "in a block": "TOOK; let ok = { WAY; let o = over(3); o && LOOK }; assert over(4)",
    "all in a block": "let ok = { TOOK; WAY; let o = over(3); o && LOOK }; assert over(4)",
    "in turns": "var ok = true; for i in 0..3u64 { TOOK; WAY; let o = over(i); ok = ok && o && LOOK }",
    "before a block": "TOOK; WAY; let ok = { let o = over(3); o && LOOK }; assert over(4)",
    "in a heap": "TOOK; let ok = { provide Alloc = Heap {}; WAY; let o = over(3); o && LOOK }; assert over(4)",
    "in a closure": "TOOK; let g = || { WAY; let o = over(3); o && LOOK }; let ok = g()",
    "out of a block": "TOOK; let z = { WAY; SEEN }; let o = over(3); let ok = o && LAST",
    "out of a turn": "TOOK; let z = loop { WAY; break SEEN }; let o = over(3); let ok = o && LAST",
    "the whole out of a block": "TOOK; let z = { WAY; ALL }; let o = over(3); let ok = o && OF_ALL",
    "the whole out of a function in it": "TOOK; let g = || { WAY; ALL }; let z = g(); let o = over(3); let ok = o && OF_ALL",
    "the whole into a name before it": "TOOK; var kept: Option<ALL_OF> = None; { WAY; kept = Some(ALL) }; let o = over(3); let z = move kept else { panic(\"none\") }; let ok = o && OF_ALL",
    "in a closure over the whole": "TOOK; WAY; let h = move || LOOK; let o = over(3); let ok = o && h()",
    "in a closure over a closure": "TOOK; WAY; let h = move || LOOK; let k = move || h(); let o = over(3); let ok = o && lent(k)",
    "in a closure that is handed on": "TOOK; WAY; let h = move || LOOK; let o = over(3); let ok = o && given(move h)",
    "out of a block by a closure": "TOOK; let h = { WAY; move || LOOK }; let o = over(3); let ok = o && h()",
    "out of a block by a closure over a closure": "TOOK; let k = { WAY; let h = move || LOOK; move || h() }; let o = over(3); let ok = o && k()",
    "out of a block by a closure in a box": "TOOK; let h: move fn() -> bool = { WAY; move || LOOK }; let o = over(3); let ok = o && given(move h)",
    "out by a list of closures": "TOOK; var kept: Vec<move fn() -> bool> = []; { WAY; kept.push(move || LOOK) }; let o = over(3); let ok = o && kept[0]()",
    "in a closure that gives it": "TOOK; WAY; let h = move || SEEN; let z = h(); let o = over(3); let ok = o && LAST",
    "out of a block by a closure that gives it": "TOOK; let h = { WAY; move || SEEN }; let o = over(3); let z = h(); let ok = o && LAST",
    "out by a list": "TOOK; var kept: Vec<T> = []; { WAY; kept.push(SEEN) }; let o = over(3); let z = kept.pop() else { panic(\"none\") }; let ok = o && LAST",
}
IN = ("a test", "a function")


def cases():
    only = os.environ.get("CASES_WITH") or ""
    for took, way, where, in_ in itertools.product(TOOK, WAYS, WHERE, IN):
        if took == "a list of its own" and re.search("out|whole|gives", where):
            continue
        case = (took, way, where, in_, "Heap")
        if re.search(only, " | ".join(case)):
            yield case


def body(case):
    took, way, where, _, _ = case
    make, view, shown, right = TOOK[took]
    run, seen = WAYS[way]
    whole = seen.removesuffix("[0]")
    text = WHERE[where].replace("OF_ALL", "(" + right.replace("R", "z" + seen.removeprefix(whole)) + ")").replace("ALL_OF", "Vec<T>" if whole != seen else "T").replace("ALL", "move " * (whole != seen) + whole).replace("TOOK", make).replace("WAY", run).replace("SEEN", seen).replace("LOOK", "(" + right.replace("R", seen) + ")").replace("LAST", "(" + right.replace("R", "z") + ")")
    text = re.sub(r"\bT\b", lambda _: shown, text)
    return re.sub(r"\bF\b", lambda _: "move || " + view, text)


def line(i, case):
    if case[3] == "a test":
        return f'test "m{i}" {{ provide Alloc = Heap {{}}; {body(case)}; expect ok }}'
    return f'fn p{i}() -> bool needs Alloc {{ {body(case)}; ok }} test "m{i}" {{ provide Alloc = Heap {{}}; expect p{i}() }}'


base.HEAD, base.cases, base.body, base.line = HEAD, cases, body, line
base.UNDER = {"Heap": ""}
base.is_fine = lambda c: False
if __name__ == "__main__":
    base.main()
