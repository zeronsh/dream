import itertools
import os
import re

import what_tasks_show as base

HEAD = """use std.alloc.{Alloc, Heap}

struct Flat { n: u64, all: [u64; 2] }
struct Holds<T> { v: T }
struct Counts<T> { n: usize, v: T }
struct Two<T> { v: T, w: T }
struct Many<T> { v: T, a: usize, b: usize, c: usize, d: usize, e: usize }
struct Beside<T> { n: f64, all: [T; 2], m: u8 }
impl<T> Many<T> { @noinline fn whole(self) -> T { self.v } }
enum Either<T> { Has(T), Not }
enum Sorts<T> { Whole(T), Part(T, usize), Far(f64, f64, f64, [T; 1]) }
@noinline fn deep(n: u64) -> u64 {
    var a = [n; 300]
    for i in 0..300usize { a[i] = a[i] *% 7 +% i as u64 }
    a.iter().fold(1u64, |s, x| s *% 31 +% x)
}
@noinline fn over(n: u64) -> bool { deep(n) != 0 }
@noinline fn one() -> usize { 1 }
@noinline fn same(a: [u64], x: u64, y: u64) -> bool { a.len == 2 && a[0] == x && a[1] == y }
@noinline fn flat_of(p: Flat) -> view Flat { p }
@noinline fn sees<T>(x: T) -> usize { 1 }
@noinline fn on<T>(move x: T) -> T { x }
"""
SEEN = {
    "an array": ("let p = [X, Y]", "p[..]", "[u64]", "same(R, X, Y)"),
    "a part of an array": ("let p = [9u64, X, Y]", "p[1..]", "[u64]", "same(R, X, Y)"),
    "a var": ("var p = [3u64, 4]; p[0] = X; p[1] = Y", "p[..]", "[u64]", "same(R, X, Y)"),
    "bytes": ("let p = [1u8, X as u8, Y as u8]", "p[..]", "[u8]", "R.len == 3 && R[1] == X as u8 && R[2] == Y as u8"),
    "a text": ("let p = \"{X}-{Y}-{one()}\"", "p[..]", "str", "R == \"{X}-{Y}-1\""),
    "a field": ("let p = Flat { n: 1, all: [X, Y] }", "p.all[..]", "[u64]", "same(R, X, Y)"),
    "a struct": ("let p = Flat { n: X, all: [X, Y] }", "flat_of(p)", "view Flat", "R.n == X && same(R.all[..], X, Y)"),
    "an option of a view": ("let p = [X, Y]", "Some(p[..])", "Option<[u64]>", "same(R else { panic(\"none\") }, X, Y)"),
}
OWNERS = {"a part of an array": "[u64; 3]", "bytes": "[u8; 3]", "a text": "String", "a field": "Flat", "a struct": "Flat"}
IN = {
    "an array of one": ("[T; 1]", "[V]", "b[0]"),
    "an array of two": ("[T; 2]", "[V, V]", "b[one()]"),
    "an array of two, the last": ("[T; 2]", "[V, V]", "b[1]"),
    "an array of three": ("[T; 3]", "[V, V, V]", "b[2]"),
    "an array of four": ("[T; 4]", "[V, V, V, V]", "b[one() + 2]"),
    "an array of two arrays": ("[[T; 1]; 2]", "[[V], [V]]", "b[one()][0]"),
    "an array of options": ("[Option<T>; 2]", "[None, Some(V)]", "(b[1] else { panic(\"none\") })"),
    "an option of an array": ("Option<[T; 1]>", "Some([V])", "(match b { Some(x) => x[0], None => panic(\"none\") })"),
    "a struct of seven words": ("Many<T>", "Many { v: V, a: 1, b: 2, c: 3, d: 4, e: 5 }", "b.v"),
    "a struct of seven words, by a method": ("Many<T>", "Many { v: V, a: 1, b: 2, c: 3, d: 4, e: 5 }", "b.whole()"),
    "an array between numbers": ("Beside<T>", "Beside { n: 1.0, all: [V, V], m: 1 }", "b.all[1]"),
    "an enum of three": ("Sorts<T>", "Sorts.Whole(V)", "(match b { Whole(x) => x, Part(x, _) => x, Far(_, _, _, x) => x[0] })"),
    "an enum of three, the last": ("Sorts<T>", "Sorts.Far(1.0, 2.0, 3.0, [V])", "(match b { Whole(x) => x, Part(x, _) => x, Far(_, _, _, x) => x[0] })"),
    "a struct": ("Holds<T>", "Holds { v: V }", "b.v"),
    "a struct with a number": ("Counts<T>", "Counts { n: 1, v: V }", "b.v"),
    "a struct of two": ("Two<T>", "Two { v: V, w: V }", "(if one() == 1 { b.v } else { b.w })"),
    "a pair": ("(usize, T)", "(1usize, V)", "b.1"),
    "a struct in an array": ("[Holds<T>; 1]", "[Holds { v: V }]", "b[0].v"),
    "an array in a struct": ("Holds<[T; 1]>", "Holds { v: [V] }", "b.v[0]"),
    "an option": ("Option<T>", "Some(V)", "(b else { panic(\"none\") })"),
    "an enum": ("Either<T>", "Either.Has(V)", "(match b { Has(x) => x, Not => panic(\"none\") })"),
}
WAYS = {
    "given back": ("", "T", "IT", "way(ARG)"),
    "given back by a name": ("", "T", "let x = IT; x", "way(ARG)"),
    "given back on a way": ("n: usize", "T", "if n == 1 { return IT }; panic(\"none\")", "way(ARG, one())"),
    "given back in a struct": ("", "Holds<T>", "Holds { v: IT }", "way(ARG).v"),
    "given back with a number": ("", "(usize, T)", "(one(), IT)", "way(ARG).1"),
    "given back as an option": ("", "Option<T>", "Some(IT)", "(way(ARG) else { panic(\"none\") })"),
    "given back whole": ("", "KIND", "b", "{ let b = way(ARG); IT }"),
    "handed on": ("", "T", "on(IT)", "way(ARG)"),
    "handed on whole": ("", "T", "let c = on(move b); { let b = move c; IT }", "way(ARG)"),
    "one of two": ("other: T", "T", "if one() == 1 { IT } else { other }", "way(ARG, OTHER)"),
    "put into what is lent": ("mut out: Option<T> from b", "()", "out = Some(IT)", "{ var out: Option<T> = None; way(ARG, mut out); out else { panic(\"none\") } }"),
    "put into a list": ("mut out: Vec<T> from b", "()", "out.push(IT)", "{ var out: Vec<T> = []; way(ARG, mut out); out.pop() else { panic(\"none\") } }"),
    "in turns": ("n: usize", "T", "var x = IT; for i in 0..n { if i == 7 { x = IT } }; x", "way(ARG, one())"),
    "beside what it is of": ("of: OWNER", "T", "assert sees(of) == 1; IT", "way(ARG, p)"),
    "through two functions": ("", "T", "let x = on(on(IT)); x", "way(ARG)"),
    "in a list": ("", "Vec<T>", "[IT]", "(way(ARG).pop() else { panic(\"none\") })"),
    "by itself": ("n: usize", "T", "if n > 0 { return way(move b, n - 1) }; IT", "way(ARG, one())"),
    "by a closure": ("", "T", "let f = || IT; f()", "way(ARG)"),
}
MODES = {"moved": "move b", "looked at": "b"}
MADE = {"at once": "", "with a name": "let hN = ARG; "}


def cases():
    only = os.environ.get("CASES_WITH") or ""
    for seen, kind, way, mode, made in itertools.product(SEEN, IN, WAYS, MODES, MADE):
        if mode == "looked at" and way in ("by itself", "handed on whole", "given back whole"):
            continue
        case = (seen, kind, way, f"{mode}, {made}", "Alloc")
        if re.search(only, " | ".join(case)):
            yield case


def line(i, case):
    seen, kind, way, how, _ = case
    mode, made = how.split(", ")
    make, view, shown, right = SEEN[seen]
    held, whole, part = IN[kind]
    more, ret, text, run = WAYS[way]
    typed = lambda t: re.sub(r"\bT\b", lambda _: shown, t.replace("KIND", held).replace("OWNER", OWNERS.get(seen, "[u64; 2]")))
    text, run = text.replace("IT", part), run.replace("IT", part)
    head = f"@noinline fn way{i}({MODES[mode]}: {typed(held)}{', ' * bool(more)}{typed(more)}) -> {typed(ret)} needs Alloc {{ {text} }} "

    def half(k, x, y):
        name = lambda t: re.sub(r"\bp\b", f"p{k}", t)
        value = lambda t: re.sub(r"\bX\b", x, re.sub(r"\bY\b", y, t))
        given = whole.replace("V", name(view))
        first = MADE[made].replace("ARG", given).replace("hN", f"h{k}")
        asked = typed(run).replace("ARG", f"move h{k}" if first and mode == "moved" else f"h{k}" if first else given).replace("OTHER", name(view)).replace(", p)", f", p{k})")
        return f"{value(name(make))}; {first}let r{k} = {asked}", value(right).replace("R", f"r{k}")

    (a, see_a), (b, see_b) = half(1, "7u64", "8u64"), half(2, "5u64", "6u64")
    text = f'{a}; let o1 = over(3); {b}; let o2 = over(9); o1 && o2 && {see_a} && {see_b}'
    return re.sub(r"\bway\(", f"way{i}(", f'{head}fn p{i}() -> bool needs Alloc {{ {text} }} test "m{i}" {{ provide Alloc = Heap {{}}; expect p{i}() }}')


base.HEAD, base.cases, base.line, base.body = HEAD, cases, line, lambda case: line(0, case)
base.UNDER = {"Alloc": ""}
base.is_fine = lambda c: True
if __name__ == "__main__":
    base.main()
