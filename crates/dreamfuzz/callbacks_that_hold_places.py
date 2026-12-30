import itertools
import os
import re

import what_tasks_show as base

HEAD = """use std.alloc.{Heap, SharedHeap}
use std.cores.Cores
use std.task.{Io, TaskIo}
use std.time.millis
use std.mem.replace

struct Flat { n: u64, all: [u64; 2] }
struct Floats { x: f32, y: f32 }
struct Many { all: [f32; 2], n: f32 }
struct Named { name: Vec<u8>, all: [u64; 2] }
struct Deep { n: usize, of: Flat, more: Option<Named> }
struct Shows { all: [u64], n: usize }
struct Keeps<T> { f: move fn(usize) -> T }
struct Holds<F> { f: F, n: usize }
struct Listed<F> { all: Vec<F>, n: usize }
struct Kept<T> { v: Option<T> }
trait Make<T> { fn make(move x: T) -> Self }
impl<T> Make<T> for Kept<T> { fn make(move x: T) -> Kept<T> { Kept { v: Some(move x) } } }
trait Put<T> { fn put(mut self, move x: T) }
impl<T> Put<T> for Kept<T> { fn put(mut self, move x: T) { self.v = Some(move x) } }
service Sink<T> { fn take(move x: T); fn give() -> Option<T> }
impl<T> Sink<T> for Kept<T> { fn take(mut self, move x: T) { self.v = Some(move x) } fn give(mut self) -> Option<T> { self.v.take() } }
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
@noinline fn swaps<T>(mut a: T, move b: T) -> T { let old = replace(mut a, move b); old }
@noinline fn as_it_is<T>(move x: T) -> T { x }
@noinline fn calls<U, B: move fn(usize) -> U>(move f: B) -> U { f(1) }
@noinline fn calls_inside<U, B: move fn(usize) -> U>(move h: Holds<B>) -> U { (h.f)(h.n) }
@noinline fn puts_inside<U, B: move fn(usize) -> U>(move h: Holds<B>) -> U { let all = [move h]; (all[0].f)(1) }
@noinline fn puts<U, B: move fn(usize) -> U>(move f: B) -> U { let h = Holds { f: move f, n: 1 }; (h.f)(1) }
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
STAYS = {
    "moved, called": "body(1)",
    "moved, a name": "let f = move body; f(1)",
    "moved, two names": "let f = move body; let g = move f; g(1)",
    "moved, a var": "var f = move body; f(1)",
    "moved, in a block": "{ let f = move body; f(1) }",
    "moved, in a turn": "for i in 1..3usize { let f = move body; return f(i) }; panic(\"none\")",
    "moved, lent": "call(|| body(1))",
    "moved, a name that is lent": "let f = move body; call(|| f(1))",
    "moved, handed on": "calls(move body)",
    "moved, handed on by a name": "let f = move body; calls(move f)",
    "moved, with a number that comes later": "let n: usize; if one() == 1 { n = 1 } else { n = 2 }; body(n)",
    "moved, with a var that comes later": "var n: usize; n = one(); let f = move body; f(n)",
    "moved, with a result that comes later": "let r: U; if one() == 1 { r = body(1) } else { r = body(2) }; r",
}
PUT = {
    "put on a way": "let f = if one() == 1 { move body } else { panic(\"none\") }; f(1)",
    "put into a name that comes later": "let f: B; if one() == 1 { f = move body } else { panic(\"none\") }; f(1)",
    "put into a var that comes later": "var f: B; f = move body; f(1)",
    "put into an option that comes later": "var h: Option<B>; if one() == 1 { h = Some(move body) } else { h = None }; match h { Some(f) => f(1), None => panic(\"none\") }",
    "called, then put into a name that comes later": "let r = body(1); let f: B; f = move body; let k = f(2); r",
    "put by a function": "let f = as_it_is(move body); f(1)",
    "put by a function, at once": "as_it_is(move body)(1)",
    "put into a struct": "let h = Holds { f: move body, n: 1 }; (h.f)(1)",
    "put into a struct, at once": "(Holds { f: move body, n: 1 }.f)(1)",
    "put into a struct, and only counted": "let h = Holds { f: move body, n: 1 }; assert h.n == 1; (h.f)(h.n)",
    "put into a pair": "let h = (move body, 1usize); (h.0)(1)",
    "put into an option": "let h = Some(move body); match h { Some(f) => f(1), None => panic(\"none\") }",
    "put into an option, asked": "let h = Some(move body); if h is Some(f) { return f(1) }; panic(\"none\")",
    "put into an array": "let h = [move body]; h[0](1)",
    "put into a list": "let h = [move body].iter().map(|f| f(1)).next(); h else { panic(\"none\") }",
    "put into a closure": "call(move || body(1))",
    "put into a closure with a name": "let f = move || body(1); f()",
    "put into a closure that is lent": "let f = move || body(1); call(f)",
    "put into a task": "Io.wait(Io.spawn(move || body(1)))",
    "put into one of two tasks": "Io.both(move || body(1), || 1usize).0",
    "put away by another": "puts(move body)",
    "put into an option later": "var h: Option<B> = None; h = Some(move body); match h { Some(f) => f(1), None => panic(\"none\") }",
    "put into an option, taken by another": "var h = Some(move body); let f = h.take() else { panic(\"none\") }; f(1)",
    "put into an option, replaced": "var h = Some(move body); let f = replace(mut h, None) else { panic(\"none\") }; f(1)",
    "put into a list that grows": "let h: Vec<B> = [move body]; h[0](1)",
    "put into a box": "let h = Box.new(move body); h.contents()(1)",
}
INSIDE = {
    "a struct": ("Holds<B>", "Holds { f: BODY, n: 1 }"),
    "a pair": ("(B, usize)", "(BODY, 1usize)"),
    "an option": ("Option<B>", "Some(BODY)"),
    "an array": ("[B; 1]", "[BODY]"),
    "a list": ("Vec<B>", "[BODY]"),
    "a struct with a list": ("Listed<B>", "Listed { all: [BODY], n: 1 }"),
    "a box": ("Box<B>", "Box.new(BODY)"),
}
STAYS_INSIDE = {
    "a struct, called": "(body.f)(body.n)",
    "a struct, a name": "let h = move body; (h.f)(h.n)",
    "a struct, its field": "let f = move body.f; f(1)",
    "a struct, opened": "let Holds { f, n } = move body; f(n)",
    "a struct, matched": "match move body { Holds { f, n } => f(n) }",
    "a struct, lent": "call(|| (body.f)(1))",
    "a struct, handed on": "calls_inside(move body)",
    "a pair, called": "(body.0)(body.1)",
    "a pair, opened": "let (f, n) = move body; f(n)",
    "an option, matched": "match body { Some(f) => f(1), None => panic(\"none\") }",
    "an option, asked": "if body is Some(f) { return f(1) }; panic(\"none\")",
    "an array, called": "body[0](1)",
    "an array, a name": "let h = move body; h[0](1)",
    "an array, in turns": "for f in body { return f(1) }; panic(\"none\")",
}
PUT_INSIDE = {
    "a struct, into an option": "let h = Some(move body); match h { Some(k) => (k.f)(1), None => panic(\"none\") }",
    "a struct, its field into a pair": "let h = (move body.f, 1usize); (h.0)(1)",
    "a struct, its field handed on": "puts(move body.f)",
    "a struct, opened and handed on": "let Holds { f, n } = move body; puts(move f)",
    "a struct, put away by another": "puts_inside(move body)",
    "a struct, into a closure": "call(move || (body.f)(1))",
    "a pair, opened, into a struct": "let (f, n) = move body; let h = Holds { f: move f, n }; (h.f)(1)",
    "an option, taken": "let f = move body else { panic(\"none\") }; f(1)",
    "an option, into a task": "Io.wait(Io.spawn(move || match body { Some(f) => f(1), None => panic(\"none\") }))",
    "an array, into a struct": "let h = Holds { f: move body, n: 1 }; (h.f[0])(1)",
    "an option, taken by another": "var o = move body; let f = o.take() else { panic(\"none\") }; f(1)",
    "an option, replaced": "var o = move body; let f = replace(mut o, None) else { panic(\"none\") }; f(1)",
    "an option, swapped": "var o = move body; let f = swaps(mut o, None) else { panic(\"none\") }; f(1)",
    "an option, asked and moved": "if move body is Some(move f) { return f(1) }; panic(\"none\")",
    "an option, put later": "var o: Option<B> = None; o = move body; match o { Some(f) => f(1), None => panic(\"none\") }",
    "an option, put on a way": "let o = if one() == 1 { move body } else { None }; match o { Some(f) => f(1), None => panic(\"none\") }",
    "a list, called": "body[0](1)",
    "a list, a name": "let h = move body; h[0](1)",
    "a list, in turns": "for f in move body { return f(1) }; panic(\"none\")",
    "a list, over it": "body.iter().map(|f| f(1)).next() else { panic(\"none\") }",
    "a struct with a list, called": "body.all[0](body.n)",
    "a box, called": "body.contents()(1)",
}
HELD = {
    "called": ("", "body(1)"),
    "from a struct": ("let h = Holds { f: move body, n: 1 }; ", "(h.f)(1)"),
    "from an option": ("let h = Some(move body); ", "(match h { Some(f) => f(1), None => panic(\"none\") })"),
}
OUT = {
    "by a callback": ("R, ", ", turn: fn(move U) -> R", "R", "", "turn(IT)", "WAY, |x| x)"),
    "by a callback that is moved": ("R, G: move fn(move U) -> R, ", ", move turn: G", "R", "", "turn(IT)", "WAY, move |x| x)"),
    "by a callback that keeps it": ("", ", mut put: fn(move U)", "()", "", "put(IT)", "{ var out: Option<T> = None; WAY, mut |x| { out = Some(move x) }); out else { panic(\"none\") } }"),
    "by a callback that collects": ("", ", mut put: fn(move U)", "()", "", "put(IT)", "{ var out: Vec<T> = []; WAY, mut |x| out.push(move x)); out.pop() else { panic(\"none\") } }"),
    "by a trait": ("V: Make<U>, ", "", "V", "", "V.make(IT)", "{ let k: Kept<T> = WAY); let Kept { v } = move k; v else { panic(\"none\") } }"),
    "into what a trait fills": ("V: Put<U>, ", ", mut out: V", "()", "", "out.put(IT)", "{ var k: Kept<T> = Kept { v: None }; WAY, mut k); let Kept { v } = move k; v else { panic(\"none\") } }"),
    "added up by a service": ("", "", "()", ", Sink<U>", "Sink<U>.take(IT)", "{ provide Sink<T> = Kept { v: None }; WAY); let r = Sink<T>.give() else { panic(\"none\") }; let o = over(4); if o { sum(r) } else { 0 } }"),
    "added up by a callback": ("R, ", ", turn: fn(move U) -> R", "R", "", "turn(IT)", "WAY, |x| sum(x))"),
    "added up by a callback that changes": ("", ", mut put: fn(move U)", "()", "", "put(IT)", "{ var out = 0u64; WAY, mut |x| { out = sum(x) }); out }"),
}
OUTSIDE = {f"{out}, {held}": (OUT[out], HELD[held]) for out in OUT for held in HELD}
MOVED = {**STAYS, **PUT, **STAYS_INSIDE, **PUT_INSIDE, **OUTSIDE}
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
    only = os.environ.get("CASES_WITH") or ""
    for through, holds, made in itertools.product({**THROUGH, **MOVED}, HOLDS, MADE):
        if any(w in str(MADE[made]) for w in ("ITER", "LATER", "move || h()", "backN", "move || k()")) and through not in ("called", "in a closure", "in a closure that is called at once", "in two closures"):
            continue
        if through in MOVED and (made == "look" or re.search("ITER|TWICE|WAY\\(mut|n \\+= 1", str(MADE[made]))):
            continue
        for gives in GIVES:
            if gives not in ("the view", "a number") and holds not in ("an array", "a field", "an option", "a closure", "a word"):
                continue
            if gives in ("a number", "a copy") and "same(R, X, Y)" != HOLDS[holds][3]:
                continue
            if "backN" in str(MADE[made]) and gives not in ("a number", "a copy"):
                continue
            if through in OUTSIDE and GIVES[gives][1] is None or through.startswith("added up") and (gives != "the view" or "same(R, X, Y)" != HOLDS[holds][3]):
                continue
            if gives == "a struct" and HOLDS[holds][2] != "[u64]" or GIVES[gives][1] is None and made in ("boxed", "kept in a struct"):
                continue
            case = (through, holds, made, gives, "TaskIo")
            if re.search(only, " | ".join(case)):
                yield case


def in_another(run, to):
    at = run.index("WAY(") + 4
    end, open_ones = at, 1
    while open_ones:
        open_ones += {"(": 1, ")": -1}.get(run[end], 0)
        end += 1
    given = run[at:end - 1]
    given = "move " + given if to != "BODY" and re.fullmatch(r"[\w.]+", given) else given
    return run[:at] + to.replace("BODY", given) + run[end - 1:]


def line(i, case, placed=None):
    through, holds, made, gives = case[:4]
    way = f"way{i}"
    text = {**THROUGH, **MOVED}[through]
    needs = " needs Io, Alloc"
    head = f"@noinline @overlapping fn {way}<U>(body: fn(usize) -> U) -> U{needs} {{ {text} }} "
    kept = INSIDE.get(through.split(",")[0]) or ("B", "BODY")
    if through in OUTSIDE:
        (generics, params, ret, services, runs, given), (first, it) = text
        head = f"@noinline fn {way}<U, {generics}B: move fn(usize) -> U>(move body: B{params}) -> {ret}{needs}{services} {{ {first}{runs.replace('IT', it)} }} "
    elif through in MOVED:
        head = f"@noinline fn {way}<U, B: move fn(usize) -> U>(move body: {kept[0]}) -> U{needs} {{ {text} }} "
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
    whole = re.sub(r"\bV\b", lambda _: kind, whole or "")
    inner = inner.replace("V", view)
    runs = MADE[made]
    before, run = runs if isinstance(runs, tuple) else ("", runs)
    run = in_another(run, kept[1]) if through in MOVED else run
    if through in OUTSIDE:
        at = run.index("WAY(")
        run = run[:at] + given.replace("WAY", run[at:-1 if at == 0 else run.rindex(")")]) + (run[run.rindex(")") + 1:] if at else "")
        run = re.sub(r"\bT\b", lambda _: whole, run)
    before, run = [w.replace("INNERS; ", "").replace("INNER", "INN").replace("WAY", way).replace("TWICE", f"twice{i}").replace("ITER", f"iter{i}").replace("LATER", f"later{i}").replace("-> T", "-> " + whole) for w in (before, run)]

    def part(k, x, y):
        name = lambda t: re.sub(r"\b([pqo])\b", lambda m: f"{m[1]}{k}", t)
        value = lambda t: re.sub(r"\bX\b", x, re.sub(r"\bY\b", y, t))
        own = lambda t: value(t).replace("INN", name(inner)).replace("backN", f"back{i}").replace("fN", f"f{k}").replace("gN", f"g{k}").replace("kN", f"k{k}").replace("itN", f"it{k}")
        see = f"r{k} == {x} * 10 + {y}" if gives == "a number" or through.startswith("added up") else value(seen).replace("R", out.replace("R", f"r{k}"))
        if placed:
            return placed(f"{i}_{k}", f"p{k}", value(name(make)), own(before), own(run), see, "u64" if through.startswith("added up") else whole)
        return value(name(make)) + "; " + (own(before) + "; " if before else "") + f"let r{k} = {own(run)}", see

    (a, see_a), (b, see_b) = part(1, "7u64", "8u64"), part(2, "5u64", "6u64")
    return head + f'fn p{i}() -> bool needs Io, Alloc {{ {a}; let o1 = over(3); {b}; let o2 = over(9); o1 && o2 && {see_a} && {see_b} }} test "m{i}" {{ {base.UNDER["TaskIo"]}; expect p{i}() }}'


base.HEAD, base.cases, base.line, base.body = HEAD, cases, line, lambda case: line(0, case)
base.NO_PROGRAM = "E0500: this closure moves"
STAY = {**STAYS, **STAYS_INSIDE, **{k: v for k, v in OUTSIDE.items() if k.endswith(", called") or k.startswith("added up by a callback")}}
ENDS_BEFORE = ("a deep one", "an option", "an option in a struct")
base.is_fine = lambda c: c[2] not in ("a name", "that counts") and not (c[0] in OUTSIDE and c[1] in ENDS_BEFORE and c[3] not in ("a number", "a copy")) and (c[0] in STAY and c[2] != "in a closure around it" or c[0] in MOVED and (c[3] in ("a number", "a copy") or c[1] in ("a view of an array", "a word by value")))
if __name__ == "__main__":
    base.main()
