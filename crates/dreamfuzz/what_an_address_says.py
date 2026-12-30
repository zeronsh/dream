import collections
import concurrent.futures as cf
import os
import pathlib
import re
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-what-an-address-says-"))
HEAD = """use std.alloc.{Arena, Heap, SharedHeap}
use std.refs.Ref
use std.box.Box
use std.lock.{Lock, Once}
use std.task.Channel
use std.mem.swap
use std.iter.Iter
struct Seen { t: str, n: u32 }
struct Own { v: str, c: Ref<str> }
struct Cells { a: Ref<str>, b: Ref<str> }
struct Both { a: Ref<str>, b: Ref<str>, v: str }
struct Deep { o: Own, n: u32 }
struct Of<T> { v: T, c: Ref<T> }
struct Calls { f: static fn(str) -> usize, t: str }
enum Way { One(str, Ref<str>), None }
enum Bad { Of(str) }
trait Does { fn does(self) }
trait Says { fn says(self) -> str }
impl Says for str { fn says(self) -> str { self } }
linear struct Must { n: u32 }
@noinline fn cut(s: str) -> String needs Alloc { "{s}!" }
"""
A = 'let a = cut("abc and more")'
LASTS = 'let a = "abc and more!"'
FACTS = {}


def fact(name, head, body, harmless, honest, silent, outer, call, seen, want, plain=None, is_open=False, says=None):
    FACTS[name] = dict(head=head, body=body, harmless=harmless, honest=honest, silent=silent, outer=outer, call=call, seen=seen, want=want, plain=plain, is_open=is_open, says=says)


fact("a `mut` option", "(mut l: Option<str> from k, k: str)", "l = Some(k)", "l = None", "static fn(mut l: Option<str> from k, k: str)", "static fn(mut Option<str>, str)", "var l: Option<str> = None", "F(mut l, a)", 'l.or("none")', "none", is_open=True)
fact("a field of a `mut` struct", "(mut l: Seen from k, k: str)", "l.t = k", "l.n += 1", "static fn(mut l: Seen from k, k: str)", "static fn(mut Seen, str)", 'var l = Seen { t: "none", n: 1 }', "F(mut l, a)", "l.t", "none")
fact("an item of a `mut` slice", "(mut l: [str] from k, k: str)", "l[0] = k", "l[0] = l[1]", "static fn(mut l: [str] from k, k: str)", "static fn(mut [str], str)", 'var l = ["none", "none"]', "F(mut l, a)", "l[0]", "none")
fact("a pair behind `mut`", "(mut l: (str, u32) from k, k: str)", "l = (k, 1)", "l.1 = 2", "static fn(mut l: (str, u32) from k, k: str)", "static fn(mut (str, u32), str)", 'var l = ("none", 1)', "F(mut l, a)", "l.0", "none")
fact("one `mut` into the other", "(mut l: Seen from k, mut k: Seen)", "l = k", "k.n = l.n", "static fn(mut l: Seen from k, mut k: Seen)", "static fn(mut Seen, mut Seen)", 'var l = Seen { t: "none", n: 1 }', "{ var k = Seen { t: a, n: 1 }; F(mut l, mut k) }", "l.t", "none")
fact("two that change places", "(mut l: Seen from k, mut k: Seen from l)", "swap(mut l, mut k)", "k.n = l.n", "static fn(mut l: Seen from k, mut k: Seen from l)", "static fn(mut Seen, mut Seen)", 'var l = Seen { t: "none", n: 1 }', "{ var k = Seen { t: a, n: 1 }; F(mut l, mut k) }", "l.t", "none")
fact("a cell", "(c: Ref<str> from k, k: str)", "c.set(k)", "", "static fn(c: Ref<str> from k, k: str)", "static fn(Ref<str>, str)", 'let c: Ref<str> = Ref.new("none")', "F(c, a)", "c.get()", "none", is_open=True)
fact("a cell in a struct", "(o: Own from k, k: str)", "o.c.set(k)", "", "static fn(o: Own from k, k: str)", "static fn(Own, str)", 'let c: Ref<str> = Ref.new("none")', 'F(Own { v: "", c }, a)', "c.get()", "none")
fact("the cell beside a view", "(o: Own)", "o.c.set(o.v)", "", None, "static fn(Own)", 'let c: Ref<str> = Ref.new("none")', "F(Own { v: a, c })", "c.get()", "none")
fact("the cell beside a view, by another", "(o: Own)", "store(o)", "", None, "static fn(Own)", 'let c: Ref<str> = Ref.new("none")', "F(Own { v: a, c })", "c.get()", "none", says="fn store(o: Own) { o.c.set(o.v) }")
fact("the cell beside a view, in a pair", "(o: (str, Ref<str>))", "o.1.set(o.0)", "", None, "static fn((str, Ref<str>))", 'let c: Ref<str> = Ref.new("none")', "F((a, c))", "c.get()", "none")
fact("the cell beside a view, in a slice", "(o: [Own])", "for x in o { x.c.set(x.v) }", "", None, "static fn([Own])", 'let c: Ref<str> = Ref.new("none")', "F([Own { v: a, c }])", "c.get()", "none")
fact("the cell beside a view, from one to the next", "(o: [Own])", "o[0].c.set(o[1].v)", "", None, "static fn([Own])", 'let c: Ref<str> = Ref.new("none")', 'F([Own { v: "", c }, Own { v: a, c }])', "c.get()", "none")
fact("the cell beside a view, further in", "(o: Deep)", "o.o.c.set(o.o.v)", "", None, "static fn(Deep)", 'let c: Ref<str> = Ref.new("none")', "F(Deep { o: Own { v: a, c }, n: 1 })", "c.get()", "none")
fact("the cell beside a view, in an option", "(o: Option<Own>)", "if o is Some(x) { x.c.set(x.v) }", "", None, "static fn(Option<Own>)", 'let c: Ref<str> = Ref.new("none")', "F(Some(Own { v: a, c }))", "c.get()", "none")
fact("the cell beside a view, in a variant", "(o: Way)", "match o { Way.One(v, c) => c.set(v), Way.None => { } }", "", None, "static fn(Way)", 'let c: Ref<str> = Ref.new("none")', "F(Way.One(a, c))", "c.get()", "none")
fact("the cell beside a view, behind `mut`", "(mut o: Own)", "o.c.set(o.v)", "o.v = o.v", None, "static fn(mut Own)", 'let c: Ref<str> = Ref.new("none")', "{ var o = Own { v: a, c }; F(mut o) }", "c.get()", "none")
fact("the cell beside a view, moved in", "(move o: Own)", "o.c.set(o.v)", "", None, "static fn(move Own)", 'let c: Ref<str> = Ref.new("none")', "{ let o = Own { v: a, c }; F(move o) }", "c.get()", "none")
fact("the cell beside a view, of an open type", "<T: Copy>(o: Of<T>)", "o.c.set(o.v)", "", None, "static fn(Of<str>)", 'let c: Ref<str> = Ref.new("none")', "{ let s: str = a; F(Of<str> { v: s, c }) }", "c.get()", "none")
fact("one cell into the next", "(o: Cells)", "o.a.set(o.b.get())", "", None, "static fn(Cells)", 'let c: Ref<str> = Ref.new("none")', "{ provide Alloc = Arena(1.kib); F(Cells { a: c, b: Ref.new(a) }) }", "c.get()", "none")
fact("one cell into the next, beside a view", "(o: Both)", "o.a.set(o.b.get())", "", None, "static fn(Both)", 'let c: Ref<str> = Ref.new("none")', '{ provide Alloc = Arena(1.kib); F(Both { a: c, b: Ref.new(a), v: "" }) }', "c.get()", "none")
fact("a view into one of two cells", "(o: Both)", "o.b.set(o.v)", "", None, "static fn(Both)", 'let c: Ref<str> = Ref.new("none")', '{ let d: Ref<str> = Ref.new(""); F(Both { a: d, b: c, v: a }) }', "c.get()", "none")
fact("one cell into the next, behind `mut`", "(mut o: Cells)", "o.a.set(o.b.get())", "o.a = o.b", None, "static fn(mut Cells)", 'let c: Ref<str> = Ref.new("none")', "{ provide Alloc = Arena(1.kib); var o = Cells { a: c, b: Ref.new(a) }; F(mut o) }", "c.get()", "none")
fact("one cell into the next, behind `mut`, by another address", "(mut o: Cells)", "NEXT(mut o)", "", None, "static fn(mut Cells)", 'let c: Ref<str> = Ref.new("none")', "{ provide Alloc = Arena(1.kib); var o = Cells { a: c, b: Ref.new(a) }; F(mut o) }", "c.get()", "none", says="const NEXT: static fn(mut Cells) = next\nfn next(mut o: Cells) { o.a.set(o.b.get()) }")
fact("one cell into the next, by another address", "(o: Cells)", "NEXT(o)", "", None, "static fn(Cells)", 'let c: Ref<str> = Ref.new("none")', "{ provide Alloc = Arena(1.kib); F(Cells { a: c, b: Ref.new(a) }) }", "c.get()", "none", says="const NEXT: static fn(Cells) = next\nfn next(o: Cells) { o.a.set(o.b.get()) }")
fact("one cell into the next, beside an address that gives one", "(mut o: Runs)", "(o.f)(mut o).set(o.b.get())", "o.b = (o.f)(mut o)", None, "static fn(mut Runs)", 'let c: Ref<str> = Ref.new("none")', "{ provide Alloc = Arena(1.kib); var o = Runs { a: c, b: Ref.new(a), f: first }; F(mut o) }", "c.get()", "none", says="struct Runs { a: Ref<str>, b: Ref<str>, f: static fn(mut Runs) -> Ref<str> }\nfn first(mut o: Runs) -> Ref<str> { o.a }")
fact("a view beside an address that gives the cell", "(mut o: Runs)", "(o.f)(mut o).set(o.v)", "o.v = \"\"", None, "static fn(mut Runs)", 'let c: Ref<str> = Ref.new("none")', "{ var o = Runs { a: c, v: a, f: first }; F(mut o) }", "c.get()", "none", says="struct Runs { a: Ref<str>, v: str, f: static fn(mut Runs) -> Ref<str> }\nfn first(mut o: Runs) -> Ref<str> { o.a }")
fact("two with cells that stay apart", "(o: Cells, p: Cells)", "p.a.set(p.b.get())", "", None, "static fn(Cells, Cells)", 'let c: Ref<str> = Ref.new("none")', "{ provide Alloc = Arena(1.kib); let d: Ref<str> = Ref.new(a); F(Cells { a: c, b: c }, Cells { a: d, b: d }) }", "c.get()", "none")
fact("two with cells that stay apart, one behind `mut`", "(o: Cells, mut p: Cells)", "p.a.set(p.b.get())", "NEXT(o, mut p)", None, "static fn(Cells, mut Cells)", 'let c: Ref<str> = Ref.new("none")', "{ provide Alloc = Arena(1.kib); let d: Ref<str> = Ref.new(a); var p = Cells { a: d, b: d }; F(Cells { a: c, b: c }, mut p) }", "c.get()", "none", says="const NEXT: static fn(Cells, mut Cells) = next\nfn next(o: Cells, mut p: Cells) { p.a.set(p.b.get()) }")
fact("a cell of one into the other", "(o: Cells from p, p: Cells)", "o.a.set(p.b.get())", "", "static fn(o: Cells from p, p: Cells)", "static fn(Cells, Cells)", 'let c: Ref<str> = Ref.new("none")', "{ provide Alloc = Arena(1.kib); let d: Ref<str> = Ref.new(a); F(Cells { a: c, b: c }, Cells { a: d, b: d }) }", "c.get()", "none")
fact("one cell of a slice into the next", "(o: [Ref<str>])", "o[0].set(o[1].get())", "", None, "static fn([Ref<str>])", 'let c: Ref<str> = Ref.new("none")', "{ provide Alloc = Arena(1.kib); F([c, Ref.new(a)]) }", "c.get()", "none")
fact("the second into a cell of the first", "(o: Own from p, p: Own)", "o.c.set(p.v)", "", "static fn(o: Own from p, p: Own)", "static fn(Own, Own)", 'let c: Ref<str> = Ref.new("none")', 'F(Own { v: "", c }, Own { v: a, c })', "c.get()", "none")
fact("the result", "(k: str) -> str", "k", None, "static fn(k: str) -> str", "static fn(str) -> str from ()", 'var l = "none"', "l = F(a)", "l", "none", is_open=True)
fact("the result, said not to be one", "(k: str) -> str from ()", None, '"none"', "static fn(str) -> str", "static fn(str) -> str from ()", 'var l = "none"', "l = F(a)", "l", "none")
fact("one of two as the result", "(j: str, k: str) -> str from k", "k", None, "static fn(j: str, k: str) -> str from k", "static fn(j: str, k: str) -> str from j", 'var l = "none"', 'l = F("", a)', "l", "none")
fact("an option as the result", "(k: str) -> Option<str>", "Some(k)", None, "static fn(str) -> Option<str>", "static fn(str) -> Option<str> from ()", "var l: Option<str> = None", "l = F(a)", 'l.or("none")', "none", is_open=True)
fact("a struct as the result", "(k: str) -> Seen", "Seen { t: k, n: 1 }", None, "static fn(str) -> Seen", "static fn(str) -> Seen from ()", 'var l = Seen { t: "none", n: 1 }', "l = F(a)", "l.t", "none")
fact("an object as the result", "(k: any Says) -> any Says", "k", None, "static fn(any Says) -> any Says", "static fn(any Says) -> any Says from ()", 'var l: any Says = "none"', "{ let s: str = a; l = F(s) }", "l.says()", "none")
fact("the error", "(k: str) -> u32 fails Bad", "fail Bad.Of(k)", None, "static fn(str) -> u32 fails Bad", "static fn(str) -> u32 fails Bad from ()", 'var l = "none"', "{ let n = F(a) catch { Bad.Of(t) => { l = t; 0 } }; if n > 3 { return } }", "l", "none")
fact("a part of an owner as the result", "(k: String) -> str", "k", None, "static fn(String) -> str", "static fn(String) -> str from ()", 'var l = "none"', "l = F(a)", "l", "none")
fact("a part of what is behind `mut`", "(mut k: Option<String>) -> str", 'if k is Some(t) { t } else { "" }', None, "static fn(mut Option<String>) -> str", "static fn(mut Option<String>) -> str from ()", 'var l = "none"', "{ var k: Option<String> = Some(cut(a)); l = F(mut k) }", "l", "none")
fact("a cell as the result", "(k: Ref<str>) -> Ref<str>", "k", None, "static fn(Ref<str>) -> Ref<str>", "static fn(Ref<str>) -> Ref<str> from ()", 'var l: Ref<str> = Ref.new("none")', "{ provide Alloc = Arena(1.kib); l = F(Ref.new(a)) }", "l.get()", "none")
fact("an owner of an inner `Alloc`", "(mut l: Option<String>, move k: String)", "l = Some(move k)", "l = None", None, "static fn(mut Option<String>, move String)", "var l: Option<String> = None", "{ provide Alloc = Arena(1.kib); F(mut l, cut(a)) }", 'if l is Some(t) { t } else { "none" }', "none")
fact("an owner that is given back", "(move k: String) -> String", "move k", None, None, "static fn(move String) -> String", 'var l = cut("none")', "{ provide Alloc = Arena(1.kib); l = F(cut(a)) }", "l", "none!")
fact("an object", "(mut l: Option<any Says> from k, k: any Says)", "l = Some(k)", "l = None", "static fn(mut l: Option<any Says> from k, k: any Says)", "static fn(mut Option<any Says>, any Says)", "var l: Option<any Says> = None", "{ let s: str = a; F(mut l, s) }", 'if l is Some(t) { t.says() } else { "none" }', "none")
fact("a struct that holds an address", "(mut l: Option<Calls> from k, k: Calls)", "l = Some(k)", "l = None", "static fn(mut l: Option<Calls> from k, k: Calls)", "static fn(mut Option<Calls>, Calls)", "var l: Option<Calls> = None", "F(mut l, Calls { f: long, t: a })", 'if l is Some(t) { t.t } else { "none" }', "none", says="fn long(s: str) -> usize { s.len }")
fact("an owned callback", "(mut l: Option<move fn() -> str> from k, move k: move fn() -> str)", "l = Some(move k)", "l = None", "static fn(mut l: Option<move fn() -> str> from k, move k: move fn() -> str)", "static fn(mut Option<move fn() -> str>, move move fn() -> str)", "var l: Option<move fn() -> str> = None", "{ let s: str = a; F(mut l, move || s) }", 'if l is Some(t) { t() } else { "none" }', "none")
fact("an iterator that is moved on", "(mut l: Option<str> from k, mut k: Iter<str>)", "l = k.next()", "l = None", "static fn(mut l: Option<str> from k, mut k: Iter<str>)", "static fn(mut Option<str>, mut Iter<str>)", "var l: Option<str> = None", "{ var k = a.lines(); F(mut l, mut k) }", 'l.or("none")', "none")
fact("a value that must be finished", "<T>(move k: T)", "{ let _k = move k }", None, None, "static fn(move Must)", "var l = 0", "F(Must { n: 1 })", "l", "0", says="fn finish(move m: Must) { let Must { n: _ } = move m }")
fact("an object that stores in itself", "(k: any Does)", "k.does()", "", None, "static fn(any Does)", 'let c: Ref<str> = Ref.new("none")', "{ let o = Own { v: a, c }; F(o) }", "c.get()", "none", says="impl Does for Own { fn does(self) { self.c.set(self.v) } }")
fact("a value of an open type that stores in itself", "<T: Does>(k: T)", "k.does()", "", None, "static fn(Own)", 'let c: Ref<str> = Ref.new("none")', "F(Own { v: a, c })", "c.get()", "none", says="impl Does for Own { fn does(self) { self.c.set(self.v) } }")
fact("a `Ref` into a cell", "(k: Ref<Option<Ref<str>>>, r: Ref<str>)", "k.set(Some(r))", "", None, "static fn(Ref<Option<Ref<str>>>, Ref<str>)", "let c: Ref<Option<Ref<str>>> = Ref.new(None)", "{ provide Alloc = Arena(1.kib); F(c, Ref.new(a)) }", 'if c.get() is Some(r) { r.get() } else { "none" }', "none")
fact("a `Ref` into a cell beside it", "(k: (Ref<Option<Ref<str>>>, Ref<str>))", "k.0.set(Some(k.1))", "", None, "static fn((Ref<Option<Ref<str>>>, Ref<str>))", "let c: Ref<Option<Ref<str>>> = Ref.new(None)", "{ provide Alloc = Arena(1.kib); F((c, Ref.new(a))) }", 'if c.get() is Some(r) { r.get() } else { "none" }', "none")
fact("the cell beside a view, of two", "(o: Own, p: Own)", "o.c.set(o.v)", "", None, "static fn(Own, Own)", 'let c: Ref<str> = Ref.new("none")', "{ let o = Own { v: a, c }; F(o, o) }", "c.get()", "none")
fact("two of one open type", "<T: Copy>(o: Ref<T>, p: Ref<T>)", "o.set(p.get())", "", None, "static fn(Ref<str>, Ref<str>)", 'let c: Ref<str> = Ref.new("none")', "{ let d: Ref<str> = Ref.new(a); F(c, d) }", "c.get()", "none")
fact("what it requires", "(k: [u32], i: usize) -> u32 requires i < k.len", "k[i]", None, None, "static fn([u32], usize) -> u32", "var l = 0u32", "{ l = F([1, 2], n as usize + a.len) }", "l", "0")
fact("what it promises", "(k: u32) -> u32", "k", None, None, "static fn(u32) -> u32", "var l = 0u32", "{ let all = [0u32, 0]; l = all[F(n + a.len as u32) as usize % 2] }", "l", "0")
fact("the processor it needs", "(k: u32) -> u32", "k - k", None, None, "static fn(u32) -> u32", "var l = 0u32", "{ l = F(a.len as u32) }", "l", "0")


WAYS = {
    "by its name": ("", "", "NAME"),
    "an address": ("", "let g: TYPE = NAME", "g"),
    "a constant": ("const G: TYPE = NAME", "", "G"),
    "a constant table": ("const G: [TYPE; 2] = [NAME, NAME]", "", "G[n as usize - 3]"),
    "a constant of a struct": ("struct Has { f: TYPE }\nconst G: Has = Has { f: NAME }", "", "(G.f)"),
    "a table": ("", "let g: [TYPE; 2] = [NAME, NAME]", "g[n as usize - 3]"),
    "a list": ("", "var g = Vec<TYPE>.new(); g.push(NAME)", "g[0]"),
    "a field": ("struct Has { f: TYPE }", "let g = Has { f: NAME }", "(g.f)"),
    "a pair": ("", "let g: (TYPE, u32) = (NAME, 1)", "(g.0)"),
    "an option": ("", "let g: Option<TYPE> = Some(NAME)", "g.or(NAME)"),
    "a default of a field": ("struct Has { f: TYPE = NAME }", "let g = Has { }", "(g.f)"),
    "handed out": ("fn made() -> (TYPE) { NAME }", "let g = made()", "g"),
    "handed through": ("fn through(f: TYPE) -> (TYPE) { f }", "let g = through(NAME)", "g"),
    "handed through as an open type": ("fn through<F: Copy>(f: F) -> F { f }", "let g = through<TYPE>(NAME)", "g"),
    "one of two": ("", "let g: TYPE = if n > 1 { NAME } else { NAME }", "g"),
    "in a closure": ("", "let g: TYPE = NAME; let by = || g", "by()"),
    "a method": ("struct Me { n: u32 }\nimpl Me { FN }", "let g: TYPE = Me.f", "g"),
    "a method in a constant": ("struct Me { n: u32 }\nimpl Me { FN }\nconst G: TYPE = Me.f", "", "G"),
    "a method of a trait": ("trait By { fn fHEAD }\nstruct Me { n: u32 }\nimpl By for Me { FN }", "let g: TYPE = Me.f", "g"),
    "a method of a bound": ("trait By { fn fHEAD }\nstruct Me { n: u32 }\nimpl By for Me { FN }\nfn made<B: By>(b: B) -> (TYPE) { B.f }", "let g = made(Me { n: 1 })", "g"),
    "a method of a generic type": ("struct Me<X> { n: X }\nimpl<X> Me<X> { FN }", "let g: TYPE = Me<u32>.f", "g"),
    "of an open type": ("OPEN", "let g: TYPE = f", "g"),
    "of an open type, handed out": ("OPEN\nfn made<T: Copy>() -> (TYPET) { f }", "let g: TYPE = made()", "g"),
    "of an open type, in a constant": ("OPEN\nconst G: TYPE = f", "", "G"),
    "of an open type, handed on": ("OPEN\nfn made<T: Copy>() -> (TYPET) { f }\nfn on<T: Copy>() -> (TYPET) { made() }", "let g: TYPE = on()", "g"),
    "a method of an open type": ("struct Me { n: u32 }\nimpl Me { OPEN }", "let g: TYPE = Me.f", "g"),
    "of an open type, by its name": ("OPEN", "", "f"),
}


TRAVELS = {
    "through a channel": ("", "let ch: Channel<TYPE> = Channel.new(1); ch.send(NAME) else { return }; let g = ch.receive_now() else { return }", "g"),
    "through a channel, by a task": ("", "let ch: Channel<TYPE> = Channel.new(1); let g = Io.both(|| ch.send(NAME), || ch.receive_now()); let g = g.1 else { return }", "g"),
    "out of a lock": ("", "let k: Lock<TYPE> = Lock.new(NAME); let g = k.read(|x| x)", "g"),
    "in a lock": ("", "let k: Lock<TYPE> = Lock.new(NAME); let by = || k.read(|x| x)", "by()"),
    "at the end of a lock": ("", "let k: Lock<TYPE> = Lock.new(NAME); let g = k.end()", "g"),
    "put into a lock": ("fn other(k: Lock<Option<TYPE>>) { k.change(|mut x| { x = Some(NAME) }) }", "let k: Lock<Option<TYPE>> = Lock.new(None); other(k); let g = k.end() else { return }", "g"),
    "in a struct in a lock": ("struct Has { f: TYPE }", "let k: Lock<Has> = Lock.new(Has { f: NAME }); let g = k.read(|x| x.f)", "g"),
    "of a `Once`": ("", "let k: Once<TYPE> = Once.new(); let g = k.get(|| NAME)", "g"),
    "in a cell": ("", "let k: Ref<TYPE> = Ref.new(NAME)", "(k.get())"),
    "in a box": ("", "let k: Box<TYPE> = Box.new(NAME)", "(k.contents())"),
    "in a map": ("", "var k: Map<u32, TYPE> = Map.new(); k.insert(1, NAME); let g = k.get(1) else { return }", "g"),
    "the result of a task": ("", "let g: TYPE = Io.wait(Io.spawn(|| NAME))", "g"),
    "the result of one of two tasks": ("fn made() -> (TYPE) { NAME }", "let g = Io.both(|| made(), || 3)", "(g.0)"),
    "the results of many tasks": ("fn made() -> (TYPE) { NAME }", "let g = Io.map([1, 2], 2, |i| made()) else { return }", "(g[0])"),
    "of a service": ("service Gives { fn gives() -> (TYPE) }\nstruct Me { n: u32 }\nimpl Gives for Me { fn gives(self) -> (TYPE) { NAME } }\nfn made() -> (TYPE) needs Gives { Gives.gives() }", "provide Gives = Me { n: 1 }; let g = made()", "g"),
    "of what a service holds": ("service Gives { fn gives() -> (TYPE) }\nstruct Me { f: TYPE }\nimpl Gives for Me { fn gives(self) -> (TYPE) { self.f } }\nfn made() -> (TYPE) needs Gives { Gives.gives() }", "provide Gives = Me { f: NAME }; let g = made()", "g"),
    "through a service": ("service Gives { fn gives(f: TYPE) -> (TYPE) }\nstruct Me { n: u32 }\nimpl Gives for Me { fn gives(self, f: TYPE) -> (TYPE) { f } }\nfn made() -> (TYPE) needs Gives { Gives.gives(NAME) }", "provide Gives = Me { n: 1 }; let g = made()", "g"),
    "of a service of a type": ("service Gives<F> { fn gives() -> F }\nstruct Me { f: TYPE }\nimpl Gives<TYPE> for Me { fn gives(self) -> (TYPE) { self.f } }\nfn made() -> (TYPE) needs Gives<TYPE> { Gives.gives() }", "provide Gives<TYPE> = Me { f: NAME }; let g = made()", "g"),
    "of an object": ("trait Gives { fn gives(self) -> (TYPE) }\nstruct Me { f: TYPE }\nimpl Gives for Me { fn gives(self) -> (TYPE) { self.f } }", "let o: any Gives = Me { f: NAME }; let g = o.gives()", "g"),
    "through an object of a type": ("trait Gives<F> { fn gives(self, f: F) -> F }\nstruct Me { n: u32 }\nimpl<F: Copy> Gives<F> for Me { fn gives(self, f: F) -> F { f } }", "let o: any Gives<TYPE> = Me { n: 1 }; let g = o.gives(NAME)", "g"),
    "what a macro writes": ("macro mac(input: Tokens) -> Code { quote { NAME } }", "let g: TYPE = mac! {}", "g"),
    "a table that a macro writes": ("macro mac(input: Tokens) -> Code { quote { const G: [TYPE; 2] = [NAME, NAME] } }\nmac! {}", "", "G[n as usize - 3]"),
    "a function that a macro writes": ("macro mac(input: Tokens) -> Code { quote { FN } }\nmac! {}", "let g: TYPE = NAME", "g"),
    "made while compiling": ("fn made() -> (TYPE) { NAME }", "let g: TYPE = comptime { made() }", "g"),
    "in an error": ("enum Told { Of(TYPE) }\nfn made(n: u32) -> u32 fails Told { if n > 1 { fail Told.Of(NAME) }; n }", "let g: TYPE = { var g: Option<TYPE> = None; let _ = made(n) catch { Told.Of(x) => { g = Some(x); 0 } }; g } else { return }", "g"),
    "of a generator": ("fn all() -> Iter<TYPE> { yield NAME }", "let g = all().next() else { return }", "g"),
    "out of what is mapped": ("", "let k: Vec<TYPE> = [1, 2].iter().map(|i| { let g: TYPE = NAME; g }).collect(); let g = k[0]", "g"),
    "a copy of a list": ("", "var k = Vec<TYPE>.new(); k.push(NAME); let g = k.clone()", "g[0]"),
    "lent to a closure": ("fn lends(f: TYPE, by: fn(TYPE) -> (TYPE)) -> (TYPE) { by(f) }", "let g = lends(NAME, |x| x)", "g"),
    "of an open type, through a channel": ("OPEN\nfn made<T: Copy>() -> (TYPET) needs shared Alloc { f }", "let ch: Channel<TYPE> = Channel.new(1); ch.send(made()) else { return }; let g = ch.receive_now() else { return }", "g"),
    "of an open type, of a service": ("OPEN\nservice Gives<T> { fn gives() -> (TYPET) }\nstruct Me { n: u32 }\nimpl<T: Copy> Gives<T> for Me { fn gives(self) -> (TYPET) { f } }", "provide Gives<str> = Me { n: 1 }; let g: TYPE = Gives<str>.gives()", "g"),
    "of an open type, of an object": ("OPEN\ntrait Gives<T> { fn gives(self) -> (TYPET) }\nstruct Me { n: u32 }\nimpl<T: Copy> Gives<T> for Me { fn gives(self) -> (TYPET) { f } }", "let o: any Gives<str> = Me { n: 1 }; let g: TYPE = o.gives()", "g"),
    "of an open type, by a macro": ("macro mac(input: Tokens) -> Code { quote { OPEN } }\nmac! {}", "let g: TYPE = f", "g"),
}
WAYS |= TRAVELS


def program(case):
    name, way, body, kind, lasting = case
    f = FACTS[name]
    ty = f[kind]
    says = f[body] if body else ""
    top, before, call = WAYS[way]
    head = f["head"]
    if body == "harmless" and kind == "silent" and "from ()" not in head:
        head = re.sub(r" from \w+", "", head)
    fn = ("@newer_cpu\n" if name == "the processor it needs" else "") + f"fn f{head} {{ {says} }}"
    opened = lambda t: re.sub(r"\bstr\b", "T", t)
    fill = lambda x: x.replace("OPEN", f"fn f<T: Copy>{opened(head)} {{ {says} }}").replace("TYPET", opened(ty)).replace("TYPE", ty).replace("NAME", "f").replace("FN", fn).replace("HEAD", head)
    top, before, call = fill(top), fill(before), fill(call)
    if "fn f" not in top:
        top = fn + "\n" + top
    a = LASTS if lasting else A
    used = f["call"].replace("F(", call + "(")
    is_shared = way in TRAVELS
    needs, gives = ("shared Alloc, Out, Io", "Out, Io") if is_shared else ("Alloc, Out", "Out")
    heap = "SharedHeap" if is_shared else "Heap"
    return HEAD + (f["says"] or "") + f"\n{top}\nfn work(n: u32) needs {needs} {{\n    {f['outer']}\n    {before}\n    if n > 0 {{ {a}; {used} }}\n    let q = cut(\"qqqqqqqqqqqq\")\n    Out.println(\"|{{{f['seen']}}}|{{q.len}}\")\n}}\nfn main() needs {gives} {{ provide Alloc = {heap} {{}}; work(3) }}\n"


def every():
    for name, f in FACTS.items():
        for way in WAYS:
            if "of an open type" in way and not f["is_open"]:
                continue
            if f["head"].startswith("<") and way in ("a method of a trait", "a method of a bound"):
                continue
            for body in ("body", "harmless"):
                if f[body] is None:
                    continue
                for kind in ("honest", "silent"):
                    if f[kind] is None or way in ("by its name", "of an open type, by its name") and kind == "honest" and f["silent"]:
                        continue
                    for lasting in (False, True):
                        yield name, way, body, kind, lasting


def one(job):
    i, case = job
    path = KEEP / f"{i}.dream"
    path.write_text(program(case))
    got = subprocess.run([DREAM, "run", "--interp", "--no-cache", str(path)], capture_output=True, stdin=subprocess.DEVNULL, env={**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short", "DREAM_CLOSES": "always"})
    said = (got.stdout + got.stderr).decode(errors="replace")
    codes = re.findall(r"\.dream:\d+:\d+: error (E\d+): (.*)", said)
    if codes:
        return i, case, "refused" if any(c[0][:3] in ("E05", "E07") or c[0] == "E0308" for c in codes) else "no program", " ".join(codes[0])
    good = re.search(r"\|(abc and more!!?|none!?|0)\|13", said)
    path.unlink() if good else None
    return i, case, "right" if good else "WRONG", re.sub(r"\s+", " ", said)[-90:]


def main():
    all_ = list(enumerate(every()))
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    if len(sys.argv) > 2 and sys.argv[1] == "show":
        print(program(dict(all_)[int(sys.argv[2])]))
        return
    KEEP.mkdir(parents=True, exist_ok=True)
    alone = KEEP / "head.dream"
    alone.write_text(HEAD + "fn main() { }\n")
    got = subprocess.run([DREAM, "check", "--no-cache", str(alone)], capture_output=True, stdin=subprocess.DEVNULL)
    if got.returncode:
        sys.exit("what all programs begin with is refused: " + (got.stdout + got.stderr).decode())
    about = os.environ.get("ABOUT") or ""
    with cf.ThreadPoolExecutor(int(os.environ.get("JOBS") or 6)) as pool:
        found = list(pool.map(one, [x for x in all_ if about in ", ".join(map(str, x[1]))][part::of]))
    named = {(c[0], c[2], c[4]): got for _, c, got, _ in found if c[1] == "by its name"}
    if part or of > 1:
        named = {(c[0], c[2], c[4]): one((i, c))[2] for i, c in all_ if c[1] == "by its name" and about in ", ".join(map(str, c))}
    kinds = collections.defaultdict(list)
    for i, c, got, why in found:
        by_name = named.get((c[0], c[2], c[4]))
        if got == "WRONG" or got == "right" and by_name == "refused" and c[1] != "by its name":
            kinds["WRONG: " + ("printed" if got == "WRONG" else "refused by its name only")].append((i, c, why))
        elif got == "refused" and by_name == "right":
            kinds["refused, right by its name"].append((i, c, why))
        elif got == "no program":
            kinds["no program"].append((i, c, why))
        else:
            kinds["as by its name"].append((i, c, why))
    print({k: len(v) for k, v in kinds.items()}, dict(collections.Counter(x[2] for x in found)))
    for kind, those in kinds.items():
        if kind == "as by its name":
            continue
        for (name, *rest), n in collections.Counter((c[0], c[2], c[3], c[4]) for _, c, _ in those).most_common(int(os.environ.get("SHOW") or 60)):
            same = [x for x in those if (x[1][0], *x[1][2:]) == (name, *rest)]
            print("  ", kind, n, name, rest, same[0][0], same[0][2][:170])
    sys.exit(any(k.startswith("WRONG") for k in kinds))


if __name__ == "__main__":
    main()
