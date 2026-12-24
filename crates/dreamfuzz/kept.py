import collections
import concurrent.futures
import os
import pathlib
import random
import re
import sys

from facts import BATCH, KEEP, REPAIRS, Node, ask, cat, repaired, shown

PRELUDE = """use std.alloc.{Arena, Heap}
use std.mem.{replace, swap, take}
use std.refs.Ref

struct Word { name: String, parts: Vec<String>, times: usize }
enum Shape { Dot, Named(String), Many(Vec<String>), Both(Word, String) }
struct Odd { k: usize, why: Vec<String> }
struct Link { word: str, times: usize, next: Ref<Link>? = None }
struct Room { texts: Vec<String>, by: Map<String, Vec<String>>, last: Word, seen: str, some: Option<Vec<String>> }

service Log {
    fn note(text: str)
    fn sum() -> usize
}
struct Lines { all: Vec<String> = [] }
impl Log for Lines {
    fn note(mut self, text: str)
        needs Alloc
    {
        self.all.push(text.to_string())
    }
    fn sum(self) -> usize { self.all.sum() }
}

trait Sum { fn sum(self) -> usize }
impl Sum for str {
    fn sum(self) -> usize {
        var n = self.len
        for b in self.bytes() { n = n *% 31 +% b as usize }
        n
    }
}
impl Sum for usize { fn sum(self) -> usize { self } }
impl Sum for String { fn sum(self) -> usize { self.as_str().sum() } }
impl<T: Sum> Sum for Vec<T> { fn sum(self) -> usize { self.iter().map(|x| x.sum()).fold(7, |a, b| a *% 31 +% b) } }
impl<T: Sum> Sum for Map<String, T> {
    fn sum(self) -> usize {
        var n = self.len
        for (k, v) in self { n = n +% (k.sum() ^ v.sum() *% 5) }
        n
    }
}
impl Sum for Word { fn sum(self) -> usize { self.name.sum() *% 7 +% self.parts.sum() +% self.times } }
impl Word {
    fn into_name(move self, i: usize) -> String
        needs Alloc
    {
        if i % 3 == 0 { return self.name.clone() }
        let Word { name: move name, parts, .. } = move self
        if i % 3 == 1 { return parts[0].clone() }
        move name
    }
}
impl<T: Sum> Sum for T? { fn sum(self) -> usize { if self is Some(x) { x.sum() +% 1 } else { 0 } } }
impl Sum for Shape {
    fn sum(self) -> usize {
        match self {
            Dot => 1
            Named(s) => s.sum()
            Many(v) => v.sum() +% 3
            Both(w, s) => w.sum() ^ s.sum()
        }
    }
}
impl Sum for Room { fn sum(self) -> usize { self.texts.sum() +% self.by.sum() *% 3 +% self.last.sum() +% self.seen.sum() +% self.some.sum() } }
impl Sum for Ref<Link>? {
    fn sum(self) -> usize {
        var (n, at) = (0, self)
        while at is Some(x) {
            n = n *% 31 +% x.word.sum() +% x.times
            at = x.next
        }
        n
    }
}

fn text(i: usize) -> String
    needs Alloc
{
    "text {i} and {i *% i}"
}
fn texts(i: usize) -> Vec<String>
    needs Alloc
{
    ["first {i}", text(i / 2), "x"]
}
fn counts(i: usize) -> Vec<usize>
    needs Alloc
{
    var all: Vec<usize> = []
    for k in 0..i % 5 + 1 { all.push(k *% i) }
    all
}
fn word(i: usize) -> Word
    needs Alloc
{
    Word { name: text(i), parts: texts(i + 1), times: i }
}
fn shape(i: usize) -> Shape
    needs Alloc
{
    match i % 4 {
        0 => Shape.Dot
        1 => Shape.Named(text(i))
        2 => Shape.Many(texts(i))
        _ => Shape.Both(word(i), text(i))
    }
}
fn table(i: usize) -> Map<String, Vec<String>>
    needs Alloc
{
    var out: Map<String, Vec<String>> = Map.new()
    for k in 0..i % 5 + 1 { out.insert("key {k *% i}", texts(k)) }
    out
}
fn maybe(i: usize) -> Option<Vec<String>>
    needs Alloc
{
    if i % 3 == 0 { None } else { Some(texts(i)) }
}
fn attempt(i: usize) -> Vec<String>
    fails Odd
    needs Alloc
{
    let own = texts(i)
    if i % 4 == 1 { fail Odd { k: own.len, why: texts(i + 3) } }
    move own
}
fn found<T: Sum>(move x: T, i: usize) -> T
    fails Odd
    needs Alloc
{
    let why = texts(i)
    let more: Vec<String> = [why[0].to_string(), "{x.sum()}"]
    if (x.sum() ^ more.sum()) % 6 == 5 { fail Odd { k: i, move why } }
    move x
}
fn both(i: usize) -> usize
    fails Odd
    needs Alloc
{
    let a = attempt(i)?
    let b = attempt(i + 2)?
    a.sum() +% b.sum()
}
fn many(n: usize) -> Iter<String>
    needs Alloc
{
    var before: Vec<String> = []
    for i in 0..n {
        before.push("name {i}")
        let gone = texts(i)
        yield "{before[i / 2]} and {gone[1]}"
    }
}
fn stash(mut all: Vec<String>, move s: String)
    needs Alloc
{
    all.push(move s)
}
fn same<T>(move x: T) -> T { move x }
fn longest(a: str, b: str) -> str { if a.len > b.len { a } else { b } }
fn note(i: usize) -> usize
    needs Alloc, Log
{
    let t = texts(i)
    Log.note(t[1])
    t.sum()
}
fn deep(n: usize) -> usize
    needs Alloc
{
    if n == 0 { return 0 }
    let mine = word(n)
    mine.sum() +% deep(n - 1)
}
fn deeper(n: usize, mut all: Vec<String>) -> usize
    needs Alloc
{
    let mine = word(n)
    if n > 0 {
        let k = deeper(n - 1, mut all)
        if k % 2 == 0 { all.push("{mine.name} {k}") }
    }
    mine.sum()
}
fn slow(n: usize) -> usize
    needs Alloc, Io
{
    var all: Vec<String> = []
    var sum = n
    for k in 0..n % 7 + 2 {
        let t = texts(k)
        if (k + n) % 2 == 0 { Io.yield() else {} }
        all.push(t[1].to_string())
        let w = word(k)
        Io.yield() else {}
        sum +%= w.sum()
    }
    sum +% all.sum()
}
fn at_once(i: usize) -> usize
    needs Alloc, Io
{
    let mine = texts(i)
    let (a, b) = Io.both(|| slow(i), || {
        var n = 0
        for k in 0..3usize {
            let t = word(k)
            n +%= slow(i + k) +% t.sum()
        }
        n
    })
    a ^ b +% mine.sum()
}
@noinline
fn once_apart<R>(f: once fn() -> R) -> R { f() }
@noinline
fn if_even<R>(i: usize, f: once fn() -> R, other: once fn() -> R) -> R { if i % 2 == 0 { f() } else { other() } }
fn run(f: fn(usize) -> usize, i: usize) -> usize { f(i) +% f(i + 1) }
fn fill<T>(mut t: T, f: fn(mut T)) { f(mut t) }
fn put<T: Copy>(mut out: Vec<T>, xs: [T])
    needs Alloc
{
    for x in xs { out.push(x) }
}
fn put_one<T: Copy>(mut out: Vec<T>, x: T)
    needs Alloc
{
    out.push(x)
}
fn set<T: Copy>(mut out: T, x: T) { out = x }
@noinline
fn each_of<T: Copy>(xs: [T], f: fn(T)) { for x in xs { f(x) } }
fn pick_of<T: Copy>(xs: [T], i: usize) -> T from xs { xs[i % xs.len] }
"""

KINDS = {
    "String": "text", "Vec<String>": "texts", "Word": "word", "Shape": "shape", "Map<String, Vec<String>>": "table", "Option<Vec<String>>": "maybe", "Vec<usize>": "counts",
}


ALLOCS = [f"{a} {{}}" for a in os.environ.get("KEPT_IN", "").split()]


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.count = 0
        self.may_fail = True

    def fresh(self, stem):
        self.count += 1
        return f"{stem}{self.count}"

    def line(self, *parts):
        return Node(*parts, "\n", removable=True)

    def number(self):
        return self.r.choice([*self.numbers, "sum % 9", str(self.r.randrange(9))])

    def of(self, kind, loose=False):
        known = [v for v, k, level in self.owned if k == kind and (not loose or level >= self.level)]
        return self.r.choice(known) if known else None

    def text(self):
        r = self.r
        k = r.random()
        if k < 0.35 and self.views:
            return r.choice(self.views)
        if k < 0.6 and self.of("String"):
            return self.of("String") + r.choice(["", ".as_str()"])
        if k < 0.75 and self.of("Vec<String>"):
            return f"{self.of('Vec<String>')}.at({self.number()}).map(|s| s.as_str()).or(\"\")"
        if k < 0.85:
            return f"{self.of('Word') or 'room.last'}.name.as_str()"
        if k < 0.88:
            return f"longest({self.text()}, {self.text()})"
        return '"a literal"'

    def make(self, kind):
        r = self.r
        k = r.random()
        self.nested += 1
        if self.nested > 12:
            k = 1
        if k < 0.25:
            own = self.of(kind, True)
            if own:
                self.owned = [x for x in self.owned if x[0] != own]
                how = r.random()
                if how < 0.25:
                    return f"once_apart(|| move {own})"
                if how < 0.35:
                    return f"if_even({self.number()}, || move {own}, || {KINDS[kind]}(2))"
                if how < 0.4:
                    return f"(if {self.number()} % 3 == 1 {{ move {own} }} else {{ {KINDS[kind]}(4) }})"
                return f"move {own}"
        if k < 0.3:
            return f"same({self.make(kind)})"
        if k < 0.36:
            return f"(if {self.number()} % 2 == 0 {{ {KINDS[kind]}({self.number()}) }} else {{ {KINDS[kind]}(3) }})"
        if k < 0.38 and self.may_fail:
            return f"found({self.make(kind)}, {self.number()})?"
        if k < 0.42 and kind == "String":
            return f'"{{{self.number()}}} {{sum % 7}}"'
        if k < 0.5 and kind == "String":
            return f"{self.text()}.to_string()"
        if k < 0.5 and kind == "Vec<String>":
            return f"[{self.make('String')}, {self.make('String')}]"
        if k < 0.5 and kind == "Word":
            return f"Word {{ name: {self.make('String')}, parts: {self.make('Vec<String>')}, times: {self.number()} }}"
        if k < 0.5 and kind == "Option<Vec<String>>":
            return f"Some({self.make('Vec<String>')})"
        if k < 0.55 and kind == "Vec<String>" and self.may_fail:
            return f"attempt({self.number()})?"
        if k < 0.6 and kind == "Vec<String>":
            return f"(attempt({self.number()}) catch {{ e => {r.choice(['e.why.clone()', 'texts(e.k)', '[]'])} }})"
        return f"{KINDS[kind]}({self.number()})"

    def scoped(self, head, count, depth, end="}\n", loop=False, first=()):
        saved = [*self.owned], [*self.views], [*self.numbers], self.level, self.loops
        self.level += 1
        self.loops += loop
        lead = [f(self) for f in first]
        inside = [self.statement(depth - 1) for _ in range(count)]
        inside += [self.line(f"sum = sum *% 31 +% {v}.sum()") for v, _, level in self.owned if level == self.level and self.r.random() < 0.5]
        moved = {v for v, *_ in saved[0]} - {v for v, *_ in self.owned}
        self.owned, self.views, self.numbers, self.level, self.loops = saved
        self.owned = [x for x in self.owned if x[0] not in moved]
        return Node(head, " {\n", *lead, *inside, end, removable=True)

    def turn(self, depth):
        r = self.r
        k = self.fresh("k")

        def number(name):
            def add(gen):
                gen.numbers.append(name)
                return ""
            return add

        def view(name):
            def add(gen):
                gen.views.append(name)
                return ""
            return add

        kind = r.randrange(6)
        count = r.randrange(2, 7)
        if kind < 3:
            return self.scoped(f"for {k} in 0..{r.randrange(2, 9)}usize", count, depth, loop=True, first=[number(k)])
        if kind == 3:
            node = self.scoped(f"while {k} < {r.randrange(2, 9)}", count, depth, loop=True, first=[lambda g: f"{k} += 1\n", number(k)])
            return Node(f"var {k} = 0\n", node, removable=True)
        if kind == 4:
            return self.scoped(f"for {k} in many({self.number()})", count, depth, loop=True, first=[view(k)])
        node = self.scoped("loop", count, depth, loop=True, first=[lambda g: f"{k} += 1\nif {k} > {r.randrange(1, 7)} {{ break }}\n", number(k)])
        return Node(f"var {k} = 0\n", node, removable=True)

    def lent(self):
        r = self.r
        self.may_fail = False
        self.nested = 0
        own, all_, x, n = self.make("String"), self.make("Vec<String>"), self.fresh("x"), self.number()
        named = [v for v in self.views if v[0] == "w"]
        w = r.choice(named) if named else None
        if r.random() < 0.15:
            v, kind = self.fresh("v"), r.choice(["Vec<String>", "Vec<usize>"])
            how = r.choice([f"{x}.clone()", f"{{{x}}}".join(['"', '"'])]) if kind == "Vec<String>" else f"{x}.sum()"
            self.owned.append((v, kind, self.level))
            return self.line(f"var {v}: {kind} = {all_}.iter().map(|{x}| {how}).collect()")
        ways = [
            f"put(mut seen, [{own}.as_str(), \"x\"])", f"put_one(mut seen, {own}.as_str())", f"seen.push({own}.as_str())",
            f"each_of([{own}.as_str(), \"y\"], |{x}| seen.push({x}))", f"{all_}.iter().each(|{x}| seen.push({x}.as_str()))",
            f"sum +%= {all_}.iter().map(|{x}| {{\nseen.push({x}.as_str())\n{x}.len\n}}).sum()",
            f"for {x} in {all_}.iter() {{ if {x}.len % 3 != 1 {{ seen.push({x}.as_str()) }} }}",
            f"sum +%= {all_}.iter().map(|{x}| {x}.sum()).fold(3, |a, b| a *% 5 +% b)", f"if {all_}.iter().any(|{x}| {x}.len % 5 == {n} % 5) {{ sum +%= 1 }}",
            f"sum +%= {all_}.iter().filter(|{x}| {x}.len > {n} % 9).count()", f"sum +%= {all_}.iter().zip({self.make('Vec<String>')}.iter()).map(|(a, b)| a.sum() ^ b.sum()).sum()",
            f"sum +%= {all_}.iter().enumerate().map(|(i, {x})| i ^ {x}.len).max().or(0)", f"sum +%= \"{{text({n})}} {{texts({n})[1]}}\".sum()",
            f"if {all_}.iter().find(|{x}| {x}.len > {n} % 7) is Some({x}) {{ sum +%= {x}.sum() }}", f"sum +%= pick_of([{own}.as_str(), \"z\"], {n}).sum()",
        ]
        if w:
            ways += [f"set(mut {w}, {own}.as_str())", f"each_of([{own}.as_str()], |{x}| {{ {w} = {x} }})", f"{all_}.iter().each(|{x}| {{ {w} = {x}.as_str() }})", f"{w} = pick_of([{own}.as_str(), \"z\"], {n})", f"{w} = longest({own}, {self.make('String')})"]
        return self.line(r.choice(ways))

    def statement(self, depth):
        r = self.r
        self.nested = 0
        if r.random() < 0.12:
            return self.lent()
        self.may_fail = True
        kind = r.choice(list(KINDS))
        k = r.random()
        if depth > 0 and k < 0.2:
            return self.turn(depth)
        if depth > 0 and k < 0.27:
            head = r.choice([f"if {self.number()} % 3 != 1", "if true", "do"])
            return self.scoped(head if head != "do" else "if sum % 2 == 0", r.randrange(2, 6), depth)
        if depth > 0 and k < 0.31:
            self.apart += 1
            node = self.scoped("if true", r.randrange(2, 6), depth)
            self.apart -= 1
            node.parts.insert(2, self.line(f"provide Alloc = {r.choice(ALLOCS or ['Arena(4.kib)', 'Arena {}', 'Heap {}'])}"))
            return node
        if k < 0.45:
            v = self.fresh("v")
            node = self.line(f"var {v}: {kind} = {self.make(kind)}")
            self.owned.append((v, kind, self.level))
            return node
        if k < 0.55:
            into = self.of(kind)
            if into:
                return self.line(f"{into} = {self.make(kind)}")
        if k < 0.62:
            into = self.of("Vec<String>")
            if into:
                return self.line(r.choice([f"{into}.push({self.make('String')})", f"stash(mut {into}, {self.make('String')})", f"if {into}.len > 0 {{ {into}[0] = {self.make('String')} }}", f"if {into}.len > 0 && {into}[0].len < 999 {{ {into}[0].push_str({self.text()}) }}", f"{into}.clear()", f"let _ = {into}.pop()", f"{into}.pop()", f"{into}.truncate({self.number()})", f"{into}.retain(|s| s.len % 3 != {r.randrange(3)})", f"if {into}.pop() is Some(last) {{ {r.choice(['sum +%= last.sum()', f'{into}.push(move last)', 'room.texts.push(move last)'])} }}"]))
        if k < 0.66:
            into = self.of("Map<String, Vec<String>>")
            if into:
                return self.line(r.choice([f"{into}.insert({self.make('String')}, {self.make('Vec<String>')})", f"{into}.remove(\"key {self.r.randrange(4)}\")", f"{into}.remove({self.make('String')})", f"if {into}.remove(text({self.number()})) is Some(old) {{ sum +%= old.sum() }}", f"{into}.retain(|k, v| (k.len + v.len) % 3 != {r.randrange(3)})", f"{into}.clear()", f"{into}.insert(\"key {{{self.number()}}}\", {self.make('Vec<String>')})"]))
        if k < 0.68:
            self.may_fail = False
            x = self.fresh("x")
            return self.line(r.choice([
                self.make(kind), f"sum +%= {KINDS[kind]}({self.number()}).sum()", f"sum +%= {KINDS['Vec<String>']}({self.number()})[1].len",
                f"sum +%= word({self.number()}).parts.len", f"for {x} in {self.make('Vec<String>')} {{ sum = sum *% 31 +% {x}.sum() }}",
                f"for {x} in texts({self.number()}) {{ if {x}.len % 3 == 1 {{ {r.choice(['break', 'continue', f'room.texts.push({x}.to_string())'])} }} }}",
                f"for ({x}, y) in table({self.number()}) {{ sum = sum *% 31 +% {x}.sum() +% y.sum() }}",
                f"match shape({self.number()}) {{\nNamed(s) => room.texts.push(move s)\nBoth(w, s) => {{ sum +%= w.sum() ^ s.sum() }}\nMany(v) => room.last.parts = move v\nDot => {{}}\n}}",
                f"if text({self.number()}) == text({self.number()}) {{ sum +%= 1 }}",
                f"let ({x}, y{x}) = (word({self.number()}), {self.make('String')})\nsum +%= {x}.sum() ^ y{x}.sum()",
            ]))
        if k < 0.7 and r.random() < 0.6 or k > 0.98:
            return self.parted(kind)
        if k < 0.7:
            v = self.fresh("w")
            node = self.line(f"var {v} = {self.text()}")
            self.views.append(v)
            return node
        named = [v for v in self.views if v[0] == "w"]
        if k < 0.75 and named:
            return self.line(f"{r.choice(named)} = {self.text()}")
        if k < 0.79:
            what = r.choice([f"room.texts.push({self.make('String')})", f"room.last = {self.make('Word')}", f"room.by.insert({self.make('String')}, {self.make('Vec<String>')})", f"room.seen = {self.text()}", f"room.some = {self.make('Option<Vec<String>>')}", f"swap(mut room.last.parts, mut room.texts)", f"room.texts = take(mut room.last.parts)", f"if room.last.name.len < 999 {{ room.last.name.push_str({self.text()}) }}"])
            return self.line(what)
        if k < 0.81 and not self.apart:
            return self.line(f"chain = Some(Ref.new(Link {{ word: {r.choice(['given', '\"a literal\"'])}, times: {self.number()}, next: chain }}))")
        if k < 0.85:
            into = self.of(kind)
            self.may_fail = False
            if into:
                return self.line(r.choice([f"fill(mut {into}, |mut q| {{ q = {self.make(kind)} }})", f"sum +%= replace(mut {into}, {self.make(kind)}).sum()", f"{{\nvar other = {self.make(kind)}\nswap(mut {into}, mut other)\n}}"]))
        if k < 0.88:
            return self.line(r.choice([f"sum +%= run(|q| word(q).sum() +% {self.text()}.len, {self.number()})", f"sum +%= note({self.number()})", f"Log.note({self.text()})", f"sum +%= deep({self.number()})", f"sum +%= at_once({self.number()})", f"sum +%= slow({self.number()})", f"sum +%= deeper({self.number()}, mut room.texts)", f"sum +%= both({self.number()}) catch {{ e => e.why.sum() }}", 'Out.println("{sum}")']))
        if k < 0.91 and not self.apart:
            self.may_fail = False
            v = self.fresh("f")
            return self.line(f"let {v}: move fn(usize) -> usize = {{\nlet held: Vec<String> = {self.make('Vec<String>')}\nmove |q| q +% held.sum()\n}}\nkeep.push(move {v})")
        if k < 0.94 and self.loops:
            return self.line(f"if {self.number()} % 5 == 2 {{ {r.choice(['break', 'continue'])} }}")
        if k < 0.95:
            return self.line(f"if sum % 11 == 3 {{ return {self.result()} }}")
        if k < 0.96:
            return self.line(f"if {self.number()} % 7 == 3 {{ fail Odd {{ k: sum % 9, why: {self.make('Vec<String>')} }} }}")
        if k < 0.965:
            return self.line(f"sum +%= both({self.number()})?")
        if k < 0.97:
            return self.line(f"defer {{ sum = sum *% 3 +% {self.text()}.sum() }}")
        shown_kind = self.of(kind)
        return self.line(f"sum = sum *% 31 +% {shown_kind or self.text()}.sum()")

    def parted(self, kind):
        r = self.r
        self.may_fail = False
        own = self.of(kind, True)
        how = r.randrange(11)
        if how == 5:
            a, b = self.fresh("v"), self.fresh("v")
            node = self.line(f"var Word {{ name: move {a}, parts: move {b}, .. }} = {self.make('Word')}")
            self.owned += [(a, "String", self.level), (b, "Vec<String>", self.level)]
            return node
        if how == 6:
            self.owned.append((self.fresh("v"), "String", self.level))
            return self.line(f"var {self.owned[-1][0]} = {self.make('Word')}.into_name({self.number()})")
        if how == 7 and self.loops:
            outer = [(v, k) for v, k, level in self.owned if 0 <= level < self.level]
            if outer:
                v, k = r.choice(outer)
                return self.line(f"if {self.number()} % 4 == 2 {{\nsum +%= same(move {v}).sum()\n{r.choice(['break', f'{v} = {self.make(k)}', f'return {self.result()}'])}\n}}")
        if not own:
            own = self.fresh("v")
            lead = f"var {own}: {kind} = {KINDS[kind]}({self.number()})\n"
        else:
            lead = ""
        self.owned = [x for x in self.owned if x[0] != own]
        away = f"{lead}if {self.number()} % 3 == 1 {{ sum +%= same(move {own}).sum() }}"
        if how >= 9:
            return self.line(away)
        if how == 8:
            self.owned.append((own, kind, self.level))
            return self.line(f"{away}\n{own} = {self.make(kind)}")
        if how < 2 and kind[:3] != "Vec" and kind != "String":
            how = 2
        if how == 0:
            return self.line(f"{lead}sum +%= {own}.sum()\n{own}.free()")
        self.owned.append((own, kind, -1))
        if how == 1:
            return self.line(f"{lead}defer {own}.free()")
        if how == 2:
            return self.line(f"{lead}defer sum = sum *% 31 +% same(move {own}).sum()")
        if how == 3:
            return self.line(f"{lead}defer {{ if sum % 2 == 0 {{ sum +%= same(move {own}).sum() }} }}")
        return self.line(f"{lead}defer {{\nsum = sum *% 31 +% {own}.sum()\n{own} = {self.make(kind)}\n}}")

    def result(self):
        own = self.of(self.gives)
        return f"move {own}" if own and self.r.random() < 0.7 else f"{KINDS[self.gives]}(sum % 9)"

    def function(self, name):
        r = self.r
        self.gives = r.choice(list(KINDS))
        self.owned, self.views, self.numbers, self.level, self.loops, self.apart = [], ["given"], ["at"], 0, 0, 0
        body = [self.statement(3) for _ in range(r.randrange(7, 18))]
        ends = [self.line(f"sum = sum *% 31 +% {v}.sum()") for v, _, _ in self.owned] + [self.line(f"sum = sum *% 31 +% {v}.sum()") for v in self.views]
        last = [self.line(f"if true {{ return {self.result()} }}")]
        head = f"\nfn {name}(at: usize, given: str, mut room: Room, mut sum: usize) -> {self.gives}\n    fails Odd\n    needs Alloc, Log, Out, Io\n{{\n"
        head += "var chain: Ref<Link>? = None\nvar keep: Vec<move fn(usize) -> usize> = []\nvar seen: Vec<str> = []\n"
        tail = "sum = sum *% 31 +% chain.sum()\nfor f in keep { sum = sum *% 31 +% f(3) }\nfor s in seen { sum = sum *% 31 +% s.sum() }\n"
        return cat(head, *body, tail, *ends, *last, f"{KINDS[self.gives]}(1)\n}}\n")

    def program(self):
        r = self.r
        names = [self.fresh("made") for _ in range(2)]
        made = [self.function(n) for n in names]
        main = f"\nfn main()\n    needs Alloc, Out, Io\n{{\nprovide Alloc = {r.choice(ALLOCS or ['Arena {}', 'Arena {}', 'Arena(4.kib)', 'Heap {}'])}\nprovide Log = Lines {{}}\n"
        main += 'var room = Room { texts: [], by: Map.new(), last: word(1), seen: "", some: None }\nvar sum = 1usize\n'
        main += f"for i in 0..{r.randrange(3, 7)}usize {{\n"
        for n in names:
            main += f'match try {n}(i, "given", mut room, mut sum) {{\nOk(r) => Out.println("{{sum}} {{r.sum()}}")\nErr(e) => Out.println("{{sum}} failed {{e.k}} {{e.why.sum()}}")\n}}\n'
        main += '}\nOut.println("{sum} {room.sum()} {Log.sum()}")\n}\n'
        return cat(PRELUDE, *made, main)


def judge(seeds):
    trees = {str(KEEP / f"{seed}.dream"): Gen(seed).program() for seed in seeds}
    done, open_ = {}, dict(trees)
    for _ in range(REPAIRS * 2):
        for path, tree in open_.items():
            pathlib.Path(path).write_text(shown(tree)[0])
        said = ask(open_)
        again = {}
        for path, tree in open_.items():
            if said[path].startswith("rejected") and repaired(tree, said[path]):
                again[path] = tree
            else:
                done[path] = said[path]
        open_ = again
        if not open_:
            break
    done.update({path: "rejected, too often" for path in open_})
    for path, said in done.items():
        if said.startswith("agreed"):
            os.remove(path)
    return list(done.items())


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: kept.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    batches = [range(at, min(at + BATCH, first + count)) for at in range(first, first + count, BATCH)]
    with concurrent.futures.ProcessPoolExecutor(jobs) as pool:
        results = [x for batch in pool.map(judge, batches) for x in batch]
    agreed = sum(said.startswith("agreed") for _, said in results)
    rejected = [x for x in results if x[1].startswith("rejected")]
    bad = [x for x in results if not x[1].startswith(("agreed", "rejected"))]
    print(f"{count} programs: {agreed} agreed, {len(rejected)} rejected, {len(bad)} failed")
    for said, n in collections.Counter(re.sub(r"\d+", "#", " ".join(said.split())[:240]) for _, said in rejected).most_common(8):
        print(f"{n} times {said}")
    for path, said in bad[:12]:
        print(f"{path}: {' '.join(said.split())[:400]}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
