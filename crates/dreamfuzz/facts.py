import collections
import concurrent.futures
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
JUDGE = os.environ.get("DREAMFUZZ") or str(ROOT / "target/fastrel/dreamfuzz")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-facts-"))
REPAIRS = 14
BATCH = 40

PRELUDE = """use std.mem
use std.sync.Atomic

struct Spot { at: usize, two: (usize, usize), xs: [i64; 5], ats: [usize; 3], view: [i64] }

enum Way {
    Left { p: usize, q: usize }
    Right { q: usize, p: usize }
}

trait Moves {
    fn move_to(mut self, to: usize)
    fn where_is(self) -> usize
}

impl Moves for Spot {
    fn move_to(mut self, to: usize) { self.at = to }
    fn where_is(self) -> usize { self.at }
}

impl Spot {
    fn shift(mut self, by: usize) -> usize {
        self.at = self.at +% by
        self.two.1
    }
}

fn run(f: fn()) { f() }

fn twice(f: fn(usize) -> usize, k: usize) -> usize { f(k) +% f(k +% 1) }

fn change(mut at: usize, f: fn(mut usize)) { f(mut at) }

@noinline
fn put<T: Copy>(mut slot: T, v: T) { slot = v }

@noinline
fn send<M: Moves>(mut m: M, to: usize) -> usize {
    m.move_to(to)
    m.where_is()
}

fn less(a: usize, b: usize) -> usize
    ensures result <= a && result <= b
{
    if a < b { a } else { b }
}

fn step(mut i: usize, n: usize) -> usize
    requires i < n
    ensures result == old(i) && i <= n
{
    let was = i
    i += 1
    was
}

fn within(k: usize, n: usize) -> usize
    fails Far
    ensures result < n
{
    if k >= n { fail Far { k } }
    k
}

struct Far { k: usize }

struct Held<T> { value: T, spare: T }

impl<T: Copy> Held<T> {
    fn get(self) -> T { self.value }
    fn set(mut self, v: T) { self.value = v }
    fn turn(mut self) { mem.swap(mut self.value, mut self.spare) }
}

struct Span {
    from: usize
    to: usize
    invariant from <= to
}

fn change_pair(mut at: (usize, usize), f: fn(mut (usize, usize))) { f(mut at) }

fn change_held(mut at: Held<usize>, f: fn(mut Held<usize>)) { f(mut at) }

fn widen(mut p: Span, f: fn()) {
    p.from = 0
    f()
    p.to = 9
}

service Count {
    fn now() -> usize
    fn add(by: usize) -> usize
    fn step(mut at: usize, to: usize)
}

struct Counter { n: usize }

impl Count for Counter {
    fn now(self) -> usize { self.n }
    fn add(mut self, by: usize) -> usize {
        self.n = self.n +% by
        self.n
    }
    fn step(self, mut at: usize, to: usize) { at = to }
}

struct Still {}

impl Count for Still {
    fn now(self) -> usize { 2 }
    fn add(self, by: usize) -> usize { by }
    fn step(self, mut at: usize, to: usize) {}
}

@noinline
fn poke(by: usize)
    needs Count
{
    let _ = Count.add(by)
}

trait Gives {
    fn gives(self) -> usize { 2 }
    fn taken(mut self, by: usize) -> usize { by }
}

struct Plain {}
impl Gives for Plain {}

struct Stored { n: usize }
impl Gives for Stored {
    fn gives(self) -> usize { self.n }
    fn taken(mut self, by: usize) -> usize {
        self.n = self.n +% by
        self.n
    }
}

struct Ticking { a: Atomic<usize> }
impl Gives for Ticking {
    fn gives(self) -> usize { self.a.add(1) }
    fn taken(mut self, by: usize) -> usize { self.a.add(by) }
}

fn asked<G: Gives>(g: G) -> usize { g.gives() }

fn steps(mut at: usize, to: usize) -> Iter<usize> {
    for i in 0..2usize {
        at = to +% i
        yield i
    }
}

fn upto(n: usize) -> Iter<usize> {
    var i = 0usize
    while i < n {
        yield i
        i += 1
    }
}

fn tried(f: fn() fails Far) -> usize
    fails Far
{
    f()?
    1
}

fn attempt(mut at: usize, to: usize) -> usize
    fails Far
{
    at = to
    if to > 2 { fail Far { k: to } }
    to
}

@noinline
fn grow(mut v: Vec<i64>, by: usize)
    needs Alloc
{
    for _ in 0..by % 4 { v.push(1) }
}

fn both(a: usize, b: usize) -> usize { a *% 5 +% b }

fn pick(ways: [usize; 2], k: usize) -> usize { ways[k % 2] }

struct Odd { v: usize }

impl Eq for Odd {
    fn eq(self, other: Self) -> bool { self.v % 2 == other.v % 2 }
}

impl Ord for Odd {
    fn cmp(self, other: Self) -> Ordering { if self.v % 3 == 1 { Less } else { Greater } }
}

fn least<T: Ord>(a: T, b: T) -> bool
    ensures result == (a <= b)
    ensures !result implies b <= a
{
    a <= b
}

@noinline
fn below(a: usize, b: usize)
    requires a < b
{}

@noinline
fn most(a: usize, b: usize)
    requires a <= b
{}

@noinline
fn same(a: usize, b: usize)
    requires a == b
{}

@noinline
fn other(a: usize, b: usize)
    requires a != b
{}

fn given(mut at: usize, to: usize) -> usize
    ensures result == old(at)
    ensures at == to
{
    let was = at
    at = to
    was
}
"""


class Node:
    def __init__(self, *parts, removable=False):
        self.parts, self.removable, self.gone = list(parts), removable, False

    def render(self, out, spans):
        if self.gone:
            return
        start = spans[0]
        for p in self.parts:
            if isinstance(p, Node):
                p.render(out, spans)
            else:
                out.append(p)
                spans[0] += len(p)
        if self.removable:
            spans[1].append((spans[0] - start, start, spans[0], self))


def cat(*parts):
    return Node(*parts)


def shown(node):
    out, spans = [], [0, []]
    node.render(out, spans)
    return "".join(out), sorted(spans[1], key=lambda s: s[0])


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.count = 0
        self.helpers, self.bent = [], []
        self.things = False

    def fresh(self, stem):
        self.count += 1
        return f"{stem}{self.count}"

    def small(self):
        return str(self.r.choice([0, 0, 1, 1, 2, 3, 4]))

    def value(self):
        r = self.r
        k = r.randrange(12)
        if k < 3:
            return self.small()
        if k < 5:
            return r.choice(["9", "100", "1000000"])
        if k < 7:
            return "k"
        if k < 9:
            return r.choice(self.spots)
        if k == 9:
            return f"({r.choice(self.spots)} +% {self.small()})"
        if k == 10:
            return f"({r.choice(self.spots)} % {r.choice([2, 4, 5])})"
        return f"({r.choice(self.spots)} -| 1)"

    def base(self):
        return self.r.choice(self.bases)

    def pick(self):
        r = self.r
        if self.known and r.random() < 0.7:
            return r.choice(self.known[-4:])
        return r.choice(self.spots), self.base()

    def limit(self, base):
        return f"{base}.len" if base not in self.fixed or self.r.random() < 0.6 else str(self.fixed[base])

    def bound(self, at, base):
        r = self.r
        n = self.limit(base)
        k = r.randrange(9)
        if k < 4:
            return f"{at} < {n}"
        if k == 4:
            other = r.choice(self.spots)
            return f"{at} <= {other} && {other} < {n}"
        if k == 5:
            return f"!({at} >= {n})"
        if k == 6:
            return f"({at} +% 1) < {n} && {at} < 100"
        if k == 7:
            return f"{at} == {r.choice([0, 1, 2])} && {n} > 2"
        return f"{n} > {at}"

    def read(self, at=None, base=None):
        if at is None:
            at, base = self.pick()
        return f"{base}[{at}]"

    def block(self, d, tail):
        parts = ["{\n"]
        for _ in range(self.r.choice([1, 1, 2])):
            parts.append(self.effect(d - 1))
        return cat(*parts, tail, "\n}")

    def number(self, d):
        r = self.r
        k = r.randrange(16)
        if d <= 0 or k < 6:
            return self.value()
        if k < 9:
            return self.block(d, self.value())
        if k == 9:
            return cat("(if ", self.condition(d - 1), " { ", self.number(d - 1), " } else { ", self.number(d - 1), " })")
        if k == 10:
            return cat("(match k {\n", r.choice(["0..=2", "_", "1 | 3", "4.."]), " if (", self.block(d, self.simple()), ") => ", self.value(), "\n_ => ", self.value(), "\n})")
        if k == 11:
            return cat("less(", self.number(d - 1), ", ", self.number(d - 1), ")")
        if k == 12:
            x = self.fresh("x")
            return cat(f"twice(|{x}| ", self.block(d, f"{x} % 7"), ", ", self.value(), ")")
        if k == 13:
            return cat("(within(", self.number(d - 1), ", ", r.choice(["3", "k", "4"]), ") catch { _ => ", self.number(d - 1), " })")
        if k == 14:
            return f"send(mut s, {self.value()})"
        return f"s.shift({self.value()})"

    def simple(self):
        r = self.r
        if r.random() < 0.5:
            return f"k {r.choice(['==', '<', '>'])} {self.small()}"
        return f"{r.choice(self.spots)} {r.choice(['==', '<', '>=', '!='])} {self.value()}"

    def condition(self, d):
        r = self.r
        k = r.randrange(8)
        if d <= 0 or k < 3:
            return self.simple()
        if k < 6:
            return self.bound(*self.pick())
        if k == 6:
            return cat(self.block(d, self.simple()))
        return cat("(", self.condition(d - 1), r.choice([" && ", " || "]), self.condition(d - 1), ")")

    def line(self, *parts):
        return Node(*parts, "\n", removable=True)

    def effect(self, d):
        r = self.r
        k = r.randrange(34)
        at = r.choice(self.cells)
        q = self.fresh("q")
        if k < 5:
            return self.line(f"{at} = ", self.number(d))
        if k < 8:
            return self.line(f"{at} {r.choice(['+%', '-|', '^', '&', '+%'])}= ", self.number(d))
        if k == 8:
            return self.line("run(|| ", self.block(max(d, 1), ""), ")")
        if k == 9:
            return self.line(f"change(mut {at}, |mut {q}| {{ {q} = {self.value()} }})")
        if k == 10:
            return self.line(f"put(mut {at}, ", self.number(d), ")")
        if k == 11:
            return self.line(f"mem.swap(mut {at}, mut {r.choice([c for c in self.cells if c != at] or [at])})")
        if k == 12:
            return self.line("defer ", self.deferred(d))
        if k == 13:
            return self.line(f"match mut o {{\nSome(mut {q}) => {{ {q} = {self.value()} }}\nNone => {{}}\n}}")
        if k == 14:
            return self.line(r.choice([f"o = Some({self.value()})", "o = None"]))
        if k == 15:
            return self.line(f"match mut w {{ Left {{ {r.choice('pq')}: mut {q}, .. }} | Right {{ {r.choice('pq')}: mut {q}, .. }} => {q} = {self.value()} }}")
        if k == 16:
            return self.line(f"w = Way.{r.choice(['Left', 'Right'])} {{ p: {self.value()}, q: {self.value()} }}")
        if k == 17:
            return self.line(f"for mut {q} in mut s.ats {{ {q} = {self.value()} }}")
        if k == 18:
            return self.line(f"s.ats[{self.value()} % 3] = ", self.number(d))
        if k == 19:
            return self.line(r.choice(["v.clear()", f"v.push({self.small()})", "v.pop()", f"v.truncate({self.small()})"]))
        if k == 20:
            return self.line(r.choice(["view = view[1..]", "view = view[..1]", "view = xs", "s.view = s.view[1..]", "s.view = view", "view = s.view"]))
        if k == 21:
            return self.line(f"s = Spot {{ at: {self.value()}, two: ({self.value()}, {self.value()}), view: xs, ..s }}")
        if k == 22:
            return self.line("match mut s {\n", f"Spot {{ at: mut {q}, .. }} if (", self.block(max(d, 1), self.simple()), f") => {{ {q} = {self.value()} }}\n_ => {{}}\n}}")
        if k == 23:
            return self.line(f"match mut s.two {{ (mut {q}, _) => {{ {q} = {self.value()} }} }}")
        if k == 24 and self.helpers:
            return self.use(d)
        if k == 25:
            return self.line(f"for {q} in {r.choice(['0..3', '0..k % 5', 'xs', 's.ats'])} ", self.body(d))
        if k == 26:
            return self.line("if ", self.condition(d), " ", self.body(d))
        if k == 27:
            return self.line(f"for mut {q} in mut s.ats {{\nif {q} < 4 {{ total +%= b[{q}] }}\n", self.effect(d - 1) if d > 0 else "", f"{q} = {self.value()}\n}}")
        if k == 28:
            other = r.choice(self.cells)
            return self.line(f"let {q} = {other}\nmem.swap(mut {other}, mut {at})\nif {q} < 4 {{ total +%= b[{r.choice([at, other, q])}] }}")
        return self.line(f"{at} = {self.value()}")

    def inline(self, d):
        at = self.r.choice(self.cells)
        return self.r.choice([f"{at} = {self.value()}", f"{at} +%= {self.value()}"]) if self.r.random() < 0.7 else self.block(max(d, 1), "")

    def deferred(self, d):
        kept = self.loops, self.stays
        self.loops, self.stays = 0, True
        made = self.inline(d)
        self.loops, self.stays = kept
        return made

    def body(self, d):
        kept = list(self.known), list(self.spots)
        n = self.r.choice([1, 2, 2, 3])
        made = cat("{\n", *[self.statement(d - 1) for _ in range(n)], "}")
        self.known, self.spots = kept
        return made

    def use(self, d):
        r = self.r
        name, needs, gives = r.choice(self.helpers)
        at, base, q, was = r.choice(self.cells), r.choice(["xs", "b", "view"]), self.fresh("r"), self.fresh("was")
        known = lambda c: c.replace("result", q).replace("old(i)", was).replace("xs", base).replace("i ", f"{at} ")
        guard = " && ".join(known(c) for c in needs) or "true"
        after = [f"total = total *% 3 +% (if {known(c)} {{ 1 }} else {{ 2 }})\n" for c in gives]
        tail = [self.line(f"if {q} < {base}.len {{ total +%= {base}[{q}] }}"), self.line(f"if {at} < 4 {{ total +%= b[{at}] }}")]
        return self.line(f"let {was} = {at}\nif {guard} {{\nlet {q} = {name}(mut {at}, {base}, ", "k" if any("k" in c for c in needs) else self.number(d), ")\n", *after, *tail, "}")

    def leave(self):
        r = self.r
        ways = ["total +%= 1" if self.stays else "return total"] + ["break", "continue", "break", "continue"] * (self.loops > 0)
        return r.choice(ways)

    def arithmetic(self, at):
        r = self.r
        k = r.randrange(8)
        n = r.choice([1, 2, 10])
        if k == 0:
            return f"{at} < 1000", f"({at} + {n}) as i64"
        if k == 1:
            return f"{at} >= {n}", f"({at} - {n}) as i64"
        if k == 2:
            return f"{at} < 256", f"({at} as u8) as i64"
        if k == 3:
            return f"{at} < 64", f"(1i64 << ({at} as u32)) ^ 1"
        if k == 4:
            return f"{at} != 0", f"(100 / {at}) as i64"
        if k == 5:
            return f"{at} < 100", f"({at} * {n}) as i64"
        if k == 6:
            return f"{at} <= view.len", f"view[..{at}].len as i64"
        return f"{at} <= xs.len", f"xs[{at}..].len as i64"

    def statement(self, d):
        r = self.r
        if self.things and r.random() < 0.6:
            return self.trial(d)
        k = r.randrange(30)
        if k == 26:
            return self.undone(d)
        if k == 29:
            return self.compound(d)
        if k > 26:
            return self.matched(d)
        if k < 4:
            at, base = self.pick()
            self.known.append((at, base))
            made = [self.statement(d - 1) if d > 0 and r.random() < 0.3 else self.effect(d - 1) for _ in range(r.choice([0, 1, 1, 2]))]
            self.known.pop()
            last = f"total +%= {self.read(at, base)}" if r.random() < 0.2 else self.told(self.bound(at, base), self.read(at, base))
            return self.line(f"if {self.bound(at, base)} {{\n", *made, last, "\n}")
        if k < 8:
            at, base = r.choice(self.spots), self.base()
            self.known.append((at, base))
            return self.line(f"if {at} >= {self.limit(base)} {{ {self.leave()} }}")
        if k < 11:
            at, base = self.pick()
            return self.line(self.told(self.bound(at, base), self.read(at, base)))
        if k == 11 and r.random() < 0.3:
            at, base = self.pick()
            self.known.append((at, base))
            return self.line(f"assert {self.bound(at, base)}")
        if k == 12:
            at, base = self.pick()
            return self.line(f"if {self.bound(at, base)} {{ total = total +% {base}[", self.block(max(d, 1), at), "] }")
        if k == 13:
            at, base = self.pick()
            return self.line(f"if {self.bound(at, base)} {{ total +%= ", self.block(max(d, 1), "1"), f" +% {base}[{at}] }}")
        if k < 16:
            at = r.choice(self.spots)
            test, value = self.arithmetic(at)
            between = self.effect(d - 1) if r.random() < 0.6 else ""
            return self.line(f"if {test} {{\n", between, f"total = total ^ {value}\n}}")
        if k == 16 and d > 0:
            return self.loop(d)
        if k == 17 and d > 0:
            return self.loop(d)
        if k == 18 and d > 0:
            return self.line("if ", self.condition(d - 1), " ", self.body(d), " else ", self.body(d))
        if k == 19 and d > 0:
            return self.line("", self.body(d))
        if k == 20:
            q = self.fresh("n")
            made = self.line(f"let {q} = ", self.number(d))
            self.spots.append(q)
            return made
        return self.effect(d)

    def told(self, test, read="1"):
        return f"if {test} {{ total +%= {read} }} else {{ total = total *% 3 +% 1 }}"

    def sworn(self, test):
        found = re.fullmatch(r"!\((.+) > (.+)\)|(.+?) (<|<=|==|!=|>=) (.+)", test)
        if not found or "&&" in test or "||" in test:
            return ""
        a, op, b = (found[1], "<=", found[2]) if found[1] else (found[3], found[4], found[5])
        call = {"<": f"below({a}, {b})", "<=": f"most({a}, {b})", "==": f"same({a}, {b})", "!=": f"other({a}, {b})", ">=": f"most({b}, {a})"}[op]
        return self.line(f"if {self.simple()} {{ {call} }}" if self.r.random() < 0.4 else call)

    def about(self, x):
        r = self.r
        k = r.randrange(10)
        n = r.choice([1, 2, 3, 4, 4, 9])
        if k < 4:
            return f"{x} < {n}"
        if k == 4:
            return f"{x} == {r.choice([0, 1, 2, 9])}"
        if k == 5:
            return f"{x} >= {n}"
        if k == 6:
            return f"{x} != {r.choice([0, 1, 2])}"
        if k == 7:
            return f"!({x} > {n})"
        if k == 8:
            return f"{x} <= {r.choice(['k', 'j', 'view.len', 'v.len'])}"
        return f"{x} < {r.choice(['xs.len', 'view.len', 'v.len', 's.view.len'])}"

    def thing(self):
        r = self.r
        n, z, x = self.far(), self.small(), self.fresh("z")
        cell = r.choice(self.cells)
        q = self.fresh("q")
        text = r.choice(['""', '"ab"', '"abcdefg"'])
        cells = [
            f"{cell} = {n}",
            f"{cell} +%= {n}",
            f"put(mut {cell}, {n})",
            f"change(mut {cell}, |mut {q}| {{ {q} = {n} }})",
            f"mem.swap(mut {cell}, mut {r.choice([c for c in self.cells if c != cell])})",
            f"let {x} = mem.replace(mut {cell}, {n})",
            f"for {x} in steps(mut {cell}, {n}) {{ total +%= {x} as i64 }}",
            f"let {x} = attempt(mut {cell}, {n}) else {{ 9 }}",
            f"let {x} = attempt(mut {cell}, {n}) catch {{ {q} => {q}.k }}",
            f"Count.step(mut {cell}, {n})",
            f"if {cell} < xs.len {{ let {x} = step(mut {cell}, xs.len) }}",
        ]
        spot = [f"s.move_to({n})", f"let {x} = send(mut s, {n})", f"match mut s {{ Spot {{ at: mut {q}, .. }} => {q} = {n} }}", f"s = Spot {{ at: {n}, ..s }}", f"let {x} = s.shift({n})"]
        whole = f"Spot {{ at: {n}, two: ({n}, {z}), xs: [5, 4, 3, 2, 1], ats: [{n}, 1, {z}], view: xs }}"
        spot += [f"s = {whole}", f"put(mut s, {whole})"]
        slots = [f"s = {whole}", f"for mut {q} in mut s.ats {{ {q} = {n} }}", f"s.ats[{n} % 3] = {n}", f"s.ats = [{n}, {z}, k]", "s.ats.reverse()", f"s.ats.fill({n})", "s.ats.swap(k % 3, 1)", f"match mut s.ats[..] {{\n[.., mut {q}, _] => {q} = {n}\n_ => {{}}\n}}"]
        vec = ["v.push(1)", "v.clear()", "let _ = v.pop()", f"v.truncate({z})", "grow(mut v, k)", "v.extend(xs)", "v.retain(|x| x > 2)", "v = [1, 2]", "mem.swap(mut v, mut u)", f"v.resize({n} % 7, 0)", "v.append(mut u)", "if v.len > 1 { let _ = v.swap_remove(0) }", "v = Vec.new()"]
        view = [f"view = xs[..min({n}, xs.len)]", f"s.view = xs[min({n}, xs.len)..]", "view = []", "view = s.view", "s = Spot { view: [], ..s }"]
        words = [f"word = {text}", f"put(mut word, {text})", "word = word.trim_matches(|c| c == 'a')", f"for {q} in {text}.words() {{ word = {q} }}"]
        texts = ["text.push('c')", "text.push_str(word)", "text.clear()", f"text = {text}.to_string()", f"text.truncate(min(text.len, {z}))"]
        maps = [f"let _ = m.insert({r.choice(['1', 'k', '2'])}, {n})", "let _ = m.remove(1)", f"m.update(1, 0, |mut {q}| {{ {q} = {n} }})", f"let _ = m.change(1, |mut {q}| {{ {q} +%= {n} }})", "m.clear()", f"m.each_mut(|{x}, mut {q}| {{ {q} = {n} }})", "m = Map.new()"]
        counts = [f"poke({n})", f"let {x} = Count.add({n})"]
        shared = [f"a.store({n})", f"let {x} = a.add({n})", f"let {x} = a.swap({n})"]
        held = [f"held.set({n})", "held.turn()", f"put(mut held.value, {n})", f"held = Held {{ value: {n}, spare: {z} }}", "mem.swap(mut held.value, mut held.spare)"]
        maybe = [f"o = Some({n})", "o = None", f"match mut o {{\nSome(mut {q}) => {{ {q} = {n} }}\nNone => {{}}\n}}", f"let {x} = mem.replace(mut o, Some({n}))", f"let {x} = o.take()"]
        ways = [f"w = Way.{r.choice(['Left', 'Right'])} {{ p: {n}, q: {z} }}", f"put(mut w, Way.Left {{ p: {n}, q: 1 }})", f"match mut w {{ Left {{ p: mut {q}, .. }} | Right {{ q: mut {q}, .. }} => {q} = {n} }}", f"match mut w {{ Left {{ q: mut {q}, .. }} | Right {{ p: mut {q}, .. }} => {q} = {n} }}"]
        span = [f"span = Span {{ from: {z}, to: {z} +| {n} }}", f"widen(mut span, || {{ j = {n} }})", f"put(mut span, Span {{ from: 2, to: 5 }})", f"span.to = max(span.from, {n})", f"span.from = min(span.to, {n})"]
        gives = [f"let {x} = g.taken({n})", "let _ = asked(g)"]
        table = [(cell, cells), (cell, cells), (cell, cells)]
        table += [("s.at", spot), ("s.where_is()", spot), ("s.two.1", spot), ("s.ats[1]", slots), ("s.ats[k % 3]", slots), ("s.ats[0]", slots)]
        table += [("v.len", vec), ("v.len", vec), ("(v.at(0) else { 7 }) as usize", vec), ("view.len", view), ("s.view.len", view), ("text.len", texts), ("word.len", words), ("word.char_count()", words)]
        table += [("(m.get(1) else { 9 })", maps), ("m.len", maps), ("(m.get(k) else { 9 })", maps), ("Count.now()", counts), ("Count.now()", counts), ("a.load()", shared)]
        table += [("(match w { Left { p, .. } | Right { q: p, .. } => p })", ways), ("(match w { Left { q, .. } => q, Right { p, .. } => p })", ways)]
        table += [("held.get()", held), ("held.value", held), ("held.spare", held), ("(o else { 9 })", maybe), ("(match w { Left { p, .. } => p, Right { p, .. } => p })", ways), ("(match w { Left { q, .. } | Right { p: q, .. } => q })", ways)]
        table += [("span.to", span), ("span.from", span), ("g.gives()", gives), ("asked(g)", gives), ("f(1)", ["total +%= f(2) as i64"])]
        table += [e for e in table if e[1] is ways]
        return r.choice(table)

    def again(self, how, probe=lambda: ""):
        r = self.r
        n, q, x = self.fresh("n"), self.fresh("q"), self.fresh("x")
        look = lambda often=0.5: probe() if r.random() < often else ""
        does = cat(look(0.1), Node(r.choice(how), "\n", removable=True))
        turn = cat(look(), does, look(0.2))
        k = r.randrange(30)
        if k < 5:
            return does
        if k == 5:
            return self.line("run(|| {\n", turn, "})")
        if k == 6:
            return self.line("run(|| run(|| {\n", turn, "}))")
        if k == 7:
            return self.line("{\ndefer {\n", does, "}\n", look(), "total +%= 1\n}")
        if k == 8:
            return self.line("loop {\ndefer {\n", does, f"}}\n{r.choice(['break', 'if k < 900 { break }', 'total +%= 1' + chr(10) + 'break'])}\n}}")
        if k == 9:
            return self.line(f"for {n} in 0..{r.choice('123')} {{\n", look(), "defer {\n", does, f"}}\nif {self.simple()} {{ continue }}\ntotal +%= 1\n}}")
        if k == 10:
            return self.line(f"'{n}: loop {{\nloop {{\ndefer {{\n", does, f"}}\nbreak '{n}\n}}\n}}")
        if k < 15:
            first = r.choice(["", f"77 if {self.simple()} => {{ total +%= 1 }}\n"])
            then = r.choice([cat("total +%= 2\n"), cat(probe()), cat(self.leave(), "\n")])
            later = r.choice(["", f"1 | 3 if {self.simple()} => {{\n"])
            return self.line(f"match k {{\n{first}{r.choice(['_', q, '0..=4', '1 | 2'])} if ({{\n", does, f"{r.choice(['k > 900', 'k == 2', self.simple()])}\n}}) => {{\n", then, "}\n", later, cat(probe(), "}\n") if later else "", "_ => {\n", probe(), "}\n}")
        if k == 15:
            return self.line("if ({\n", does, f"{self.simple()}\n}}) {{ total +%= 1 }}")
        if k == 16:
            return self.line("total +%= {\n", does, "1\n}")
        if k == 17:
            return self.line(f"let {x} = both({self.value()}, {{\n", does, "1\n})")
        if k == 18:
            return self.line(f"for {x} in upto(2).map(|{q}| {{\n", turn, f"{q}\n}}) {{\n", look(), f"total +%= {x} as i64\n}}")
        if k == 19:
            return self.line(f"let {x} = xs.iter().filter(|{q}| {{\n", turn, f"{q} > 1\n}}).count()")
        if k == 20:
            return self.line(f"let {x} = twice(|{q}| {{\n", turn, f"{q} % 3\n}}, k)")
        if k < 23:
            return self.line(f"let {x} = tried(|| {{\n", turn, f"if {self.simple()} {{ fail Far {{ k }} }}\n}}) else {{\n", look(), "7\n}")
        if k == 23:
            return self.line(f"var {n} = 0\nwhile ({{\n", does, f"{n} < 2\n}}) {{\n{n} += 1\n", look(), "}")
        if k == 24:
            return self.line(f"let {x} = if {self.simple()} {{\n", does, "1\n} else { 2 }")
        if k == 25:
            return self.line("{\nprovide Count = Counter { n: 1 }\n", look(), does, "}")
        if k == 26:
            return self.line("widen(mut span, || {\n", turn, "})")
        if k == 27 and self.bent:
            return self.line(f"let {x} = tried(|| {{\n{r.choice(self.bent)}(mut span, k, |{q}| {{\n", does, f"if {self.simple()} {{ fail Far {{ k }} }}\n{q}\n}})?\n}}) else {{ 7 }}\n", self.told("span.from <= span.to"))
        return cat(does, Node(r.choice(how), "\n", removable=True))

    def trial(self, d):
        r = self.r
        x, how = self.thing()
        fact, was, n = self.about(x), self.fresh("was"), self.fresh("n")

        def probe():
            test = fact if r.random() < 0.6 else f"{x} == {was}" if r.random() < 0.6 else self.about(x)
            return cat(self.sworn(test) if r.random() < 0.25 else "", self.line(self.told(test)))

        sure = lambda: self.line(self.told(fact))
        keep = Node(f"let {was} = {x}\n")
        more = self.effect(d - 1) if d > 0 and r.random() < 0.15 else ""
        k = r.randrange(30)
        if k < 6:
            return self.line(keep, f"if {fact} {{\n", self.again(how, probe), more, probe(), probe() if r.random() < 0.3 else "", "}" if r.random() < 0.5 else "} else { total +%= 1 }")
        if k < 9:
            return self.line(keep, f"if {fact} {{ {self.leave()} }}\n", self.again(how, probe), more, probe())
        if k < 11:
            return cat(self.line(keep, self.again(how, probe), more, probe(), probe()))
        if k < 16:
            clauses = [Node(f"invariant {c}\n", removable=True) for c in ([fact] if r.random() < 0.3 else [])]
            head = r.choice([f"var {n} = 0\nwhile {n} < 3\n", f"for {n}i in 0..3\n"])
            step = f"{n} += 1\n" if head.startswith("var") else ""
            leave = self.line(f"if {self.simple()} {{ {r.choice(['break', 'continue'])} }}") if r.random() < 0.4 else ""
            first = [self.again(how) if r.random() < 0.5 else "", keep]
            also = [Node(c, "\n", removable=True) for c in r.choice([[r.choice(self.thing()[1])], [r.choice(how)], [f"s.at = {self.far()}", r.choice(how)], [f"s.at = {self.far()}", f"s = Spot {{ at: k, two: ({self.far()}, 9), xs: [0; 5], ats: [9; 3], view: [] }}"]])]
            inner = self.line(*first, head, *clauses, "{\n", step, probe(), leave, *also, self.again(how, probe), probe() if r.random() < 0.5 else "", "}\n", probe())
            return self.line(f"if {fact} {{\n", inner, "}") if r.random() < 0.6 else inner
        if k < 17:
            return self.line(keep, f"if {fact} && ({{\n", self.again(how), f"{r.choice(['true', self.simple()])}\n}}) {{\n", probe(), "} else {\n", probe(), "}")
        if k == 17:
            p, q = self.fresh("p"), self.fresh("q")
            made = r.choice([(f"let ({p}, {q}) = ({x}, {{\n", f"{x}\n}})\n"), (f"let [{p}, {q}] = [{x}, {{\n", f"{x}\n}}]\n"), (f"let Way.Left {{ p: {p}, q: {q} }} = Way.Left {{ p: {x}, q: {{\n", f"{x}\n}} }} else {{ return total }}\n")])
            return self.line(made[0], self.again(how), made[1], self.told(f"{p} == {q}"), "\n", self.told(f"{q} == {x}"))
        if k < 21:
            return self.elsewhere()
        if k < 23:
            return self.walked(how)
        if k == 23:
            return self.twice_asked()
        if k == 24:
            return self.ordered()
        if k < 27:
            return self.line(keep, self.broken(fact, how, probe, sure))
        if k < 29:
            return self.updated()
        return self.parted()

    def broken(self, fact, how, probe, sure):
        r = self.r
        n, m = self.fresh("n"), self.fresh("m")
        does = lambda: Node(r.choice(how), "\n", removable=True)
        out = r.choice(["return total", f"break '{n}"])
        jump = r.choice(["break", "break", "continue", f"break '{n}", f"continue '{n}"])
        inside = [f"{m} += 1\nif {fact} {{}} else {{ {out} }}\n", "defer {\n", does(), "}\n", self.line("defer ", self.inline(0)) if r.random() < 0.3 else ""]
        if r.random() < 0.4:
            inside += [f"if {self.simple()} {{ {jump} }}\n", "total +%= 1\n"]
        else:
            inside += [jump, "\n"]
        body = self.line(r.choice([f"while {m} < 3 {{\n", f"loop {{\nif {m} > 2 {{ break }}\n"]), *inside, "}\n")
        return self.line(f"var {m} = 0\n'{n}: for {n}i in 0..1 {{\n", body, sure(), "}\n", probe())

    def updated(self):
        r = self.r
        x, y, n = r.choice(self.cells), self.fresh("r"), r.choice([1, 2, 4])
        first = r.choice([f"{x} < {n}", f"{x} == {n}", f"{x} == k", f"{x} < k"])
        by = cat("{\n", self.line(f"{x} = {self.far()}"), self.again([f"{x} = {self.far()}", f"put(mut {x}, {self.far()})"]) if r.random() < 0.3 else "", r.choice(["0", "1", "k % 4"]), "\n}")
        does = r.choice([[f"{x} {r.choice(['+%', '-|', '^', '&', '|', '*%'])}= ", by], [f"let {y} = given(mut {x}, ", by, ")"], [f"let {y} = mem.replace(mut {x}, ", by, ")"], [f"let {y} = less({x}, ", by, ")"]])
        about = [self.told(f"{x} < {r.choice([n + 1, n + 2, 9])}"), self.told(first), self.told(f"{x} == {n}")]
        about += [self.told(f"{y} < {n}"), self.told(f"{y} == {x}"), self.told(f"{y} == {n}"), self.told(f"{y} == k")] * (len(does) > 2)
        return self.line(f"if {first} {{\n", *does, "\n", "\n".join(r.sample(about, 3)), "\n}")

    def parted(self):
        r = self.r
        q, p, n, v = self.fresh("q"), self.fresh("p"), self.fresh("n"), self.far()
        test = r.choice([f"{q} < 3", f"{q} == 1", f"{q} >= 2", f"{q} != 0"])
        rest = r.choice(["", f"{p} = {self.value()}\n"])
        inner = [f"if {test} {{\nvar {n} = 0\nwhile {n} < 2 {{\n{n} += 1\n", self.told(test), f"\n{q} = {v}\n{rest}}}\n", self.told(test), "\n}"]
        shape, seen = r.choice([(f"change_pair(mut s.two, |mut ({q}, {p})| {{\n", "s.two.0"), (f"change_pair(mut s.two, |mut ({p}, {q})| {{\n", "s.two.1"), (f"change_held(mut held, |mut Held {{ value: {q}, spare: {p} }}| {{\n", "held.value"), (f"match mut s {{\nSpot {{ at: mut {q}, two: (mut {p}, _), .. }} => {{\n", "s.at"), (f"match mut s.two {{\n(mut {q}, mut {p}) => {{\n", "s.two.0"), (f"match mut s.two {{\n(mut {p}, mut {q}) => {{\n", "s.two.1"), (f"match mut s.ats {{\n[mut {p}, mut {q}, _] => {{\n", "s.ats[1]"), (f"match mut s.ats[..] {{\n[mut {p}, .., mut {q}] => {{\n", "s.ats[2]"), (f"match mut w {{\nLeft {{ p: mut {q}, q: mut {p} }} | Right {{ q: mut {q}, p: mut {p} }} => {{\n", "(match w { Left { p, .. } => p, Right { p, .. } => p })"), (f"match mut held {{\nHeld {{ value: mut {q}, spare: mut {p} }} => {{\n", "held.value")])
        last = "\n_ => {}" if "ats[..]" in shape else ""
        end = "})" if shape.startswith("change") else "}" + last + "\n}"
        fact = test.replace(q, seen)
        return self.line(f"if {fact} {{\n{shape}", *inner, f"\n{end}\n", self.told(fact), "\n}")

    def bending(self):
        r = self.r
        name, n = self.fresh("bent"), self.fresh("n")
        value = lambda: r.choice(["0", "1", "7", "k", "p.from", "p.to", "k +| 2"])
        step = lambda: Node(r.choice([f"p.from = {value()}", f"p.to = {value()}", f"p.from = {value()}", f"p.to = {value()}", f"defer p.to = {value()}", f"if f({value()}) > 2 {{ return }}", f"for {n} in 0..2 {{ p.to = f({n}) }}", f"mem.swap(mut p.from, mut p.to)"]), "\n", removable=True)
        call = r.choice([f"let {n}a = f(1)", f"let {n}a = twice(f, 1)", f"let {n}a = twice(|x| f(x) +% 1, 1)", f"for {n}a in upto(2).map(|x| f(x)) {{ p.to = {n}a }}", f"let {n}a = upto(2).map(|x| f(x)).count()"])
        low, high = value(), value()
        self.bent.append(name)
        return cat(f"\nfn {name}(mut p: Span, k: usize, f: fn(usize) -> usize) {{\n", *[step() for _ in range(r.choice([1, 1, 2]))], self.line(call), *[step() for _ in range(r.choice([0, 1, 2]))], f"let ({n}l, {n}h) = ({low}, {high})\np = Span {{ from: min({n}l, {n}h), to: max({n}l, {n}h) }}\n}}\n")

    def elsewhere(self):
        r = self.r
        x, z, n = r.choice(self.cells + ["k", "s.where_is()"]), self.fresh("z"), r.choice([1, 2])
        safe, value = r.choice([(f"{x} >= {n}", f"{x} - {n}"), (f"{x} >= {n}", f"{x} - {n}"), (f"{x} >= {n}", f"{x} - {n}"), (f"{x} < 200", f"({x} as u8) as usize"), (f"{x} < 9", f"{x} + {n}"), (f"{x} < 9", f"{x} * {n + 1}"), (f"{x} > 0", f"9 / {x}"), (f"{x} < 9", f"1usize << {x}")])
        into = r.choice([value, f"[{value}, 5][k % 2]", f"[{value}, 5][k % 2]", f"[{value}, 5, k][k % 3]", f"pick([{value}, 5], k)", f"({value}, 5).0", f"Held {{ value: {value}, spare: 1 }}.get()", f"both({value}, 1)", f"less({value}, 9)", f"xs[..min({value}, xs.len)].len"])
        other = r.choice(["7", "k", f"{x}"])
        test = r.choice([safe, safe, f"{safe} && {self.simple()}"])
        looked = r.choice([f"{z} < 9", f"{z} == 7", f"{z} == {x}", self.simple()])
        narrow = r.choice([looked, "k % 2 == 0", f"{looked} && k % 2 == 0", f"{looked} && k == 0", f"{looked} && k % 2 == 0", f"{looked} && !({safe})"])
        sworn = self.sworn(safe if r.random() < 0.7 else looked)
        return self.line(f"let {z} = if {test} {{ {into} }} else {{ {other} }}\n", self.told(looked), "\n", self.told(safe), "\n", Node(f"if {narrow} {{\n", sworn, "}\n"), f"if {narrow} {{ {self.told(safe)} }} else {{ total +%= 3 }}")

    def walked(self, how):
        r = self.r
        n, x, q = self.fresh("n"), self.fresh("x"), self.fresh("q")
        base = r.choice(["xs", "view", "v", "s.view"])
        over = r.choice(["", "", ".skip(1)", ".filter(|x| x > 1)", ".take(2)", ".map(|x| x +% 1)", ".step_by(2)", ".skip_while(|x| x < 2)", ".inspect(|x| {})"])
        source = r.choice([f"{base}.iter(){over}", f"{base}.iter(){over}", f"{base}.rev(){over}"])
        inside = self.again(how) if r.random() < 0.4 else ""
        checks = [self.told(f"{n} < {base}.len", f"{base}[{n}]"), self.told(f"{n} < {base}.len && {base}[{n}] == {x}"), self.told(f"{n} +% 1 < {base}.len")]
        k = r.randrange(6)
        if k == 5:
            it = self.fresh("it")
            ahead = r.choice([f"{it}.next()", f"{it}.next()", f"if {self.simple()} {{ {it}.next() }}", f"for _ in 0..k % 3 {{ {it}.next() }}"])
            return self.line(f"var {it} = {r.choice([source, base + '.iter()'])}\n{ahead}\nfor ({n}, {x}) in {it}.enumerate() {{\n", inside, "\n".join(r.sample(checks, 2)), "\n}")
        if k < 3:
            return self.line(f"for ({n}, {x}) in {source}.enumerate() {{\n", inside, "\n".join(r.sample(checks, 2)), "\n}")
        if k == 3:
            size = r.choice([1, 2, 3])
            return self.line(f"for {x} in {base}.{r.choice(['windows', 'chunks'])}({size}) {{\n", inside, self.told(f"{x}.len == {size}"), "\n", self.told(f"{x}.len > 0", f"{x}[0]"), "\n}")
        return self.line(f"for ({x}, {q}) in {source}.zip({r.choice(['xs', 'v', 'view'])}.iter()) {{\n", inside, self.told(f"{x} == {q}"), "\n}")

    def twice_asked(self):
        r = self.r
        p, q, n = self.fresh("p"), self.fresh("q"), self.small()
        call = r.choice([f"s.shift({n})", f"Count.add({n})", "Count.now()", f"a.add({n})", f"f({n})", "g.gives()", "asked(g)", f"g.taken({n})", f"(m.insert(1, {n}) else {{ 7 }})", "(v.pop() else { 7 }) as usize", f"send(mut s, {n})", f"twice(f, {n})", f"mem.replace(mut j, {n})", f"(attempt(mut j, {n}) else {{ 9 }})"])
        return self.line(f"let {p} = {call}\nlet {q} = {call}\n", self.told(f"{p} == {q}"), "\n", self.told(f"{p} < {q}"))

    def ordered(self):
        r = self.r
        p, q, z = self.fresh("p"), self.fresh("q"), self.fresh("z")
        return self.line(f"let {p} = Odd {{ v: {self.value()} }}\nlet {q} = Odd {{ v: {self.value()} }}\n", self.told(f"{p} == {p}"), "\n", self.told(f"!({p} < {q}) || !({q} < {p})"), "\n", self.told(f"{p}.v == {q}.v || {p} < {q} || {q} < {p}"), "\n", f"let {z} = least({p}, {q})\n", self.told(f"{z} || {q} <= {p}"), "\n", self.told(f"{z} || {q}.v <= {p}.v"))

    def undone(self, d):
        r = self.r
        n, at, base = self.fresh("n"), r.choice(self.cells), self.base()
        head = f"if {at} >= {self.limit(base)} {{ return total }}\n"
        between = self.effect(d - 1) if r.random() < 0.3 else ""
        inner = r.choice(["", f"for {n}i in 0..3 {{\ndefer {at} = {self.value()}\nif {n}i == k % 4 {{ {r.choice(['break', 'continue', f'break {chr(39)}{n}', f'continue {chr(39)}{n}'])} }}\n}}\n"])
        jump = f"if {self.simple()} {{ {r.choice(['break', 'break', 'continue'])} }}\n"
        after = r.choice(["", f"{at} = {self.value()}\n", f"total +%= {base}[0]\n"])
        loop = self.line(f"var {n} = 0\n'{n}: while {n} < 4 {{\n{n} += 1\n", head, between, self.line(f"defer {at} = {self.far()}") if r.random() < 0.6 else self.line("defer ", self.deferred(d)), inner, jump, after, "}")
        return cat(loop, self.line(f"if {self.bound(at, base)} {{ total +%= {self.read(at, base)} }} else {{ total +%= 1 }}"))

    def far(self):
        return self.r.choice(["1000000", "9", self.value()])

    def compound(self, d):
        r = self.r
        at, base = r.choice(self.cells), self.base()
        by = cat("{\n", self.line(f"{at} = {self.far()}"), self.effect(d - 1) if r.random() < 0.3 else "", r.choice(["0", "1", "k % 4", at]), "\n}")
        return self.line(f"if {self.bound(at, base)} {{\n{at} {r.choice(['+%', '-|', '^', '&', '|', '*%'])}= ", by, f"\nif {at} < {self.limit(base)} {{ total +%= {base}[{at}] }}\n}}")

    def matched(self, d):
        r = self.r
        at, base, q = r.choice(self.cells), self.base(), self.fresh("q")
        what, pattern = r.choice([(at, q), (at, q), ("s.two", f"({q}, _)"), ("s.ats[..]", f"[{q}, ..]"), ("(k, view.len)", f"(_, {q})"), (f"(k, {at})", f"(_, {q})")])
        whole = what[:-4] if what.endswith("[..]") else what if what == at else "s.two" if what == "s.two" else at
        value = {"s.two": f"({self.far()}, 1)", "s.ats": f"[{self.far()}, 1, 2]"}.get(whole, self.far())
        test = self.bound(q, base) if r.random() < 0.5 else self.simple()
        guard = cat("{\n", self.line(f"{whole} = {value}"), self.effect(d - 1) if r.random() < 0.4 else "", test, "\n}") if r.random() < 0.7 else self.block(max(d, 1), test)
        taken = f"if {q} < {self.limit(base)} {{ total +%= {base}[{q}] }}"
        return self.line(f"match {what} {{\n{pattern} if (", guard, f") => {{ {taken} }}\n", f"{pattern} if {self.simple()} => {{ {taken} }}\n" if r.random() < 0.5 else "", f"_ => {{ if {self.bound(at, base)} {{ total +%= {base}[{at}] }} }}\n}}")

    def loop(self, d):
        r = self.r
        n, at, base = self.fresh("n"), r.choice(self.cells), self.base()
        self.loops += 1
        body = self.body(d)
        self.loops -= 1
        clauses = [Node(f"invariant {c}\n", removable=True) for c in r.sample([f"{at} <= {base}.len", f"{at} < {self.limit(base)}", f"{n} <= 4", f"{at} <= k", f"{at} < 4"], r.randrange(3))]
        k = r.randrange(4)
        if k == 0:
            return self.line(f"var {n} = 0\nwhile {n} < 4\n", *clauses, "{\n", f"{n} += 1\n", body, "\n}")
        if k == 1:
            clauses = [c for c in clauses if f"{n} <=" not in c.parts[0]]
            return self.line(f"for {n} in 0..{r.choice(['3', base + '.len % 8', '4'])}\n", *clauses, "{\n", f"if {n} < {self.limit(base)} {{ total +%= {base}[{n}] }}\n", body, "\n}")
        if k == 2:
            return self.line(f"var {n} = 0\nwhile {n} < 4 && {self.bound(at, base)}\n", *clauses, "{\n", f"{n} += 1\ntotal +%= {base}[{at}]\n", body, "\n}")
        return self.line(f"var {n} = 0\nloop\n", *clauses, "{\n", f"if {n} >= 3 {{ break }}\n{n} += 1\n", body, "\n}")

    def helper(self):
        r = self.r
        name = self.fresh("h")
        needs = r.sample(["i < xs.len", "xs.len > 2", "k < 4"], r.randrange(3))
        gives = r.sample(["result < xs.len", "i <= old(i)", "result <= k", "i < 4", "i == old(i)", "i < xs.len", "result < 4"], r.randrange(1, 4))
        self.spots, self.cells, self.bases, self.fixed, self.known, self.loops = ["i", "k", "at"], ["i", "at"], ["xs"], {}, [], 0
        self.stays, self.things = False, False
        if "i < xs.len" in needs:
            self.known.append(("i", "xs"))
        made = [f"var at = {r.choice(['i', 'k', '0', '1', '9'])}\n"]
        for _ in range(r.randrange(1, 4)):
            q = self.fresh("q")
            x = r.choice(self.cells)
            made.append(
                self.line(
                    *r.choice(
                        [
                            [f"{x} = {self.value()}"],
                            [f"if {self.bound(x, 'xs')} {{ at +%= 1 }} else {{ {x} = {self.value()} }}"],
                            [f"defer i = {self.value()}"],
                            [f"if k > {self.small()} {{\n{x} = {self.value()}\nreturn {self.value()}\n}}"],
                            [f"if {x} >= {r.choice(['4', 'xs.len', 'k'])} {{ return {self.value()} }}"],
                            [f"run(|| {{ {x} = {self.value()} }})"],
                            [f"for {q} in 0..xs.len\ninvariant i <= old(i)\n{{\nif xs[{q}] == 3 {{ {x} = {q} }}\nif {q} == k {{ break }}\n}}"],
                            [f"match k {{\n0..=3 if ({{ {x} = {self.value()}\nk == 2 }}) => {{}}\n_ => {{ at = {self.value()} }}\n}}"],
                            [f"change(mut {x}, |mut {q}| {{ {q} -|= 1 }})"],
                        ]
                    )
                )
            )
        tail = r.choice([self.value(), "at", f"if at < xs.len {{ at }} else {{ {self.small()} }}", f"less(at, {self.value()})", "less(i, k)"])
        clauses = [Node(f"    requires {c}\n", removable=True) for c in needs] + [Node(f"    ensures {c}\n", removable=True) for c in gives]
        self.helpers.append((name, needs, gives))
        mark = r.choice(["@noinline\n", ""])
        return cat(f"\n{mark}fn {name}(mut i: usize, xs: [i64], k: usize) -> usize\n", *clauses, "{\n", *made, tail, "\n}\n")

    def function(self, name):
        r = self.r
        self.cells = ["i", "j", "s.at", "s.two.0", "s.two.1", "i", "s.ats[1]"]
        self.spots = self.cells + ["k", "s.ats[k % 3]", "(o else { 9 })", "(match w { Left { p, .. } => p, Right { p, .. } => p })"]
        self.fixed = {"b": 4, "s.xs": 5}
        self.bases = ["b", "xs", "v", "view", "s.xs", "s.view", "b"]
        self.known, self.loops, self.stays, self.things = [], 0, False, True
        head = f"\n@noinline\nfn {name}<G: Gives>(k: usize, mut i: usize, xs: [i64], b: [i64; 4], a: Atomic<usize>, mut g: G, f: fn(usize) -> usize) -> i64\n    needs Alloc, Count\n{{\n"
        head += "var m: Map<usize, usize> = Map.new()\nlet _ = m.insert(1, k)\nvar text = \"ab\".to_string()\nvar word: str = \"abc\"\n"
        head += "var u: Vec<i64> = [7]\nvar held = Held { value: k, spare: 2 }\nvar span = Span { from: k, to: k +| 9 }\n"
        head += "var total = 0i64\nvar j = k\nvar o: usize? = Some(i)\n" + f"var w = Way.{r.choice(['Left', 'Right'])} {{ p: k, q: i }}\n" + "var view = xs\nvar v: Vec<i64> = [1, 2, 3, 4, 5]\n"
        head += "var s = Spot { at: i, two: (k, i), xs: [1, 2, 3, 4, 5], ats: [i, k, 1], view: xs }\n"
        made = [self.statement(3) for _ in range(r.randrange(4, 10))]
        seen = ["i as i64", "s.at as i64", "s.two.0 as i64", "s.ats[1] as i64", "j as i64", "v.len as i64", "view.len as i64", "text.len as i64", "word.len as i64", "m.len as i64", "(m.get(1) else { 9 }) as i64", "held.value as i64", "span.to as i64", "Count.now() as i64", "a.load() as i64", "g.gives() as i64"]
        end = "".join(f"total = total *% 31 +% {x}\n" for x in seen) + "total\n}\n"
        return cat(head, *made, end)

    def program(self):
        r = self.r
        helpers = [self.helper() for _ in range(r.randrange(3))] + [self.bending() for _ in range(r.randrange(3))]
        names = [self.fresh("f") for _ in range(2)]
        made = [self.function(n) for n in names]
        main = ["\nfn main(args: [str])\n    needs Out, Alloc\n{\nlet n = args.len - args.len\nlet b = [10i64, 20, 30, 40]\nlet xs = [1i64, 2, 3, 4, 5, 6]\nlet a = Atomic<usize>(n)\nvar c = n\nprovide Count = ", r.choice(["Counter { n: 0 }", "Counter { n: 0 }", "Still {}"]), "\n"]
        for name in names:
            for k, i, m in r.sample([(0, 0, 6), (1, 2, 6), (3, 1, 4), (2, 3, 2), (5, 0, 6), (0, 5, 3), (1, 1, 1), (4, 2, 5), (9, 7, 0), (2, 0, 3)], 6):
                at = self.fresh("i")
                gives = r.choice(["Plain {}", f"Stored {{ n: n + {k} }}", "Ticking { a: Atomic(n) }"])
                asks = r.choice(["|x| x", "|x| x +% 2", "|x| {\nc +%= 1\nc\n}", "|x| {\nc = c +% x\nc % 3\n}"])
                main.append(f"var {at} = n + {i}\nvar g{at} = {gives}\nOut.println(\"{name} {{{name}(n + {k}, mut {at}, xs[..n + {m}], b, a, mut g{at}, {asks})}} {{{at}}}\")\n")
        return cat(PRELUDE, *helpers, *made, *main, "}\n")


def ask(paths):
    said, left = {}, list(paths)
    while left:
        try:
            done = subprocess.run([JUDGE, *left], capture_output=True, text=True, timeout=240, errors="replace")
            out, why = done.stdout, "crashed: " + done.stderr[-400:].strip()
        except subprocess.TimeoutExpired as late:
            out, why = (late.stdout or b"").decode(errors="replace"), "never ends"
        at = None
        for line in out.splitlines():
            path, _, rest = line.partition(": ")
            if path in left:
                at, said[path] = path, rest
            elif at:
                said[at] += "\n" + line
        left = [p for p in left if p not in said]
        if left:
            said[left.pop(0)] = why
    return said


def repaired(tree, said):
    text, spans = shown(tree)
    starts = [0]
    for line in text.splitlines(True):
        starts.append(starts[-1] + len(line))
    found = False
    for line, column in re.findall(r"error.*\n *--> case\.dream:(\d+):(\d+)", said):
        at = starts[int(line) - 1] + int(column) - 1
        for _, lo, hi, node in spans:
            if lo <= at < hi:
                found |= not node.gone
                node.gone = True
                break
    return found


def judge(seeds):
    trees = {str(KEEP / f"{seed}.dream"): Gen(seed).program() for seed in seeds}
    done, open_ = {}, dict(trees)
    for _ in range(REPAIRS):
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
        sys.exit("usage: facts.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    batches = [range(at, min(at + BATCH, first + count)) for at in range(first, first + count, BATCH)]
    with concurrent.futures.ProcessPoolExecutor(jobs) as pool:
        results = [x for batch in pool.map(judge, batches) for x in batch]
    agreed = collections.Counter(re.sub(r"\d+", "#", said.splitlines()[0]) for _, said in results if said.startswith("agreed"))
    rejected = [x for x in results if x[1].startswith("rejected")]
    bad = [x for x in results if not x[1].startswith(("agreed", "rejected"))]
    print(f"{count} programs: {sum(agreed.values())} agreed, {len(rejected)} rejected, {len(bad)} failed")
    for said, n in agreed.most_common(6):
        print(f"{n} times {said}")
    for said, n in collections.Counter(re.sub(r"\d+", "#", said.splitlines()[0]) for _, said in rejected).most_common(6):
        print(f"{n} times {said}")
    for path, said in bad[:12]:
        print(f"{path}: {' '.join(said.split())[:300]}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
