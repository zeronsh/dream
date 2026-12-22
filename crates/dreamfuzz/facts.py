import collections
import concurrent.futures
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
JUDGE = os.environ.get("DREAMFUZZ") or str(ROOT / "target/fastrel/dreamfuzz")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-facts-"))
REPAIRS = 14
BATCH = 40

PRELUDE = """use std.mem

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
        self.helpers = []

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
            return self.line(f"mem.swap(mut {at}, mut {r.choice(self.cells)})")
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
            return self.line(r.choice(["view = view[1..]", "view = view[..1]", "view = xs", "s.view = s.view[1..]", "s.view = view", "mem.swap(mut view, mut s.view)", "put(mut view, xs)"]))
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
            return self.line(f"for mut {q} in mut s.ats {{\nif {q} < 4 {{ total +%= a[{q}] }}\n", self.effect(d - 1) if d > 0 else "", f"{q} = {self.value()}\n}}")
        if k == 28:
            other = r.choice(self.cells)
            return self.line(f"let {q} = {other}\nmem.swap(mut {other}, mut {at})\nif {q} < 4 {{ total +%= a[{r.choice([at, other, q])}] }}")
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
        at, base, q, was = r.choice(self.cells), r.choice(["xs", "a", "view"]), self.fresh("r"), self.fresh("was")
        known = lambda c: c.replace("result", q).replace("old(i)", was).replace("xs", base).replace("i ", f"{at} ")
        guard = " && ".join(known(c) for c in needs) or "true"
        after = [f"total = total *% 3 +% (if {known(c)} {{ 1 }} else {{ 2 }})\n" for c in gives]
        tail = [self.line(f"if {q} < {base}.len {{ total +%= {base}[{q}] }}"), self.line(f"if {at} < 4 {{ total +%= a[{at}] }}")]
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
            return self.line(f"if {self.bound(at, base)} {{\n", *made, f"total +%= {self.read(at, base)}\n}}")
        if k < 8:
            at, base = r.choice(self.spots), self.base()
            self.known.append((at, base))
            return self.line(f"if {at} >= {self.limit(base)} {{ {self.leave()} }}")
        if k < 11:
            at, base = self.pick()
            return self.line(f"if {self.bound(at, base)} {{ total +%= {self.read(at, base)} }}")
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
        self.stays = False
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
        self.fixed = {"a": 4, "s.xs": 5}
        self.bases = ["a", "xs", "v", "view", "s.xs", "s.view", "a"]
        self.known, self.loops, self.stays = [], 0, False
        head = f"\n@noinline\nfn {name}(k: usize, mut i: usize, xs: [i64], a: [i64; 4]) -> i64\n    needs Alloc\n{{\n"
        head += "var total = 0i64\nvar j = k\nvar o: usize? = Some(i)\nvar w = Way.Left { p: k, q: i }\nvar view = xs\nvar v: Vec<i64> = [1, 2, 3, 4, 5]\n"
        head += "var s = Spot { at: i, two: (k, i), xs: [1, 2, 3, 4, 5], ats: [i, k, 1], view: xs }\n"
        made = [self.statement(3) for _ in range(r.randrange(4, 10))]
        end = "total +% (i as i64) *% 7 +% (s.at as i64) *% 11 +% (j as i64) *% 13 +% v.len as i64 +% view.len as i64\n}\n"
        return cat(head, *made, end)

    def program(self):
        helpers = [self.helper() for _ in range(self.r.randrange(3))]
        names = [self.fresh("f") for _ in range(2)]
        made = [self.function(n) for n in names]
        main = ["\nfn main(args: [str])\n    needs Out, Alloc\n{\nlet n = args.len - args.len\nlet a = [10i64, 20, 30, 40]\nlet xs = [1i64, 2, 3, 4, 5, 6]\n"]
        for name in names:
            for k, i, m in self.r.sample([(0, 0, 6), (1, 2, 6), (3, 1, 4), (2, 3, 2), (5, 0, 6), (0, 5, 3), (1, 1, 1), (4, 2, 5)], 5):
                main.append(f"var i{self.fresh('')} = n + {i}\nOut.println(\"{name} {{{name}(n + {k}, mut i{self.count}, xs[..n + {m}], a)}} {{i{self.count}}}\")\n")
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
