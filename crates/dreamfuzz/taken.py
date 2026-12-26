import pathlib
import random
import re
import tempfile

import facts
import kept
import unnamed

KEEP = pathlib.Path(tempfile.gettempdir()) / "dreamfuzz-taken"
TESTS = 8

PRELUDE = """use std.alloc.{Arena, Heap}
use guard.Guard

fn text(n: usize) -> String needs Alloc { "a text that needs a block {n}" }
fn ones(n: usize) -> Vec<u64> needs Alloc { [n as u64 + 1; n % 7 + 1] }
fn sum_of(v: [u64]) -> usize { var all = 0usize; for x in v { all = all *% 31 +% x as usize }; all }
fn longer(mut s: String) needs Alloc { s.push_str(" and more than the block of before can hold") }
fn more(mut v: Vec<u64>) needs Alloc { for i in 0..20u64 { v.push(i) } }
fn same<T>(move x: T) -> T { move x }
fn lost<T>(move x: T) -> usize { 3 }
fn twice(f: fn() -> usize) -> usize { f() +% f() }
fn never(f: fn() -> usize) -> usize { 5 }
fn hold<F: move fn() -> usize>(move f: F) -> usize { f() +% f() }
fn drops<F: move fn() -> usize>(move f: F) -> usize { 7 }
fn at_most_once(f: once fn() -> usize, n: usize) -> usize { if n % 2 == 0 { f() } else { 1 } }
"""


class Leaf:
    is_owned = True

    def __init__(self, name, made, seen, grown):
        self.name, self.made, self.seen, self.grown = name, made, seen, grown
        self.fields = []


STRING = Leaf("String", "text({})", "{}.len", "longer(mut {})")
LIST = Leaf("Vec<u64>", "ones({})", "sum_of({})", "more(mut {})")
WORD = Leaf("usize", "({} +% 1)", "{}", "{} +%= 3")
BYTE = Leaf("u8", "({} % 200) as u8", "{} as usize", "{} = 9")
WORD.is_owned = BYTE.is_owned = False


class Named:
    is_owned = True

    def __init__(self, name, fields, is_generic=False):
        self.name, self.fields = name, fields
        low = name.lower()
        self.made, self.seen, self.grown = f"new_{low}({{}})", f"seen_{low}({{}})", f"grow_{low}(mut {{}})"

    def text(self):
        low, name, fs = self.name.lower(), self.name, self.fields
        made = ", ".join(f"f{i}: {t.made.format(f'n + {i}')}" for i, t in enumerate(fs))
        seen = " +% ".join(f"{t.seen.format(f'x.f{i}')} *% {2 * i + 1}" for i, t in enumerate(fs))
        grown = "; ".join(t.grown.format(f"x.f{i}") for i, t in enumerate(fs))
        return f"struct {name} {{ " + ", ".join(f"f{i}: {t.name}" for i, t in enumerate(fs)) + f" }}\nfn new_{low}(n: usize) -> {name} needs Alloc {{ {name} {{ {made} }} }}\nfn seen_{low}(x: {name}) -> usize {{ {seen} }}\nfn grow_{low}(mut x: {name}) needs Alloc {{ {grown} }}\n"


class Maybe:
    is_owned = True

    def __init__(self, of):
        self.of, self.name, self.fields = of, f"{of.name}?", []
        low = re.sub(r"\W", "", of.name).lower()
        self.low = low
        self.made, self.seen, self.grown = f"may_{low}({{}})", f"seen_may_{low}({{}})", f"grow_may_{low}(mut {{}})"

    def text(self):
        t, low = self.of, self.low
        return f"fn may_{low}(n: usize) -> {t.name}? needs Alloc {{ if n % 3 > 0 {{ Some({t.made.format('n')}) }} else {{ None }} }}\nfn seen_may_{low}(x: {t.name}?) -> usize {{ if x is Some(s) {{ {t.seen.format('s')} }} else {{ 4 }} }}\nfn grow_may_{low}(mut x: {t.name}?) needs Alloc {{ if x is Some(mut s) {{ {t.grown.format('s')} }} }}\nfn try_{low}(n: usize) -> {t.name} needs Alloc fails String {{ if n % 3 == 0 {{ fail text(n) }}; {t.made.format('n')} }}\n"


class Gen(kept.Gen):
    def __init__(self, seed):
        super().__init__(seed)
        self.r = r = random.Random(seed)
        self.maybes = [Maybe(STRING), Maybe(LIST)]
        self.types = []
        for k in range(r.randrange(3, 6)):
            fields = [r.choice([STRING, STRING, LIST, WORD, BYTE, *self.maybes, *self.types]) for _ in range(r.choice([1, 2, 2, 3, 3, 4, 6]))]
            if not any(f.is_owned for f in fields):
                fields[0] = STRING
            t = Named(f"T{k}", fields)
            self.types.append(t)
            if r.random() < 0.5:
                self.maybes.append(Maybe(t))
        self.live = []

    def n(self):
        return self.r.choice(["k", "sum % 9", str(self.r.randrange(9))])

    def make(self, t, deep):
        r = self.r
        plain = lambda: t.made.format(self.n())
        named = [x for x in self.live if x[1] is t]
        if deep <= 0 or not t.is_owned:
            return plain()
        of = [plain, plain, lambda: f"same({self.make(t, deep - 1)})", lambda: f"(if {self.n()} > 3 {{ {self.make(t, deep - 1)} }} else {{ {self.make(t, deep - 1)} }})"]
        if t in [m.of for m in self.maybes]:
            m = next(m for m in self.maybes if m.of is t)
            of += [lambda: f"({m.made.format(self.n())} else {{ {self.make(t, deep - 1)} }})", lambda: f"(try_{m.low}({self.n()}) catch {{ e => {self.make(t, deep - 1)} }})"]
        if named:
            of += [lambda: f"(move {r.choice(named)[0]})"] * 2
        if isinstance(t, Named):
            of += [lambda: self.rest_of(t, deep)] * 5
        holders = [(w, i) for w in self.types for i, f in enumerate(w.fields) if f is t]
        if holders:
            def part():
                w, i = r.choice(holders)
                return f"(move {self.whole(w, deep)}.f{i})"
            of += [part] * 2
        return r.choice(of)()

    def whole(self, w, deep):
        named = [x[0] for x in self.live if x[1] is w]
        return self.r.choice(named) if named and self.r.random() < 0.6 else self.make(w, deep - 1)

    def rest_of(self, t, deep):
        r = self.r
        given = r.sample(range(len(t.fields)), r.randrange(0, len(t.fields) + (len(t.fields) == 1)))
        base = r.choice([lambda: self.base(t, deep), lambda: self.base(t, deep), lambda: self.make(t, deep - 1)])()
        return f"{t.name} {{ " + ", ".join([f"..{base}"] + [f"f{i}: {self.make(t.fields[i], deep - 1)}" for i in given]) + " }"

    def base(self, t, deep):
        r = self.r
        named = [x[0] for x in self.live if x[1] is t]
        inside = [f"{x[0]}.f{i}" for x in self.live for i, f in enumerate(x[1].fields) if f is t]
        inside += [f"{w.made.format(self.n())}.f{i}" for w in self.types for i, f in enumerate(w.fields) if f is t]
        return r.choice(named + inside + ([f"move {x}" for x in named[:1]] or [t.made.format(self.n())]))

    def some(self):
        return self.r.choice([*self.types, *self.types, *self.maybes, STRING, LIST])

    def scrutinee(self, t):
        r = self.r
        inside = [f"{x[0]}.f{i}" for x in self.live for i, f in enumerate(x[1].fields) if f is t]
        inside += [f"{w.made.format(self.n())}.f{i}" for w in self.types for i, f in enumerate(w.fields) if f is t] * 2
        named = [x[0] for x in self.live if x[1] is t]
        return r.choice(named + inside + [self.make(t, 1)])

    def chosen(self, t, deep):
        r = self.r
        ways = [lambda: self.scrutinee(t), lambda: self.scrutinee(t)]
        if deep > 0:
            ways += [
                lambda: f"(if {self.n()} > 3 {{ {self.chosen(t, deep - 1)} }} else {{ {self.chosen(t, deep - 1)} }})",
                lambda: f"(match {self.n()} % 3 {{ 0 => {self.chosen(t, deep - 1)}, 1 => {self.chosen(t, deep - 1)}, _ => {self.scrutinee(t)} }})",
                lambda: f"({{ {self.chosen(t, deep - 1)} }})",
            ]
        return r.choice(ways)()

    def opened(self, t, deep=1):
        r = self.r
        shown, names = [], []
        for i in sorted(r.sample(range(len(t.fields)), r.randrange(1, len(t.fields) + 1))):
            f, x = t.fields[i], self.fresh("x")
            if isinstance(f, Named) and deep > 0 and r.random() < 0.5:
                p, inner = self.opened(f, deep - 1)
                shown.append(f"f{i}: {p}")
                names += inner
            elif r.random() < 0.15:
                shown.append(f"f{i}: _")
            else:
                shown.append(f"f{i}: {x}")
                names.append((x, f))
        return f"{t.name} {{ {', '.join(shown + ['..'])} }}", names

    def seen(self, names):
        return " +% ".join(["1", *(t.seen.format(x) for x, t in names)])

    def looked(self, deep):
        r = self.r
        names = r.sample(self.live, min(len(self.live), r.randrange(1, 3)))
        return self.seen(names)

    def closure(self, deep):
        r, f = self.r, self.fresh("f")
        bound = r.choice(["var", "var", "let"])
        x = r.choice(self.live)
        how = r.randrange(7)
        if how < 3:
            head = f"{bound} {f} = || {{ {self.looked(deep)} }}\n"
        elif how == 3:
            head = f"var {f} = || {{ {x[1].grown.format(x[0])}; {x[1].seen.format(x[0])} }}\n"
        elif how == 4:
            head = f"var {f} = || {{ {x[0]} = {x[1].made.format(self.n())}; {x[1].seen.format(x[0])} }}\n"
        elif how == 5:
            t, y = self.some(), self.fresh("y")
            head = f"let {y} = {self.make(t, 1)}\n{bound} {f} = move || {t.seen.format(y)}\n"
        else:
            t, y, g = self.some(), self.fresh("y"), self.fresh("g")
            head = f"let {y} = {self.make(t, 1)}\nvar {g} = move || {t.seen.format(y)}\n{bound} {f} = || {{ {g}() +% {self.looked(deep)} }}\n"
        uses = r.sample([f"sum +%= {f}()", f"sum +%= {f}()", f"sum +%= twice({f})", f"sum +%= never({f})", f"if {self.n()} > 4 {{ sum +%= {f}() }}"], r.randrange(0, 4))
        return self.line(r.choice([
            lambda: "{\n" + head + "\n".join(uses) + "\n}",
            lambda: "{\n" + head + "\n".join(uses) + "\n}",
            lambda: head + "\n".join(uses),
            lambda: f"let {(b := self.fresh('b'))} = {{\nlet {(c := self.fresh('c'))}: usize? = {{\n{head}Some({f}())\n}}\nmove {c}\n}}\nsum +%= {b} else {{ 2 }}",
        ])())

    def passed(self):
        r, y = self.r, self.fresh("y")
        t = self.some()
        of = r.choice(["hold", "drops", "at_most_once"])
        body = r.choice([t.seen.format(y), f"lost(move {y})"]) if of == "at_most_once" else t.seen.format(y)
        return self.line(f"let {y} = {self.make(t, 2)}\nsum +%= {of}(move || {body}{', ' + self.n() if of == 'at_most_once' else ''})")

    def bind(self, x, t):
        self.live.append((x, t))

    def inner(self, deep, names=()):
        before = list(self.live)
        self.live += names
        body = [self.statement(deep - 1) for _ in range(self.r.randrange(1, 3))]
        self.live = before
        return body

    def statement(self, deep):
        r = self.r
        t, x = self.some(), self.fresh("v")
        how = r.randrange(21 if deep > 0 else 16) if self.live else 0
        if how < 4:
            shown = self.make(t, 2)
            self.bind(x, t)
            return self.line(f"var {x} = {shown}\nsum = sum *% 7 +% {t.seen.format(x)}")
        if how == 4:
            y, of = r.choice(self.live)
            return self.line(f"{y} = {self.make(of, 2)}")
        if how == 5:
            y, of = r.choice([v for v in self.live if v[1].fields] or self.live)
            i = r.randrange(len(of.fields)) if of.fields else None
            return self.line(f"{y} = {self.make(of, 2)}" if i is None else f"{y}.f{i} = {self.make(of.fields[i], 2)}")
        if how == 6:
            y, of = r.choice(self.live)
            return self.line(f"{of.grown.format(y)}\nsum +%= {of.seen.format(y)}")
        if how in (7, 8):
            of = r.choice(self.types)
            p, names = self.opened(of)
            grown = "\n".join(t.grown.format(x) for x, t in names if r.random() < 0.8)
            return self.line(f"match mut {self.scrutinee(of)} {{\n{p} => {{\n{grown}\nsum +%= {self.seen(names)}\n}}\n}}")
        if how == 9:
            of = r.choice(self.types)
            p, names = self.opened(of)
            head = r.choice(["match", "match move"])
            return self.line(f"{head} {self.scrutinee(of)} {{\n{p}{r.choice(['', '', f' if {self.n()} > 4'])} => {{\nsum +%= {self.seen(names)}\n}}\n_ => {{}}\n}}")
        if how == 10:
            of = r.choice(self.maybes)
            mut = r.random() < 0.5
            return self.line(f"if {self.scrutinee(of)} is Some({'mut ' if mut else ''}{x}) {{\n{of.of.grown.format(x) if mut else ''}\nsum +%= {of.of.seen.format(x)}\n}}")
        if how in (11, 12, 13):
            return self.closure(deep)
        if how == 14:
            return self.passed()
        if how == 15:
            of = self.some()
            return self.line(f"sum +%= {of.seen.format(self.chosen(of, 2))}")
        if how == 16:
            return self.line(f"if {self.n()} > 4 {{\n", *self.inner(deep), "} else {\n", *self.inner(deep), "}")
        if how == 17:
            i = self.fresh("i")
            return self.line(f"for {i} in 0..3 {{\nif {self.n()} == {i} {{ {r.choice(['continue', 'break', 'sum +%= 1'])} }}\n", *self.inner(deep), "}")
        if how == 18:
            of = r.choice(self.types)
            p, names = self.opened(of)
            return self.line(f"match {self.scrutinee(of)} {{\n{p} => {{\n", *self.inner(deep, names), "}\n}")
        if how == 19:
            body = self.inner(deep)
            y = self.make(t, 2)
            self.bind(x, t)
            return self.line(f"var {x} = {{\n", *body, f"{y}\n}}")
        return self.line("{\n", *self.inner(deep), "}")

    def program(self):
        types = "".join(t.text() for t in [*self.types, *self.maybes])
        parts = [types]
        for k in range(TESTS):
            self.live = []
            body = [self.statement(2) for _ in range(self.r.randrange(3, 9))]
            seen = [self.line(f"sum = sum *% 5 +% {t.seen.format(x)}") for x, t in self.live]
            parts.append(kept.cat(f"\nfn made{k}(k: usize) -> usize\n    needs Alloc\n{{\nvar sum = k\n", *body, *seen, "sum\n}\n"))
            parts.append(unnamed.test_of(k, f"made{k}(i)"))
        return facts.cat(PRELUDE, *parts)


if __name__ == "__main__":
    unnamed.main(Gen, KEEP, TESTS)
