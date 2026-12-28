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
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-given-"))
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug --release --small --interp").split()
CASES = 14
REFUSED = 5
TURNS = 4000


class Panics(Exception):
    pass


class Leaves(Exception):
    pass


class TooLong(Exception):
    pass


class Cell:
    def __init__(self, n, more):
        self.n, self.more = n, more


class Grid:
    def __init__(self, cells, at):
        self.cells, self.at, self.total = cells, at, 0


class Node:
    def __init__(self, text, run, of=()):
        self.text, self.run, self.of = text, run, set(of)


class Ref:
    def __init__(self, of, key):
        self.of, self.key = of, key

    def get(self):
        return self.of[self.key] if isinstance(self.of, list) else getattr(self.of, self.key)

    def set(self, x):
        if isinstance(self.of, list):
            self.of[self.key] = x
        else:
            setattr(self.of, self.key, x)


def at(l, k):
    if k >= len(l):
        raise Panics
    return Ref(l, k)


def rest(a, b):
    if b == 0:
        raise Panics
    return a % b


def less(g, amount):
    del g.cells[max(len(g.cells) - amount, 0):]
    return Ref(g, "at")


def more(g, k):
    if len(g.cells) < 9:
        g.cells.append(Cell(k % 10, [k % 7, 3]))
    return Ref(g, "at")


def count(g):
    g.at = (g.at + 1) % 1000
    return Ref(g, "at")


def pick(g, k):
    if not g.cells:
        return Ref(g, "at")
    g.total = (g.total + 1) % 1000
    return Ref(g.cells[k % len(g.cells)], "n")


def turned(s, name, g, c):
    setattr(s, name, (getattr(s, name) * 7 + c) % 60)
    return Ref(g, "at")


def shrunk(l, amount):
    del l[max(len(l) - amount, 0):]


def longer(l, k):
    if len(l) < 9:
        l.append(k % 100)
    return l


class Given:
    def __init__(self, r, k):
        self.r, self.k = r, k
        self.ty = r.choice(["usize", "i64", "u8", "i32"])
        self.names, self.wish = 0, None

    def name(self, word):
        self.names += 1
        return f"{word}{self.names}"

    def simple(self, free):
        r = self.r
        kind = r.choice(["i", "i", "c", "n", "m", "len"])
        if kind == "n" and "n" in free or kind == "m" and "m" in free:
            return Node(kind, lambda s: getattr(s, kind), kind)
        if kind == "len":
            l = r.choice(["xs", "ys", "g", "h"])
            if l in free:
                return Node(f"{l}.len", lambda s: len(getattr(s, l)), [l]) if l in ("xs", "ys") else Node(f"{l}.cells.len", lambda s: len(getattr(s, l).cells), [l])
        if kind == "c":
            c = r.randrange(7)
            return Node(f"{c}usize", lambda s: c)
        return Node("i", lambda s: s.i)

    def number(self, deep, free):
        r = self.r
        if deep <= 0 or r.random() < 0.15:
            return self.simple(free)
        kind = r.randrange(9)
        if kind <= 1:
            a, b = self.number(deep - 1, free), self.number(deep - 1, free)
            return Node(f"({a.text} + {b.text})", lambda s: a.run(s) + b.run(s), a.of | b.of)
        if kind == 2:
            a, c = self.number(deep - 1, free), r.randint(1, 6)
            return Node(f"({a.text} % {c})", lambda s: a.run(s) % c, a.of)
        if kind <= 5:
            p = self.place(deep - 1, free)
            return p and Node(p.text, lambda s: p.run(s).get(), p.of) or self.simple(free)
        p = self.element(deep, free)
        return p and Node(p.text, lambda s: p.run(s).get(), p.of) or self.simple(free)

    def list(self, deep, free):
        r = self.r
        kind = r.randrange(7)
        l = r.choice(["xs", "ys"])
        if kind <= 1 and l in free:
            return Node(l, lambda s: getattr(s, l), [l]), l
        if kind == 2 and l in free:
            c = r.randint(1, 6)
            return Node(f"shrunk{self.k}_{l}(mut {l}, {c})", lambda s: (shrunk(getattr(s, l), c), getattr(s, l))[1], [l]), l
        if kind == 3 and l in free:
            e = self.number(deep - 1, free - {l})
            return Node(f"longer{self.k}_{l}(mut {l}, {e.text})", lambda s: (lambda v: longer(getattr(s, l), v))(e.run(s)), e.of | {l}), l
        g = r.choice(["g", "h"])
        if kind == 4 and g in free:
            e = self.number(deep - 1, free)
            def row(s):
                k = e.run(s)
                g0 = getattr(s, g)
                if not g0.cells:
                    raise Panics
                return g0.cells[k % len(g0.cells)].more
            return Node(f"{g}.row({e.text})", row, e.of | {g}), "ys"
        return None, None

    def element(self, deep, free):
        l, which = self.list(deep, free)
        if l is None:
            return None
        inner = free - l.of
        e = self.number(deep - 1, inner)
        named = l.text in ("xs", "ys")
        if named and self.r.random() < 0.8:
            name = l.text
            def run(s):
                k = e.run(s)
                xs = getattr(s, name)
                return at(xs, rest(k, len(xs)))
            text = f"{name}[({e.text}) % {name}.len]"
        else:
            c = self.r.randint(1, 4)
            def run(s):
                xs = l.run(s)
                return at(xs, e.run(s) % c)
            text = f"{l.text}[({e.text}) % {c}]"
        n = Node(text if which == "ys" or self.ty == "usize" else f"({text} as usize)", run, l.of | e.of)
        n.bare, n.which = text, which
        return n

    def place(self, deep, free):
        r = self.r
        kind = r.randrange(12)
        g, l, n = r.choice(["g", "h"]), r.choice(["xs", "ys"]), r.choice(["n", "m"])
        if self.wish and r.random() < 0.5:
            key, of = self.wish
            if key in ("n", "m") and r.random() < 0.6:
                kind, n = 10, key
            elif of in ("xs", "ys"):
                kind, l = r.choice([5, 12, 12]), of
            else:
                kind, g = 0, of
        if kind == 12 and l in free and g in free:
            c = r.randint(1, 6)
            field = r.choice(["at", "total"])
            return Node(f"apart{self.k}_{l}(mut {l}, mut {g}, {c}).{field}", lambda s: (shrunk(getattr(s, l), c), Ref(getattr(s, g), field))[1], [l, g])
        if kind == 0 and g in free:
            c = r.randint(1, 3)
            return Node(f"{g}.less({c})", lambda s: less(getattr(s, g), c), [g])
        if kind == 1 and g in free:
            e = self.number(deep - 1, free)
            return Node(f"{g}.more({e.text})", lambda s: (lambda v: more(getattr(s, g), v))(e.run(s)), e.of | {g})
        if kind == 2 and g in free:
            return Node(f"{g}.count()", lambda s: count(getattr(s, g)), [g])
        if kind <= 4 and g in free:
            e = self.number(deep - 1, free - {g})
            return Node(f"pick{self.k}(mut {g}, {e.text})", lambda s: (lambda v: pick(getattr(s, g), v))(e.run(s)), e.of | {g})
        if kind <= 6 and l in free and n in free:
            c = r.randint(1, 6)
            return Node(f"beside{self.k}_{l}(mut {l}, mut {n}, {c})", lambda s: (shrunk(getattr(s, l), c), Ref(s, n))[1], [l, n])
        if kind >= 10 and g in free and n in free:
            c = r.choice([1, 3, 50])
            if r.random() < 0.6:
                e = self.number(deep - 1, free - {g, n})
                field = r.choice(["at", "total"])
                def grid(s):
                    v = e.run(s)
                    turned(s, n, getattr(s, g), v)
                    return Ref(getattr(s, g), field)
                return Node(f"aside{self.k}(mut {n}, mut {g}, {e.text}).{field}", grid, e.of | {g, n})
            return Node(f"turned{self.k}(mut {n}, mut {g}, {c})", lambda s: turned(s, n, getattr(s, g), c), [g, n])
        if kind == 7 and deep > 0:
            p = self.place(deep - 1, free)
            return p and Node(f"one{self.k}(mut {p.text})", p.run, p.of)
        if kind == 8 and {"n", "m"} <= free:
            e = self.number(deep - 1, free - {"n", "m"})
            return Node(f"either{self.k}(mut n, mut m, {e.text})", lambda s: Ref(s, "n" if e.run(s) % 2 == 0 else "m"), e.of | {"n", "m"})
        if n in free:
            return Node(n, lambda s: Ref(s, n), [n])
        return None

    def statement(self, deep, inside):
        r = self.r
        free = {"xs", "ys", "g", "h", "n", "m"}
        kind = r.randrange(16)
        if kind >= 12:
            p = self.place(2, free)
            if r.random() < 0.3:
                e = self.element(2, free)
                if e and e.which == "ys":
                    p = e
            q = self.name("q")
            c = r.randrange(9)
            def run(s):
                x = p.run(s)
                x.set((x.get() + c) % 1000)
            text = [f"{q} = ({q} + {c}) % 1000"]
            way = r.randrange(4)
            if way == 0:
                return [f"if Some(mut {p.text}) is Some(mut {q}) {{ {text[0]} }}"], run
            if way == 1:
                return [f"let {q} = mut {p.text}", *text], run
            return [f"let {q}: mut usize = mut {p.text}", *text], run
        if kind <= 2:
            t = self.name("t")
            e = self.number(3, free)
            def run(s):
                s.total = (s.total * 31 + e.run(s)) % 1000003
            return [f"let {t} = {e.text}", f"total = (total * 31 + {t}) % 1000003"], run
        if kind == 3:
            p = self.place(2, free)
            e = self.number(2, free)
            def run(s):
                v = e.run(s) % 1000
                p.run(s).set(v)
            return [f"{p.text} = ({e.text}) % 1000"], run
        if kind == 4:
            p = self.place(2, free)
            e = self.number(2, free - p.of)
            def run(s):
                q = p.run(s)
                v = e.run(s) % 100
                q.set(q.get() + v)
            return [f"{p.text} += ({e.text}) % 100"], run
        if kind <= 6:
            p = self.element(2, free)
            if p is None:
                return [], lambda s: None
            e = self.number(2, free - p.of)
            ty = "usize" if p.which == "ys" else self.ty
            def run(s):
                v = e.run(s) % 100
                p.run(s).set(v)
            return [f"{p.bare} = (({e.text}) % 100)" + ("" if ty == "usize" else f" as {ty}")], run
        if kind == 7:
            e = self.number(2, free - {"ys"})
            q = self.name("q")
            def run(s):
                a = rest(e.run(s), len(s.ys) + 1)
                if len(s.ys) > a:
                    s.ys[a] = 5
                    s.total += len(s.ys) - a
            return [f"let {q} = mut ys[({e.text}) % (ys.len + 1)..]", f"if {q}.len > 0 {{", f"    {q}[0] = 5", f"    total += {q}.len", "}"], run
        if kind == 8:
            l, which = self.list(2, free)
            if l is None:
                return [], lambda s: None
            x = self.name("x")
            of = "" if which == "ys" or self.ty == "usize" else " as usize"
            def run(s):
                for v in l.run(s):
                    s.total = (s.total * 7 + v) % 1000003
            return [f"for {x} in {l.text} {{ total = (total * 7 + {x}{of}) % 1000003 }}"], run
        if kind == 9:
            p, q = self.place(2, free), None
            q = self.place(1, free - p.of)
            if q is None:
                return [], lambda s: None
            def run(s):
                a = p.run(s)
                b = q.run(s)
                x, y = a.get(), b.get()
                a.set(y)
                b.set(x)
            return [f"swap(mut {p.text}, mut {q.text})"], run
        if deep > 0:
            return self.guarded(deep)
        return [], lambda s: None

    def guarded(self, deep):
        r = self.r
        l = r.choice(["xs", "ys", "g", "h"])
        k = r.choice(["i", "i", "n", "m", "2usize", "0usize"])
        key = lambda s: {"i": lambda: s.i, "n": lambda: s.n, "m": lambda: s.m}.get(k, lambda: int(k[0]))()
        whole = lambda s: getattr(s, l) if l in ("xs", "ys") else getattr(s, l).cells
        name = l if l in ("xs", "ys") else l + ".cells"
        inner, runs = [], []
        outer, self.wish = self.wish, (k, l)
        if l in "gh" and r.random() < 0.5:
            t = self.name("t")
            inner += [f"let {t} = {l}.cell({k}).n", f"total += {t}"]
            def first(s):
                s.total += whole(s)[key(s)].n
            runs.append(first)
        if r.random() < 0.8:
            for _ in range(r.randint(1, 2)):
                lines, run = self.statement(deep - 1, True)
                if lines:
                    inner += lines
                    runs.append(run)
        self.wish = outer
        use = f"{name}[{k}]" + (".n" if l in "gh" else "" if l == "ys" or self.ty == "usize" else " as usize")
        inner.append(f"total += {use}")
        def last(s):
            x = at(whole(s), key(s)).get()
            s.total += x.n if l in "gh" else x
        runs.append(last)
        def run(s):
            if key(s) < len(whole(s)):
                for f in runs:
                    f(s)
        return [f"if {k} < {name}.len {{", *("    " + x for x in inner), "}"], run

    def helpers(self):
        r, k, ty = self.r, self.k, self.ty
        hidden = lambda: r.choice(["", "", "@noinline\n"])
        out = [f"struct Cell{k} {{ n: usize, more: Vec<usize> }}\nstruct Grid{k} {{ cells: Vec<Cell{k}>, at: usize, total: usize }}\nimpl Grid{k} {{"]
        for text in [
            f"fn cell(mut self, k: usize) -> mut Cell{k} requires k < self.cells.len {{ self.cells[k] }}",
            "fn row(mut self, k: usize) -> mut Vec<usize> { self.cells[k % self.cells.len].more }",
            "fn less(mut self, n: usize) -> mut usize {\n        self.cells.truncate(self.cells.len - self.cells.len.min(n))\n        self.at\n    }",
            f"fn more(mut self, k: usize) -> mut usize needs Alloc {{\n        if self.cells.len < 9 {{ self.cells.push(Cell{k} {{ n: k % 10, more: [k % 7, 3] }}) }}\n        self.at\n    }}",
            "fn count(mut self) -> mut usize {\n        self.at = (self.at + 1) % 1000\n        self.at\n    }",
        ]:
            out.append(f"    {hidden().strip()}\n    {text}" if r.random() < 0.3 else f"    {text}")
        out.append("}")
        out.append(f"{hidden()}fn pick{k}(mut g: Grid{k}, k: usize) -> mut usize {{\n    if g.cells.len == 0 {{ return g.at }}\n    g.total = (g.total + 1) % 1000\n    let k = k % g.cells.len\n    g.cells[k].n\n}}")
        out.append(f"{hidden()}fn one{k}(mut n: usize) -> mut usize {{ n }}")
        out.append(f"{hidden()}fn either{k}(mut n: usize, mut m: usize, k: usize) -> mut usize {{ if k % 2 == 0 {{ n }} else {{ m }} }}")
        out.append(f"{hidden()}fn turned{k}(mut n: usize, mut g: Grid{k}, c: usize) -> mut usize from g {{\n    n = (n * 7 + c) % 60\n    g.at\n}}")
        out.append(f"{hidden()}fn aside{k}(mut n: usize, mut g: Grid{k}, c: usize) -> mut Grid{k} from g {{\n    n = (n * 7 + c) % 60\n    g\n}}")
        for l, t in [("xs", ty), ("ys", "usize")]:
            out.append(f"{hidden()}fn beside{k}_{l}(mut l: Vec<{t}>, mut n: usize, c: usize) -> mut usize {{\n    l.truncate(l.len - l.len.min(c))\n    n\n}}")
            out.append(f"{hidden()}fn apart{k}_{l}(mut l: Vec<{t}>, mut g: Grid{k}, c: usize) -> mut Grid{k} from g {{\n    l.truncate(l.len - l.len.min(c))\n    g\n}}")
            out.append(f"{hidden()}fn shrunk{k}_{l}(mut l: Vec<{t}>, c: usize) -> mut Vec<{t}> {{\n    l.truncate(l.len - l.len.min(c))\n    l\n}}")
            out.append(f"{hidden()}fn longer{k}_{l}(mut l: Vec<{t}>, k: usize) -> mut Vec<{t}>\n    needs Alloc\n{{\n    if l.len < 9 {{ l.push((k % 100) as {t}) }}\n    l\n}}")
        return out

    def case(self):
        r, k = self.r, self.k
        self.names = 0
        lines, runs = [], []
        for _ in range(r.randint(3, 6)):
            some, run = self.guarded(2) if r.random() < 0.6 else self.statement(2, False)
            if some:
                lines += some
                runs.append(run)
        turns = r.choice([1, 1, 2, 5])
        s = type("State", (), {})()
        grids = []
        for g in "gh":
            cells = [(r.randrange(10), [r.randrange(9) for _ in range(r.randint(1, 3))]) for _ in range(r.randint(1, 5))]
            grids.append((cells, r.randrange(5)))
            setattr(s, g, Grid([Cell(n, list(m)) for n, m in cells], grids[-1][1]))
        s.xs, s.ys = ([r.randrange(100) for _ in range(r.randint(2, 7))] for _ in range(2))
        s.n, s.m, s.total = r.randrange(5), r.randrange(5), 0
        first = r.randrange(4)
        text = self.helpers()
        text.append(f"@noinline\nfn run{k}(mut g: Grid{k}, mut h: Grid{k}, mut xs: Vec<{self.ty}>, mut ys: Vec<usize>, mut n: usize, mut m: usize, first: usize) -> usize\n    needs Alloc\n{{\n    var total = 0usize\n    for i in first..first + {turns} {{")
        text += ["        " + x for x in lines]
        text.append("        total = total % 1000003\n    }\n    total\n}")
        made = lambda g: f"Grid{k} {{ cells: [" + ", ".join(f"Cell{k} {{ n: {n}, more: {m} }}" for n, m in g[0]) + f"], at: {g[1]}, total: 0 }}"
        text.append(f"@noinline\nfn case{k}() needs Alloc, Out {{\n    var g = {made(grids[0])}\n    var h = {made(grids[1])}\n    var xs: Vec<{self.ty}> = {s.xs}\n    var ys: Vec<usize> = {s.ys}\n    var n = {s.n}usize\n    var m = {s.m}usize\n    let total = run{k}(mut g, mut h, mut xs, mut ys, mut n, mut m, {first})\n    Out.println(\"{{total}} {{xs:?}} {{ys:?}} {{n}} {{m}} {{g.at}} {{g.total}} {{h.at}} {{h.total}}\")\n    for c in g.cells {{ Out.println(\"{{c.n}} {{c.more:?}}\") }}\n    for c in h.cells {{ Out.println(\"{{c.n}} {{c.more:?}}\") }}\n}}")
        try:
            for s.i in range(first, first + turns):
                for f in runs:
                    f(s)
                s.total %= 1000003
        except Panics:
            return "\n".join(text), None
        out = [f"{s.total} {s.xs} {s.ys} {s.n} {s.m} {s.g.at} {s.g.total} {s.h.at} {s.h.total}"]
        out += [f"{c.n} {c.more}" for g in (s.g, s.h) for c in g.cells]
        return "\n".join(text), "\n".join(out) + "\n"


class Moved:
    def __init__(self, r, k):
        self.r, self.k, self.names, self.turns = r, k, 0, 0
        self.of = r.choice(["String", "String", f"Big{k}", "i64", "[i64; 2]", f"Two{k}"])
        self.many = r.choice([1, 2, 3, 3, 5])
        self.is_list = r.random() < 0.35
        self.whole = f"Vec<{self.of}>" if self.is_list else f"[{self.of}; {self.many}]"
        self.copies = self.of in ("i64", "[i64; 2]") and not self.is_list
        self.plain = self.of in ("i64", "[i64; 2]")

    def name(self, word):
        self.names += 1
        return f"{word}{self.names}"

    def value(self, k):
        if self.of == "String":
            return f"a text of more than the few bytes that fit in place, number {k}"
        if self.of == "i64":
            return k * 3
        if self.of == "[i64; 2]":
            return (k, -k)
        if self.of == f"Big{self.k}":
            return ("big", k, f"text {k} of a value that is large")
        return ("two", f"the first of two texts, number {k}", f"the second of two texts, number {k + 1}")

    def shown(self, x):
        if self.of == "[i64; 2]":
            return f"[{x[0]}, {x[1]}]"
        if x and isinstance(x, tuple):
            return f"{x[1]} {x[2]}"
        return str(x)

    def show(self, x):
        if self.of == "[i64; 2]":
            return f"{{{x}:?}}"
        if self.of == f"Big{self.k}":
            return f"{{{x}.l[7]}} {{{x}.s}}"
        if self.of == f"Two{self.k}":
            return f"{{{x}.a}} {{{x}.b}}"
        return f"{{{x}}}"

    def made(self, k):
        return [self.value(k + j) for j in range(self.many)]

    def text(self):
        r, k = self.r, self.k
        one = {"String": '"a text of more than the few bytes that fit in place, number {i}"', "i64": "i * 3", "[i64; 2]": "[i, 0 - i]", f"Big{k}": f'Big{k} {{ l: [i; 12], s: "text {{i}} of a value that is large" }}'}.get(self.of, f'Two{k} {{ a: "the first of two texts, number {{i}}", b: "the second of two texts, number {{i + 1}}" }}')
        out = [f"struct Big{k} {{ l: [i64; 12], s: String }}\nstruct Two{k} {{ a: String, b: String }}\nstruct Holds{k} {{ n: i64, l: {self.whole}, after: String }}"]
        out.append(f"fn one{k}(i: i64) -> {self.of}\n    needs Alloc\n{{\n    {one}\n}}")
        hidden = r.choice(["", "@noinline\n"])
        out.append(f"{hidden}fn made{k}(i: i64) -> {self.whole}\n    needs Alloc\n{{\n    [{', '.join(f'one{k}(i + {j})' for j in range(self.many))}]\n}}")
        out.append(f"fn each{k}(move all: {self.whole}) -> Iter<{self.of}> {{\n    for x in move all {{ yield move x }}\n}}")
        out.append(f"fn deeper{k}(move all: {self.whole}) -> Iter<{self.of}> {{\n    for x in each{k}(move all) {{ yield move x }}\n}}")
        return out

    def body(self, a, deep, seed):
        r = self.r
        x = self.name("x")
        lines, acts = [], []
        ready = self.copies
        moved = False
        for _ in range(r.randint(2, 5)):
            kind = r.randrange(9)
            if kind <= 2:
                c = r.randrange(50)
                if r.random() < 0.3:
                    d = r.randrange(50)
                    lines += [f"if turn % 2 == 0 {{ {a} = made{self.k}(turn + {c}) }} else {{ {a} = made{self.k}({d}) }}"]
                    acts.append(lambda s, v, c=c, d=d: s.a.__setitem__(a, self.made(s.turn + c if s.turn % 2 == 0 else d)))
                else:
                    lines.append(f"{a} = made{self.k}(turn + {c})")
                    acts.append(lambda s, v, c=c: s.a.__setitem__(a, self.made(s.turn + c)))
                ready = True
            elif kind == 3 and (not moved or self.plain):
                lines.append(f'Out.println("{self.show(x)}")')
                acts.append(lambda s, v: s.out.append(self.shown(v)))
            elif kind == 4 and (not moved or self.plain):
                lines.append(f"kept.push(move {x})" if not self.plain else f"kept.push({x})")
                acts.append(lambda s, v: s.kept.append(v))
                moved = True
            elif kind == 5 and ready:
                j = r.randrange(self.many)
                y = self.name("y")
                lines.append(f"let {y} = {a}[{j}]" if self.plain else f"{a}[{j}] = one{self.k}(turn)")
                if self.plain:
                    lines.append(f'Out.println("{self.show(y)}")')
                    acts.append(lambda s, v, j=j: s.out.append(self.shown(s.a[a][j])))
                else:
                    acts.append(lambda s, v, j=j: s.a[a].__setitem__(j, self.value(s.turn)))
            elif kind == 6 and ready:
                lines.append(f"{a}.reverse()")
                acts.append(lambda s, v: s.a[a].reverse())
            elif kind == 7 and ready and deep > 0:
                some, act = self.loop(a, deep - 1)
                lines += some
                acts.append(lambda s, v, act=act: act(s))
                ready = self.copies
            elif kind == 8:
                c = r.randrange(4)
                lines.append(f"if turn % 5 == {c} {{ break }}")
                def leave(s, v, c=c):
                    if s.turn % 5 == c:
                        raise Leaves
                acts.append(leave)
        def run(s, v):
            for f in acts:
                f(s, v)
        return x, lines, run

    def loop(self, a, deep):
        r = self.r
        way = r.choice(["move {}"] * 3 + [f"each{self.k}(move {{}})", f"deeper{self.k}(move {{}})"])
        x, lines, body = self.body(a, deep, 0)
        def run(s):
            all = list(s.a[a])
            for v in all:
                self.turns += 1
                if self.turns > TURNS:
                    raise TooLong
                s.turn += 1
                try:
                    body(s, v)
                except Leaves:
                    break
        return [f"for {x} in {way.format(a)} {{", "    turn += 1", *("    " + l for l in lines), "}"], run

    def case(self):
        r, k = self.r, self.k
        s = type("State", (), {})()
        s.turn, s.kept, s.out, s.a = 0, [], [], {}
        where = r.choice(["a", "a", "h.l", "b[1]"])
        lines = {"a": ["var a = made%d(1)" % k], "h.l": [f'var h = Holds{k} {{ n: 5, l: made{k}(1), after: "what stands after it, {{turn}}" }}'], "b[1]": [f"var b = [made{k}(90), made{k}(1), made{k}(80)]"]}[where]
        if where == "b[1]" and not self.copies:
            where, lines = "a", ["var a = made%d(1)" % k]
        s.a[where] = self.made(1)
        for _ in range(r.randint(1, 3)):
            some, run = self.loop(where, 1)
            lines += some
            run(s)
            c = r.randrange(99)
            lines += [f"{where} = made{k}({c})"]
            s.a[where] = self.made(c)
            if r.random() < 0.5:
                y = self.name("last")
                lines += [f'for {y} in {where} {{ Out.println("{self.show(y)}") }}']
                s.out += [self.shown(v) for v in s.a[where]]
        if where == "h.l":
            lines.append('Out.println("{h.n} {h.after}")')
            s.out.append("5 what stands after it, 0")
        if where == "b[1]":
            y = self.name("last")
            lines += [f'for {y} in b[0] {{ Out.println("{self.show(y)}") }}', f'for {y} in b[2] {{ Out.println("{self.show(y)}") }}']
            s.out += [self.shown(v) for v in self.made(90) + self.made(80)]
        lines.append(f'for x in kept {{ Out.println("{self.show("x")}") }}')
        s.out += [self.shown(v) for v in s.kept]
        text = self.text()
        text.append(f"@noinline\nfn case{k}() needs Alloc, Out {{\n    var turn = 0i64\n    var kept: Vec<{self.of}> = []")
        text += ["    " + l for l in lines]
        text.append('    Out.println("{turn}")\n}')
        return "\n".join(text), "\n".join([*s.out, str(s.turn)]) + "\n"


def program(seed):
    r = random.Random(seed)
    texts, wants, stops = [], [], None
    for k in range(CASES * 5):
        if len(texts) >= CASES and stops:
            break
        try:
            text, want = (Moved if r.random() < 0.4 and len(texts) < CASES else Given)(r, k).case()
        except TooLong:
            continue
        if want is None:
            stops = k, text
        elif len(texts) < CASES:
            texts.append((k, text))
            wants.append(want)
    if stops:
        texts.append(stops)
    main = "".join(f"    case{k}()\n" for k, _ in texts)
    start = "    needs Out\n{\n    provide Alloc = Heap {}" if seed % 2 else "    needs Alloc, Out\n{"
    return "\n".join(t for _, t in texts) + f"\nfn main()\n{start}\n{main}}}\n", "".join(wants), 101 if stops else 0


def beyond(seed):
    r = random.Random(seed)
    while True:
        g = Given(r, 0)
        text, _ = g.case()
        if r.random() < 0.5:
            g.wish = "n", "g"
            lines, _ = g.statement(0, True)
            if not re.search(r"(aside|turned)0\(mut n,|\bg\.less\(", "\n".join(lines)):
                continue
            inner = ["if n < g.cells.len {", *("    " + x for x in lines), "    total += g.cell(n).n", "}"]
            where = "        total = total % 1000003"
            text = text.replace(where, "\n".join("        " + x for x in inner) + "\n" + where)
            return text + "\nfn main()\n    needs Out\n{\n    provide Alloc = Heap {}\n    case0()\n}\n"
        start = text.index("fn run0(")
        body = text[start:]
        calls = list(re.finditer(r"\b(pick0|either0|shrunk0_xs|shrunk0_ys|longer0_xs|longer0_ys|beside0_xs|beside0_ys|row|more|less)\(", body))
        if not calls:
            continue
        call = r.choice(calls)
        name = call[1]
        head = re.search(rf"fn {name}\(.*?(?=\s*(needs Alloc\s*)?\{{)", text)
        number = re.findall(r"(\w+): usize", head[0])[-1]
        asks = head[0].replace(f"fn {name}(", f"fn asks_{name}(") + f" requires {number} > 1000000 && {number} < 1000009"
        end, open = text.index("{", head.end()), 0
        while True:
            open += {"{": 1, "}": -1}.get(text[end], 0)
            if open == 0:
                break
            end += 1
        whole = asks + text[head.end():end + 1]
        body = body[:call.start(1)] + "asks_" + body[call.start(1):]
        return text[:head.start()] + whole + "\n    " + text[head.start():start] + body + "\nfn main()\n    needs Out\n{\n    provide Alloc = Heap {}\n    case0()\n}\n"


def judge(seed):
    for k in range(REFUSED):
        path = KEEP / f"{seed}_{k}.dream"
        path.write_text(beyond(seed * 100 + k))
        ran = subprocess.run([DREAM, "check", "--no-cache", str(path)], capture_output=True, text=True, errors="replace", timeout=300)
        if "error E0700" not in ran.stderr + ran.stdout or ran.returncode == 0:
            return seed, "failed: a demand that is not met is not refused" if ran.returncode == 0 else "failed: refused for another reason", (ran.stderr + ran.stdout)[:600]
        path.unlink()
    text, want, code = program(seed)
    path = KEEP / f"{seed}.dream"
    path.write_text(text)
    for mode in MODES:
        try:
            ran = subprocess.run([DREAM, "run", mode, "--no-cache", str(path)], capture_output=True, text=True, errors="replace", timeout=300)
        except subprocess.TimeoutExpired:
            return seed, f"failed: {mode} takes too long", ""
        if (ran.returncode, ran.stdout) != (code, want):
            errors = [x for x in ran.stderr.splitlines() if "error" in x or "panic" in x]
            return seed, "failed: rejected" if "error E" in ran.stderr else f"failed: {mode} differs", "\n".join(errors)[:600]
    path.unlink()
    return seed, "agreed", ""


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: given.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    KEEP.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        results = list(pool.map(judge, range(first, first + count)))
    for said, n in collections.Counter(x[1] for x in results).most_common():
        print(f"{n} times {said}")
    bad = [x for x in results if x[1].startswith("failed")]
    for seed, said, more in bad[:10]:
        print(f"{KEEP / f'{seed}.dream'}: {said}\n{more}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
