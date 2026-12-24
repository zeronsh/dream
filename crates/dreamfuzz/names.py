import collections
import concurrent.futures
import os
import pathlib
import random
import re
import sys

from facts import BATCH, KEEP, ask

TURNS = 40
INDICES = ["i", "j", "k", "m"]
FIELDS = {
    "World": {"cells": "Vec<Cell>", "one": "Cell", "maybe": "Option<Cell>", "grid": "Rows", "total": "i64", "turns": "Vec<i64>"},
    "Cell": {"n": "i64", "items": "Vec<i64>", "inner": "Pair", "four": "Four"},
    "Pair": {"a": "i64", "b": "i64"},
}
ELEMENT = {"Vec<Cell>": "Cell", "Vec<i64>": "i64", "Rows": "Four", "Four": "i64", "[i64]": "i64", "[Cell]": "Cell"}
SPELLED = {"Rows": "[[i64; 4]; 5]", "Four": "[i64; 4]"}
GIVEN = {
    "World": [("cell_of", ("cells", None), "Cell"), ("one_of", ("one",), "Cell")],
    "Cell": [("item_of", ("items", None), "i64"), ("pair_of", ("inner",), "Pair"), ("four_of", ("four",), "Four"), ("items_of", ("items",), "Vec<i64>")],
}
SLICED = {"Vec<Cell>": "[Cell]", "Vec<i64>": "[i64]", "[i64]": "[i64]", "[Cell]": "[Cell]", "Four": "[i64]"}

PRELUDE = """struct Pair { a: i64, b: i64 }
struct Cell { n: i64, items: Vec<i64>, inner: Pair, four: [i64; 4] }
struct World { cells: Vec<Cell>, one: Cell, maybe: Option<Cell>, grid: [[i64; 4]; 5], total: i64, turns: Vec<i64> }

fn cell(n: i64) -> Cell
    needs Alloc
{
    Cell { n, items: [n, n + 1, n + 2, n + 3, n + 4, n + 5], inner: Pair { a: n * 3, b: n * 5 }, four: [n, n * 2, n * 3, n * 4] }
}
fn world() -> World
    needs Alloc
{
    World {
        cells: [cell(1), cell(2), cell(3), cell(4), cell(5), cell(6)]
        one: cell(7)
        maybe: Some(cell(8))
        grid: [[1, 2, 3, 4], [5, 6, 7, 8], [9, 8, 7, 6], [5, 4, 3, 2], [1, 0, 1, 0]]
        total: 0
        turns: [1, 2, 3, 4, 5, 6]
    }
}
fn mixed(h: i64, n: i64) -> i64 { (h *% 31 +% n) % 1000003 }
fn weight(c: Cell) -> i64 {
    var h = mixed(mixed(mixed(1, c.n), c.inner.a), c.inner.b)
    for x in c.items { h = mixed(h, x) }
    for x in c.four { h = mixed(h, x) }
    h
}
fn whole(w: World) -> i64 {
    var h = w.total
    for c in w.cells { h = mixed(h, weight(c)) }
    h = mixed(h, weight(w.one))
    if w.maybe is Some(c) { h = mixed(h, weight(c)) }
    for row in w.grid { for x in row { h = mixed(h, x) } }
    for x in w.turns { h = mixed(h, x) }
    h
}
fn add(mut to: i64, n: i64) { to = mixed(to, n) }
fn trade(mut a: i64, mut b: i64) {
    a = mixed(a, b)
    b = mixed(b, a)
}
fn turn(mut c: Cell, n: i64) {
    c.n = mixed(c.n, n)
    c.inner.b += c.n
    for mut x in mut c.items { x = mixed(x, n) }
}
fn cell_of(mut w: World, i: usize) -> mut Cell { w.cells[i] }
fn one_of(mut w: World) -> mut Cell { w.one }
fn item_of(mut c: Cell, i: usize) -> mut i64 { c.items[i] }
fn pair_of(mut c: Cell) -> mut Pair { c.inner }
fn four_of(mut c: Cell) -> mut [i64; 4] { c.four }
fn items_of(mut c: Cell) -> mut Vec<i64> {
    c.n = mixed(c.n, 1)
    c.items
}
fn meet(mut c: Cell, mut d: Cell) {
    c.n = mixed(c.n, d.n)
    d.inner.a = mixed(d.inner.a, c.n)
}
"""


class Stopped(Exception):
    pass


class Broken(Exception):
    pass


def rest(n, by):
    return n % by if n >= 0 else -(-n % by)


def mixed(h, n):
    return rest((h * 31 + n + (1 << 63)) % (1 << 64) - (1 << 63), 1000003)


def checked(n):
    if not -(1 << 63) <= n < 1 << 63:
        raise Stopped
    return n


def cell(n):
    return {"n": n, "items": [n + k for k in range(6)], "inner": {"a": n * 3, "b": n * 5}, "four": [n * k for k in range(1, 5)]}


def world():
    return {
        "cells": [cell(k) for k in range(1, 7)], "one": cell(7), "maybe": [cell(8)],
        "grid": [[1, 2, 3, 4], [5, 6, 7, 8], [9, 8, 7, 6], [5, 4, 3, 2], [1, 0, 1, 0]], "total": 0, "turns": [1, 2, 3, 4, 5, 6],
    }


def weight(c):
    h = mixed(mixed(mixed(1, c["n"]), c["inner"]["a"]), c["inner"]["b"])
    for x in c["items"] + c["four"]:
        h = mixed(h, x)
    return h


def whole(w):
    h = w["total"]
    for c in w["cells"] + [w["one"]] + w["maybe"]:
        h = mixed(h, weight(c))
    for x in [x for row in w["grid"] for x in row] + w["turns"]:
        h = mixed(h, x)
    return h


class Name:
    def __init__(self, path, above, shared=False, begins=0, size=None):
        self.path, self.above, self.shared, self.begins, self.size, self.dead = path, above, shared, begins, size, False


def meets(a, b):
    return all(x == y for x, y in zip(a, b))


class Run:
    def __init__(self, given):
        self.state = {"w": world()}
        self.numbers = dict(given)
        self.names = {"w": Name(("w",), None)}
        self.fuel = 4000

    def above(self, name):
        found = []
        while name is not None:
            found.append(name)
            name = name.above
        return found

    def touch(self, by, now, changes):
        mine = self.above(by)
        for x in self.names.values():
            if x not in mine and x.above is not None and (changes or not x.shared) and overlap(x, now):
                x.dead = "changed" if changes else x.dead or "read"

    def index(self, i):
        kind, *rest = i
        if kind == "n":
            return rest[0]
        if kind == "v":
            return self.numbers[rest[0]]
        return self.numbers[rest[0]] + rest[1]

    def get(self, path):
        at = self.state
        for step in path:
            at = at[step]
        return at

    def put(self, path, value):
        self.get(path[:-1])[path[-1]] = value

    def slice_of(self, lo, hi, size):
        a = self.index(lo) if lo else 0
        b = self.index(hi) if hi else size
        if not 0 <= a <= b <= size:
            raise Stopped
        return a, b

    def place(self, p):
        kind = p[0]
        if kind == "root":
            name = self.names[p[1]]
            if name.dead:
                raise Broken(p[1])
            return name, name.path, name.begins, name.size
        if kind == "given":
            at = self.index(p[4]) if p[4] else None
            name, path, _, _ = self.touches(p[1], True)
            if p[2] == "items_of":
                self.put(path + ("n",), mixed(self.get(path + ("n",)), 1))
            path = path + tuple(at if step is None else step for step in p[3])
            if at is not None and at >= len(self.get(path[:-1])):
                raise Stopped
            return name, path, 0, None
        name, path, begins, size = self.place(p[1])
        if kind == "field":
            return name, path + (p[2],), 0, None
        holds = self.get(path)
        size = len(holds) if size is None else size
        if kind == "index":
            at = self.index(p[2])
            if not 0 <= at < size:
                raise Stopped
            return name, path + (begins + at,), 0, None
        lo, hi = self.slice_of(p[2], p[3], size)
        return name, path, begins + lo, hi - lo

    def touches(self, p, changes):
        name, path, begins, size = self.place(p)
        self.touch(name, Name(path, None, False, begins, size), changes)
        return name, path, begins, size

    def value(self, e):
        kind = e[0]
        if kind == "n":
            return e[1]
        if kind == "v":
            return self.numbers[e[1]]
        if kind == "read":
            _, path, _, _ = self.touches(e[1], False)
            return self.get(path)
        if kind == "len":
            _, path, _, size = self.place(e[1])
            for x in self.names.values():
                if x.above is not None and not x.shared and x not in self.above(self.names[root(e[1])]) and x.path == path:
                    x.dead = x.dead or "read"
            return len(self.get(path)) if size is None else size
        a, b = self.value(e[1]), self.value(e[2])
        return checked(a + b) if kind == "+" else mixed(a, b)

    def lend(self, p, shared=False):
        name, path, begins, size = self.touches(p, not shared)
        return Name(path, name, shared, begins, size)

    def block(self, stmts):
        known, numbers = set(self.names), set(self.numbers)
        try:
            for s in stmts:
                if not s.gone:
                    self.fuel -= 1
                    if self.fuel < 0:
                        raise Stopped
                    s.run(self)
        finally:
            for k in [k for k in self.names if k not in known]:
                del self.names[k]
            for k in [k for k in self.numbers if k not in numbers]:
                del self.numbers[k]


def overlap(a, b):
    if not meets(a.path, b.path):
        return False
    if len(a.path) == len(b.path) and a.size is not None and b.size is not None:
        return a.begins < b.begins + b.size and b.begins < a.begins + a.size
    for x, y in ((a, b), (b, a)):
        if x.size is not None and len(y.path) > len(x.path):
            return x.begins <= y.path[len(x.path)] < x.begins + x.size
    return True


def root(p):
    while p[0] != "root":
        p = p[1]
    return p[1]


def shown_index(i):
    return str(i[1]) if i[0] in "nv" else f"{i[1]} + {i[2]}"


def shown_place(p):
    if p[0] == "root":
        return p[1]
    if p[0] == "field":
        return f"{shown_place(p[1])}.{p[2]}"
    if p[0] == "given":
        return f"{p[2]}(mut {shown_place(p[1])}{', ' + shown_index(p[4]) if p[4] else ''})"
    if p[0] == "index":
        return f"{shown_place(p[1])}[{shown_index(p[2])}]"
    return f"{shown_place(p[1])}[{shown_index(p[2]) if p[2] else ''}..{shown_index(p[3]) if p[3] else ''}]"


def shown_value(e):
    if e[0] in "nv":
        return f"({e[1]})" if e[0] == "n" and e[1] < 0 else str(e[1]) + (" as i64" if e[0] == "v" else "")
    if e[0] == "read":
        return shown_place(e[1])
    if e[0] == "len":
        return shown_place(e[1]) + ".len as i64"
    if e[0] == "+":
        return f"{shown_value(e[1])} + {shown_value(e[2])}"
    return f"mixed({shown_value(e[1])}, {shown_value(e[2])})"


def words(node):
    if isinstance(node, tuple):
        if node and node[0] in ("root", "v", "+") and len(node) > 1 and isinstance(node[1], str):
            yield node[1]
        for x in node:
            yield from words(x)


class Stmt:
    def __init__(self, head, does, uses=(), binds=(), blocks=(), between=(), ends=("}",)):
        self.head, self.does, self.uses, self.binds, self.blocks, self.between = head, does, [w for u in uses for w in words(u)], list(binds), list(blocks), list(between)
        self.ends = ends
        self.gone, self.line = False, 0

    def run(self, run):
        self.does(run, *self.blocks)

    def settle(self, known):
        if self.gone or any(u not in known for u in self.uses):
            self.gone = True
            return known
        for b in self.blocks:
            inner = known | set(self.binds)
            for s in b:
                inner = s.settle(inner)
        return known if self.blocks else known | set(self.binds)

    def show(self, out, depth):
        if self.gone:
            return
        self.line, pad = len(out) + 1, "    " * depth
        if not self.blocks:
            out.append(pad + self.head)
            return
        for head, b in zip([self.head, *self.between], self.blocks):
            out.append(pad + head)
            for s in b:
                s.show(out, depth + 1)
        out += [pad + line for line in self.ends]

    def all(self):
        yield self
        for b in self.blocks:
            for s in b:
                yield from s.all()


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.scope = [("w", "World", True)]
        self.numbers = list(INDICES)
        self.next = 0
        self.depth = 0

    def fresh(self, stem):
        self.next += 1
        return f"{stem}{self.next}"

    def index(self, most):
        r = self.r
        if r.random() < 0.25:
            return ("n", r.randrange(min(most, 6)))
        return ("v", r.choice(self.numbers)) if r.random() < 0.85 else ("+", r.choice(self.numbers), 1)

    def grown(self, p, t, changes):
        r = self.r
        if changes and t in GIVEN and r.random() < 0.15:
            by, steps, of = r.choice(GIVEN[t])
            return ("given", p, by, steps, self.index(6) if None in steps else ()), of
        if t in FIELDS:
            f = r.choice([f for f in FIELDS[t] if f != "maybe"] if t == "World" else list(FIELDS[t]))
            if t == "World" and r.random() < 0.5:
                f = "cells"
            return ("field", p, f), FIELDS[t][f]
        if t in ELEMENT:
            if t in SLICED and r.random() < 0.12:
                lo, hi = (self.index(5), None) if r.random() < 0.5 else (None, self.index(5))
                return ("slice", p, lo, hi), SLICED[t]
            return ("index", p, self.index(4 if t in ("Four", "Rows") else 6)), ELEMENT[t]
        return None

    def place(self, want=None, changes=True):
        r = self.r
        for _ in range(200):
            known = [s for s in self.scope if s[2] or not changes]
            name, t, _ = r.choice(known[-4:] if r.random() < 0.6 else known)
            p = ("root", name)
            while True:
                if t == want or want is None and p[0] != "root" and r.random() < 0.45 and t != "World":
                    return p, t
                more = self.grown(p, t, changes)
                if more is None:
                    break
                p, t = more
        w = ("root", "w")
        plain = {"Cell": ("one", "Cell"), "Pair": ("one", "inner", "Pair"), "Four": ("one", "four", "Four"), "Vec<i64>": ("turns", "Vec<i64>"), "Vec<Cell>": ("cells", "Vec<Cell>")}
        *steps, t = plain.get(want, ("total", "i64"))
        for f in steps:
            w = ("field", w, f)
        return w, t

    def value(self, depth=2):
        r = self.r
        n = r.random()
        if depth and n < 0.35:
            return (r.choice(["+", "mix"]), self.value(depth - 1), self.value(depth - 1))
        if n < 0.75:
            return ("read", self.place("i64", False)[0])
        if n < 0.8:
            p, _ = self.place(r.choice(["Vec<i64>", "Vec<Cell>"]), False)
            return ("len", p)
        return ("n", r.randrange(-9, 10)) if n < 0.9 else ("v", r.choice(self.numbers))

    def inside(self, size, names=(), numbers=()):
        scope, known = len(self.scope), len(self.numbers)
        self.scope += names
        self.numbers += numbers
        self.depth += 1
        made = self.block(size)
        self.depth -= 1
        del self.scope[scope:]
        del self.numbers[known:]
        return made

    def block(self, size):
        return [s for _ in range(size) for s in self.stmt()]

    def name(self):
        r = self.r
        n = r.random()
        v = self.fresh("a")
        if n < 0.12:
            p, t = self.place(r.choice(["Vec<i64>", "Vec<Cell>", "Four"]), False)
            lo, hi = (self.index(5), None) if r.random() < 0.5 else (None, self.index(5))
            s = Stmt(f"let {v} = {shown_place(('slice', p, lo, hi))}", lambda run: run.names.__setitem__(v, run.lend(("slice", p, lo, hi), True)), [p, lo or (), hi or ()], [v])
            self.scope.append((v, SLICED[t], False))
            return s
        p, t = self.place()
        written = f": {SPELLED.get(t, t)}" if r.random() < 0.1 and not t.startswith("[") else ""
        self.scope.append((v, t, True))
        return Stmt(f"let {v}{written} = mut {shown_place(p)}", lambda run: run.names.__setitem__(v, run.lend(p)), [p], [v])

    def stmt(self):
        r = self.r
        n = r.random()
        if n < 0.3:
            return [self.name()]
        if n < 0.62 or self.depth > 3:
            return [self.simple()]
        return [self.nested()]

    def simple(self):
        r = self.r
        n = r.random()
        if n < 0.45:
            p, _ = self.place("i64")
            e = self.value()

            def does(run):
                v = run.value(e)
                _, path, _, _ = run.touches(p, True)
                run.put(path, v)
            return Stmt(f"{shown_place(p)} = {shown_value(e)}", does, [p, e])
        if n < 0.55:
            p, _ = self.place("i64")
            e = self.value(1)

            def does(run):
                v = run.value(e)
                _, path, _, _ = run.touches(p, True)
                run.put(path, mixed(run.get(path), v))
            return Stmt(f"add(mut {shown_place(p)}, {shown_value(e)})", does, [p, e])
        if n < 0.68:
            t = r.choice(["i64", "i64", "Cell"])
            p, q = self.place(t)[0], self.place(t)[0]

            def does(run):
                first = run.lend(p)
                run.names["first"] = first
                second = run.lend(q)
                del run.names["first"]
                if first.dead:
                    raise Broken("first")
                if t == "i64":
                    run.put(first.path, mixed(run.get(first.path), run.get(second.path)))
                    run.put(second.path, mixed(run.get(second.path), run.get(first.path)))
                else:
                    c, d = run.get(first.path), run.get(second.path)
                    c["n"] = mixed(c["n"], d["n"])
                    d["inner"]["a"] = mixed(d["inner"]["a"], c["n"])
            return Stmt(f"{'trade' if t == 'i64' else 'meet'}(mut {shown_place(p)}, mut {shown_place(q)})", does, [p, q])
        if n < 0.76:
            p, _ = self.place("Cell")
            e = self.value(0)

            def does(run):
                v = run.value(e)
                _, path, _, _ = run.touches(p, True)
                c = run.get(path)
                c["n"] = mixed(c["n"], v)
                c["inner"]["b"] = checked(c["inner"]["b"] + c["n"])
                c["items"] = [mixed(x, v) for x in c["items"]]
            return Stmt(f"turn(mut {shown_place(p)}, {shown_value(e)})", does, [p, e])
        if n < 0.88:
            t = r.choice(["Vec<i64>", "Vec<i64>", "Vec<Cell>"])
            p, _ = self.place(t)
            e = self.value(0)

            def does(run):
                v = run.value(e)
                _, path, _, _ = run.touches(p, True)
                if t == "Vec<Cell>":
                    checked(v * 5)
                run.get(path).append(v if t == "Vec<i64>" else cell(rest(v, 1000)))
            shown = shown_value(e)
            return Stmt(f"{shown_place(p)}.push({shown if t == 'Vec<i64>' else f'cell(({shown}) % 1000)'})", does, [p, e])
        p, t = self.place(r.choice(["Cell", "Pair", "Vec<i64>"]))
        e = self.value(0)

        def does(run):
            v = run.value(e)
            v = rest(v, 1000)
            _, path, _, _ = run.touches(p, True)
            run.put(path, cell(v) if t == "Cell" else {"a": v, "b": 1} if t == "Pair" else [v] * 6)
        small = f"({shown_value(e)}) % 1000"
        new = f"cell({small})" if t == "Cell" else f"Pair {{ a: {small}, b: 1 }}" if t == "Pair" else f"[{small}; 6]"
        return Stmt(f"{shown_place(p)} = {new}", does, [p, e])

    def nested(self):
        r = self.r
        n = r.random()
        size = r.randrange(1, 5)
        if n < 0.3:
            a, b = r.sample(self.numbers, 2)
            op, holds = r.choice([("!=", lambda x, y: x != y), ("<", lambda x, y: x < y), ("==", lambda x, y: x == y), ("<=", lambda x, y: x <= y)])
            yes, no = self.inside(size), self.inside(size)
            return Stmt(f"if {a} {op} {b} {{", lambda run, yes, no: run.block(yes if holds(run.numbers[a], run.numbers[b]) else no), [("v", a), ("v", b)], [], [yes, no], ["} else {"])
        if n < 0.5:
            v = self.fresh("t")
            lo = r.choice([("n", 0), ("+", r.choice(self.numbers), 1), ("v", r.choice(self.numbers))])
            hi = r.choice([("n", 5), ("n", 3), ("v", r.choice(self.numbers))])

            def does(run, body):
                for k in range(run.index(lo), run.index(hi)):
                    run.numbers[v] = k
                    run.block(body)
                run.numbers.pop(v, None)
            return Stmt(f"for {v} in {shown_index(lo)}..{shown_index(hi)} {{", does, [lo, hi], [v], [self.inside(size, (), [v])])
        if n < 0.68:
            v = self.fresh("x")
            t = r.choice(["Vec<i64>", "Four", "Vec<Cell>"])
            p, t = self.place(t)

            def does(run, body):
                run.names[v + "'"] = held = run.lend(p)
                for k in range(held.size if held.size is not None else len(run.get(held.path))):
                    if held.dead:
                        raise Broken(v)
                    run.names[v] = Name(held.path + (held.begins + k,), held)
                    run.block(body)
                run.names.pop(v, None)
                del run.names[v + "'"]
            return Stmt(f"for mut {v} in mut {shown_place(p)} {{", does, [p], [v], [self.inside(size, [(v, ELEMENT[t], True)])])
        if n < 0.82:
            v = self.fresh("o")
            p = ("field", ("root", "w"), "maybe")
            inner = self.inside(size, [(v, "Cell", True)])
            other = self.inside(size)
            if r.random() < 0.3:
                inner.append(Stmt("w.maybe = None", lambda run: (run.touches(p, True), run.put(("w", "maybe"), [])), [p]))

            def does(run, yes, no):
                name = run.lend(p)
                if not run.get(name.path):
                    return run.block(no)
                run.names[v] = Name(name.path + (0,), name.above)
                run.block(yes)
                run.names.pop(v, None)
            return Stmt(f"if w.maybe is Some(mut {v}) {{", does, [p], [v], [inner, other], ["} else {"])
        if n < 0.92:
            a, b = self.fresh("p"), self.fresh("p")
            p, _ = self.place("Pair")
            inner = self.inside(size, [(a, "i64", True), (b, "i64", True)])

            def does(run, body):
                name = run.lend(p)
                run.names[a], run.names[b] = (Name(name.path + (f,), name.above) for f in "ab")
                run.block(body)
                del run.names[a], run.names[b]
            return Stmt(f"match mut {shown_place(p)} {{ Pair {{ a: {a}, b: {b} }} => {{", does, [p], [a, b], [inner], [], ["} }"])
        p, _ = self.place("i64")
        e = self.value(1)
        f = self.fresh("f")
        inner = self.inside(size)

        def one(run):
            v = run.value(("mix", ("read", p), e))
            _, path, _, _ = run.touches(p, True)
            run.put(path, v)

        def does(run, body):
            held = [run.names[w] for w in words((p, e)) if w in run.names]
            held = [x for x in held if not x.dead]
            run.block(body)
            for x in held:
                x.dead = x.dead != "read" and x.dead
            one(run)
        changed = shown_place(p)
        return Stmt(f"{{ let {f} = || {{ {changed} = mixed({changed}, {shown_value(e)}) }}", does, [p, e], [], [inner], [], [f"    {f}()", "}"])

    def program(self):
        body = self.block(self.r.randrange(6, 16))
        rows = [tuple(self.r.randrange(4) for _ in INDICES) for _ in range(3)]
        rows += [tuple(self.r.randrange(5) for _ in INDICES) for _ in range(30)]
        return body, rows


def shown(body, rows):
    known = {"w", *INDICES}
    for s in body:
        known = s.settle(known)
    out = PRELUDE.splitlines()
    out += [f"fn changes(mut w: World, {', '.join(f'{i}: usize' for i in INDICES)})", "    needs Alloc", "{"]
    for s in body:
        s.show(out, 1)
    out += ["}", "fn main()", "    needs Alloc, Out", "{"]
    for row in rows[:3]:
        out += ["    {", "        var w = world()", f"        changes(mut w, {', '.join(map(str, row))})", '        Out.println("{whole(w)}")', "    }"]
    return "\n".join(out + ["}", ""])


def played(body, rows):
    out = []
    for n, row in enumerate(rows):
        run = Run(zip(INDICES, row))
        try:
            run.block(body)
        except Stopped:
            if n < 3:
                return "stops", row
            continue
        except Broken as name:
            return "broken", f"{name} with {dict(zip(INDICES, row))}"
        if n < 3:
            out.append(str(whole(run.state["w"])))
    return "fine", "\n".join(out) + "\n"


def repaired(r, body, said):
    lines = {int(n) for n in re.findall(r"--> [^\n]*?:(\d+):\d+", said)}
    labels = {int(n) for n in re.findall(r"^ *(\d+) \|", said, re.M)}
    every = [s for b in body for s in b.all() if not s.gone]
    last = lambda n: [s for s in every if s.line <= n]
    if r.random() < 0.3:
        lines |= labels
    found = [last(n)[-1] for n in sorted(lines) if last(n)]
    if not found:
        return False
    for s in found if len(found) < 4 else r.sample(found, len(found) // 2):
        s.gone = True
    return True


def judge(seeds):
    made, open_, done, refused = {}, [], {}, collections.Counter()
    for seed in seeds:
        g = Gen(seed)
        path = str(KEEP / f"{seed}.dream")
        made[path] = (g.r, *g.program())
        open_.append(path)
    kept = collections.Counter()
    for _ in range(TURNS):
        for path in open_:
            _, body, rows = made[path]
            pathlib.Path(path).write_text(shown(body, rows))
            how, what = played(body, rows)
            pathlib.Path(path).with_suffix(".output").unlink(missing_ok=True)
            if how == "fine":
                pathlib.Path(path).with_suffix(".output").write_text(what)
        said, again = ask(open_), []
        for path in open_:
            r, body, rows = made[path]
            refused.update(re.findall(r"error\[(E\d+)\]", said[path]))
            how, what = played(body, rows)
            if said[path].startswith("rejected"):
                if repaired(r, body, said[path]):
                    again.append(path)
                else:
                    done[path] = said[path]
            elif how == "broken":
                done[path] = f"accepted though broken: {what}"
            elif how == "stops" and said[path].startswith("agreed"):
                done[path] = "agreed, it stops"
            else:
                done[path] = said[path]
                kept[len([s for b in body for s in b.all() if not s.gone])] += 1
        open_ = again
        if not open_:
            break
    done.update({path: "rejected, too often" for path in open_})
    for path, said in done.items():
        if said.startswith(("agreed", "rejected")):
            os.remove(path)
            pathlib.Path(path).with_suffix(".output").unlink(missing_ok=True)
    return list(done.items()), refused, kept


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: names.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    batches = [range(at, min(at + BATCH, first + count)) for at in range(first, first + count, BATCH)]
    results, refused, kept = [], collections.Counter(), collections.Counter()
    with concurrent.futures.ProcessPoolExecutor(jobs) as pool:
        for said, codes, sizes in pool.map(judge, batches):
            results += said
            refused += codes
            kept += sizes
    agreed = sum(said.startswith("agreed") for _, said in results)
    rejected = [x for x in results if x[1].startswith("rejected")]
    bad = [x for x in results if not x[1].startswith(("agreed", "rejected"))]
    mean = sum(k * n for k, n in kept.items()) / max(1, sum(kept.values()))
    print(f"{count} programs: {agreed} agreed, {len(rejected)} rejected, {len(bad)} failed; {mean:.1f} statements are left; refused on the way: {dict(refused.most_common(12))}")
    for said, n in collections.Counter(re.sub(r"\d+", "#", " ".join(said.split())[:300]) for _, said in rejected).most_common(12):
        print(f"{n} times {said}")
    for path, said in bad[:12]:
        print(f"{path}: {' '.join(said.split())[:500]}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
