import concurrent.futures
import os
import pathlib
import random
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
JUDGE = os.environ.get("DREAMFUZZ") or str(ROOT / "target/fastrel/dreamfuzz")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-buffers-"))
NAMES = {"V": "Vec<i64>", "S": "String", "N": "Vec<Vec<i64>>", "P": "Pair", "I": "i64", "L": "[i64]"}
STEPS = 30000
LONGEST = 400
HEAD = """use std.vec.vec_repeat

struct Pair {
    left: Vec<i64>
    right: Vec<i64>
    size: i64
}

@noinline
fn total(xs: [i64]) -> i64 {
    var h = 7i64
    for x in xs { h = h *% 31 +% x }
    h
}

@noinline
fn spelled(text: str) -> i64 {
    var h = 3i64
    for b in text.bytes() { h = h *% 33 +% (b as i64) }
    h
}

fn copied(move xs: Vec<i64>) -> Vec<i64> { xs }

fn swapped(move pairs: Vec<(i64, i64)>) -> Vec<(i64, i64)>
    needs Alloc
{
    pairs.into_iter().map(|(a, b)| (b, a)).collect()
}

fn whole(rows: [Vec<i64>]) -> i64 {
    var h = 5i64
    for r in rows { h = h *% 37 +% total(r) }
    h
}

"""


class TooLong(Exception):
    pass


class Leave(Exception):
    def __init__(self, kind, value=None):
        self.kind, self.value = kind, value


class Place:
    def __init__(self, v):
        self.v = v


def wrap(v):
    v &= (1 << 64) - 1
    return v - (1 << 64) if v >> 63 else v


def total(xs):
    h = 7
    for x in xs:
        h = wrap(h * 31 + x)
    return h


def spelled(text):
    h = 3
    for b in text.encode():
        h = wrap(h * 33 + b)
    return h


def whole(rows):
    h = 5
    for r in rows:
        h = wrap(h * 37 + total(r))
    return h


def copied(v):
    if isinstance(v, list):
        return [copied(x) for x in v]
    if isinstance(v, dict):
        return {k: Place(copied(p.v)) for k, p in v.items()}
    return v


class Var:
    def __init__(self, name, kind, changes, owned):
        self.name, self.kind, self.changes, self.owned, self.base, self.grows = name, kind, changes, owned, None, True


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.count = 0
        self.steps = 0
        self.functions = []

    def fresh(self, name):
        self.count += 1
        return f"{name}{self.count}"

    def tick(self, n=1):
        self.steps += n
        if self.steps > STEPS:
            raise TooLong()

    def vars(self, kinds, changes=False, owned=False):
        return [v for v in self.scope if v.kind in kinds and (v.changes or not changes) and (v.owned or not owned) and v.name not in self.busy]

    def place(self, v):
        if v.base is None:
            return lambda e: e[v.name]
        base, field = v.base
        return lambda e: e[base].v[field]

    def lists(self, changes=False, grows=False):
        found = [v for v in self.vars("V" if grows else "VL", changes) if v.grows or not grows]
        for p in self.vars("P", changes):
            for field in ("left", "right"):
                v = Var(f"{p.name}.{field}", "V", p.changes, False)
                v.base = (p.name, field)
                if v.name not in self.busy:
                    found.append(v)
        return found

    def number(self, depth=2):
        r = self.r
        pick = r.random()
        if depth == 0 or pick < 0.2:
            n = r.choice([0, 1, 2, 3, 5, 8, 11, r.randrange(-90, 90)])
            return (f"{n}i64" if n >= 0 else f"(0i64 -% {-n})"), lambda e: n
        if pick < 0.5 and self.vars("I"):
            v = r.choice(self.vars("I"))
            return v.name, lambda e: e[v.name].v
        lists, rows, texts = self.lists(), self.vars("N"), self.vars("S")
        if pick < 0.6 and lists:
            v = r.choice(lists)
            at = self.place(v)
            return f"(if {v.name}.len > 0 {{ {v.name}[{v.name}.len - 1] }} else {{ 4 }})", lambda e: at(e).v[-1] if at(e).v else 4
        if pick < 0.68 and lists:
            v = r.choice(lists)
            at = self.place(v)
            return f"({v.name}.len as i64)", lambda e: len(at(e).v)
        if pick < 0.76 and lists:
            v = r.choice(lists)
            at = self.place(v)

            def run(e):
                self.tick(len(at(e).v))
                return total(at(e).v)
            return f"total({v.name})", run
        if pick < 0.8 and texts:
            v = r.choice(texts)
            return f"spelled({v.name})", lambda e: spelled(e[v.name].v)
        if pick < 0.84 and rows:
            v = r.choice(rows)

            def run(e):
                self.tick(sum(map(len, e[v.name].v)))
                return whole(e[v.name].v)
            return f"whole({v.name})", run
        a, x = self.number(depth - 1)
        b, y = self.number(depth - 1)
        op, f = r.choice([("+%", lambda p, q: p + q), ("-%", lambda p, q: p - q), ("*%", lambda p, q: p * q), ("^", lambda p, q: p ^ q)])
        return f"({a} {op} {b})", lambda e: wrap(f(x(e), y(e)))

    def index(self, v):
        t, k = self.number(1)
        return f"((({t}) as u64) % ({v.name}.len as u64)) as usize", lambda e, n: (k(e) & ((1 << 64) - 1)) % n

    def chain(self, depth):
        r, owned = self.r, self.vars("V", owned=True)
        if owned and not self.held and depth == 2 and r.random() < 0.6:
            v = r.choice(owned)
            self.scope.remove(v)
            text, start = f"(move {v.name}).into_iter()", lambda e: list(e[v.name].v)
        else:
            t, k = self.made("V", 0)
            text, start = f"copied({t}).into_iter()", k
        if r.random() < 0.3:
            b = self.number(1)
            pairs = [f"{text}.enumerate().map(|(i, x)| (x, i as i64)).collect()", "swapped(PAIRS)", "PAIRS.into_iter().map(|(i, x)| x *% i +% KEY)"]
            text = pairs[2].replace("PAIRS", pairs[1].replace("PAIRS", pairs[0])).replace("KEY", b[0])
            return text + ".collect()", lambda e: self.finished([wrap(x * i + b[1](e)) for i, x in enumerate(start(e))])
        steps = []
        for _ in range(r.randrange(1, 4)):
            n, (t, k) = r.choice([0, 1, 2, 3, 8, 20]), self.number(1)
            text_of, step = r.choice([
                (f".map(|x| x *% 3 +% {t})", lambda xs, k: [wrap(x * 3 + k) for x in xs]),
                (f".map(|x| (x & 65535) * 5 + 1)", lambda xs, k: [(x & 65535) * 5 + 1 for x in xs]),
                (f".filter(|x| (x ^ {t}) & 3 != 0)", lambda xs, k: [x for x in xs if (x ^ k) & 3 != 0]),
                (f".filter_map(|x| if x & 1 == 0 {{ Some(x ^ {t}) }} else {{ None }})", lambda xs, k: [x ^ k for x in xs if x & 1 == 0]),
                (f".take({n})", lambda xs, k, n=n: xs[:n]),
                (f".skip({n})", lambda xs, k, n=n: xs[n:]),
                (f".step_by({n + 1})", lambda xs, k, n=n: xs[:: n + 1]),
                (f".take_while(|x| x & 7 != 5)", lambda xs, k: xs[: next((i for i, x in enumerate(xs) if x & 7 == 5), len(xs))]),
                (f".chain((0..{n}i64).iter())", lambda xs, k, n=n: xs + list(range(n))),
                (f".flat_map(|x| (0..x & 3).iter())", lambda xs, k: [i for x in xs for i in range(x & 3)]),
                (f".zip((5..{n + 40}i64).iter()).map(|(x, y)| x -% y)", lambda xs, k, n=n: [wrap(x - y) for x, y in zip(xs, range(5, n + 40))]),
            ])
            text += text_of
            steps.append((step, k))

        def run(e):
            xs = start(e)
            self.tick(len(xs))
            for step, k in steps:
                xs = step(xs, k(e))
            return self.finished(xs)
        return text + ".collect()", run

    def finished(self, xs):
        self.tick(len(xs))
        return xs

    def made(self, kind, depth=2):
        r = self.r
        if kind == "V" and depth and r.random() < 0.25:
            return self.chain(depth)
        if kind == "V":
            old = self.lists()
            pick = r.random()
            if pick < 0.3 and old:
                v = r.choice(old)
                at = self.place(v)
                return f"{v.name}.{'to_vec' if v.kind == 'L' else 'clone'}()", lambda e: list(at(e).v)
            if pick < 0.42 and old:
                v = r.choice(old)
                at = self.place(v)
                k, x = self.number(1)
                return f"{v.name}.iter().map(|x| x +% {k}).collect()", lambda e: [wrap(y + x(e)) for y in at(e).v] if at(e).v else []
            if pick < 0.55 and self.vars("V", owned=True) and not self.held and depth == 2:
                v = r.choice(self.vars("V", owned=True))
                self.scope.remove(v)
                return f"move {v.name}", lambda e: e[v.name].v
            call = self.call("V") if pick < 0.75 and depth else None
            if call:
                return call
            if pick < 0.88:
                n = r.choice([1, 2, 3, 7, 16, 40])
                k, x = self.number(1)
                return f"vec_repeat({k}, {n})", lambda e: [x(e)] * n
            parts = [self.number(1) for _ in range(r.randrange(1, 6))]
            return f"[{', '.join(p[0] for p in parts)}].to_vec()", lambda e: [p[1](e) for p in parts]
        if kind == "S":
            call = self.call("S") if r.random() < 0.3 and depth else None
            if call:
                return call
            text, run = self.text()
            return text + ".to_string()", run
        if kind == "N":
            call = self.call("N") if r.random() < 0.3 and depth else None
            if call:
                return call
            parts = [self.made("V", 0) for _ in range(r.randrange(1, 4))]
            return f"[{', '.join(p[0] for p in parts)}]", lambda e: [p[1](e) for p in parts]
        a, x = self.made("V", 0)
        b, y = self.made("V", 0)
        n, z = self.number(1)
        return f"Pair {{ left: {a}, right: {b}, size: {n} }}", lambda e: {"left": Place(x(e)), "right": Place(y(e)), "size": Place(z(e))}

    def text(self):
        parts = []
        for _ in range(self.r.randrange(1, 4)):
            if self.vars("S") and self.r.random() < 0.3:
                v = self.r.choice(self.vars("S"))
                parts.append((f"{{{v.name}}}", lambda e, v=v: e[v.name].v))
            elif self.r.random() < 0.4:
                w = self.r.choice(["ab", "-", "xyz ", "q"])
                parts.append((w, lambda e, w=w: w))
            else:
                t, k = self.number(1)
                parts.append((f"{{{t}}}", lambda e, k=k: str(k(e))))
        return '"' + "".join(p[0] for p in parts) + '"', lambda e: "".join(p[1](e) for p in parts)

    def call(self, wanted, only=None):
        fits = [only] if only else [f for f in self.functions if f[2] == wanted]
        if not fits:
            return None
        name, params, _, body = self.r.choice(fits)
        args, busy = [], set(self.busy)
        try:
            for mode, kind in params:
                arg = self.argument(mode, kind)
                if arg is None:
                    return None
                args.append(arg)
        finally:
            self.busy = busy

        def run(e):
            self.tick(5)
            return body([a[1](e) for a in args])
        return f"{name}({', '.join(a[0] for a in args)})", run

    def argument(self, mode, kind):
        r = self.r
        if kind == "I":
            t, k = self.number(1)
            return t, lambda e: Place(k(e))
        if mode == "mut":
            found = self.lists(True) if kind in "VL" else self.vars(kind, True)
            found = [v for v in found if not any(b == v.name or b.startswith(v.name + ".") or v.name.startswith(b + ".") for b in self.busy)]
            if kind == "V":
                found = [v for v in found if v.kind == "V" and v.grows]
            if not found or self.held:
                return None
            v = r.choice(found)
            self.busy.add(v.name)
            return f"mut {v.name}", self.place(v)
        if mode == "move" or r.random() < 0.3 and kind != "L":
            t, k = self.made(kind, r.random() < 0.2)
            return t, lambda e: Place(k(e))
        found = self.lists() if kind in "VL" else self.vars(kind)
        found = [v for v in found if (kind != "V" or v.kind == "V") and not any(b.startswith(v.name + ".") for b in self.busy)]
        if not found:
            return None
        v = r.choice(found)
        self.busy.add(v.name) if v.changes else None
        at = self.place(v)
        if kind == "L" and r.random() < 0.3:
            half = r.choice([(f"{v.name}[..{v.name}.len / 2]", lambda x: x[: len(x) // 2]), (f"{v.name}[{v.name}.len / 2..]", lambda x: x[len(x) // 2 :])])
            return half[0], lambda e: Place(half[1](at(e).v))
        return v.name, at

    def block(self, depth, room):
        scope, out = list(self.scope), []
        for _ in range(self.r.randrange(1, room)):
            out.append(self.statement(depth))
        self.scope = [v for v in scope if v in self.scope]
        text = "\n".join(x[0] for x in out)

        def run(e):
            late = []
            try:
                for _, f in out:
                    self.tick()
                    f(e, late)
            except TooLong:
                late = []
                raise
            finally:
                for f in reversed(late):
                    f(e)
        return text, run

    def statement(self, depth):
        r = self.r
        while True:
            made = self.attempt(depth, r.random())
            if made:
                return made

    def attempt(self, depth, pick):
        r = self.r
        if pick < 0.2:
            kind = r.choice("VVVVSNP")
            t, k = self.made(kind)
            v = Var(self.fresh("v"), kind, r.random() < 0.7, not self.looping)
            v.depth = depth
            self.scope.append(v)

            def run(e, late):
                e[v.name] = Place(k(e))
            return f"{'var' if v.changes else 'let'} {v.name}: {NAMES[kind]} = {t}", run
        if pick < 0.25:
            t, k = self.text()
            v = Var(self.fresh("t"), "S", False, False)
            v.kind = "T"
            u = self.fresh("u")
            self.scope.append(Var(u, "I", False, False))

            def run(e, late):
                e[u] = Place(spelled(k(e)))
            return f"let {v.name} = {t}\nlet {u} = spelled({v.name})", run
        if pick < 0.42:
            found = self.lists(True)
            if not found:
                return None
            v = r.choice(found)
            at = self.place(v)
            i, x = self.index(v)
            t, k = self.number()

            def run(e, late):
                if at(e).v:
                    n = x(e, len(at(e).v))
                    at(e).v[n] = wrap(at(e).v[n] + k(e))
            return f"if {v.name}.len > 0 {{\nlet at = {i}\n{v.name}[at] = {v.name}[at] +% {t}\n}}", run
        if pick < 0.58:
            return self.change()
        if pick < 0.64:
            found = self.vars("S", True)
            if not found:
                return None
            v = r.choice(found)
            self.busy.add(v.name)
            t, k = self.text()
            self.busy.discard(v.name)

            def run(e, late):
                if len(e[v.name].v) < LONGEST:
                    e[v.name].v += k(e)
            return f"if {v.name}.len < {LONGEST} {{ {v.name}.push_str({t}) }}", run
        if pick < 0.72:
            call = self.call(None)
            return call and (call[0], lambda e, late: call[1](e))
        if pick < 0.78:
            t, k = self.number()

            def run(e, late):
                e["h"].v = wrap(e["h"].v * 31 + k(e))
            return f"h = h *% 31 +% {t}", run
        if pick < 0.81:
            found = self.lists(True)
            if not found:
                return None
            v = r.choice(found)
            other = self.vars("VL")
            other = [o for o in other if o.name != v.name]
            if not other:
                return None
            o = r.choice(other)
            at, src = self.place(v), self.place(o)

            def run(e, late):
                a, b = at(e).v, src(e).v
                self.tick(len(b))
                for i in range(min(len(a), len(b))):
                    a[i] = wrap(a[i] * 3 + b[0] + b[i])
            return f"for i in 0..min({v.name}.len, {o.name}.len) {{\n{v.name}[i] = {v.name}[i] *% 3 +% {o.name}[0] +% {o.name}[i]\n}}", run
        if pick < 0.84 and not self.held and depth == 0:
            t, k = self.number(1)
            self.held = True

            def last(e):
                e["h"].v = wrap(e["h"].v * 17 + k(e))
            return f"defer {{ h = h *% 17 +% {t} }}", lambda e, late: late.append(last)
        if pick < 0.86 and self.looping and depth > 0:
            t, k = self.number(1)
            word = r.choice(["continue", "break"])

            def run(e, late):
                if k(e) & 7 == 3:
                    raise Leave(word)
            return f"if {t} & 7 == 3 {{ {word} }}", run
        if pick < 0.88 and self.result is None:
            t, k = self.number(1)

            def run(e, late):
                if k(e) & 15 == 5:
                    raise Leave("return")
            return f"if {t} & 15 == 5 {{ return }}", run
        if depth >= 3 or pick < 0.88:
            return None
        if pick < 0.92:
            t, body = self.block(depth + 1, 5)
            return f"{{\n{t}\n}}", lambda e, late: body(e)
        if pick < 0.95:
            c, k = self.number(1)
            before = list(self.scope)
            a, x = self.block(depth + 1, 4)
            left, self.scope = self.scope, list(before)
            b, y = self.block(depth + 1, 4)
            self.scope = [v for v in left if v in self.scope]
            return f"if {c} & 1 == 0 {{\n{a}\n}} else {{\n{b}\n}}", lambda e, late: x(e) if k(e) & 1 == 0 else y(e)
        return self.loop(depth)

    def loop(self, depth):
        owned, looping = [(v, v.owned) for v in self.scope], self.looping
        for v in self.scope:
            v.owned = False
        self.looping = True
        n, i = self.r.choice([1, 2, 3, 6]), self.fresh("i")
        self.scope.append(Var(i, "I", False, False))
        t, body = self.block(depth + 1, 6)
        self.scope = [v for v in self.scope if v.name != i]
        self.looping = looping
        for v, was in owned:
            v.owned = was

        def run(e, late):
            for k in range(n):
                e[i] = Place(k)
                try:
                    body(e)
                except Leave as l:
                    if l.kind == "break":
                        break
                    if l.kind != "continue":
                        raise
        return f"for {i} in 0..{n}i64 {{\n{t}\n}}", run

    def change(self):
        r = self.r
        rows = self.vars("N", True)
        if rows and r.random() < 0.4:
            v = r.choice(rows)
            if r.random() < 0.5:
                self.busy.add(v.name)
                t, k = self.made("V", 1)
                self.busy.discard(v.name)

                def run(e, late):
                    if len(e[v.name].v) < 12:
                        e[v.name].v.append(k(e))
                return f"if {v.name}.len < 12 {{ {v.name}.push({t}) }}", run
            t, k = self.number(1)

            def run(e, late):
                for row in e[v.name].v:
                    if len(row) < LONGEST:
                        row.append(k(e))
            return f"for i in 0..{v.name}.len {{\nif {v.name}[i].len < {LONGEST} {{\nlet x = {t}\n{v.name}[i].push(x)\n}}\n}}", run
        found = self.lists(True, True)
        if not found:
            return None
        v = r.choice(found)
        at = self.place(v)
        pick = r.randrange(9)
        if pick == 0 and v.base is None and not self.held:
            self.busy.add(v.name)
            t, k = self.made("V", 1)
            self.busy.discard(v.name)

            def run(e, late):
                at(e).v = k(e)
            return f"{v.name} = {t}", run
        if pick == 1:
            n = r.choice([0, 1, 3, 9])

            def run(e, late):
                del at(e).v[n:]
            return f"{v.name}.truncate({n})", run
        if pick == 2:
            def run(e, late):
                at(e).v.reverse()
            return f"{v.name}.reverse()", run
        if pick == 3:
            other = [o for o in self.vars("VL") if o.name != v.name]
            if other:
                o = r.choice(other)
                src = self.place(o)

                def run(e, late):
                    if len(at(e).v) + len(src(e).v) < LONGEST:
                        at(e).v.extend(src(e).v)
                return f"if {v.name}.len + {o.name}.len < {LONGEST} {{ {v.name}.extend({o.name}) }}", run
        if pick >= 7:
            other = [o for o in self.vars("VL") if o.name != v.name]
            if other:
                o = r.choice(other)
                src = self.place(o)
                t, k = self.number(1)
                checked, half = r.random() < 0.5, r.random() < 0.3
                value = f"(x & 1023) * 7 + 1" if checked else f"x *% {t} +% 1"

                def run(e, late):
                    xs = src(e).v
                    self.tick(len(xs))
                    if len(at(e).v) + len(xs) < LONGEST:
                        for x in list(xs):
                            if not half or x & 1 == 0:
                                at(e).v.append((x & 1023) * 7 + 1 if checked else wrap(x * k(e) + 1))
                body = f"if x & 1 == 0 {{ {v.name}.push({value}) }}" if half else f"{v.name}.push({value})"
                busy = v.name in t and not checked
                return None if busy else (f"if {v.name}.len + {o.name}.len < {LONGEST} {{\nfor x in {o.name} {{ {body} }}\n}}", run)
        if pick == 4:
            n = r.choice([1, 30, 90])
            t, k = self.number(1)

            def run(e, late):
                xs, x = at(e).v, k(e)
                xs[:] = (xs + [x] * n)[:n]
            return f"let {self.fresh('x')} = {t}\n{v.name}.resize({n}, x{self.count})", run
        t, k = self.number(1)
        n = r.choice([1, 2, 9, 40])

        def run(e, late):
            self.tick(n)
            for _ in range(n):
                if len(at(e).v) < LONGEST:
                    at(e).v.append(k(e))
        return f"for _ in 0..{n} {{\nif {v.name}.len < {LONGEST} {{\nlet x = {t}\n{v.name}.push(x)\n}}\n}}", run

    def function(self, params, result, name):
        self.scope, self.busy, self.held, self.looping, self.result = [], set(), False, False, result
        names = []
        for mode, kind in params:
            v = Var(self.fresh("p"), kind, mode == "mut", mode == "move")
            v.grows = self.r.random() < 0.5
            names.append(v.name)
            self.scope.append(v)
        text, body = self.block_open(result, name)
        head = ", ".join(f"{m + ' ' if m != 'read' else ''}{n}: {NAMES[k]}" for (m, k), n in zip(params, names))
        shape = f"{'@noinline' + chr(10) if self.r.random() < 0.7 else ''}fn {name}({head}){f' -> {NAMES[result]}' if result else ''}\nneeds Alloc, Out\n{{\n{text}\n}}\n"

        def run(args):
            e = {n: a for n, a in zip(names, args)}
            return body(e)
        return shape, run

    def block_open(self, result, name):
        self.scope.append(Var("h", "I", False, False))
        out = [self.statement(0) for _ in range(self.r.randrange(3, 10))]
        for f in self.functions if name == "main" else []:
            call = next(filter(None, (self.call(f[2], f) for _ in range(9))), None)
            if call and f[2]:
                v = Var(self.fresh("v"), f[2], True, True)
                self.scope.append(v)
                out.append((f"var {v.name}: {NAMES[f[2]]} = {call[0]}", lambda e, late, v=v, k=call[1]: e.update({v.name: Place(k(e))})))
            elif call:
                out.append((call[0], lambda e, late, k=call[1]: k(e)))
            out += [self.statement(0) for _ in range(2)]
        show, seen = [], [v for v in self.scope if v.kind in "VLSNP"]
        for v in seen:
            if v.kind == "P":
                show += [(f"total({v.name}.left) +% total({v.name}.right)", lambda e, v=v: total(e[v.name].v["left"].v) + total(e[v.name].v["right"].v))]
            else:
                f, g = {"V": ("total", total), "L": ("total", total), "S": ("spelled", spelled), "N": ("whole", whole)}[v.kind]
                show.append((f"{f}({v.name})", lambda e, v=v, g=g: g(e[v.name].v)))
        end = self.made(result) if result else None
        lines = [x[0] for x in out] + [f"h = h *% 31 +% ({t})" for t, _ in show] + ['Out.println("{h}")']
        text = "\n".join(["var h = 1i64"] + lines + ([end[0]] if end else []))

        def run(e):
            e["h"], late = Place(1), []
            try:
                for _, f in out:
                    self.tick()
                    f(e, late)
                for _, f in show:
                    e["h"].v = wrap(e["h"].v * 31 + f(e))
                self.said.append(str(e["h"].v))
                return end[1](e) if end else None
            except Leave as l:
                if l.kind != "return":
                    raise
            except TooLong:
                late = []
                raise
            finally:
                for f in reversed(late):
                    f(e)
        return text, run

    def program(self):
        r = self.r
        while True:
            try:
                return self.attempted()
            except TooLong:
                self.functions = []

    def attempted(self):
        r, text = self.r, HEAD
        self.steps, self.said = 0, []
        for _ in range(r.randrange(3, 7)):
            params = [(r.choice(["read", "mut", "mut", "move"]), r.choice("VVVVSNP")) if r.random() < 0.7 else (r.choice(["read", "mut"]), "L") if r.random() < 0.6 else ("read", "I") for _ in range(r.randrange(1, 5))]
            result, name = r.choice([None, None, "V", "V", "S", "N"]), self.fresh("f")
            shape, body = self.function(params, result, name)
            text += shape + "\n"
            self.functions.append((name, params, result, body))
        shape, body = self.function([], None, "main")
        body([])
        return text + shape.replace("@noinline\n", ""), "".join(x + "\n" for x in self.said)


def judge(seeds):
    out = []
    for seed in seeds:
        text, want = Gen(seed).program()
        path = KEEP / f"{seed}.dream"
        path.write_text(text)
        path.with_suffix(".output").write_text(want)
        try:
            done = subprocess.run([JUDGE, path], capture_output=True, text=True, timeout=300)
            said = done.stdout.partition(": ")[2].strip() or "crashed " + done.stderr[-300:]
        except subprocess.TimeoutExpired:
            said = "never ends"
        if said == "agreed, Exit(0)":
            os.remove(path)
            os.remove(path.with_suffix(".output"))
        out.append((path, said))
    return out


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: buffers.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    batches = [range(at, min(at + 5, first + count)) for at in range(first, first + count, 5)]
    with concurrent.futures.ProcessPoolExecutor(jobs) as pool:
        results = [x for batch in pool.map(judge, batches) for x in batch]
    agreed = sum(said == "agreed, Exit(0)" for _, said in results)
    rejected = [x for x in results if x[1].startswith("rejected")]
    bad = [x for x in results if x[1] != "agreed, Exit(0)" and x not in rejected]
    print(f"{count} programs: {agreed} agreed, {len(rejected)} rejected, {len(bad)} failed")
    for path, said in bad[:12] + rejected[:8]:
        print(f"{path}: {' '.join(said.split())[:400]}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
