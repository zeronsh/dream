import collections
import concurrent.futures
import math
import os
import pathlib
import random
import re
import struct
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
JUDGE = os.environ.get("DREAMFUZZ") or str(ROOT / "target/fastrel/dreamfuzz")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-lowering-"))
WORD = 32 if os.environ.get("DREAMFUZZ_NARROW") else 64
INTS = [(b, s) for b in (8, 16, 32, 64) for s in (True, False)] + [(WORD, False, "usize")] * 3
BOOL = ("bool",)
I64 = ("int", 64, True)
USIZE = ("int", WORD, False, "usize")
STEPS = 4000


class Trap(Exception):
    pass


class Leave(Exception):
    def __init__(self, kind, value=None):
        self.kind, self.value = kind, value


class TooLong(Exception):
    pass


def wrap(v, t):
    v &= (1 << t[1]) - 1
    return v - (1 << t[1]) if t[2] and v >> (t[1] - 1) else v


def limits(t):
    return (-(1 << (t[1] - 1)), (1 << (t[1] - 1)) - 1) if t[2] else (0, (1 << t[1]) - 1)


def checked(v, t):
    lo, hi = limits(t)
    if not lo <= v <= hi:
        raise Trap("Overflow")
    return v


def clamped(v, t):
    lo, hi = limits(t)
    return max(lo, min(hi, v))


def single(v):
    return struct.unpack("f", struct.pack("f", v))[0]


def rounded(v, t):
    return single(v) if t[1] == 32 else float(v)


def to_int(v, t):
    return 0 if v != v else clamped(int(max(-1e30, min(1e30, v))), t)


def quotient(a, b, t):
    if b == 0:
        raise Trap("DivZero")
    q = abs(a) // abs(b)
    return checked(-q if (a < 0) != (b < 0) else q, t)


def remainder(a, b, t):
    q = quotient(a, b, t)
    return a - q * b


def shifted(op, a, n, t):
    if op[-1] == "%":
        n &= t[1] - 1
    elif not 0 <= n < t[1]:
        raise Trap("Shift")
    return wrap(a << n, t) if op[0] == "<" else a >> n


def spell(t):
    k = t[0]
    if k == "int":
        return t[3] if len(t) > 3 else ("i" if t[2] else "u") + str(t[1])
    if k == "float":
        return f"f{t[1]}"
    if k == "tuple":
        return "(" + ", ".join(spell(x) for x in t[1]) + ")"
    if k == "array":
        return f"[{spell(t[1])}; {t[2]}]"
    if k == "option":
        return spell(t[1]) + "?"
    return t[1] if k in ("struct", "enum") else k


def parts(t):
    if t[0] == "struct":
        return [("." + n, i, x) for i, (n, x) in enumerate(t[2])]
    if t[0] == "tuple":
        return [(f".{i}", i, x) for i, x in enumerate(t[1])]
    if t[0] == "array":
        return [(f"[{i}]", i, t[1]) for i in range(t[2])]
    return []


def put(v, path, new):
    return new if not path else v[: path[0]] + (put(v[path[0]], path[1:], new),) + v[path[0] + 1 :]


def get(v, path):
    for i in path:
        v = v[i]
    return v


class Var:
    def __init__(self, name, ty, mutable):
        self.name, self.ty, self.mutable = name, ty, mutable


class Fn:
    def __init__(self, name, params, ret, errs, text=None, run=None):
        self.name, self.params, self.ret, self.errs, self.text, self.run = name, params, ret, errs, text, run


class World:
    steps = 0


def tick():
    World.steps += 1
    if World.steps > STEPS:
        raise TooLong()


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.items, self.types, self.errs, self.fns, self.count = [], [], [], [], 0

    def fresh(self, stem):
        self.count += 1
        return f"{stem}{self.count}"

    def int_type(self):
        return ("int", *self.r.choice(INTS))

    def leaf(self):
        k = self.r.randrange(10)
        return self.int_type() if k < 7 else BOOL if k < 9 else ("float", self.r.choice([32, 64]))

    def ty(self, d=2):
        k = self.r.randrange(12)
        if d == 0 or k < 5:
            return self.leaf()
        if k < 9 and self.types:
            return self.r.choice(self.types)
        if k == 9:
            return ("tuple", tuple(self.ty(d - 1) for _ in range(self.r.randrange(2, 4))))
        if k == 10:
            return ("array", self.ty(d - 1), self.r.choice([1, 2, 3, 5]))
        inner = self.ty(d - 1)
        return inner if inner[0] == "option" else ("option", inner)

    def fields(self, most):
        return tuple((f"f{i}", self.ty(1)) for i in range(self.r.randrange(most + 1)))

    def declare(self):
        for _ in range(self.r.randrange(2, 5)):
            name = self.fresh("T")
            if self.r.random() < 0.55:
                fields = self.fields(self.r.choice([2, 4, 7])) or (("f0", self.leaf()),)
                self.items.append(f"struct {name} {{ " + ", ".join(f"{n}: {spell(t)}" for n, t in fields) + " }")
                self.types.append(("struct", name, fields))
            else:
                variants = tuple((f"V{i}", self.fields(3)) for i in range(self.r.randrange(1, 5)))
                shown = ", ".join(v + (" { " + ", ".join(f"{n}: {spell(t)}" for n, t in fs) + " }" if fs else "") for v, fs in variants)
                self.items.append(f"enum {name} {{ {shown} }}")
                self.types.append(("enum", name, variants))
        for _ in range(self.r.randrange(1, 5)):
            name, fields = self.fresh("Err"), self.fields(self.r.choice([0, 1, 3]))
            self.items.append(f"struct {name} {{ " + ", ".join(f"{n}: {spell(t)}" for n, t in fields) + " }")
            self.errs.append(("struct", name, fields))

    def digest(self, t, v):
        k = t[0]
        if k == "int":
            return f"mix(h, ({v} as i64))"
        if k == "bool":
            return f"mix(h, (if {v} {{ 1i64 }} else {{ 0i64 }}))"
        if k == "float":
            return f"mix(h, ({v} as i64))"
        return f"{self.digester(t)}(h, {v})"

    def digester(self, t):
        known = self.digests.get(t)
        if known:
            return known
        name = self.digests[t] = self.fresh("digest")
        if t[0] in ("enum", "option"):
            arms = []
            for i, (label, fs) in enumerate(self.variants(t)):
                binds = [(n, f"p{j}", x) for j, (n, x) in enumerate(fs)]
                inner = f"h = mix(h, {i}i64)\n" + "".join(f"h = {self.digest(x, b)}\n" for _, b, x in binds)
                arms.append(f"{self.pattern(t, label, binds)} => {{ {inner} }}")
            body = "match v {\n" + "\n".join(arms) + "\n}\n"
        else:
            body = "".join(f"h = {self.digest(x, 'v' + p)}\n" for p, _, x in parts(t))
        self.items.append(f"@noinline\nfn {name}(h0: i64, v: {spell(t)}) -> i64 {{\nvar h = h0\n{body}h\n}}")
        return name

    def hashed(self, t, v, h):
        k = t[0]
        if k in ("int", "bool"):
            return wrap((h ^ int(v)) * 31 + 7, I64)
        if k == "float":
            return wrap((h ^ to_int(v, I64)) * 31 + 7, I64)
        if k in ("enum", "option"):
            h = wrap((h ^ v[0]) * 31 + 7, I64)
            for (_, x), y in zip(self.variants(t)[v[0]][1], v[1:]):
                h = self.hashed(x, y, h)
            return h
        for _, i, x in parts(t):
            h = self.hashed(x, v[i], h)
        return h

    def variants(self, t):
        return (("None", ()), ("Some", (("0", t[1]),))) if t[0] == "option" else t[2]

    def pattern(self, t, label, binds):
        if t[0] == "option":
            return f"Some({binds[0][1]})" if binds else "None"
        return f"{t[1]}.{label}" + (" { " + ", ".join(f"{n}: {b}" for n, b, _ in binds) + " }" if binds else "")

    def literal(self, t):
        if t == BOOL:
            v = self.r.random() < 0.5
            return "true" if v else "false", v
        if t[0] == "float":
            v = self.r.choice([0.0, 1.0, 0.5, 3.25, 1e6, 0.1, 1e19, 255.75])
            return f"{v:f}f{t[1]}", rounded(v, t)
        lo, hi = limits(t)
        v = self.r.choice([lo, hi, lo + 1, hi - 1, 0, 1, 2, 3, 7, hi // 2 + 1, self.r.randrange(lo, hi + 1), self.r.randrange(0, 100)])
        return (f"({v}{spell(t)})" if v < 0 else f"{v}{spell(t)}"), v

    def places(self, t, mutable=False):
        out = []

        def walk(v, text, path, at, depth):
            if at == t:
                out.append((v, text, path))
            if depth < 3:
                for p, i, x in parts(at):
                    walk(v, text + p, path + (i,), x, depth + 1)

        for v in self.scope:
            if v.mutable or not mutable:
                walk(v, v.name, (), v.ty, 0)
        return out

    def expr(self, t, d):
        r = self.r
        if d <= 0 or r.random() < 0.12:
            found = self.places(t)
            if found and r.random() < 0.85:
                v, text, path = r.choice(found)
                return text, lambda e: get(e[v.name], path)
            if t[0] in ("int", "bool", "float"):
                text, v = self.literal(t)
                return text, lambda e: v
            return self.build(t, 0)
        k = r.randrange(20)
        if k < 2:
            (c, fc), (a, fa), (b, fb) = self.expr(BOOL, d - 1), self.block(t, d - 1), self.block(t, d - 1)
            return f"(if {c} {a} else {b})", lambda e: fa(e) if fc(e) else fb(e)
        if k == 2:
            a, fa = self.block(t, d - 1)
            return a, fa
        if k == 3:
            return self.matching(t, d)
        if k < 8:
            made = self.call(t, d)
            if made:
                return made
        if k == 8:
            made = self.unwrap(t, d)
            if made:
                return made
        if k == 9:
            made = self.applied(t, d)
            if made:
                return made
        if k < 13:
            made = self.element(t, d)
            if made:
                return made
        if t[0] == "int":
            return self.arith(t, d)
        if t == BOOL:
            return self.truth(d)
        if t[0] == "float":
            return self.real(t, d)
        return self.build(t, d)

    def build(self, t, d):
        r, k = self.r, t[0]
        if k == "struct":
            order = list(range(len(t[2])))
            r.shuffle(order)
            base = self.expr(t, d - 1) if d > 0 and len(order) > 1 and r.random() < 0.3 else None
            if base:
                order = order[: r.randrange(1, len(order))]
            made = [(i, *self.expr(t[2][i][1], d - 1)) for i in order]
            texts = [f"{t[2][i][0]}: {x}" for i, x, _ in made] + ([f"..{base[0]}"] if base else [])

            def run(e):
                got = {i: f(e) for i, _, f in made}
                rest = base[1](e) if base else None
                return tuple(got[i] if i in got else rest[i] for i in range(len(t[2])))

            return (f"({t[1]} {{ " + ", ".join(texts) + " })" if texts else f"({t[1]} {{}})"), run
        if k in ("tuple", "array"):
            made = [self.expr(x, d - 1) for _, _, x in parts(t)]
            text = ", ".join(m[0] for m in made)
            return (f"({text})" if k == "tuple" else f"[{text}]"), lambda e: tuple(f(e) for _, f in made)
        i = r.randrange(len(self.variants(t)))
        label, fs = self.variants(t)[i]
        order = list(range(len(fs)))
        r.shuffle(order)
        made = [(j, *self.expr(fs[j][1], d - 1)) for j in order]

        def run(e):
            got = {j: f(e) for j, _, f in made}
            return (i, *(got[j] for j in range(len(fs))))

        if k == "option":
            return (f"Some({made[0][1]})" if made else "None"), run
        return (f"({t[1]}.{label} {{ " + ", ".join(f"{fs[j][0]}: {x}" for j, x, _ in made) + " })" if made else f"{t[1]}.{label}"), run

    def index(self, n, d):
        r = self.r
        near = [x for x in self.places(USIZE) if (x[1], n) in self.bounded] or self.places(USIZE)
        if near and r.random() < 0.6:
            v, i, path = r.choice(near)
            fi = lambda e: get(e[v.name], path)
        else:
            i, fi = self.expr(USIZE, d - 1)
        if r.random() < (0.2 if (i, n) in self.bounded else 0.8):
            return f"({i} % {n}usize)", lambda e: fi(e) % n

        def run(e):
            got = fi(e)
            if got >= n:
                raise Trap("Bounds")
            return got

        return i, run

    def grown(self, t, d, most):
        r = self.r
        found = self.places(t, True)
        if not found or self.deferred:
            return None
        v, text, path = r.choice(found)

        def make():
            made = [self.stmt(d - 1) for _ in range(r.randrange(2))]
            if r.random() < 0.5:
                shown, new = self.literal(t)
                made.append((f"{text} = {shown}", lambda e: e.__setitem__(v.name, put(e[v.name], path, new))))
            return made

        made = self.scoped(make)
        by = r.choice([1, 2])
        body = "".join(m[0] + "\n" for m in made)

        def run(e):
            if get(e[v.name], path) >= most:
                return None
            run_block(e, made, lambda e: None)
            e[v.name] = put(e[v.name], path, checked(get(e[v.name], path) + by, t))
            return get(e[v.name], path)

        return f"if {text} < {most}{spell(t)} {{\n{text} += {{\n{body}{by}{spell(t)}\n}}\n", text, most + by, run

    def element(self, t, d):
        r = self.r
        arrays = [(v, text, path, a) for a in self.arrays() if a[1] == t for v, text, path in self.places(a)]
        if not arrays:
            return None
        v, text, path, a = r.choice(arrays)
        made = self.grown(USIZE, d, max(1, a[2] - 2)) if r.random() < 0.3 else None
        if made:
            head, at, _, grow = made
            other, fo = self.block(t, d - 1)

            def after(e):
                i = grow(e)
                if i is None:
                    return fo(e)
                if i >= a[2]:
                    raise Trap("Bounds")
                return get(e[v.name], path)[i]

            return f"({head}{text}[{at}] }} else {other})", after
        small = [p for p in self.places(USIZE)]
        if small and r.random() < 0.5:
            i, ti, pi = r.choice(small)
            other, fo = self.block(t, d - 1)
            near = r.choice([0, 0, 1])
            shown = f"{ti} + {near}" if near else ti
            return f"(if {ti} < {a[2] - near}usize {{ {text}[{shown}] }} else {other})", lambda e: get(e[v.name], path)[get(e[i.name], pi) + near] if get(e[i.name], pi) < a[2] - near else fo(e)
        i, fi = self.index(a[2], d)
        return f"{text}[{i}]", lambda e: get(e[v.name], path)[fi(e)]

    def arrays(self):
        seen = {}

        def walk(t, depth):
            if t[0] == "array":
                seen[t] = None
            if depth < 3:
                for _, _, x in parts(t):
                    walk(x, depth + 1)

        for v in self.scope:
            walk(v.ty, 0)
        return list(seen)

    def arith(self, t, d):
        r = self.r
        k = r.randrange(14)
        if k > 11:
            found = self.places(t)
            if found:
                v, text, path = r.choice(found)
                n = r.choice([1, 2, 7, 100])
                op, f = r.choice([("+", lambda x: x + n), ("-", lambda x: x - n), ("*", lambda x: x * n)])
                near = r.choice([1, 10, 100])
                plain = f"({text} {op} {n}{spell(t)})"
                if r.random() < 0.3:
                    return plain, lambda e: checked(f(get(e[v.name], path)), t)
                test, holds = r.choice([(f"{text} < {near}{spell(t)}", lambda x: x < near), (f"{text} > {near}{spell(t)}", lambda x: x > near), (f"{text} == {near}{spell(t)}", lambda x: x == near)])
                other, fo = self.expr(t, d - 1)

                def guarded(e):
                    x = get(e[v.name], path)
                    return checked(f(x), t) if holds(x) else fo(e)

                return f"(if {test} {{ {plain} }} else {{ {other} }})", guarded
        if k == 0:
            s = self.int_type()
            a, fa = self.expr(s, d - 1)
            return f"({a} as {spell(t)})", lambda e: wrap(fa(e), t)
        if k == 1:
            s = ("float", r.choice([32, 64]))
            a, fa = self.expr(s, d - 1)
            return f"({a} as {spell(t)})", lambda e: to_int(fa(e), t)
        a, fa = self.expr(t, d - 1)
        if k == 2:
            return f"(~{a})", lambda e: wrap(~fa(e), t)
        if k == 3 and t[2]:
            return f"(-{a})", lambda e: checked(-fa(e), t)
        if k == 4:
            op = r.choice(["<<%", ">>%", "<<%", ">>%", "<<", ">>"])
            if op[-1] == "%":
                n, fn = self.expr(("int", 32, False), d - 1)
            else:
                m, fm = self.expr(("int", 32, False), d - 1)
                n, fn = f"({m} & {t[1] - 1}u32)", lambda e: fm(e) & (t[1] - 1)
            return f"({a} {op} {n})", lambda e: shifted(op, fa(e), fn(e), t)
        b, fb = self.expr(t, d - 1)
        if k == 5:
            op, f = r.choice([("/", quotient), ("%", remainder)])
            if r.random() < 0.9:
                b, fc = f"({b} & 63{spell(t)} | 1{spell(t)})", fb
                fb = lambda e: fc(e) & 63 | 1
        elif k == 6:
            op, f = r.choice([("+", lambda x, y, t: checked(x + y, t)), ("-", lambda x, y, t: checked(x - y, t)), ("*", lambda x, y, t: checked(x * y, t))])
            if r.random() < 0.8:
                shift = t[1] // 2 + 1
                a, b = (f"({x} >>% {shift}u32)" for x in (a, b))
                ga, gb = fa, fb
                fa, fb = lambda e: ga(e) >> shift, lambda e: gb(e) >> shift
                op, f = ("+", lambda x, y, t: checked(x + y, t)) if not t[2] else (op, f)
        else:
            op, f = r.choice(
                [
                    ("+%", lambda x, y, t: wrap(x + y, t)),
                    ("-%", lambda x, y, t: wrap(x - y, t)),
                    ("*%", lambda x, y, t: wrap(x * y, t)),
                    ("+|", lambda x, y, t: clamped(x + y, t)),
                    ("-|", lambda x, y, t: clamped(x - y, t)),
                    ("&", lambda x, y, t: x & y),
                    ("|", lambda x, y, t: x | y),
                    ("^", lambda x, y, t: x ^ y),
                ]
            )

        def run(e):
            x = fa(e)
            return f(x, fb(e), t)

        return f"({a} {op} {b})", run

    def truth(self, d):
        r = self.r
        k = r.randrange(8)
        if k < 4:
            t = self.int_type() if r.random() < 0.8 else ("float", r.choice([32, 64]))
            (a, fa), (b, fb) = self.expr(t, d - 1), self.expr(t, d - 1)
            op = r.choice(["==", "!=", "<", "<=", ">", ">="])

            def run(e):
                x = fa(e)
                y = fb(e)
                return {"==": x == y, "!=": x != y, "<": x < y, "<=": x <= y, ">": x > y, ">=": x >= y}[op]

            return f"({a} {op} {b})", run
        if k == 4:
            a, fa = self.expr(BOOL, d - 1)
            return f"(!{a})", lambda e: not fa(e)
        if k == 5:
            t = self.ty(1)
            if t[0] in ("option", "enum"):
                a, fa = self.settled(t, d - 1)
                i = r.randrange(len(self.variants(t)))
                label, fs = self.variants(t)[i]
                shape = ("Some(_)" if i else "None") if t[0] == "option" else f"{t[1]}.{label}" + (" { .. }" if fs else "")
                return f"({a} is {shape})", lambda e: fa(e)[0] == i
        (a, fa), (b, fb) = self.expr(BOOL, d - 1), self.expr(BOOL, d - 1)
        if k == 7 and r.random() < 0.5:
            made = self.grown(self.int_type(), d, r.choice([1, 10, 100]))
            if made:
                head, at, bound, grow = made

                def below(e):
                    x = grow(e)
                    return fa(e) if x is None else x < bound

                return f"({head}{at} < {bound} }} else {{ {a} }})", below
        if k == 6:
            return f"({a} && {b})", lambda e: fa(e) and fb(e)
        return f"({a} || ({b}))", lambda e: fa(e) or fb(e)

    def real(self, t, d):
        k = self.r.randrange(4)
        if k == 0:
            s = ("float", 96 - t[1])
            a, fa = self.expr(s, d - 1)
            return f"({a} as {spell(t)})", lambda e: rounded(max(-3e38, min(3e38, fa(e))), t) if t[1] == 32 else fa(e)
        s = self.int_type()
        s = ("int", min(s[1], 32), s[2])
        a, fa = self.expr(s, d - 1)
        if k == 1:
            return f"({a} as {spell(t)})", lambda e: rounded(fa(e), t)
        b, vb = self.literal(t)
        op = self.r.choice("+-")
        return f"(({a} as {spell(t)}) {op} {b})", lambda e: rounded(rounded(fa(e), t) + vb if op == "+" else rounded(fa(e), t) - vb, t)

    def scoped(self, make):
        kept = len(self.scope)
        out = make()
        del self.scope[kept:]
        return out

    def block(self, t, d):
        def make():
            made = [self.stmt(d) for _ in range(self.r.choice([0, 0, 1, 1, 2]))]
            tail, ft = self.expr(t, d)
            body = "\n".join(m[0] for m in made)

            def run(e):
                return run_block(e, made, ft)

            return "{\n" + (body + "\n" if body else "") + tail + "\n}", run

        return self.scoped(make)

    def settled(self, t, d):
        text, run = self.expr(t, d)
        if "None" not in text:
            return text, run
        name = self.fresh("s")
        return f"{{\nlet {name}: {spell(t)} = {text}\n{name}\n}}", run

    def shape(self, t, d, binds):
        r, k = self.r, t[0]
        pick = r.randrange(10)
        if pick == 0 or (d <= 0 and pick < 5) or (k == "float" and pick < 5):
            return "_", lambda v, e: True
        if pick < 3 or d <= 0 or k == "float":
            if binds is None:
                return "_", lambda v, e: True
            name = self.fresh("b")
            binds.append(Var(name, t, False))

            def bind(v, e):
                e[name] = v
                return True

            return name, bind
        if binds is not None and pick == 3 and k != "float":
            name = self.fresh("b")
            inner, test = self.shape(t, d - 1, None)
            if inner != "_":
                binds.append(Var(name, t, False))

                def named(v, e):
                    e[name] = v
                    return test(v, e)

                return f"{name} @ {inner}", named
        if pick == 4 and k not in ("float", "bool"):
            some = [self.shape(t, d - 1, None) for _ in range(2)]
            if all(x[0] != "_" and "|" not in x[0] for x in some):
                return f"({some[0][0]} | {some[1][0]})", lambda v, e: some[0][1](v, e) + some[1][1](v, e)
        if k == "bool":
            want = r.random() < 0.5
            return "true" if want else "false", lambda v, e: bool(v) == want
        if k == "int":
            lo, hi = limits(t)
            ends = sorted(r.choice([lo, lo + 1, 0, 1, 2, 7, 100, hi - 1, hi]) for _ in range(2))
            if ends[0] == ends[1] or r.random() < 0.4:
                return f"{ends[0]}{spell(t)}", lambda v, e: v == ends[0]
            if r.random() < 0.5:
                return f"{ends[0]}{spell(t)}..={ends[1]}{spell(t)}", lambda v, e: ends[0] <= v <= ends[1]
            return f"{ends[0]}{spell(t)}..{ends[1]}{spell(t)}", lambda v, e: ends[0] <= v < ends[1]
        if k in ("tuple", "array"):
            inner = [self.shape(x, d - 1, binds) for _, _, x in parts(t)]
            text = ", ".join(x[0] for x in inner)
            return (f"({text})" if k == "tuple" else f"[{text}]"), lambda v, e: math.prod([x[1](y, e) for x, y in zip(inner, v)])
        i = r.randrange(len(self.variants(t))) if k != "struct" else 0
        label, fs = self.variants(t)[i] if k != "struct" else ("", t[2])
        kept = [j for j in range(len(fs)) if k == "option" or r.random() < 0.7]
        r.shuffle(kept)
        inner = [(j, *self.shape(fs[j][1], d - 1, binds)) for j in kept]
        at = 0 if k == "struct" else 1

        def test(v, e):
            return (k == "struct" or v[0] == i) and math.prod([x[2](v[x[0] + at], e) for x in inner])

        if k == "option":
            return (f"Some({inner[0][1]})" if inner else "None"), test
        head = t[1] if k == "struct" else f"{t[1]}.{label}"
        fields = [f"{fs[j][0]}: {text}" for j, text, _ in inner] + ([".."] if len(kept) < len(fs) else [])
        return head + (" { " + ", ".join(fields) + " }" if fs or k == "struct" else ""), test

    def choosing(self, t, d):
        s = self.ty()
        v, fv = self.settled(s, d - 1)
        arms = []
        for i in range(self.r.randrange(1, 5)):

            def make():
                binds = []
                text, test = self.shape(s, 3, binds)
                self.scope += binds
                guard, fg = "", None
                if self.r.random() < 0.4:
                    guard, fg = self.expr(BOOL, d - 1) if self.r.random() < 0.5 else self.block(BOOL, d)
                    guard = f" if ({guard})"
                body, run = self.block(t, d - 1)
                return f"{text}{guard} => {body}", test, fg, run

            arms.append(self.scoped(make))
        last, fl = self.block(t, d - 1)

        def run(e):
            got = fv(e)
            for _, test, guard, body in arms:
                ways = test(got, e)
                if ways and (guard is None or any(guard(e) for _ in range(ways))):
                    return body(e)
            return fl(e)

        return f"(match {v} {{\n" + "\n".join(a[0] for a in arms) + f"\n_ => {last}\n}})", run

    def matching(self, t, d):
        if self.r.random() < 0.6:
            return self.choosing(t, d)
        s = self.r.choice([x for x in self.types if x[0] == "enum"] or [("option", self.leaf())])
        v, fv = self.settled(s, d - 1)
        arms = []
        for label, fs in self.variants(s):

            def make():
                binds = [(n, self.fresh("b"), x) for n, x in fs]
                self.scope += [Var(b, x, False) for _, b, x in binds]
                body, run = self.block(t, d - 1)
                return f"{self.pattern(s, label, binds)} => {body}", [b for _, b, _ in binds], run

            arms.append(self.scoped(make))

        def run(e):
            got = fv(e)
            _, names, body = arms[got[0]]
            e.update(zip(names, got[1:]))
            return body(e)

        return f"(match {v} {{\n" + "\n".join(a[0] for a in arms) + "\n})", run

    def args(self, fn, d):
        texts, runs, taken = [], [], []
        for mode, _, t in fn.params:
            if mode == "mut":
                found = [p for p in self.places(t, True) if p[0] not in taken]
                if not found:
                    return None
                v, text, path = self.r.choice(found)
                taken.append(v)
                texts.append(f"mut {text}")
                runs.append((v.name, path))
            else:
                text, run = self.expr(t, d - 1)
                texts.append(text)
                runs.append(run)

        def call(e):
            changed = [None if isinstance(x, tuple) else x(e) for x in runs]
            changed = [get(e[x[0]], x[1]) if isinstance(x, tuple) else v for x, v in zip(runs, changed)]
            tick()
            try:
                return fn.run(changed)
            except Leave as l:
                raise Leave("failed", l.value)
            finally:
                for x, new in zip(runs, changed):
                    if isinstance(x, tuple):
                        e[x[0]] = put(e[x[0]], x[1], new)

        return f"{fn.name}({', '.join(texts)})", call

    def call(self, t, d):
        ready = [f for f in self.fns if f.ret == t]
        if not ready or self.deferred:
            return None
        fn = self.r.choice(ready[-4:])
        made = self.args(fn, d)
        if not made:
            return None
        text, run = made
        if not fn.errs:
            return text, run
        if self.errs_here and set(fn.errs) <= set(self.errs_here) and self.r.random() < 0.7:

            def passed(e):
                try:
                    return run(e)
                except Leave as l:
                    raise Leave("fail", l.value) if l.kind == "failed" else l

            return f"{text}?", passed
        if self.r.random() < 0.2:
            other, fo = self.expr(t, d - 1)

            def orelse(e):
                try:
                    return run(e)
                except Leave as l:
                    if l.kind != "failed":
                        raise
                return fo(e)

            return f"({text} catch {{ _ => {other} }})", orelse
        arms = {}
        texts = []
        for err in fn.errs:

            def make():
                binds = [(n, self.fresh("b"), x) for n, x in err[2]]
                self.scope += [Var(b, x, False) for _, b, x in binds]
                body, go = self.block(t, d - 1)
                arms[err] = [b for _, b, _ in binds], go
                return f"{err[1]} {{" + ", ".join(f" {n}: {b}" for n, b, _ in binds) + f" }} => {body}"

            texts.append(self.scoped(make))

        def catch(e):
            try:
                return run(e)
            except Leave as l:
                if l.kind != "failed":
                    raise
                err, v = l.value
            names, go = arms[err]
            e.update(zip(names, v))
            return go(e)

        return f"({text} catch {{\n" + "\n".join(texts) + "\n})", catch

    def unwrap(self, t, d):
        if t[0] == "option":
            return None
        a, fa = self.settled(("option", t), d - 1)
        if self.ret_here[0] == "option" and not self.deferred and not self.inside:

            def run(e):
                v = fa(e)
                if v[0] == 0:
                    raise Leave("return", (0,))
                return v[1]

            return f"({a})?", run
        b, fb = self.block(t, d - 1)

        def run(e):
            v = fa(e)
            return v[1] if v[0] else fb(e)

        return f"({a} else {b})", run

    def applied(self, t, d):
        if t != I64 or self.deferred:
            return None
        n, fn = self.expr(I64, d - 1)
        x = self.fresh("x")

        def make():
            self.scope.append(Var(x, I64, False))
            outer = self.inside, self.loops
            self.inside, self.loops = True, 0
            made = self.block(I64, d - 1)
            self.inside, self.loops = outer
            return made

        body, fb = self.scoped(make)

        def run(e):
            got = fn(e)
            total = 0
            for i in range(3):
                tick()
                e[x] = wrap(got + i, I64)
                total = wrap(total * 5 + fb(e), I64)
            return total

        return f"thrice({n}, |{x}| {body})", run

    def stmt(self, d):
        r = self.r
        k = r.randrange(16)
        if k < 5:
            t = self.ty()
            v, fv = self.expr(t, d)
            var = Var(self.fresh("v"), t, r.random() < 0.7)
            self.scope.append(var)

            def run(e):
                e[var.name] = fv(e)

            return f"{'var' if var.mutable else 'let'} {var.name}: {spell(t)} = {v}", run
        if k == 5 and self.arrays():
            made = self.store(d)
            if made:
                return made
        if k < 9:
            t = self.ty() if r.random() < 0.6 else self.int_type()
            found = self.places(t, True)
            if not found:
                return self.stmt(d)
            v, text, path = r.choice(found)
            if t[0] == "int" and r.random() < 0.5:
                op, f = r.choice([("+%", lambda x, y: wrap(x + y, t)), ("^", lambda x, y: x ^ y), ("-|", lambda x, y: clamped(x - y, t))])
                a, fa = self.expr(t, d)

                def run(e):
                    by = fa(e)
                    e[v.name] = put(e[v.name], path, f(get(e[v.name], path), by))

                return f"{text} {op}= {a}", run
            a, fa = self.expr(t, d)

            def run(e):
                new = fa(e)
                e[v.name] = put(e[v.name], path, new)

            return f"{text} = {a}", run
        if k < 11:
            c, fc = self.expr(BOOL, d - 1)
            a, fa = self.body(d - 1)
            b, fb = self.body(d - 1)

            def run(e):
                (fa if fc(e) else fb)(e)

            return f"if {c} {a} else {b}", run
        if k == 11 and not self.deferred:
            return self.loop(d)
        if k == 12 and not self.deferred:
            found = self.places(self.int_type(), True)
            if found:
                v, text, path = r.choice(found)
                t = v.ty
                for i in path:
                    t = t[1] if t[0] == "array" else t[2][i][1] if t[0] == "struct" else t[1][i]
                self.deferred = True
                a, fa = self.expr(t, 1)
                self.deferred = False

                def late(e):
                    old = get(e[v.name], path)
                    new = wrap(old * 3 + fa(e), t)
                    e[v.name] = put(e[v.name], path, new)

                return f"defer {text} = {text} *% 3{spell(t)} +% {a}", ("defer", late)
        if k < 15 and not self.deferred:
            return self.leaving(d)
        t = self.leaf()
        a, fa = self.expr(t, d)
        name = self.fresh("w")
        self.scope.append(Var(name, t, False))

        def run(e):
            e[name] = fa(e)

        return f"let {name} = {a}", run

    def store(self, d):
        r = self.r
        found = [(v, text, path, a) for a in self.arrays() for v, text, path in self.places(a, True)]
        if not found:
            return None
        v, text, path, a = r.choice(found)
        t = a[1]
        i, fi = self.index(a[2], d)
        b, fb = self.expr(t, d)

        def change(e, at, f):
            now = get(e[v.name], path)
            e[v.name] = put(e[v.name], path, put(now, (at,), f(now[at])))

        if t[0] == "int" and r.random() < 0.6:

            def add(e):
                at = fi(e)
                by = fb(e)
                change(e, at, lambda old: wrap(old + by, t))

            return f"{text}[{i}] +%= {b}", add

        def run(e):
            new = fb(e)
            at = fi(e)
            change(e, at, lambda old: new)

        return f"{text}[{i}] = {b}", run

    def leaving(self, d):
        r = self.r
        small = self.places(USIZE)
        known = None
        if small and r.random() < 0.4:
            held, shown, at = r.choice(small)
            n = r.choice([a[2] for a in self.arrays()] or [4])
            known = (shown, n)
            c, fc = f"({shown} >= {n}usize)", lambda e: get(e[held.name], at) >= n
        else:
            c, fc = self.expr(BOOL, d - 1)
        choices = (["break", "continue"] if self.loops else []) + ([] if self.inside else ["return"]) + (["fail"] * 2 if self.errs_here and not self.inside else [])
        if not choices:
            return self.stmt(d)
        kind = r.choice(choices)
        if kind == "return":
            v, fv = self.expr(self.ret_here, d - 1)
            text, go = f"return {v}", lambda e: fv(e)
        elif kind == "fail":
            err = r.choice(self.errs_here)
            v, fv = self.build(err, d - 1)
            text, go = f"fail {v}", lambda e: (err, fv(e))
        else:
            text, go = kind, lambda e: None

        def run(e):
            if fc(e):
                raise Leave(kind, go(e))

        if known:
            self.bounded.add(known)
        return f"if {c} {{ {text} }}", run

    def body(self, d):
        def make():
            made = [self.stmt(d) for _ in range(self.r.choice([0, 1, 1, 2, 3]))]
            return "{\n" + "".join(m[0] + "\n" for m in made) + "}", lambda e: run_block(e, made, lambda e: None)

        return self.scoped(make)

    def loop(self, d):
        r = self.r
        arrays = [v for v in self.scope if v.ty[0] == "array"]
        x = self.fresh("i")
        k = r.randrange(3)
        self.loops += 1
        if k and arrays:
            a = r.choice(arrays)
            changing = k == 2 and a.mutable
            kept = self.scope
            self.scope = [v for v in kept if v is not a] + [Var(x, a.ty[1], changing)]
            text, fb = self.body(d - 1)
            self.scope = kept

            def run(e):
                for i in range(a.ty[2]):
                    e[x] = e[a.name][i]
                    try:
                        go = around(fb, e)
                    finally:
                        if changing:
                            e[a.name] = put(e[a.name], (i,), e[x])
                    if not go:
                        break

            head = f"for mut {x} in mut {a.name}" if changing else f"for {x} in {a.name}"
        else:
            t = self.int_type()
            lo, hi = limits(t)
            first = r.choice([lo, 0, hi - 2, r.randrange(lo, hi - 3)])
            n = r.randrange(4)
            closed = r.random() < 0.4 and n > 0
            last = first + n - (1 if closed else 0)
            if last > hi:
                last, n = hi, hi - first
                closed = False
            self.scope.append(Var(x, t, False))
            text, fb = self.body(d - 1)
            self.scope.pop()

            def run(e):
                for i in range(n):
                    e[x] = first + i
                    if not around(fb, e):
                        break

            head = f"for {x} in ({first}{spell(t)})..{'=' if closed else ''}({last}{spell(t)})"
        self.loops -= 1
        return f"{head} {text}", run

    def function(self, plain):
        r = self.r
        self.scope, self.loops, self.inside, self.deferred, self.bounded = [], 0, False, False, set()
        params = [("mut" if r.random() < 0.4 and not plain else "", self.fresh("a"), self.ty()) for _ in range(r.choice([1, 2, 3, 3, 5, 9]))]
        self.ret_here = self.ty() if r.random() < 0.8 else ("option", self.leaf())
        self.errs_here = () if plain or r.random() < 0.5 else tuple(r.sample(self.errs, r.randrange(1, len(self.errs) + 1)))
        self.scope = [Var(n, t, m == "mut") for m, n, t in params]
        made = [self.stmt(3) for _ in range(r.randrange(1, 6))]
        tail, ft = self.expr(self.ret_here, 2)
        name, names = self.fresh("fn"), [n for _, n, _ in params]
        fails = f"\n    fails {', '.join(e[1] for e in self.errs_here)}\n" if self.errs_here else " "
        mark = "@noinline\n" if r.random() < 0.7 else ""
        shown = ", ".join(f"{m} {n}: {spell(t)}".strip() for m, n, t in params)
        text = f"{mark}fn {name}({shown}) -> {spell(self.ret_here)}{fails}{{\n" + "".join(m[0] + "\n" for m in made) + tail + "\n}"

        def run(given):
            e = dict(zip(names, given))
            try:
                return run_block(e, made, ft)
            except Leave as l:
                if l.kind == "return":
                    return l.value
                raise
            finally:
                given[:] = [e[n] for n in names]

        self.items.append(text)
        self.fns.append(Fn(name, params, self.ret_here, self.errs_here, text, run))

    def constant(self, t):
        self.bounded = set()
        self.scope, self.deferred, self.errs_here, self.ret_here, self.inside, self.loops = [], True, (), I64, True, 0
        text, run = self.build(t, 0) if t[0] not in ("int", "bool", "float") else self.literal(t)
        return text, run if not callable(run) else run({})

    def program(self):
        self.digests = {}
        self.declare()
        for i in range(self.r.randrange(3, 8)):
            self.function(i == 0)
        main, end = [], "Exit(0)"
        for fn in self.fns * 2:
            given, lines, h = [], [], 7
            for i, (mode, n, t) in enumerate(fn.params):
                text, v = self.constant(t)
                lines.append(f"{'var' if mode else 'let'} {n}: {spell(t)} = {text}")
                given.append(v)
            World.steps = 0
            failed = None
            try:
                got = fn.run(given)
            except TooLong:
                continue
            except Leave as l:
                failed, got = l.value
            except Trap as trap:
                if self.r.random() < 0.8:
                    continue
                end = f"Trap({trap})"
            call = f"{fn.name}({', '.join(f'{m} {n}'.strip() for m, n, _ in fn.params)})"
            if end != "Exit(0)":
                got = 0
            shape = failed or fn.ret
            place = 1 + fn.errs.index(failed) if failed else 0
            show = f"let r = {call}\nh = {self.digest(fn.ret, 'r')}\n"
            if fn.errs:
                arms = []
                for i, err in enumerate(fn.errs):
                    names = "".join(f" {n}: q{j}," for j, (n, _) in enumerate(err[2])).rstrip(",")
                    inner = "".join(f"h = {self.digest(t, f'q{j}')}\n" for j, (_, t) in enumerate(err[2]))
                    arms.append(f"{err[1]} {{{names} }} => {{\nh = {1 + i}i64\n{inner}None\n}}")
                show = f"let got = kept_{call} catch {{\n" + "\n".join(arms) + f"\n}}\nif got is Some(r) {{\nh = {self.digest(fn.ret, 'r')}\n}}\n"
                if fn.name not in self.digests:
                    self.digests[fn.name] = fn.name
                    params = ", ".join(f"{m} {n}: {spell(t)}".strip() for m, n, t in fn.params)
                    self.items.append(f"fn kept_{fn.name}({params}) -> Option<{spell(fn.ret)}>\n    fails {', '.join(e[1] for e in fn.errs)}\n{{\nSome({call}?)\n}}")
            if end == "Exit(0)":
                h = place if failed else h
                if failed:
                    for (_, t), v in zip(failed[2], got):
                        h = self.hashed(t, v, h)
                else:
                    h = self.hashed(shape, got, h)
            check = ""
            for (mode, n, t), v in zip(fn.params, given):
                if mode and end == "Exit(0)":
                    check += f"h = {self.digest(t, n)}\n"
                    h = self.hashed(t, v, h)
            want = f"({h}i64)" if h > -(1 << 63) else "i64.MIN"
            main.append("{\n" + "\n".join(lines) + "\nvar h = 7i64\n" + show + check + f"if h != {want} {{ panic(\"{fn.name}: {{h}} instead of {h}\") }}\n}}")
            if end != "Exit(0)":
                break
        head = "fn mix(h: i64, v: i64) -> i64 { (h ^ v) *% 31 +% 7 }\nfn thrice(n: i64, f: fn(i64) -> i64) -> i64 {\nvar total = 0i64\nfor i in 0..3i64 { total = total *% 5 +% f(n +% i) }\ntotal\n}\n"
        return head + "\n".join(self.items) + "\nfn main() {\n" + "\n".join(main) + "\n}\n", end


def around(body, e):
    tick()
    try:
        body(e)
    except Leave as l:
        if l.kind == "break":
            return False
        if l.kind != "continue":
            raise
    return True


def run_block(e, made, tail):
    late = []
    try:
        for _, run in made:
            tick()
            if isinstance(run, tuple):
                late.append(run[1])
            else:
                run(e)
        return tail(e)
    except (Trap, TooLong):
        late = []
        raise
    finally:
        for run in reversed(late):
            run(e)


def judge(seeds):
    wanted = {}
    for seed in seeds:
        text, end = Gen(seed).program()
        path = KEEP / f"{seed}.dream"
        path.write_text(text)
        wanted[str(path)] = end
    seen, out, left = {}, [], list(wanted)
    while left:
        try:
            done = subprocess.run([JUDGE, *left], capture_output=True, text=True, timeout=300)
            why = "crashed " + done.stderr[-300:].strip()
        except subprocess.TimeoutExpired as late:
            done, why = late, "never ends"
        said = done.stdout.decode() if isinstance(done.stdout, bytes) else done.stdout or ""
        for line in said.splitlines():
            path, _, rest = line.partition(": ")
            if path in wanted:
                seen[path] = rest
        left = [path for path in left if path not in seen]
        if left:
            seen[left.pop(0)] = why
    for path, end in wanted.items():
        said = seen[path]
        if said == f"agreed, {end}":
            os.remove(path)
        out.append((path, end, said))
    return out


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: lowering.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    batches = [range(at, min(at + 20, first + count)) for at in range(first, first + count, 20)]
    with concurrent.futures.ProcessPoolExecutor(jobs) as pool:
        results = [x for batch in pool.map(judge, batches) for x in batch]
    agreed = sum(said == f"agreed, {end}" for _, end, said in results)
    rejected = [x for x in results if x[2].startswith("rejected")]
    bad = [x for x in results if x[2] != f"agreed, {x[1]}" and not x[2].startswith("rejected")]
    print(f"{count} programs: {agreed} agreed, {len(rejected)} rejected, {len(bad)} failed")
    reasons = collections.Counter(re.sub(r"[0-9]+", "#", said) for _, _, said in rejected)
    for said, n in reasons.most_common(8):
        print(f"{n} times {said}")
    for path, end, said in bad[:12]:
        print(f"{path}: expected {end}: {' '.join(said.split())[:300]}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
