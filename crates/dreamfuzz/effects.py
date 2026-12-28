import collections
import concurrent.futures
import json
import os
import pathlib
import random
import subprocess
import sys
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM", str(ROOT / "target/debug/dream"))
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP", ROOT / "target/effects"))
MODES = [["--debug"], ["--release"], ["--interp"], ["--release", "--small"]]
MOST_STEPS = 30000
MOST_LINES = 500
WIDE = 10
LETTERS = "abcdefghijklmnopqrstuvwxyz"

sys.setrecursionlimit(6000)


def wrapped(x):
    return (x + (1 << 63)) % (1 << 64) - (1 << 63)


class Signal(BaseException):
    pass


class Break(Signal):
    def __init__(self, label, value=None):
        self.label, self.value = label, value


class Continue(Signal):
    def __init__(self, label):
        self.label = label


class Return(Signal):
    def __init__(self, value):
        self.value = value


class Failed(Signal):
    def __init__(self, error):
        self.error = error


class Left(Signal):
    pass


class TooLong(Exception):
    pass


class Unsettled(Exception):
    pass


LEAVE = object()
CANCEL = object()
SYSTEM = {"T", "Alloc", "Io"}
CHANGES = {"assign", "add", "setn", "seta", "push", "regen", "lend", "nextelse", "pulled"}
ITERS = {"each", "moved", "gen", "range", "map", "filter", "take", "skip", "take_while", "skip_while", "step_by", "inspect", "chain", "zip", "flat_map", "dedup", "scan", "enumerate"}


class Error:
    def __init__(self, name, is_struct, variants):
        self.name, self.is_struct, self.variants = name, is_struct, variants


class Var:
    def __init__(self, name, ty, mut=False, region=0, fails=(), once=False, of=None, stamp=None):
        self.name, self.ty, self.mut, self.region = name, ty, mut, region
        self.fails, self.once, self.of, self.stamp = list(fails), once, of, stamp


class Fn:
    def __init__(self, name, kind, params, ret, needs, fails):
        self.name, self.kind, self.params, self.ret, self.needs, self.fails = name, kind, params, ret, needs, fails
        self.body, self.head, self.touch, self.callback = None, "", set(fails), None


class Method:
    def __init__(self, name, params, ret, needs=(), fails=(), body=None):
        self.name, self.params, self.ret, self.needs, self.fails, self.body = name, params, ret, list(needs), list(fails), body


class Handler:
    def __init__(self, name, service, variants, needs):
        self.name, self.service, self.variants, self.needs = name, service, variants, needs
        self.is_enum = len(variants) > 1
        self.methods, self.release = {}, None


class Trait:
    def __init__(self, name, needs, fails):
        self.name, self.needs, self.fails, self.kinds = name, needs, fails, []


class Ctx:
    def __init__(self, svcs, errors=(), ret=None):
        self.vars, self.svcs, self.errors, self.ret = [], set(svcs), list(errors), ret
        self.loops, self.lent, self.fixed = [], set(), set()
        self.yields = self.inside = self.closed = False
        self.region, self.stamp, self.depth = 0, 0, 0
        self.made, self.pulled = {}, set()
        self.keeps = False
        self.used = set()
        self.convert = True
        self.touch = set()

    def inner(self, **changes):
        c = Ctx.__new__(Ctx)
        c.__dict__.update(self.__dict__)
        c.vars, c.svcs, c.lent, c.loops, c.fixed = list(self.vars), set(self.svcs), set(self.lent), list(self.loops), set(self.fixed)
        c.depth = self.depth + 1
        for k, v in changes.items():
            setattr(c, k, v)
        if c.inside:
            c.vars = [v for v in c.vars if v.name != "f"]
        return c

    def of(self, ty, mut=False):
        return [v for v in self.vars if v.ty == ty and v.name not in self.lent and (not mut or v.mut and v.name not in self.fixed)]


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.names = 0
        self.texts = self.r.random() < 0.06
        self.tags = 0
        self.stamps = 0
        self.fns, self.handlers, self.traits = [], [], []
        self.fuel = 0
        self.errors = [self.error(k) for k in range(self.r.randint(2, 4))]
        self.tasks = self.r.random() < 0.4
        if self.tasks:
            self.errors.append(Error("Cancelled", False, [("Cancelled", [], False)]))
        self.calm = self.r.random() < 0.8
        self.froms = {}
        for a in self.errors:
            for b in self.errors:
                if a is not b and b.name != "Cancelled" and (b.name, a.name) not in self.froms and self.r.random() < 0.6:
                    self.froms[a.name, b.name] = [(self.r.randrange(len(b.variants)), self.r.randint(1, 99)) for _ in a.variants]
        self.services = {"T": [Method("t", [("tag", "i"), ("x", "i")], "u")]}
        for k in range(self.r.randint(2, 4)):
            self.services[f"S{k}"] = self.service(k)
        self.build()

    def name(self, start):
        self.names += 1
        return f"{start}{self.names}"

    def tag(self):
        self.tags += 1
        return self.tags

    def chance(self, p):
        return self.r.random() < p

    def error(self, k):
        r = self.r
        fields = lambda n: [r.choice(["i", "i", "y", "a", "t" if self.texts else "a"]) for _ in range(n)]
        if r.random() < 0.3:
            return Error(f"E{k}", True, [(f"E{k}", fields(r.choice([0, 1, 1, 2, 3])), True)])
        return Error(f"E{k}", False, [(f"V{k}{LETTERS[v]}", fields(r.choice([0, 0, 1, 1, 2, 3])), r.random() < 0.3) for v in range(r.randint(1, 4))])

    def service(self, k):
        r = self.r
        low = lambda: [s for s in (["T"] + (["S0"] if k else [])) if r.random() < 0.25]
        methods = [Method("get", [("x", "i")], "i", low())]
        if r.random() < 0.7:
            methods.append(Method("put", [("x", "i")], "u", low()))
        if r.random() < 0.6:
            methods.append(Method("hard", [("x", "i")], "i", low(), [e.name for e in r.sample(self.errors, r.randint(1, 2))]))
        apart = self.tasks and self.calm
        if r.random() < 0.4 and not apart:
            methods.append(Method("with", [("f", "f"), ("x", "i")], "i", low()))
        if r.random() < 0.4:
            methods.append(Method("name", [("x", "i")], "s", low() + ["Alloc"]))
        if r.random() < 0.3 and not apart:
            methods.append(Method("each", [("x", "i")], "g", low()))
        if r.random() < 0.3:
            methods.append(Method("wide", [("x", "i")], "b", low()))
        if r.random() < 0.5:
            hard = next((m for m in methods if m.name == "hard"), None)
            fails = [] if hard is None or r.random() < 0.5 else hard.fails
            m = Method("both", [("x", "i")], "i", sorted(set(methods[0].needs) | set(hard.needs if hard and fails else []) | {"T"}), fails)
            m.default = True
            methods.append(m)
        return methods

    def method(self, s, m):
        return next(x for x in self.services[s] if x.name == m)

    def lit(self):
        return ("lit", self.r.choice([0, 1, 2, 3, 5, 7, 10, 100, -1, -3, 1000003]))

    def small(self, c):
        v = c.of("i")
        if v and self.chance(0.7):
            return ("var", self.r.choice(v).name)
        return self.lit()

    def cond(self, c, d=1):
        r = self.r
        if d > 0 and r.random() < 0.15:
            return (r.choice(["and", "or"]), self.cond(c, d - 1), self.cond(c, d - 1))
        if r.random() < 0.6:
            return ("cmp", "==" if r.random() < 0.6 else "!=", ("bin", "&", self.int(c, d - 1), ("lit", r.choice([1, 1, 3, 7]))), ("lit", r.randint(0, 2)))
        return ("cmp", r.choice(["<", ">", "<=", ">="]), self.int(c, d - 1), self.lit())

    def can(self, c, needs):
        return set(needs) <= c.svcs

    def int(self, c, d=None):
        r = self.r
        if d is None:
            d = r.choice([0, 1, 1, 2])
        if d <= 0 or self.fuel <= 0 or c.depth > 7:
            return self.small(c)
        if r.random() < 0.04 and "T" in c.svcs and not c.inside:
            return self.relay(c, d, "i")
        for _ in range(4):
            made = self.int_try(c, d, r.random())
            if made:
                return made
        return ("bin", r.choice(["+", "-", "*", "^"]), self.int(c, d - 1), self.int(c, d - 1))

    def relay(self, c, d, ty):
        r = self.r
        self.fuel -= 1
        way = r.choice(["through", "passes", "relays", "tries", "twice", "kept"])
        if way == "kept" and "Alloc" not in c.svcs:
            way = "tries"
        may = [e.name for e in self.errors]
        errors = [] if way == "kept" else may if r.random() < 0.8 else []
        inner = c.inner(errors=errors, ret=ty, loops=[], yields=False, inside=False, closed=True, convert=False)
        if way == "kept":
            inner.vars = [Var(v.name, v.ty, False, v.region) for v in inner.vars if v.ty == "i" and not v.name.startswith(("self.", "hs"))]
            inner.svcs &= {"T"}
        if way == "through":
            inner.touch = set(may)
        body = self.block_in(inner, r.randint(0, 2), ty, bool(errors) and r.random() < 0.8)
        fails = sorted(self.escapes(body))
        return self.handled(c, d, ("relay", way, self.tag(), ("closure", None, body)), fails, ty)

    def int_try(self, c, d, k):
        r = self.r
        if k < 0.18:
            return ("bin", r.choice(["+", "-", "*", "^", "&"]), self.int(c, d - 1), self.int(c, d - 1))
        if k < 0.36:
            s = r.choice(sorted(c.svcs - SYSTEM) or [None])
            if s is None:
                return None
            m = r.choice([m for m in self.services[s] if m.ret == "i" and not (c.basic and hasattr(m, "default"))])
            return self.of_service(c, d, s, m)
        if k < 0.60:
            return self.of_fn(c, d, "i")
        if k < 0.66:
            return ("ifx", self.cond(c), self.block(c, r.randint(0, 1), "i"), self.block(c, r.randint(0, 1), "i"))
        if k < 0.71:
            return self.block(c, r.randint(1, 3), "i")
        if k < 0.80:
            v = c.of("c")
            if v:
                v = r.choice(v)
                return self.handled(c, d, ("clo", v.name, self.int(c, d - 1)), v.fails, "i", v.ty_e if hasattr(v, "ty_e") else False)
            return None
        if k < 0.86:
            v = c.of("g", True)
            if v:
                v = r.choice(v)
                c.pulled.add(v.name)
                return ("nextelse", v.name, self.block(c, 0, "i"))
            return None
        if k < 0.88:
            v = c.of("g", True)
            if v:
                v = r.choice(v)
                c.pulled.add(v.name)
                return ("pulled", v.name)
            return ("drain", self.iter(c, d - 1), r.randint(0, 3)) if self.fuel > 0 else None
        if k < 0.90:
            v = c.of("b")
            if v:
                v = r.choice(v)
                return ("bn", v.name) if r.random() < 0.5 else ("ba", v.name, r.randrange(9))
            return None
        if k < 0.93:
            v = c.of("s") + c.of("v")
            if v:
                v = r.choice(v)
                return ("len", v.name) if v.ty == "s" or r.random() < 0.5 else ("total", v.name)
            return None
        if k < 0.97:
            o = self.opt(c, d - 1)
            return ("orelse", o, self.arm(c, "i")) if o else None
        if k > 0.985 and "Io" in c.svcs and self.fuel > 0:
            return self.beside(c, d)
        return ("fold", self.iter(c, d - 1)) if self.fuel > 0 else None

    def nap(self, c):
        return ("do", self.handled(c, 1, ("nap", self.r.randint(1, 9999)), ["Cancelled"], "u"))

    def task(self, c, ty, may):
        r = self.r
        fixed = [Var(v.name, v.ty, False, v.region) for v in c.vars if v.ty not in "cg"]
        shared = set(c.svcs) if self.calm else c.svcs & SYSTEM
        inner = c.inner(svcs=shared, vars=fixed, errors=[e for e in may if r.random() < 0.6], ret="i" if ty else "u", loops=[], yields=False, inside=False, closed=True, convert=False)
        body = [self.nap(inner)]
        for _ in range(r.randint(1, 3)):
            body += self.busy(inner) if r.random() < 0.4 else self.stmts(inner, 1)
            if r.random() < 0.5:
                body.append(self.nap(inner))
        made = ("closure", None, ("block", body, self.int(inner) if ty else None))
        return made, self.escapes(made[2])

    def beside(self, c, d):
        r = self.r
        self.fuel -= 1
        may = [e.name for e in self.errors]
        k = r.random()
        if k < 0.4:
            a, x = self.task(c, "i", may)
            b, y = self.task(c, "i", may)
            return self.handled(c, d, ("duo", a, b), sorted(x | y), "i")
        if k < 0.75:
            spawned, fails = [], set()
            for _ in range(r.randint(1, 2)):
                a, x = self.task(c, None, sorted(fails) if spawned else may)
                spawned.insert(0, a)
                fails |= x
            a, x = self.task(c, "i", may)
            _, stmts, tail = a[2]
            for a in spawned:
                stmts.insert(0, ("spawn", a))
            return self.handled(c, d, ("scope", ("closure", None, ("block", stmts, tail))), sorted(fails | x), "i")
        n = self.name("t")
        a, x = self.task(c, "i", may)
        shared = set(c.svcs) if self.calm else c.svcs & SYSTEM
        inner = c.inner(svcs=shared, vars=[Var(v.name, v.ty, False, v.region) for v in c.vars if v.ty not in "cg"], inside=True, loops=[], yields=False, closed=True)
        stmts = self.stmts(inner, r.randint(0, 2)) + ([self.nap(inner)] if r.random() < 0.7 else [])
        return ("block", [("begin", n, a, ("block", stmts, None), r.random() < 0.4)], self.handled(c, d, ("wait", n), sorted(x), "i"))

    def opt(self, c, d):
        r = self.r
        made = self.of_fn(c, d, "o") if r.random() < 0.6 else None
        if made:
            return made
        return ("ifo", self.cond(c), self.int(c, d))

    def big(self, c, d):
        r = self.r
        if self.fuel > 0 and r.random() < 0.1 and "T" in c.svcs and not c.inside and c.depth < 6:
            return self.relay(c, d, "b")
        v = c.of("b")
        if v and r.random() < 0.3:
            return ("var", r.choice(v).name)
        if r.random() < 0.6 and self.fuel > 0:
            made = self.of_fn(c, d, "b")
            if made:
                return made
            for s in r.sample(sorted(c.svcs - SYSTEM), len(c.svcs - SYSTEM)):
                m = [m for m in self.services[s] if m.name == "wide"]
                if m:
                    made = self.of_service(c, d, s, m[0])
                    if made:
                        return made
        return ("big", self.int(c, d - 1), self.int(c, d - 1))

    def text(self, c, d, leaves=False):
        r = self.r
        if leaves:
            c = c.inner(svcs=c.svcs & SYSTEM)
        if r.random() < 0.6:
            made = self.of_fn(c, d, "s")
            if made:
                return made
            for s in sorted(c.svcs - SYSTEM):
                m = [m for m in self.services[s] if m.name == "name"]
                if m and r.random() < 0.5:
                    made = self.of_service(c, d, s, m[0])
                    if made:
                        return made
        return ("text", r.choice(["", "a", "bcd", "x" * 30]), self.small(c))

    def of_service(self, c, d, s, m):
        if not self.can(c, m.needs):
            return None
        fails = list(m.fails)
        if m.name == "with":
            if self.fuel <= 0:
                return None
            inner = c.inner(svcs=c.svcs & {"T"} if c.top else set(), vars=[v for v in c.vars if v.ty not in "cg"])
            f, extra = self.closure(inner, [e.name for e in self.errors])
            fails = sorted(set(extra))
            args = [f, self.int(c, d - 1)]
        else:
            args = [self.int(c, d - 1)]
        return self.handled(c, d, ("svc", s, m.name, args), fails, m.ret)

    def of_fn(self, c, d, ret):
        r = self.r
        fns = [f for f in self.fns if f.ret == ret and f.kind in ("fn", "hof", "drive") and not (f.needs - c.svcs) & SYSTEM]
        if not fns or self.fuel <= 0:
            return None
        f = r.choice(fns[-6:])
        lacks = sorted(f.needs - c.svcs)
        if lacks and ret == "s":
            return None
        if lacks:
            return self.under(c, d, f, lacks, ret)
        self.fuel -= 1
        return self.called(c, d, f)

    def called(self, c, d, f):
        r = self.r
        args, fails, before = [], list(f.fails), []
        for name, ty in f.params:
            if ty == "f":
                bad = f.touch | c.touch if f.callback == "plain" else set()
                may = [e.name for e in self.errors if e.name not in bad]
                if f.callback == "named":
                    may = f.named
                v = [v for v in c.of("c") if not v.fails and not v.once] if f.callback != "named" else []
                if v and r.random() < 0.3:
                    args.append(("var", r.choice(v).name))
                    c.touch |= f.touch
                    continue
                clo, extra = self.closure(c, may)
                c.touch |= f.touch
                args.append(clo)
                if f.callback != "named":
                    fails = sorted(set(fails) | set(extra))
            elif ty == "b":
                args.append(self.big(c, 0))
            elif ty == "j":
                kind = r.choice(f.trait.kinds)
                n = self.name("j")
                before.append(("letj", n, ("make", kind, [self.big(c, 0) if t == "b" else self.int(c, d - 1) for _, t in kind.variants[0][1]])))
                args.append(("lend", n))
            else:
                args.append(self.int(c, d - 1))
        made = self.handled(c, d, ("call", f.name, args), fails, f.ret)
        return ("block", before, made) if before else made

    def under(self, c, d, f, lacks, ret):
        inner = c.inner()
        stmts = []
        self.fuel -= 1
        for s in lacks:
            p = self.provide(inner, s)
            if not p:
                return None
            stmts.append(p)
        return ("block", stmts, self.called(inner, d, f))

    def converts(self, c, e):
        if e in c.errors:
            return e
        if not c.convert:
            return None
        ways = [b for b in c.errors if (e, b) in self.froms and e not in c.errors]
        return ways[0] if len(ways) == 1 else None

    def handled(self, c, d, call, fails, ret, generic=False):
        r = self.r
        if not fails:
            return call
        ways = {e: self.converts(c, e) for e in fails}
        can = all(ways.values()) and not c.inside
        k = r.random()
        if can and k < 0.45:
            c.used.update(ways.values())
            return ("prop", call, dict(ways))
        if k < 0.6 or generic:
            return ("else", call, list(fails), self.arm(c, ret))
        if k < 0.72 and can and len(fails) > 1:
            c.used.update(ways.values())
            return ("refail", call, dict(ways), self.name("e"))
        if k < 0.80 and ret in "ibo":
            return ("try", call, list(fails), self.name("v"), self.arms(c, fails, ret))
        return ("catch", call, list(fails), self.arms(c, fails, ret))

    def arm(self, c, ty, names=()):
        r = self.r
        inner = c.inner()
        inner.vars += names
        if r.random() < 0.3:
            end = self.leaving(inner)
            if end:
                return ("block", self.stmts(inner, r.randint(0, 1)) + [end], None)
        return self.block_in(inner, r.randint(0, 1) if self.fuel > 0 else 0, ty)

    def arms(self, c, fails, ret):
        r = self.r
        arms, left = [], list(fails)
        r.shuffle(left)
        while left:
            k = r.random()
            if k < 0.12 and arms:
                arms.append((("wild",), self.arm(c, ret)))
                return arms
            if k < 0.25:
                n = self.name("e")
                ways = {e: self.converts(c, e) for e in (left if len(left) == 1 else fails)}
                if all(ways.values()) and not c.inside and r.random() < 0.7:
                    c.used.update(ways.values())
                    arms.append((("whole", n), ("block", self.stmts(c.inner(), r.randint(0, 1)) + [("again", n, ways)], None)))
                else:
                    arms.append((("whole", n), self.arm(c, ret)))
                return arms
            e = left.pop()
            error = self.error_of(e)
            if k < 0.45 and len(fails) > 1:
                n = self.name("e")
                way = self.converts(c, e)
                if way and not c.inside and r.random() < 0.7:
                    c.used.add(way)
                    arms.append((("typed", n, e), ("block", self.stmts(c.inner(), r.randint(0, 1)) + [("again", n, {e: way})], None)))
                else:
                    arms.append((("typed", n, e), self.arm(c, ret)))
                continue
            for v, (vname, fields, record) in enumerate(error.variants):
                binds = [self.name("p") for _ in fields]
                arms.append((("variant", e, v, binds), self.arm(c, ret, [Var(b, "i" if k == "i" else "p" + k) for b, k in zip(binds, fields)])))
        return arms

    def error_of(self, name):
        return next(e for e in self.errors if e.name == name)

    def made_error(self, c):
        e = self.error_of(self.r.choice(c.errors))
        v = self.r.randrange(len(e.variants))
        return ("error", e.name, v, [("lit", self.r.randint(0, 5)) if k == "t" else self.int(c, 1) for k in e.variants[v][1]])

    def leaving(self, c):
        r = self.r
        ways = []
        if c.loops:
            ways += ["break", "continue"]
        if c.ret and not c.inside:
            ways.append("return")
        if c.errors and not c.inside:
            ways += ["fail", "fail"]
        if c.yields and not c.inside:
            ways.append("return")
        if not ways:
            return None
        k = r.choice(ways)
        if k in ("break", "continue"):
            label, ty = r.choice(c.loops) if r.random() < 0.4 else c.loops[-1]
            if k == "break":
                return ("break", label, self.value(c, ty) if ty else None)
            return ("continue", label)
        if k == "return":
            if c.yields:
                return ("return", None)
            if c.ret in ("s", "v") and c.region:
                return None
            return ("return", self.value(c, c.ret, 2, True))
        e = self.made_error(c)
        c.used.add(e[1])
        return ("fail", e)

    def value(self, c, ty, d=2, leaves=False):
        if ty == "i":
            return self.int(c, d)
        if ty == "b":
            return self.big(c, d)
        if ty == "o":
            o = self.opt(c, d)
            return o
        if ty == "s":
            return self.text(c, d, leaves)
        return None

    def block(self, c, n, ty):
        return self.block_in(c.inner(), n, ty)

    def block_in(self, c, n, ty, busy=False):
        stmts = self.busy(c) if busy else []
        stmts += self.stmts(c, n)
        return ("block", stmts, None if ty in (None, "u") else self.value(c, ty, 1, True))

    def closure(self, c, may):
        r = self.r
        n = self.name("k")
        inner = c.inner(errors=may if r.random() < 0.5 else [], ret="i", loops=[], yields=False, inside=False, closed=True, convert=False, used=set())
        inner.vars.append(Var(n, "i"))
        body = self.block_in(inner, r.randint(0, 3), "i", bool(inner.errors) and r.random() < 0.5)
        return ("closure", n, body), sorted(self.escapes(body))

    def escapes(self, e):
        if not isinstance(e, (tuple, list)):
            return set()
        out = set()
        match e:
            case ("closure", *_):
                return out
            case ("fail", ("error", name, *_)):
                out.add(name)
            case ("prop" | "refail", _, ways, *_) | ("again", _, ways):
                out.update(ways.values())
        for x in e:
            out |= self.escapes(x)
        return out

    def mentioned(self, e, out):
        if isinstance(e, (tuple, list)):
            for x in e:
                self.mentioned(x, out)
        elif isinstance(e, str):
            out.add(e)
        return out

    def changed(self, e, out):
        if isinstance(e, (tuple, list)):
            if len(e) > 1 and isinstance(e[0], str) and e[0] in CHANGES and isinstance(e[1], str):
                out.add(e[1])
            for x in e:
                self.changed(x, out)
        return out

    def hold(self, c, e):
        names, changed = self.mentioned(e, set()), self.changed(e, set())
        for v in c.vars:
            if v.name in changed or v.name in names and v.ty == "c" and v.name == "f":
                c.lent.add(v.name)
            elif v.name in names:
                c.fixed.add(v.name)

    def handler_value(self, c, h):
        r = self.r
        inner = c.inner()
        inner.depth = c.depth
        lend = []
        def make(v):
            name, fields = h.variants[v]
            for _, ty in fields:
                if ty == "m":
                    free = [x for x in inner.of("i", True) if not x.name.startswith("self.")]
                    if not free:
                        return None
                    lend.append(r.choice(free).name)
                    inner.lent.add(lend[-1])
            lends = iter(lend)
            out = []
            for _, ty in fields:
                if ty == "m":
                    out.append(("lend", next(lends)))
                elif ty == "v":
                    out.append(("list", []))
                elif ty == "b":
                    out.append(self.big(inner, 0))
                else:
                    out.append(self.int(inner, 1))
            return ("variant", h, v, out)
        if h.is_enum:
            a, b = r.sample(range(len(h.variants)), 2)
            x, y = make(a), make(b)
            made = ("ifx", self.cond(c), ("block", [], x), ("block", [], y))
        else:
            made = make(0)
            if made is None:
                return None
        return made, lend

    def provide(self, c, s):
        r = self.r
        hs = [h for h in self.handlers if h.service == s and set(h.needs) <= c.svcs]
        r.shuffle(hs)
        for h in hs:
            made = self.handler_value(c, h)
            if made is None:
                continue
            value, lend = made
            c.lent |= set(lend)
            c.svcs.add(s)
            if s == "T":
                c.top = c.top and h.needs <= {"T"}
            self.stamps += 1
            c.stamp = self.stamps
            return ("provide", s, value)
        return None

    def gens(self, c):
        return [f for f in self.fns if f.kind == "gen" and f.needs <= c.svcs and c.made.get(f.name, c.stamp) == c.stamp]

    def closures_in(self, it):
        if it[0] in ("moved", "gen", "range", "each"):
            return []
        return [x for x in it[2:] if it[0] not in ("chain", "zip", "flat_map")] + [y for x in it[1:] if isinstance(x, tuple) and x[0] in ITERS for y in self.closures_in(x)]

    def iter(self, c, d):
        r = self.r
        made = None
        gens = self.gens(c)
        k = r.random()
        v = [v for v in c.of("g", True) if v.name not in c.pulled]
        if v and k < 0.25 and not c.loops and not c.closed:
            v = r.choice(v)
            c.vars.remove(v)
            made = ("moved", v.name)
        elif gens and k < 0.85:
            f = r.choice(gens[-5:])
            c.made[f.name] = c.stamp
            made = ("gen", f.name, [self.int(c, d) for _ in f.params])
        else:
            made = ("range", r.randint(0, 5))
        while self.fuel > 0 and r.random() < 0.35:
            self.fuel -= 1
            k = r.choice(["map", "filter", "take", "skip", "take_while", "skip_while", "step_by", "inspect", "chain", "zip", "flat_map", "dedup", "scan", "enumerate"])
            if k in ("take", "skip"):
                made = (k, made, r.randint(0, 3))
            elif k == "step_by":
                made = (k, made, r.randint(1, 3))
            elif k in ("dedup", "enumerate"):
                made = (k, made)
            elif k in ("chain", "zip"):
                other = self.iter(c, d - 1) if d > 0 else ("range", 3)
                made = (k, made, other)
            elif k == "flat_map":
                if not gens:
                    continue
                f = r.choice(gens[-5:])
                c.made[f.name] = c.stamp
                n = self.name("k")
                made = (k, made, n, ("gen", f.name, [("bin", "&", ("var", n), ("lit", 3)) for _ in f.params]))
            else:
                n = self.name("k")
                inner = c.inner(vars=[v for v in c.vars if not (c.keeps and (v.name.startswith("self.") or v.name.startswith("hs")))], errors=[], ret=None, loops=[], yields=False, inside=True, closed=True, convert=False)
                inner.vars.append(Var(n, "i"))
                size = r.randint(0, 2)
                if k in ("map", "inspect"):
                    made = (k, made, n, self.block_in(inner, size, "i" if k == "map" else "u"))
                elif k == "scan":
                    m = self.name("k")
                    inner.vars.append(Var(m, "i", True))
                    made = (k, made, m, n, ("block", self.stmts(inner, size) + [("assign", m, ("bin", "+", ("var", m), ("var", n)))], ("ifo", self.cond(inner), ("var", m))))
                else:
                    made = (k, made, n, self.stmts(inner, size), self.cond(inner))
        return made

    def stmts(self, c, n):
        out = []
        for _ in range(n):
            if self.fuel <= 0:
                break
            self.fuel -= 1
            made = self.stmt(c)
            if made:
                out.append(made)
        return out

    def busy(self, c):
        r = self.r
        made = []
        for k in range(r.randint(1, 3)):
            made.append(self.stmt_try(c, 0.6) if r.random() < 0.6 else self.stmt_try(c, 0.73))
            if r.random() < 0.6:
                inner = c.inner()
                end = self.leaving(inner)
                if end:
                    made.append(("if", self.cond(c, 0), ("block", [end], None), None))
        return [x for x in made if x]

    def stmt(self, c):
        for _ in range(5):
            made = self.stmt_try(c, self.r.random())
            if made:
                return made
        return ("trace", self.tag(), self.int(c, 1)) if "T" in c.svcs else None

    def stmt_try(self, c, k):
        r = self.r
        if k < 0.12:
            return ("trace", self.tag(), self.int(c)) if "T" in c.svcs else None
        if k < 0.19:
            ty = r.choice("iiiib") if "Alloc" not in c.svcs else r.choice("iiibssv")
            if ty == "v":
                value = ("list", [self.int(c, 1) for _ in range(r.randint(0, 2))])
            else:
                value = self.value(c, ty)
            mut = r.random() < 0.7
            n = self.name("x")
            c.vars.append(Var(n, ty, mut, c.region))
            return ("let", n, ty, mut, value)
        if k < 0.27:
            v = c.of("i", True)
            if v:
                v = r.choice(v)
                return ("assign", v.name, self.int(c)) if r.random() < 0.6 else ("add", v.name, self.small(c))
            return None
        if k < 0.30:
            v = c.of("b", True) + c.of("s", True) + c.of("v", True)
            v = [x for x in v if x.ty == "b" or (x.region == c.region and "Alloc" in c.svcs)]
            if not v:
                return None
            v = r.choice(v)
            if v.ty == "b":
                return ("setn", v.name, self.int(c)) if r.random() < 0.5 else ("seta", v.name, r.randrange(9), self.int(c))
            return ("push", v.name, v.ty, self.small(c))
        if c.depth > 5:
            return None
        if k < 0.45:
            inner = c.inner()
            end = self.leaving(inner) if r.random() < 0.75 else None
            if end:
                return ("if", self.cond(c), ("block", self.stmts(inner, r.randint(0, 1)) + [end], None), None)
            other = self.block(c, r.randint(1, 2), None) if r.random() < 0.4 else None
            return ("if", self.cond(c), self.block_in(inner, r.randint(1, 3), None), other)
        if k < 0.54:
            return self.loop(c)
        if k < 0.66:
            inner = c.inner(inside=True, loops=[], yields=False)
            body = self.stmts(inner, r.randint(1, 3))
            return ("defer", ("block", body, None)) if body else None
        if k < 0.76:
            s = r.choice(sorted(self.services))
            if s == "T" and "T" not in c.svcs:
                return None
            if r.random() < 0.5:
                inner = c.inner()
                p = self.provide(inner, s)
                return ("do", ("block", [p] + self.stmts(inner, r.randint(1, 4)), None)) if p else None
            return self.provide(c, s)
        if k < 0.79:
            if "Alloc" not in c.svcs and r.random() < 0.8:
                return None
            self.stamps += 1
            inner = c.inner(region=self.stamps, stamp=self.stamps)
            inner.svcs.add("Alloc")
            return ("do", ("block", [("alloc", r.choice(["Arena {}", "Heap {}", "Arena(4.kib)"]))] + self.stmts(inner, r.randint(1, 4)), None))
        if k < 0.84:
            if c.closed:
                return None
            f, fails = self.closure(c, [e.name for e in self.errors])
            n = self.name("c")
            self.hold(c, f)
            c.vars.append(Var(n, "c", fails=fails))
            return ("letc", n, f)
        if k < 0.89:
            gens = self.gens(c)
            old = [v for v in c.of("g", True) if v.stamp == c.stamp]
            if old and r.random() < 0.4 and not c.closed:
                v = r.choice(old)
                return ("regen", v.name, ("gen", v.of.name, [self.int(c, 1) for _ in v.of.params]))
            if not gens:
                return None
            f = r.choice(gens[-5:])
            c.made[f.name] = c.stamp
            n = self.name("it")
            made = ("letg", n, ("gen", f.name, [self.int(c, 1) for _ in f.params]))
            c.vars.append(Var(n, "g", True, of=f, stamp=c.stamp))
            return made
        if k < 0.95 and c.yields and not c.inside:
            return ("yield", self.int(c))
        if "Io" in c.svcs and r.random() < 0.6:
            if r.random() < 0.4:
                return self.nap(c)
            if self.fuel <= 0:
                return None
            x = self.name("x")
            made = ("let", x, "i", True, self.beside(c, 1))
            c.vars.append(Var(x, "i", True))
            return made
        s = r.choice(sorted(c.svcs - SYSTEM) or [None])
        if s and r.random() < 0.6:
            m = [m for m in self.services[s] if m.name == "put"]
            if m and self.can(c, m[0].needs):
                return ("do", ("svc", s, "put", [self.int(c)]))
        made = self.of_fn(c, 1, "u")
        return ("do", made) if made else None

    def loop(self, c):
        r = self.r
        label = self.name("l")
        k = r.random()
        if k < 0.35:
            i = self.name("i")
            inner = c.inner()
            inner.loops.append((label, None))
            inner.vars.append(Var(i, "i"))
            return ("for", label, i, ("range", r.randint(1, 4)), self.block_in(inner, r.randint(1, 4), None, r.random() < 0.4))
        if k < 0.7:
            i = self.name("i")
            inner = c.inner()
            ways = [(s, m) for s in sorted(c.svcs - SYSTEM) for m in self.services[s] if m.name == "each" and self.can(c, m.needs) and c.made.get(s, c.stamp) == c.stamp]
            if ways and c.top and r.random() < 0.4:
                s, m = r.choice(ways)
                c.made[s] = c.stamp
                it = ("each", s, [self.int(c, 1)])
                inner.svcs &= SYSTEM
                inner.vars = [v for v in inner.vars if v.ty not in "cg"]
            else:
                it = self.iter(c, 1)
            inner.loops.append((label, None))
            inner.vars.append(Var(i, "i"))
            self.hold(inner, self.closures_in(it))
            return ("for", label, i, it, self.block_in(inner, r.randint(1, 4), None, r.random() < 0.4))
        w = self.name("w")
        c.vars.append(Var(w, "i"))
        inner = c.inner()
        if k < 0.8:
            inner.loops.append((label, None))
            return ("while", label, w, r.randint(1, 4), self.block_in(inner, r.randint(1, 4), None, r.random() < 0.4))
        v = c.of("g", True)
        if k < 0.9 and v:
            v = r.choice(v)
            c.pulled.add(v.name)
            x = self.name("x")
            inner.loops.append((label, None))
            inner.vars.append(Var(x, "i"))
            return ("pull", label, w, v.name, x, r.randint(1, 5), self.block_in(inner, r.randint(1, 3), None))
        ty = r.choice("iib")
        inner.loops.append((label, ty))
        x = self.name("x")
        end = self.block(c, 0, ty)
        made = ("loop", label, w, r.randint(1, 4), end, self.block_in(inner, r.randint(1, 4), None, r.random() < 0.4), x, ty)
        c.vars.append(Var(x, ty))
        return made

    def ctx(self, svcs, errors=(), ret=None):
        c = Ctx(svcs, errors, ret)
        c.top, c.basic = True, False
        return c

    def handler(self, s, k):
        r = self.r
        name = f"H{s}{LETTERS[k]}"
        if s == "T":
            needs = {"T"}
        elif s == "S0":
            needs = {"T"} | {x for x in ("S0", "Alloc") if r.random() < 0.4 and k}
        else:
            needs = {"T"} | {x for x in ["Alloc", *self.services] if r.random() < 0.35 and (k or x < s)}
        shape = r.random()
        types = lambda n: [r.choice("iiimb" + ("v" if "Alloc" in needs else "")) for _ in range(n)]
        if k == 0:
            types = lambda n: ["i"] * n
        if shape < 0.2 and k and not any(m.name == "each" for m in self.services[s]):
            variants = [(f"{name}{LETTERS[v]}", [(f"{name.lower()}{LETTERS[v]}{i}", r.choice("iib")) for i in range(r.randint(0, 3))]) for v in range(r.randint(2, 3))]
        else:
            n = 0 if shape < 0.35 else r.choice([1, 1, 2, 3, 8])
            variants = [(name, [(f"a{i}", t) for i, t in enumerate(types(n))])]
        h = Handler(name, s, variants, needs)
        self.handlers_method(h)
        return h

    def handlers_method(self, h):
        r = self.r
        for m in self.services[h.service]:
            if m.body or getattr(m, "default", False) and r.random() < 0.6:
                continue
            reads = r.random() < 0.3 and m.ret != "g"
            bodies = []
            for vname, fields in h.variants:
                c = self.ctx(h.needs | set(m.needs), m.fails, m.ret)
                c.touch = set(m.fails)
                if "Alloc" in m.needs:
                    c.region = 1
                self.enter(c, h, fields, reads)
                for n, ty in m.params:
                    c.vars.append(Var(n, "c" if ty == "f" else ty))
                self.fuel = 6 if h.service != "T" else 2
                if m.ret == "g":
                    c.yields = c.keeps = True
                    bodies.append(self.yielding(c))
                    continue
                bodies.append(self.block_in(c, r.randint(0, 3 if h.service != "T" else 1), m.ret, m.name == "hard" and r.random() < 0.7))
                if h.service == "T":
                    bodies[-1][1].append(("say", ("bin", "+", ("var", "tag"), ("lit", 1000 * r.randint(0, 3))), ("bin", r.choice("+^"), ("var", "x"), self.small(c))))
            h.methods[m.name] = (reads, bodies)
        if r.random() < 0.5:
            reads = r.random() < 0.3
            bodies = []
            for vname, fields in h.variants:
                c = self.ctx(h.needs)
                c.inside = True
                c.region = 1
                self.enter(c, h, fields, reads)
                self.fuel = 4
                bodies.append(self.block_in(c, r.randint(1, 3), None))
            h.release = (reads, bodies)

    def enter(self, c, h, fields, reads):
        for n, ty in fields:
            c.vars.append(Var(n if h.is_enum else f"self.{n}", {"m": "i"}.get(ty, ty), not reads and not (ty == "v" and c.region)))

    def yielding(self, c):
        r = self.r
        body = (self.busy(c) if r.random() < 0.6 else []) + self.stmts(c, r.randint(0, 2))
        for _ in range(r.randint(1, 2)):
            inner = c.inner()
            if r.random() < 0.7:
                label, i = self.name("l"), self.name("i")
                inner.loops.append((label, None))
                inner.vars.append(Var(i, "i"))
                it = self.iter(c, 1) if r.random() < 0.3 else ("range", r.randint(1, 4))
                body.append(("for", label, i, it, ("block", (self.busy(inner) if r.random() < 0.6 else []) + self.stmts(inner, r.randint(0, 2)) + [("yield", self.int(inner))] + self.stmts(inner, r.randint(0, 2)), None)))
            else:
                body.append(("yield", self.int(c)))
            body += self.stmts(c, r.randint(0, 1))
        return ("block", body, None)

    def function(self, k):
        r = self.r
        kind = r.choice(["fn", "fn", "fn", "rec", "gen", "gen", "hof", "hof", "drive"])
        if kind == "drive" and not self.traits:
            kind = "fn"
        needs = {"T"} | {s for s in [*self.services, "Alloc"] if r.random() < 0.45}
        if self.tasks and r.random() < 0.6:
            needs.add("Io")
        fails = [] if kind == "gen" or r.random() < 0.3 else [e.name for e in r.sample(self.errors, r.choice([1, 1, 2, min(3, len(self.errors))]))]
        ret = r.choice("iiiiuob" + ("ss" if "Alloc" in needs else ""))
        params = [(self.name("a"), "i") for _ in range(r.randint(0, 3))]
        if r.random() < 0.2:
            params.append((self.name("a"), "b"))
        repeats = kind == "rec"
        if repeats:
            kind = "fn"
            params.insert(0, (self.name("a"), "i"))
        f = Fn(f"f{k}", kind, params, ret, needs, fails)
        f.inline = r.choice(["", "", "@noinline\n"])
        if kind == "gen":
            f.name, f.ret, f.params = f"g{k}", "g", [(self.name("a"), "i") for _ in range(r.randint(0, 2))]
        c = self.ctx(needs, fails, f.ret)
        c.touch = set(fails)
        c.vars = [Var(n, ty) for n, ty in f.params]
        c.yields = kind == "gen"
        if kind == "drive":
            f.trait = r.choice(self.traits)
            needs |= f.trait.needs
            c.svcs |= f.trait.needs
            f.params.append(("j", "j"))
            f.head = f"<J: {f.trait.name}>"
        if kind == "hof":
            f.callback = r.choice(["plain", "plain", "named", "once"])
            v = Var("f", "c")
            if f.callback == "named":
                f.named = [e.name for e in r.sample(self.errors, r.randint(1, 2))]
                v.fails = f.named
            f.params.insert(r.randint(0, len(f.params)), ("f", "f"))
            if f.callback != "once":
                c.vars.append(v)
        self.fuel = r.choice([6, 10, 16])
        n = r.randint(1, 5)
        if kind == "gen":
            f.body = self.yielding(c)
        elif f.callback == "once":
            body = self.stmts(c, r.randint(0, 3))
            x = self.name("x")
            body.append(("let", x, "i", True, ("clo", "f", self.int(c, 1))))
            c.vars.append(Var(x, "i", True))
            f.body = ("block", body + self.stmts(c, r.randint(0, 2)), self.value(c, ret) if ret != "u" else None)
            f.touch |= c.touch
        elif kind == "drive":
            body = self.stmts(c, r.randint(0, 2))
            for _ in range(r.randint(1, 3)):
                x = self.name("x")
                body.append(("let", x, "i", True, self.handled(c, 1, ("go", self.int(c, 1)), f.trait.fails, "i")))
                c.vars.append(Var(x, "i", True))
                body += self.stmts(c, r.randint(0, 1))
            f.body = ("block", body, self.value(c, ret) if ret != "u" else None)
        else:
            if repeats:
                self.fns.append(f)
                n0 = params[0][0]
                stop = self.value(c, ret, 0) if ret != "u" else None
                below = ("call", f.name, [("bin", "-", ("var", n0), ("lit", 1))] + [self.big(c, 0) if t == "b" else self.small(c) for _, t in params[1:]])
                self.fns.pop()
                head = [("if", ("or", ("cmp", "<", ("var", n0), ("lit", 1)), ("cmp", ">", ("var", n0), ("lit", 3))), ("block", [("return", stop)], None), None)]
                head += self.busy(c) if r.random() < 0.7 else []
                x = self.name("x")
                call = self.handled(c, 1, below, fails, ret)
                if ret == "u":
                    head.append(("do", call))
                elif ret == "o":
                    head.append(("let", x, "i", True, ("orelse", call, ("block", [], ("lit", 0)))))
                    c.vars.append(Var(x, "i", True))
                else:
                    head.append(("let", x, ret, True, call))
                    c.vars.append(Var(x, ret, True, c.region))
                rest = self.block_in(c, r.randint(0, 2), ret)
                f.body = ("block", head + rest[1], rest[2])
            else:
                f.body = self.block_in(c, n, ret, r.random() < 0.7)
            f.touch |= c.touch
        return f

    def trait(self, k):
        r = self.r
        needs = {"T"} | {s for s in self.services if r.random() < 0.4}
        t = Trait(f"W{k}", needs, [e.name for e in r.sample(self.errors, r.randint(0, 2))])
        for i in range(2):
            h = Handler(f"J{k}{LETTERS[i]}", None, [(f"J{k}{LETTERS[i]}", [(f"a{x}", r.choice("iib")) for x in range(r.randint(0, 3))])], needs)
            c = self.ctx(needs, t.fails, "i")
            self.enter(c, h, h.variants[0][1], False)
            c.vars.append(Var("x", "i"))
            self.fuel = 8
            h.methods["go"] = (False, [self.block_in(c, r.randint(1, 4), "i", r.random() < 0.5)])
            t.kinds.append(h)
        return t

    def build(self):
        r = self.r
        for s, methods in self.services.items():
            for m in methods:
                if getattr(m, "default", False):
                    c = self.ctx(set(m.needs) | {s}, m.fails, "i")
                    c.basic = True
                    c.vars.append(Var("x", "i"))
                    self.fuel = 4
                    m.body = self.block_in(c, r.randint(0, 2), "i")
                    body = m.body
                    m.body, m.default = None, body
        order = [("handler", s, 0) for s in self.services]
        rest = [("handler", s, k) for s in self.services for k in (range(1, r.randint(2, 4)) if s != "T" else range(1, 3))]
        rest += [("fn", k) for k in range(r.randint(4, 9))] + [("trait", k) for k in range(r.randint(0, 2))]
        r.shuffle(rest)
        for what in order + rest:
            if what[0] == "handler":
                self.handlers.append(self.handler(*what[1:]))
            elif what[0] == "fn":
                self.fns.append(self.function(what[1]))
            else:
                self.traits.append(self.trait(what[1]))
        self.hashed = r.random() < 0.3
        c = self.ctx({"T", "Alloc"} | ({"Io"} if self.tasks else set()))
        zero = Var("zero", "i")
        c.vars.append(zero)
        body = []
        self.fuel = 60
        for s in self.services:
            if s != "T":
                body.append(self.provide(c, s))
        for f in self.fns[-7:] + self.fns[-4:]:
            inner = c.inner()
            stmts = self.stmts(inner, r.randint(0, 2))
            if f.kind == "gen":
                i = self.name("i")
                call = ("gen", f.name, [self.int(inner, 1) for _ in f.params])
                stmts.append(("for", self.name("l"), i, call, ("block", [("trace", self.tag(), ("var", i))], None)))
            elif f.needs <= inner.svcs:
                self.fuel += 3
                e = self.called(inner, 1, f)
                x = self.name("x")
                if f.ret == "u":
                    stmts.append(("do", e))
                elif f.ret == "o":
                    stmts.append(("trace", self.tag(), ("orelse", e, ("block", [], ("lit", -5)))))
                else:
                    stmts.append(("let", x, f.ret, False, e))
                    stmts.append(("trace", self.tag(), {"i": ("var", x), "b": ("ba", x, 3), "s": ("hash", x)}[f.ret]))
            body.append(("do", ("block", stmts, None)))
        self.main = ("block", body, None)


OPS = {"+": "+%", "-": "-%", "*": "*%", "^": "^", "&": "&"}


class Printer:
    def __init__(self, g):
        self.g = g

    def payload(self, kind, e):
        if kind == "t":
            return '"' + "q" * max(e[1], 0) + '"'
        x = self.e(e)
        return {"i": x, "y": f"({x} & 255) as u8", "a": f"row({x})"}[kind]

    def error(self, name, v, parts):
        e = self.g.error_of(name)
        vname, fields, record = e.variants[v]
        head = vname if e.is_struct else f"{name}.{vname}"
        if not fields:
            return head
        if record:
            return head + " { " + ", ".join(f"n{i}: {p}" for i, p in enumerate(parts)) + " }"
        return head + "(" + ", ".join(parts) + ")"

    def pattern(self, name, v, binds):
        vname, fields, record = self.g.error_of(name).variants[v]
        if not fields:
            return vname
        if record:
            return vname + " { " + ", ".join(f"n{i}: {b}" for i, b in enumerate(binds)) + " }"
        return vname + "(" + ", ".join(binds) + ")"

    def arms(self, arms, wrap="{}"):
        out = []
        for p, body in arms:
            match p:
                case ("wild",):
                    head = "_"
                case ("whole", n):
                    head = n
                case ("typed", n, e):
                    head = f"{n} @ {e}"
                case ("variant", e, v, binds):
                    head = self.pattern(e, v, binds)
            head = head if head == "_" and wrap != "{}" else wrap.format(head)
            out.append(f"{head} => {self.e(body)}")
        return "{\n" + "\n".join(out) + "\n}"

    def args(self, xs):
        return ", ".join(self.e(x) for x in xs)

    def e(self, e):
        match e:
            case ("lit", n):
                return str(n) if n >= 0 else f"({n})"
            case ("var", n):
                return n
            case ("bin", op, a, b):
                return f"({self.e(a)} {OPS[op]} {self.e(b)})"
            case ("and", a, b):
                return f"({self.e(a)} && {self.e(b)})"
            case ("or", a, b):
                return f"({self.e(a)} || {self.e(b)})"
            case ("cmp", op, a, b):
                return f"({self.e(a)} {op} {self.e(b)})"
            case ("svc", s, m, args):
                return f"{s}.{m}({self.args(args)})"
            case ("relay", way, tag, f):
                return f"{way}({tag}, {'move ' if way == 'kept' else ''}{self.e(f)})"
            case ("nap", n):
                return f"nap({n})"
            case ("duo", a, b):
                return f"duo({self.e(a)}, {self.e(b)})"
            case ("scope", a):
                return f"Io.scope(|mut tasks| {self.e(a[2])})"
            case ("wait", n):
                return f"Io.wait(move {n})"
            case ("call", f, args):
                return f"{f}({self.args(args)})"
            case ("clo", f, a):
                return f"{f}({self.e(a)})"
            case ("go", a):
                return f"j.go({self.e(a)})"
            case ("make", h, args):
                return self.variant(h, 0, args)
            case ("ifx", c, a, b):
                return f"(if {self.e(c)} {self.e(a)} else {self.e(b)})"
            case ("block", stmts, tail):
                return "{\n" + "".join(self.s(s) + "\n" for s in stmts) + (self.e(tail) + "\n" if tail else "") + "}"
            case ("nextelse", n, b):
                return f"({n}.next() else {self.e(b)})"
            case ("bn", n):
                return f"{n}.n"
            case ("ba", n, i):
                return f"{n}.a[{i}]"
            case ("len", n):
                return f"({n}.len as i64)"
            case ("total", n):
                return f"total({n})"
            case ("hash", n):
                return f"hashed({n})"
            case ("orelse", o, b):
                return f"({self.e(o)} else {self.e(b)})"
            case ("pulled", n):
                return f"pulled(mut {n})"
            case ("drain", it, n):
                return f"drained({self.it(it)}, {n})"
            case ("fold", it):
                return f"{self.it(it)}.fold(0i64, |a, b| a *% 3 +% b)"
            case ("ifo", c, a):
                return f"(if {self.e(c)} {{ None }} else {{ Some({self.e(a)}) }})"
            case ("big", a, n):
                return f"big({self.e(a)}, {self.e(n)})"
            case ("text", t, a):
                return f'made("{t}", {self.e(a)})'
            case ("list", xs):
                return f"[{self.args(xs)}]"
            case ("lend", x):
                return f"mut {x}"
            case ("prop", call, _):
                return f"{self.e(call)}?"
            case ("else", call, _, b):
                return f"({self.e(call)} else {self.e(b)})"
            case ("refail", call, _, n):
                return f"({self.e(call)} catch {n} {{ fail {n} }})"
            case ("try", call, _, n, arms):
                return f"(match try {self.e(call)} {{\nOk({n}) => {n}\n" + self.arms(arms, "Err({})")[2:] + ")"
            case ("catch", call, _, arms):
                return f"({self.e(call)} catch {self.arms(arms)})"
            case ("closure", n, body):
                return (f"|{n}: i64| " if n else "|| ") + self.e(body)
            case ("variant", h, v, args):
                return self.variant(h, v, args)
        raise ValueError(e)

    def variant(self, h, v, args):
        name, fields = h.variants[v]
        head = f"{h.name}.{name}" if h.is_enum else name
        if h.is_enum and not fields:
            return head
        return head + " { " + ", ".join(f"{n}: {self.e(a)}" for (n, _), a in zip(fields, args)) + " }"

    def it(self, it):
        match it:
            case ("moved", n):
                return f"(move {n})"
            case ("each", s, args):
                return f"{s}.each({self.args(args)})"
            case ("gen", f, args):
                return f"{f}({self.args(args)})"
            case ("range", n):
                return f"(0..{n}i64).iter()"
            case ("take" | "skip" | "step_by" as k, a, n):
                return f"{self.it(a)}.{k}({n})"
            case ("dedup", a):
                return f"{self.it(a)}.dedup()"
            case ("enumerate", a):
                return f"{self.it(a)}.enumerate().map(|p| (p.0 as i64) *% 7 +% p.1)"
            case ("chain", a, b):
                return f"{self.it(a)}.chain({self.it(b)})"
            case ("zip", a, b):
                return f"{self.it(a)}.zip({self.it(b)}).map(|p| p.0 *% 5 +% p.1)"
            case ("flat_map", a, n, b):
                return f"{self.it(a)}.flat_map(|{n}| {self.it(b)})"
            case ("map" | "inspect" as k, a, n, body):
                return f"{self.it(a)}.{k}(|{n}| {self.e(body)})"
            case ("scan", a, m, n, body):
                return f"{self.it(a)}.scan(0i64, |mut {m}, {n}| {self.e(body)})"
            case ("filter" | "take_while" | "skip_while" as k, a, n, stmts, cond):
                return f"{self.it(a)}.{k}(|{n}| {self.e(('block', stmts, cond))})"
        raise ValueError(it)

    def s(self, s):
        match s:
            case ("trace", tag, e):
                return f"T.t({tag}, {self.e(e)})"
            case ("say", tag, e):
                return f"T.t({self.e(tag)}, {self.e(e)})"
            case ("let", n, ty, mut, e):
                kind = {"i": ": i64", "s": ": String", "v": ": Vec<i64>"}.get(ty, "")
                return f"{'var' if mut else 'let'} {n}{kind} = {self.e(e)}"
            case ("letc", n, f):
                return f"let {n} = {self.e(f)}"
            case ("spawn", a):
                return f"tasks.spawn({self.e(a)})"
            case ("begin", n, a, b, cancels):
                return f"let {n} = Io.spawn({self.e(a)})\n{self.e(b)}" + (f"\nIo.cancel({n})" if cancels else "")
            case ("letj", n, e):
                return f"var {n} = {self.e(e)}"
            case ("letg", n, it):
                return f"var {n} = {self.it(it)}"
            case ("regen", n, it):
                return f"{n} = {self.it(it)}"
            case ("assign", n, e):
                return f"{n} = {self.e(e)}"
            case ("add", n, e):
                return f"{n} +%= {self.e(e)}"
            case ("setn", n, e):
                return f"{n}.n = {self.e(e)}"
            case ("seta", n, i, e):
                return f"{n}.a[{i}] = {self.e(e)}"
            case ("push", n, "v", e):
                return f"{n}.push({self.e(e)})"
            case ("push", n, _, e):
                return f'{n}.push_str("+{{{self.e(e)}}}")'
            case ("if", c, a, b):
                return f"if {self.e(c)} {self.e(a)}" + (f" else {self.e(b)}" if b else "")
            case ("do", e):
                return self.e(e)
            case ("defer", b):
                return f"defer {self.e(b)}"
            case ("provide", s, v):
                return f"provide {s} = {self.e(v)}"
            case ("alloc", a):
                return f"provide Alloc = {a}"
            case ("yield", e):
                return f"yield {self.e(e)}"
            case ("return", e):
                return f"return {self.e(e)}" if e else "return"
            case ("fail", ("error", name, v, args)):
                fields = self.g.error_of(name).variants[v][1]
                return "fail " + self.error(name, v, [self.payload(k, a) for k, a in zip(fields, args)])
            case ("again", n, _):
                return f"fail {n}"
            case ("break", label, e):
                return f"break '{label}" + (f" {self.e(e)}" if e else "")
            case ("continue", label):
                return f"continue '{label}"
            case ("for", label, i, it, body):
                return f"'{label}: for {i} in {self.it(it)} {self.e(body)}"
            case ("while", label, w, n, body):
                return f"var {w} = 0i64\n'{label}: while {w} < {n} {{\n{w} += 1\n" + self.e(body)[2:]
            case ("pull", label, w, it, x, n, body):
                return f"var {w} = 0i64\n'{label}: while {w} < {n} && {it}.next() is Some({x}) {{\n{w} += 1\n" + self.e(body)[2:]
            case ("loop", label, w, n, end, body, x, _):
                return f"var {w} = 0i64\nlet {x} = '{label}: loop {{\n{w} += 1\nif {w} > {n} {{ break '{label} {self.e(end)} }}\n" + self.e(body)[2:]
        raise ValueError(s)

    def clauses(self, needs, fails=()):
        order = [s for s in ["T", *self.g.services, "Io", "Alloc", "Out"] if s in needs]
        order = list(dict.fromkeys(order))
        return ("\nneeds " + ", ".join(order) if order else "") + ("\nfails " + ", ".join(fails) if fails else "")

    def type(self, ty):
        return {"i": "i64", "b": "Big", "o": "i64?", "s": "String", "g": "Iter<i64>", "v": "Vec<i64>", "m": "mut i64", "y": "u8", "a": f"[i64; {WIDE}]", "t": "str", "f": "fn(i64) -> i64"}[ty]

    def signature(self, name, params, ret, head=""):
        return f"fn {name}{head}({', '.join(params)})" + (f" -> {self.type(ret)}" if ret != "u" else "")

    def program(self):
        g = self.g
        out = ["struct Big { a: [i64; 9], n: i64 }",
               "fn big(x: i64, n: i64) -> Big { Big { a: [x, x +% 1, x +% 2, x +% 3, x +% 4, x +% 5, x +% 6, x +% 7, x +% 8], n } }",
               f"fn row(x: i64) -> [i64; {WIDE}] {{ [{', '.join(f'x +% {i}' for i in range(WIDE))}] }}",
               "fn total(xs: [i64]) -> i64 {\nvar t = 0i64\nfor x in xs { t = t *% 3 +% x }\nt\n}",
               "fn hashed(s: str) -> i64 {\nvar t = 0i64\nfor b in s.bytes() { t = t *% 31 +% (b as i64) }\nt\n}",
               "@noinline\nfn pulled(mut it: Iter<i64>) -> i64 { it.next() else { -9 } }",
               "fn drained(move it: Iter<i64>, most: i64) -> i64 {\nvar t = 0i64\nvar n = 0i64\nfor x in move it {\nif n == most { break }\nn += 1\nt = t *% 5 +% x\n}\nt\n}",
               'fn made(s: str, x: i64) -> String\nneeds Alloc\n{\n"{s}{x}"\n}']
        if g.tasks:
            out[0:0] = ["use std.task.{Cancelled, TaskIo}\nuse std.time.Duration"]
            out.append("fn nap(n: i64)\nneeds Io\nfails Cancelled\n{\nIo.sleep(Duration { nanos: n * 1000 })?\n}")
            out.append("@overlapping\nfn duo<E, F>(a: once fn() -> i64 fails E, b: once fn() -> i64 fails F) -> i64\nneeds Io\nfails E, F\n{\nlet p = Io.both(a, b)?\np.0 *% 3 +% p.1\n}")
        out += ["fn through<X>(_tag: i64, f: once fn() -> X) -> X { f() }",
                "@noinline\nfn passes<X>(tag: i64, f: fn() -> X) -> X\nneeds T\n{\ndefer T.t(tag, 5)\nf()\n}",
                "fn relays<X, E>(tag: i64, f: fn() -> X fails E) -> X\nneeds T\nfails E\n{\ndefer T.t(tag, 5)\nf() catch e {\nT.t(tag, 4)\nfail e\n}\n}",
                "@noinline\nfn tries<X, E>(tag: i64, f: fn() -> X fails E) -> X\nneeds T\nfails E\n{\nf() else {\nT.t(tag, 3)\nf()?\n}\n}",
                "fn twice<X>(tag: i64, f: fn() -> X) -> X\nneeds T\n{\ndefer T.t(tag, 5)\nf()\nT.t(tag, 2)\nf()\n}",
                "struct Kept<X> { run: Vec<move fn() -> X needs T> }\n\nfn kept<X>(tag: i64, move f: move fn() -> X needs T) -> X\nneeds T, Alloc\n{\nvar all: Kept<X> = Kept { run: [] }\nall.run.push(move f)\nT.t(tag, all.run.len as i64)\nall.run[0]()\n}"]
        for e in g.errors:
            if e.name == "Cancelled":
                continue
            if e.is_struct:
                fields = e.variants[0][1]
                out.append(f"struct {e.name} {{ " + ", ".join(f"n{i}: {self.type(k)}" for i, k in enumerate(fields)) + " }")
            else:
                vs = []
                for vname, fields, record in e.variants:
                    vs.append(vname + ("" if not fields else " { " + ", ".join(f"n{i}: {self.type(k)}" for i, k in enumerate(fields)) + " }" if record else "(" + ", ".join(map(self.type, fields)) + ")"))
                out.append(f"enum {e.name} {{\n" + "\n".join(vs) + "\n}")
        for (a, b), ways in g.froms.items():
            arms = []
            for v, (to, n) in enumerate(ways):
                fields = g.error_of(a).variants[v][1]
                x = {"i": "b0", "y": "(b0 as i64)", "a": "b0[2]", "t": "(b0.len as i64)"}[fields[0]] if fields else "1"
                parts = [self.payload(k, ("lit", n % 6) if k == "t" else ("var", f"({x} +% {n + i})")) for i, k in enumerate(g.error_of(b).variants[to][1])]
                arms.append(f"{self.pattern(a, v, [f'b{i}' if i == 0 else '_' for i in range(len(fields))])} => {self.error(b, to, parts)}")
            out.append(f"impl From<{a}> for {b} {{\nfn from(move e: {a}) -> {b} {{\nmatch e {{\n" + "\n".join(arms) + "\n}\n}\n}")
        out.append("struct Root {}\nimpl T for Root {\nfn t(self, tag: i64, x: i64)\nneeds Out\n{\nOut.println(\"{tag} {x}\")\n}\n}")
        out.append("struct Quiet { into: mut i64 }\nimpl T for Quiet {\nfn t(mut self, tag: i64, x: i64) { self.into = (self.into *% 1000003 +% tag) *% 1000003 +% x }\n}")
        for s, methods in g.services.items():
            lines = []
            for m in methods:
                sig = self.signature(m.name, [f"{n}: {self.type(t)}" for n, t in m.params], m.ret) + self.clauses(m.needs, m.fails)
                body = getattr(m, "default", None)
                lines.append(sig + ("\n" + self.e(body) if body else ""))
            out.append(f"service {s} {{\n" + "\n".join(lines) + "\n}")
        for t in g.traits:
            out.append(f"trait {t.name} {{\nfn go(mut self, x: i64) -> i64" + self.clauses(t.needs, t.fails) + "\n}")
            for h in t.kinds:
                out.append(self.shape(h))
                out.append(f"impl {t.name} for {h.name} {{\nfn go(mut self, x: i64) -> i64" + self.clauses(t.needs, t.fails) + "\n" + self.e(h.methods["go"][1][0]) + "\n}")
        for h in g.handlers:
            out.append(self.shape(h))
            lines = []
            for name, (reads, bodies) in h.methods.items():
                m = g.method(h.service, name)
                sig = self.signature(name, ["self" if reads else "mut self"] + [f"{n}: {self.type(t)}" for n, t in m.params], m.ret)
                lines.append(sig + self.clauses(h.needs | set(m.needs), m.fails) + "\n" + self.bodies(h, reads, bodies))
            out.append(f"impl {h.service} for {h.name} {{\n" + "\n".join(lines) + "\n}")
            if h.release:
                out.append(f"impl Release for {h.name} {{\nfn release(mut self)" + self.clauses(h.needs) + "\n" + self.bodies(h, h.release[0], h.release[1]) + "\n}")
        for f in g.fns:
            params = []
            for n, ty in f.params:
                kind = self.type(ty) if ty != "j" else "J"
                if ty == "f":
                    kind = ("once " if f.callback == "once" else "") + kind + (" fails " + ", ".join(f.named) if f.callback == "named" else "")
                params.append(f"{'mut ' if ty == 'j' else ''}{n}: {kind}")
            out.append(f.inline + self.signature(f.name, params, f.ret, f.head) + self.clauses(f.needs, f.fails) + "\n" + self.e(f.body))
        start = "let zero = if args.len > 50 { 1i64 } else { 0i64 }\n"
        if g.tasks:
            start += "provide Io = TaskIo.with_fake_time()\n"
        if g.hashed:
            main = start + "var h = 7i64\n{\nprovide T = Quiet { into: mut h }\n" + self.e(g.main)[2:] + '\nOut.println("{h}")'
        else:
            main = start + "provide T = Root {}\n" + self.e(g.main)[2:-2]
        out.append("fn main(args: [str])\nneeds Out, Alloc\n{\n" + main + "\n}")
        return self.indented("\n\n".join(out)) + "\n"

    def shape(self, h):
        if h.is_enum:
            return f"enum {h.name} {{\n" + "\n".join(v + (" { " + ", ".join(f"{n}: {self.type(t)}" for n, t in fields) + " }" if fields else "") for v, fields in h.variants) + "\n}"
        return f"struct {h.name} {{ " + ", ".join(f"{n}: {self.type(t)}" for n, t in h.variants[0][1]) + " }"

    def bodies(self, h, reads, bodies):
        if not h.is_enum:
            return self.e(bodies[0])
        arms = []
        for (v, fields), body in zip(h.variants, bodies):
            head = v + (" { " + ", ".join(n if reads else f"mut {n}" for n, _ in fields) + " }" if fields else "")
            arms.append(f"{head} => {self.e(body)}")
        return f"{{\nmatch {'' if reads else 'mut '}self {{\n" + "\n".join(arms) + "\n}\n}"

    def indented(self, text):
        out, depth = [], 0
        for line in text.split("\n"):
            low = 0
            level = 0
            for ch in line:
                level += (ch in "{([") - (ch in "})]")
                low = min(low, level)
            out.append("    " * max(depth + low, 0) + line if line else "")
            depth += level
        return "\n".join(out)


class Env:
    def __init__(self, names, svcs):
        self.names, self.svcs = names, svcs


class Instance:
    def __init__(self, handler, variant, cells, svcs):
        self.handler, self.variant, self.cells, self.svcs = handler, variant, cells, svcs


class Side:
    def __init__(self, go):
        self.go, self.wake, self.done, self.error, self.value = go, None, False, None, None


class Walk:
    def __init__(self, go):
        self.go, self.begun, self.done = go, False, False


COMPARE = {"==": lambda a, b: a == b, "!=": lambda a, b: a != b, "<": lambda a, b: a < b, ">": lambda a, b: a > b, "<=": lambda a, b: a <= b, ">=": lambda a, b: a >= b}


class Model:
    def __init__(self, g):
        self.g = g
        self.steps = 0
        self.lines = []
        self.fns = {f.name: f for f in g.fns}
        self.seen = collections.Counter()

    def tick(self):
        self.steps += 1
        if self.steps > MOST_STEPS or len(self.lines) > MOST_LINES:
            raise TooLong

    def run(self):
        root = Instance(None, 0, {}, {})
        env = Env({"zero": [0]}, {"T": root, "Alloc": None, "Io": None})
        self.now, self.dying = 0, 0
        for what, at in self.block(self.g.main, env):
            assert what == "wait"
            self.now = at
        if not self.g.hashed:
            return "".join(f"{a} {b}\n" for a, b in self.lines)
        h = 7
        for a, b in self.lines:
            h = wrapped((h * 1000003 + a) * 1000003 + b)
        return f"{h}\n"

    def child(self, env, **names):
        return Env({**env.names, **{k: [v] for k, v in names.items()}}, env.svcs)

    def block(self, b, env):
        _, stmts, tail = b
        env = Env(dict(env.names), dict(env.svcs))
        ends = []
        value = None
        try:
            for s in stmts:
                self.tick()
                yield from self.stmt(s, env, ends)
            if tail is not None:
                value = yield from self.e(tail, env)
        except Signal as left:
            self.seen["left by " + type(left).__name__] += 1
            self.seen["ends run by " + type(left).__name__] += len(ends)
            yield from self.end(ends)
            raise
        yield from self.end(ends)
        return value

    def end(self, ends):
        while ends:
            yield from ends.pop()()

    def close(self, cell):
        walk = cell[0]
        if walk is None or walk.done:
            return
        walk.done = True
        if not walk.begun:
            return
        self.seen["generator left early"] += 1
        sent = LEAVE
        while True:
            try:
                got = walk.go.send(sent)
            except StopIteration:
                return
            assert got[0] == "wait"
            sent = yield got

    def step(self, side, sent=None):
        try:
            what, side.wake = side.go.send(sent)
            assert what == "wait"
        except StopIteration as s:
            side.done, side.value = True, s.value
        except Failed as f:
            side.done, side.error = True, f.error

    def kill(self, side):
        self.dying += 1
        self.seen["cancelled"] += 1
        while not side.done:
            self.tick()
            self.step(side, CANCEL)
        self.dying -= 1

    def pause(self, wakes):
        if wakes.count(min(wakes)) > 1:
            raise Unsettled
        return ("wait", min(wakes))

    def group(self, sides):
        if self.dying:
            raise Unsettled
        for s in sides[:]:
            self.step(s)
        first = None
        while True:
            self.tick()
            live = [s for s in sides if not s.done]
            for s in sides:
                if s.error and not first:
                    first = s.error
                    self.seen["task failed"] += 1
                    if len(live) > 1:
                        raise Unsettled
                    for x in live:
                        self.kill(x)
                    live = []
            if not live:
                break
            if (yield self.pause([s.wake for s in live])) is CANCEL:
                if len(live) > 1:
                    raise Unsettled
                self.kill(live[0])
            else:
                self.step(min(live, key=lambda s: s.wake))
        if first:
            raise Failed(first)
        return [s.value for s in sides]

    def next(self, walk):
        if walk is None:
            raise Unsettled
        if walk.done:
            return None
        walk.begun = True
        sent = None
        while True:
            self.tick()
            try:
                got = walk.go.send(sent)
            except StopIteration:
                walk.done = True
                return None
            if got[0] == "item":
                return got
            sent = yield got

    def give(self, value):
        if (yield ("item", value)) is LEAVE:
            raise Left

    def started(self, go):
        def guarded():
            try:
                yield from go
            except Left:
                pass
        return Walk(guarded())

    def e(self, e, env):
        self.tick()
        match e:
            case ("lit", n):
                return n
            case ("var", n):
                return env.names[n][0]
            case ("bin", op, a, b):
                a = yield from self.e(a, env)
                b = yield from self.e(b, env)
                return wrapped({"+": a + b, "-": a - b, "*": a * b, "^": a ^ b, "&": a & b}[op])
            case ("and", a, b):
                return (yield from self.e(a, env)) and (yield from self.e(b, env))
            case ("or", a, b):
                return (yield from self.e(a, env)) or (yield from self.e(b, env))
            case ("cmp", op, a, b):
                a = yield from self.e(a, env)
                b = yield from self.e(b, env)
                return COMPARE[op](a, b)
            case ("svc" | "call" | "clo" | "go", *_):
                return (yield from (yield from self.ready(e, env)))
            case ("relay", way, tag, f):
                self.seen["generic"] += 1
                return (yield from self.relay(way, tag, f, env))
            case ("nap", n):
                if (yield ("wait", self.now + n)) is CANCEL:
                    raise Failed(("Cancelled", 0, []))
                return None
            case ("duo", a, b):
                self.seen["both"] += 1
                a, b = yield from self.group([Side(self.body(a[2], env)), Side(self.body(b[2], env))])
                return wrapped(a * 3 + b)
            case ("scope", a):
                self.seen["scope"] += 1
                sides = []
                here = Env({**env.names, "tasks": sides}, env.svcs)
                sides.append(Side(self.body(a[2], here)))
                return (yield from self.group(sides))[0]
            case ("wait", n):
                side = env.names[n]
                while not side.done:
                    if (yield ("wait", side.wake)) is CANCEL:
                        raise Unsettled
                    self.step(side)
                if side.error:
                    raise Failed(side.error)
                return side.value
            case ("make", h, args) | ("variant", h, _, args):
                v = e[2] if e[0] == "variant" else 0
                cells = {}
                for (n, _), a in zip(h.variants[v][1], args):
                    if a[0] == "lend":
                        cells[n] = env.names[a[1]]
                    else:
                        cells[n] = [(yield from self.e(a, env))]
                return Instance(h, v, cells, {s: env.svcs[s] for s in h.needs if s in env.svcs})
            case ("ifx", c, a, b):
                return (yield from self.e(a if (yield from self.e(c, env)) else b, env))
            case ("block", _, _):
                return (yield from self.block(e, env))
            case ("nextelse", n, b):
                got = yield from self.next(env.names[n][0])
                return got[1] if got else (yield from self.e(b, env))
            case ("bn", n):
                return env.names[n][0][1]
            case ("ba", n, i):
                return env.names[n][0][0][i]
            case ("len", n):
                return len(env.names[n][0])
            case ("total", n):
                t = 0
                for x in env.names[n][0]:
                    t = wrapped(t * 3 + x)
                return t
            case ("hash", n):
                t = 0
                for x in env.names[n][0].encode():
                    t = wrapped(t * 31 + x)
                return t
            case ("orelse", o, b):
                x = yield from self.e(o, env)
                return x[0] if x else (yield from self.e(b, env))
            case ("ifo", c, a):
                if (yield from self.e(c, env)):
                    return ()
                return ((yield from self.e(a, env)),)
            case ("pulled", n):
                got = yield from self.next(env.names[n][0])
                return got[1] if got else -9
            case ("drain", it, most):
                t = n = 0
                def body(x):
                    nonlocal t, n
                    if n == most:
                        return True
                    n += 1
                    t = wrapped(t * 5 + x)
                    return False
                    yield
                yield from self.each((yield from self.it(it, env)), body)
                return t
            case ("fold", it):
                cell = [(yield from self.it(it, env))]
                t = 0
                while got := (yield from self.next(cell[0])):
                    t = wrapped(t * 3 + got[1])
                return t
            case ("big", a, n):
                a = yield from self.e(a, env)
                n = yield from self.e(n, env)
                return (tuple(wrapped(a + i) for i in range(9)), n)
            case ("text", t, a):
                return t + str((yield from self.e(a, env)))
            case ("lend", n):
                return env.names[n][0]
            case ("list", xs):
                return tuple((yield from self.all(xs, env)))
            case ("prop" | "refail", call, ways, *_):
                call = yield from self.ready(call, env)
                try:
                    return (yield from call)
                except Failed as f:
                    if f.error[0] not in ways:
                        raise
                    raise Failed(self.converted(f.error, ways[f.error[0]]))
            case ("else", call, fails, b):
                call = yield from self.ready(call, env)
                try:
                    return (yield from call)
                except Failed as f:
                    if f.error[0] not in fails:
                        raise
                return (yield from self.e(b, env))
            case ("try", call, fails, _, arms) | ("catch", call, fails, arms):
                call = yield from self.ready(call, env)
                try:
                    return (yield from call)
                except Failed as f:
                    if f.error[0] not in fails:
                        raise
                    error = f.error
                return (yield from self.caught(error, arms, env))
            case ("closure", _, _):
                return (e, env)
        raise ValueError(e)

    def relay(self, way, tag, f, env):
        say = lambda x: self.service("T", "t", [tag, x], env)
        run = lambda: self.body(f[2], env)
        if way == "kept":
            yield from say(1)
            return (yield from run())
        try:
            if way == "twice":
                yield from run()
                yield from say(2)
                return (yield from run())
            if way == "tries":
                try:
                    return (yield from run())
                except Failed:
                    yield from say(3)
                return (yield from run())
            return (yield from run())
        except Failed:
            if way == "relays":
                yield from say(4)
            raise
        finally:
            if way in ("passes", "relays", "twice"):
                yield from say(5)

    def ready(self, call, env):
        match call:
            case ("svc", s, m, args):
                return self.service(s, m, (yield from self.all(args, env)), env)
            case ("call", f, args):
                return self.call(f, (yield from self.all(args, env)), env)
            case ("clo", f, a):
                return self.closure(env.names[f][0], (yield from self.e(a, env)))
            case ("go", a):
                return self.go(env.names["j"][0], (yield from self.e(a, env)), env)
            case ("nap" | "duo" | "scope" | "wait" | "relay", *_):
                return self.e(call, env)
        raise ValueError(call)

    def go(self, j, a, env):
        names = {f"self.{n}": cell for n, cell in j.cells.items()}
        names["x"] = [a]
        return (yield from self.body(j.handler.methods["go"][1][0], Env(names, {s: env.svcs[s] for s in j.handler.needs})))

    def caught(self, error, arms, env):
        for p, body in arms:
            match p:
                case ("wild",):
                    return (yield from self.e(body, env))
                case ("whole", n):
                    return (yield from self.e(body, self.child(env, **{n: error})))
                case ("typed", n, name):
                    if name == error[0]:
                        return (yield from self.e(body, self.child(env, **{n: error})))
                case ("variant", name, v, binds):
                    if name == error[0] and v == error[1]:
                        return (yield from self.e(body, self.child(env, **dict(zip(binds, error[2])))))
        raise AssertionError("no arm")

    def converted(self, error, to):
        name, v, parts = error
        if name == to:
            return error
        way, n = self.g.froms[name, to][v]
        fields = self.g.error_of(name).variants[v][1]
        x = (wrapped(parts[0] + 2) if fields[0] == "a" else parts[0]) if fields else 1
        self.seen["error converted"] += 1
        return (to, way, [self.payload(k, n % 6 if k == "t" else wrapped(x + n + i)) for i, k in enumerate(self.g.error_of(to).variants[way][1])])

    def payload(self, kind, x):
        return x & 255 if kind == "y" else x

    def all(self, xs, env):
        out = []
        for x in xs:
            out.append((yield from self.e(x, env)))
        return out

    def body(self, b, env):
        try:
            return (yield from self.block(b, env))
        except Return as r:
            return r.value

    def closure(self, f, a):
        (_, n, body), env = f
        return (yield from self.body(body, self.child(env, **{n: a})))

    def call(self, name, args, env):
        f = self.fns[name]
        names = {n: [a] for (n, _), a in zip(f.params, args)}
        return (yield from self.body(f.body, Env(names, {s: env.svcs[s] for s in f.needs})))

    def service(self, s, m, args, env):
        h = env.svcs[s]
        if h.handler is None:
            self.lines.append(tuple(args))
            return None
        method = self.g.method(s, m)
        given = {n: env.svcs[n] for n in method.needs}
        names = {n: [a] for (n, _), a in zip(method.params, args)}
        if method.ret == "g":
            mark = "" if h.handler.is_enum else "self."
            names = {**{mark + n: cell for n, cell in h.cells.items()}, **names}
            self.seen["handler yields"] += 1
            return self.started(self.body(h.handler.methods[m][1][h.variant], Env(names, {**h.svcs, **given})))
        if m not in h.handler.methods:
            return (yield from self.body(method.default, Env(names, {**given, s: h})))
        return (yield from self.inside(h, h.handler.methods[m][1], names, given))

    def inside(self, h, bodies, names, given):
        mark = "" if h.handler.is_enum else "self."
        names = {**{mark + n: cell for n, cell in h.cells.items()}, **names}
        self.seen["handler " + ("enum" if h.handler.is_enum else "struct")] += 1
        return (yield from self.body(bodies[h.variant], Env(names, {**h.svcs, **given})))

    def walk(self, name, args, env):
        f = self.fns[name]
        names = {n: [a] for (n, _), a in zip(f.params, args)}
        return self.started(self.body(f.body, Env(names, {s: env.svcs[s] for s in f.needs})))

    def it(self, it, env):
        self.tick()
        match it:
            case ("moved", n):
                cell = env.names[n]
                walk, cell[0] = cell[0], None
                return walk
            case ("gen", f, args):
                args = yield from self.all(args, env)
                return self.walk(f, args, env)
            case ("each", s, args):
                args = yield from self.all(args, env)
                return (yield from self.service(s, "each", args, env))
            case ("range", n):
                return self.started(self.range(n))
            case ("flat_map", a, n, b):
                a = yield from self.it(a, env)
                return self.started(self.flat_map(a, n, b, env))
            case ("chain" | "zip" as k, a, b):
                a = yield from self.it(a, env)
                b = yield from self.it(b, env)
                return self.started(getattr(self, k)(a, b))
            case (k, a, *rest):
                a = yield from self.it(a, env)
                return self.started(getattr(self, k)(a, env, *rest))

    def range(self, n):
        for x in range(n):
            yield from self.give(x)

    def each(self, walk, body):
        cell = [walk]
        try:
            while got := (yield from self.next(walk)):
                if (yield from body(got[1])):
                    break
        except Signal:
            yield from self.close(cell)
            raise
        yield from self.close(cell)

    def chain(self, a, b):
        yield from self.each(a, self.give)
        yield from self.each(b, self.give)

    def zip(self, a, b):
        def body(x):
            y = yield from self.next(b)
            if not y:
                return True
            yield from self.give(wrapped(x * 5 + y[1]))
        try:
            yield from self.each(a, body)
        except Signal:
            yield from self.close([b])
            raise
        yield from self.close([b])

    def flat_map(self, a, n, b, env):
        def body(x):
            inner = yield from self.it(b, self.child(env, **{n: x}))
            yield from self.each(inner, self.give)
        yield from self.each(a, body)

    def take(self, a, env, left):
        if left == 0:
            return
        def body(x):
            nonlocal left
            yield from self.give(x)
            left -= 1
            return left == 0
        yield from self.each(a, body)

    def skip(self, a, env, left):
        def body(x):
            nonlocal left
            if left == 0:
                yield from self.give(x)
            else:
                left -= 1
        yield from self.each(a, body)

    def step_by(self, a, env, step):
        wait = 0
        def body(x):
            nonlocal wait
            if wait == 0:
                wait = step
                yield from self.give(x)
            wait -= 1
        yield from self.each(a, body)

    def dedup(self, a, env):
        last = None
        def body(x):
            nonlocal last
            if x != last:
                last = x
                yield from self.give(x)
        yield from self.each(a, body)

    def enumerate(self, a, env):
        i = 0
        def body(x):
            nonlocal i
            yield from self.give(wrapped(i * 7 + x))
            i += 1
        yield from self.each(a, body)

    def map(self, a, env, n, b):
        def body(x):
            y = yield from self.block(b, self.child(env, **{n: x}))
            yield from self.give(y)
        yield from self.each(a, body)

    def inspect(self, a, env, n, b):
        def body(x):
            yield from self.block(b, self.child(env, **{n: x}))
            yield from self.give(x)
        yield from self.each(a, body)

    def scan(self, a, env, m, n, b):
        state = [0]
        def body(x):
            inner = self.child(env, **{n: x})
            inner.names[m] = state
            y = yield from self.block(b, inner)
            if not y:
                return True
            yield from self.give(y[0])
        yield from self.each(a, body)

    def asks(self, env, n, stmts, cond, x):
        return (yield from self.block(("block", stmts, cond), self.child(env, **{n: x})))

    def filter(self, a, env, n, stmts, cond):
        def body(x):
            if (yield from self.asks(env, n, stmts, cond, x)):
                yield from self.give(x)
        yield from self.each(a, body)

    def take_while(self, a, env, n, stmts, cond):
        def body(x):
            if not (yield from self.asks(env, n, stmts, cond, x)):
                return True
            yield from self.give(x)
        yield from self.each(a, body)

    def skip_while(self, a, env, n, stmts, cond):
        dropping = True
        def body(x):
            nonlocal dropping
            if dropping and (yield from self.asks(env, n, stmts, cond, x)):
                return
            dropping = False
            yield from self.give(x)
        yield from self.each(a, body)

    def turn(self, label, body, env):
        try:
            yield from self.block(body, env)
        except Continue as c:
            if c.label != label:
                raise
        except Break as b:
            if b.label != label:
                raise
            return b
        return None

    def stmt(self, s, env, ends):
        match s:
            case ("trace", tag, e):
                x = yield from self.e(e, env)
                yield from self.service("T", "t", [tag, x], env)
            case ("say", tag, e):
                tag = yield from self.e(tag, env)
                x = yield from self.e(e, env)
                yield from self.service("T", "t", [tag, x], env)
            case ("let", n, _, _, e):
                env.names[n] = [(yield from self.e(e, env))]
            case ("spawn", a):
                side = Side(self.body(a[2], env))
                env.names["tasks"].append(side)
                self.step(side)
            case ("begin", n, a, b, cancels):
                if self.dying:
                    raise Unsettled
                self.seen["spawn"] += 1
                env.names[n] = child = Side(self.body(a[2], env))
                here = Side(self.block(b, env))
                self.step(child)
                self.step(here)
                while not here.done:
                    if (yield self.pause([x.wake for x in (here, child) if not x.done])) is CANCEL:
                        raise Unsettled
                    self.step(min([x for x in (here, child) if not x.done], key=lambda x: x.wake))
                if here.error:
                    raise Failed(here.error)
                if cancels and not child.done:
                    self.kill(child)
            case ("letj", n, e):
                env.names[n] = [(yield from self.e(e, env))]
            case ("letc", n, f):
                env.names[n] = [(f, Env(dict(env.names), dict(env.svcs)))]
            case ("letg", n, it):
                cell = [(yield from self.it(it, env))]
                env.names[n] = cell
                ends.append(lambda: self.close(cell))
            case ("regen", n, it):
                new = yield from self.it(it, env)
                yield from self.close(env.names[n])
                env.names[n][0] = new
            case ("assign", n, e):
                x = yield from self.e(e, env)
                env.names[n][0] = x
            case ("add", n, e):
                x = yield from self.e(e, env)
                env.names[n][0] = wrapped(env.names[n][0] + x)
            case ("setn", n, e):
                x = yield from self.e(e, env)
                env.names[n][0] = (env.names[n][0][0], x)
            case ("seta", n, i, e):
                x = yield from self.e(e, env)
                a, m = env.names[n][0]
                env.names[n][0] = (a[:i] + (x,) + a[i + 1:], m)
            case ("push", n, ty, e):
                x = yield from self.e(e, env)
                env.names[n][0] += (x,) if ty == "v" else f"+{x}"
            case ("if", c, a, b):
                if (yield from self.e(c, env)):
                    yield from self.block(a, env)
                elif b:
                    yield from self.block(b, env)
            case ("do", e):
                yield from self.e(e, env)
            case ("defer", b):
                here = Env(dict(env.names), dict(env.svcs))
                ends.append(lambda: self.block(b, here))
            case ("provide", name, v):
                h = yield from self.e(v, env)
                env.svcs[name] = h
                if h.handler.release:
                    self.seen["release"] += 1
                    ends.append(lambda: self.inside(h, h.handler.release[1], {}, {}))
            case ("alloc", _):
                env.svcs["Alloc"] = None
            case ("yield", e):
                x = yield from self.e(e, env)
                yield from self.give(x)
            case ("return", e):
                raise Return((yield from self.e(e, env)) if e else None)
            case ("fail", ("error", name, v, args)):
                xs = yield from self.all(args, env)
                raise Failed((name, v, [self.payload(k, x) for k, x in zip(self.g.error_of(name).variants[v][1], xs)]))
            case ("again", n, ways):
                error = env.names[n][0]
                raise Failed(self.converted(error, ways[error[0]]))
            case ("break", label, e):
                raise Break(label, (yield from self.e(e, env)) if e else None)
            case ("continue", label):
                raise Continue(label)
            case ("for", label, i, it, body):
                walk = yield from self.it(it, env)
                yield from self.each(walk, lambda x: self.turn(label, body, self.child(env, **{i: x})))
            case ("while", label, w, n, body):
                cell = env.names[w] = [0]
                while cell[0] < n:
                    cell[0] += 1
                    if (yield from self.turn(label, body, env)):
                        break
            case ("pull", label, w, it, x, n, body):
                cell = env.names[w] = [0]
                while cell[0] < n:
                    got = yield from self.next(env.names[it][0])
                    if not got:
                        break
                    cell[0] += 1
                    if (yield from self.turn(label, body, self.child(env, **{x: got[1]}))):
                        break
            case ("loop", label, w, n, end, body, x, _):
                cell = env.names[w] = [0]
                while True:
                    self.tick()
                    cell[0] += 1
                    if cell[0] > n:
                        env.names[x] = [(yield from self.e(end, env))]
                        break
                    got = yield from self.turn(label, body, env)
                    if got:
                        env.names[x] = [got.value]
                        break
            case _:
                raise ValueError(s)


def program(seed):
    for turn in range(50):
        g = Gen(f"{seed}.{turn}")
        model = Model(g)
        try:
            want = model.run()
        except (TooLong, Unsettled, RecursionError):
            continue
        return Printer(g).program(), want, model.seen
    return None, None, None


def judge(seed):
    text, want, seen = program(seed)
    if text is None:
        return seed, "too long", "", {}
    path = KEEP / f"{seed}.dream"
    path.write_text(text)
    for mode in MODES:
        try:
            ran = subprocess.run([DREAM, "run", *mode, "--no-cache", "--diagnostics=json", str(path)], capture_output=True, text=True, timeout=120)
        except subprocess.TimeoutExpired:
            return seed, f"failed: {' '.join(mode)} takes too long", "", seen
        if (ran.returncode, ran.stdout) != (0, want):
            said = [json.loads(x) for x in ran.stderr.split("\n") if x.startswith("{")]
            wrong = [f"{x['code']}: {x['message']}, line {(x['location'] or {}).get('line')}" for x in said if x["severity"] == "error" and x["code"] != "E0999"]
            if ran.returncode == 1 and wrong and "where the iterator is made" not in wrong[0]:
                return seed, "rejected", (mode, wrong), seen
            (KEEP / f"{seed}.expect").write_text(want)
            return seed, f"failed: {' '.join(mode)} differs", f"exit {ran.returncode}\n" + "\n".join(x for x in ran.stderr.split("\n") if '"warning"' not in x)[:600], seen
    path.unlink()
    return seed, "agreed", "", seen


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: effects.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    KEEP.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ProcessPoolExecutor(jobs) as pool:
        results = list(pool.map(judge, range(first, first + count), chunksize=4))
    for said, n in collections.Counter(x[1] for x in results).most_common():
        print(f"{n} times {said}")
    seen = collections.Counter()
    for x in results:
        seen.update({k: 1 for k, n in x[3].items() if n})
    print("programs with: " + ", ".join(f"{k} {n}" for k, n in seen.most_common()))
    refused = collections.Counter()
    where = {}
    for seed, said, more, _ in results:
        if said == "rejected":
            line = more[1][0] + " " + " ".join(more[0])
            code = line.split(":")[0]
            refused[code] += 1
            where.setdefault(code, (seed, line))
    for code, n in refused.most_common():
        print(f"{n} times {code}, first {where[code][0]}: {where[code][1]}")
    bad = [x for x in results if x[1].startswith("failed")]
    for seed, said, more, _ in bad[:12]:
        print(f"{KEEP / f'{seed}.dream'}: {said}\n{more}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
