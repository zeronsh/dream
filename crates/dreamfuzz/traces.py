import concurrent.futures
import os
import queue
import random
import re
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

DREAM = os.environ.get("DREAM", "target/fastrel/dream")
KEEP = os.environ.get("DREAM_FUZZ_KEEP")
INTS = ["u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64", "usize"]
NAMES = ["a", "b", "c", "d", "x", "y", "z", "sum", "item", "left"]
WORDS = ["", "a", "be", "sea", "dawn", "ember", "a\\nb", "q\\\"q", "ü"]
HEAD = """@derive(Clone, Debug)
struct Pair { one: i32, two: u8 }
@derive(Clone, Debug)
struct Person { name: String, age: u16, pair: Pair }
@derive(Clone, Debug)
enum Shape {
    Dot
    Line(i32)
    Box { w: u8, h: u8 }
    Named(String)
}
enum Bad {
    Empty
    Low(i32)
    Said(char)
}
impl Pair {
    fn shift(mut self, by: i32) -> i32 {
        self.one = self.one +% by
        self.two = self.two +% 1
        self.one
    }
}
fn apply(n: i32, f: fn(i32) -> i32) -> i32 {
    let first = f(n)
    let second = f(first)
    second
}
fn same<T>(move value: T, n: u8) -> T {
    if n == 0 {
        return move value
    }
    same(move value, n - 1)
}
"""


class Leaves(Exception):
    def __init__(self, how, what=None):
        self.how, self.what = how, what


class Text(str):
    pass


class Variant:
    def __init__(self, name, fields=(), names=None):
        self.name, self.fields, self.names = name, list(fields), names


class Struct:
    def __init__(self, name, fields):
        self.name, self.fields = name, fields


def copied(v):
    if isinstance(v, list):
        return [copied(x) for x in v]
    if isinstance(v, tuple):
        return tuple(copied(x) for x in v)
    if isinstance(v, Variant):
        return Variant(v.name, copied(v.fields), v.names)
    if isinstance(v, Struct):
        return Struct(v.name, {k: copied(x) for k, x in v.fields.items()})
    return v


def quoted(text):
    return '"' + text.replace("\\", "\\\\").replace("\n", "\\n").replace('"', '\\"') + '"'


def some_of(items, most):
    out = ""
    for i, item in enumerate(items):
        if i > 0:
            out += ", "
        if i == most:
            return out + f".. {len(items) - i} more"
        out += item
    return out


def shown(v, depth=0):
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, (int, float)):
        return repr(v)
    if isinstance(v, Text):
        return quoted(v)
    if isinstance(v, str):
        return "'" + v + "'"
    if isinstance(v, list):
        return "[" + some_of([shown(x, depth + 1) for x in v], 8 if depth == 0 else 4) + "]"
    if isinstance(v, tuple):
        return "(" + ", ".join(shown(x, depth + 1) for x in v) + ")"
    if isinstance(v, Struct):
        return v.name + " { " + ", ".join(f"{k}: {shown(x, depth + 1)}" for k, x in v.fields.items()) + " }"
    if not v.fields:
        return v.name
    if v.names:
        return v.name + " { " + ", ".join(f"{n}: {shown(x, depth + 1)}" for n, x in zip(v.names, v.fields)) + " }"
    return v.name + "(" + ", ".join(shown(x, depth + 1) for x in v.fields) + ")"


def in_turn(acts, env, r, call):
    late = []
    try:
        for a in acts:
            if isinstance(a, tuple):
                late.append(a[1])
            else:
                a(env, r, call)
    finally:
        for a in reversed(late):
            a(env, r, call)


def wrap(kind, n):
    bits = 64 if kind == "usize" else int(kind[1:])
    n &= (1 << bits) - 1
    return n - (1 << bits) if kind[0] == "i" and n >> (bits - 1) else n


COPIES = INTS + ["bool", "char", "f64", "str", "(u8, i32)", "Option<u16>", "Pair", "[u8; 3]"]
OWNED = ["String", "Vec<i32>", "Vec<String>", "Shape", "Person", "Option<String>"]


class Seat(list):
    def __init__(self, items, i):
        super().__init__([None])
        self.items, self.i = items, i

    def __getitem__(self, k):
        return self.items[self.i] if k == 0 else super().__getitem__(k)

    def __setitem__(self, k, value):
        self.items[self.i] = value


class Var:
    def __init__(self, name, kind, mutable):
        self.name, self.kind, self.mutable, self.moved, self.busy = name, kind, mutable, False, False


class Function:
    def __init__(self, k):
        self.k, self.name = k, f"f{k}"


class Call:
    def __init__(self, function, told):
        self.function, self.told = function, told
        self.values, self.last, self.fresh, self.places = {}, None, [], []


class Run:
    def __init__(self):
        self.out, self.calls, self.met, self.steps = [], [], set(), 0

    def say(self, depth, text):
        self.out.append("  " * min(depth, 8) + text)

    def enter(self, name, line, column, arguments):
        whence = "" if name in self.met else f" at main.dream:{line}:{column}"
        self.met.add(name)
        self.say(len(self.calls), f"{name}({', '.join(f'{n} = {shown(c[0])}' for n, c in arguments)}){whence}")
        call = Call(name, True)
        for n, c in arguments:
            call.places.append((n, c))
            call.values[id(c)] = shown(c[0])
        self.calls.append(call)
        return call

    def flush(self, call):
        groups = {}
        for place in call.places:
            n, c = place
            now = shown(c[0])
            if c[0] is None or call.values.get(id(c)) == now:
                continue
            fresh = [f for f in call.fresh if f[0] is c]
            line = fresh[0][1] if fresh else call.last
            groups.setdefault((bool(fresh), line), []).append(f"{n} = {now}")
            call.values[id(c)] = now
        merged = {}
        for (_, line), texts in sorted(groups.items(), key=lambda g: g[0][0]):
            merged.setdefault(line, []).extend(texts)
        for line, texts in merged.items():
            self.say(len(self.calls), f"{line}: {', '.join(texts)}")
        call.fresh = []

    def begin(self, call, line):
        self.steps += 1
        if self.steps > 700:
            raise OverflowError
        self.flush(call)
        call.last = line

    def bind(self, call, name, cell, line, key):
        for k, (n, c) in enumerate(call.places):
            if len(c) > 1 and c[1] == key:
                call.values[id(cell)] = call.values.get(id(c))
                call.places[k] = (name, cell)
                break
        else:
            call.places.append((name, cell))
        cell.append(key)
        self.kept = getattr(self, "kept", [])
        self.kept.append(cell)
        call.fresh.append((cell, line))

    def leave(self, call, how, what):
        self.flush(call)
        self.calls.pop()
        text = "" if what is None else " " + ("with " if how == "fails" else "") + shown(what)
        self.say(len(self.calls), f"{call.function} {how}{text}")


class Maker:
    def __init__(self, rng):
        self.rng, self.lines, self.functions = rng, HEAD.rstrip("\n").split("\n"), []
        self.key, self.late = 0, ""

    def fresh_key(self):
        self.key += 1
        return self.key

    def put(self, indent, text):
        self.lines.append("    " * indent + text)
        return len(self.lines)

    def literal(self, kind):
        rng = self.rng
        if kind in INTS:
            low, high = (0, 255) if kind[0] == "u" else (-128, 127)
            if rng.random() < 0.15:
                high = wrap(kind, -1) if kind[0] == "u" else (1 << int(kind[1:]) - 1) - 1
            n = rng.randint(low, high)
            return f"{n}", n
        if kind == "bool":
            b = rng.random() < 0.5
            return ("true" if b else "false"), b
        if kind == "char":
            c = rng.choice("abzü9")
            return f"'{c}'", c
        if kind == "f64":
            n = rng.randrange(-50, 50) / 4
            return f"{n}", n
        if kind in ("str", "String"):
            w = rng.choice(WORDS)
            v = Text(w.replace("\\n", "\n").replace('\\"', '"'))
            return (f'"{w}"' if kind == "str" else f'"{w}".to_string()'), v
        if kind == "(u8, i32)":
            a, b = self.literal("u8"), self.literal("i32")
            return f"({a[0]}, {b[0]})", (a[1], b[1])
        if kind in ("Option<u16>", "Option<String>"):
            if rng.random() < 0.35:
                return "None", Variant("None")
            a = self.literal(kind[7:-1])
            return f"Some({a[0]})", Variant("Some", [a[1]])
        if kind == "Pair":
            a, b = self.literal("i32"), self.literal("u8")
            return f"Pair {{ one: {a[0]}, two: {b[0]} }}", Struct("Pair", {"one": a[1], "two": b[1]})
        if kind == "Person":
            a, b, c = self.literal("String"), self.literal("u16"), self.literal("Pair")
            return f"Person {{ name: {a[0]}, age: {b[0]}, pair: {c[0]} }}", Struct("Person", {"name": a[1], "age": b[1], "pair": c[1]})
        if kind == "Shape":
            k = rng.randrange(4)
            if k == 0:
                return "Shape.Dot", Variant("Dot")
            if k == 1:
                a = self.literal("i32")
                return f"Shape.Line({a[0]})", Variant("Line", [a[1]])
            if k == 2:
                a, b = self.literal("u8"), self.literal("u8")
                return f"Shape.Box {{ w: {a[0]}, h: {b[0]} }}", Variant("Box", [a[1], b[1]], ["w", "h"])
            a = self.literal("String")
            return f"Shape.Named({a[0]})", Variant("Named", [a[1]])
        if kind == "[u8; 3]":
            items = [self.literal("u8") for _ in range(3)]
        else:
            items = [self.literal(kind[4:-1]) for _ in range(rng.choice([0, 1, 2, 3, 3, 9]))]
        return "[" + ", ".join(i[0] for i in items) + "]", [i[1] for i in items]

    def usable(self, scope, kind, mutable=False):
        seen, found = set(), []
        for v in reversed(scope):
            if v.name in seen:
                continue
            seen.add(v.name)
            if v.kind == kind and not v.moved and not v.busy and (v.mutable or not mutable):
                found.append(v)
        return found

    def expr(self, scope, kind, deep=0):
        rng = self.rng
        known = self.usable(scope, kind)
        p = rng.random()
        if known and p < 0.45:
            v = rng.choice(known)
            if kind in COPIES:
                return v.name, lambda env: copied(env[v][0])
            return f"{v.name}.clone()", lambda env: copied(env[v][0])
        if kind in INTS and deep < 2 and p < 0.8:
            a, b = self.expr(scope, kind, deep + 1), self.expr(scope, kind, deep + 1)
            sign, act = rng.choice([("+%", lambda x, y: x + y), ("-%", lambda x, y: x - y), ("*%", lambda x, y: x * y), ("^", lambda x, y: x ^ y)])
            return f"({a[0]} {sign} {b[0]})", lambda env: wrap(kind, act(a[1](env), b[1](env)))
        if kind == "bool" and deep < 2 and p < 0.9:
            of = rng.choice([v.kind for v in scope if v.kind in INTS] or ["i32"])
            a, b = self.expr(scope, of, deep + 1), self.literal(of)
            sign, act = rng.choice([("<", lambda x, y: x < y), (">", lambda x, y: x > y), ("!=", lambda x, y: x != y)])
            return f"({a[0]} {sign} {b[0]}{of})", lambda env: act(a[1](env), b[1])
        if kind == "i32" and self.usable(scope, "Pair") and p < 0.95:
            v = rng.choice(self.usable(scope, "Pair"))
            return f"{v.name}.one", lambda env: env[v][0].fields["one"]
        text, value = self.literal(kind)
        return text, lambda env: copied(value)

    def kind(self):
        return self.rng.choice(COPIES if self.rng.random() < 0.65 else OWNED)

    def block(self, indent, scope, f, budget, loop):
        scope = list(scope)
        acts = []
        for _ in range(self.rng.randint(1, budget)):
            act, ends = self.statement(indent, scope, f, budget - 1, loop)
            acts.append(act)
            if ends:
                break

        return lambda env, r, call: in_turn(acts, env, r, call)

    def let(self, indent, scope, kind, text, get, mutable=None, before=None):
        mutable = self.rng.random() < 0.5 if mutable is None else mutable
        v = Var(self.rng.choice(NAMES), kind, mutable)
        line = self.put(indent, f"{'var' if mutable else 'let'} {v.name}: {kind} = {text}")
        key = self.fresh_key()

        def run(env, r, call):
            r.begin(call, line)
            env[v] = [get(env)]
            r.bind(call, v.name, env[v], line, key)
        scope.append(v)
        return run

    def call(self, indent, scope, f):
        rng = self.rng
        targets = [g for g in self.functions if g is not f]
        if f.recursive and rng.random() < 0.3:
            targets = [f]
        if not targets:
            return None
        g = rng.choice(targets)
        if g.fails and not f.fails and rng.random() < 0.3:
            return None
        args, busy = [], []
        for name, kind, mode in g.params:
            if mode == "depth":
                args.append(("depth - 1", lambda env: env[f.depth][0] - 1) if g is f else (str(n := rng.randrange(3)), lambda env, n=n: n))
                continue
            if mode == "mut":
                all_ = self.usable(scope, kind, True)
                if not all_:
                    for v in busy:
                        v.busy = False
                    return None
                v = rng.choice(all_)
                v.busy = True
                busy.append(v)
                args.append((f"mut {v.name}", v))
                continue
            text, get = self.expr(scope, kind)
            args.append((text, get))
        for v in busy:
            v.busy = False
        text = f"{g.name}({', '.join(a[0] for a in args)})"

        def run(env, r):
            cells = [env[a[1]] if isinstance(a[1], Var) else [a[1](env)] for a in args]
            return g.run(r, [c if isinstance(a[1], Var) else c for a, c in zip(args, cells)])
        return g, text, run

    def statement(self, indent, scope, f, budget, loop):
        rng = self.rng
        p = rng.random()
        if budget > 0 and p < 0.34:
            return self.nested(indent, scope, f, budget, loop)
        if p < 0.5:
            made = self.call(indent, scope, f)
            if made:
                return self.call_statement(indent, scope, f, *made)
        if p < 0.7:
            v = [v for v in scope if v in self.usable(scope, v.kind, True) and v.name != "depth"]
            if v:
                return self.change(indent, scope, rng.choice(v)), False
        if p < 0.74 and indent > 1:
            if loop and rng.random() < 0.6:
                how = rng.choice(["break", "continue"])
                line = self.put(indent, how)

                def run(env, r, call):
                    r.begin(call, line)
                    raise Leaves(how)
                return run, True
            if f.fails and rng.random() < 0.6:
                return self.fail(indent, scope), True
            return self.returns(indent, scope, f), True
        if p < 0.78:
            kind = rng.choice(["i32", "Shape", "String", "Vec<i32>", "u64", "Person"])
            text, get = self.expr(scope, kind)
            return self.let(indent, scope, kind, f"same({text}, {rng.randrange(3)})", get), False
        if p < 0.82:
            return self.applied(indent, scope), False
        if p < 0.86 and self.usable(scope, "Pair", True):
            v = rng.choice(self.usable(scope, "Pair", True))
            text, get = self.expr(scope, "i32")
            return self.let(indent, scope, "i32", f"{v.name}.shift({text})" if v.name not in text.replace("(", " ").replace(".", " ").split() else f"{v.name}.shift(1)", self.shifted(v, get, v.name in text.replace("(", " ").replace(".", " ").split())), False
        if p < 0.9:
            v = [v for v in scope if v.kind in COPIES and v in self.usable(scope, v.kind, True) and v.name != "depth"]
            if v:
                self.late = "defer { "
                act = self.change(indent, scope, rng.choice(v))
                self.late = ""
                return ("defer", act), False
        kind = self.kind()
        text, get = self.expr(scope, kind)
        return self.let(indent, scope, kind, text, get), False

    def shifted(self, v, get, plain):
        def run(env):
            pair = env[v][0]
            by = 1 if plain else get(env)
            pair.fields["one"] = wrap("i32", pair.fields["one"] + by)
            pair.fields["two"] = wrap("u8", pair.fields["two"] + 1)
            return pair.fields["one"]
        return run

    def applied(self, indent, scope):
        rng = self.rng
        a, k = self.expr(scope, "i32"), rng.randrange(1, 9)
        counts = [v for v in self.usable(scope, "i32", True) if v.name not in a[0]]
        if counts and rng.random() < 0.6:
            v = rng.choice(counts)

            def get(env):
                n = a[1](env)
                for _ in range(2):
                    env[v][0] = wrap("i32", env[v][0] + 1)
                    n = wrap("i32", n * k)
                return n
            return self.let(indent, scope, "i32", f"apply({a[0]}, |n| {{ {v.name} = {v.name} +% 1; n *% {k} }})", get)
        return self.let(indent, scope, "i32", f"apply({a[0]}, |n| n *% {k})", lambda env: wrap("i32", a[1](env) * k * k))

    def change(self, indent, scope, v):
        rng, kind = self.rng, v.kind
        if kind == "String" and rng.random() < 0.6:
            w = rng.choice("xyz")
            text = f'{v.name}.push_str("{w}")'

            def act(env):
                env[v][0] = Text(env[v][0] + w)
        elif kind == "Vec<i32>" and rng.random() < 0.7:
            e, get = self.expr([s for s in scope if s is not v], "i32")
            text = f"{v.name}.push({e})"

            def act(env):
                env[v][0].append(get(env))
        elif kind == "[u8; 3]" and rng.random() < 0.7:
            i = rng.randrange(3)
            e, get = self.expr(scope, "u8")
            text = f"{v.name}[{i}] = {e}"

            def act(env):
                env[v][0][i] = get(env)
        elif kind == "Pair" and rng.random() < 0.7:
            e, get = self.expr(scope, "u8")
            text = f"{v.name}.two = {e}"

            def act(env):
                env[v][0].fields["two"] = get(env)
        elif kind == "Person" and rng.random() < 0.7:
            e, get = self.expr(scope, "i32")
            text = f"{v.name}.pair.one = {e}"

            def act(env):
                env[v][0].fields["pair"].fields["one"] = get(env)
        else:
            e, get = self.expr(scope, kind)
            text = f"{v.name} = {e}"

            def act(env):
                env[v][0] = get(env)
        line = self.put(indent, self.late + text + (" }" if self.late else ""))

        def run(env, r, call):
            r.begin(call, line)
            act(env)
        return run

    def fail(self, indent, scope):
        k = self.rng.randrange(3)
        if k == 0:
            text, get = "Bad.Empty", lambda env: Variant("Empty")
        elif k == 1:
            e = self.expr(scope, "i32")
            text, get = f"Bad.Low({e[0]})", lambda env: Variant("Low", [e[1](env)])
        else:
            text, get = "Bad.Said('n')", lambda env: Variant("Said", ["n"])
        line = self.put(indent, f"fail {text}")

        def run(env, r, call):
            r.begin(call, line)
            raise Leaves("fails", get(env))
        return run

    def returns(self, indent, scope, f):
        if f.result is None:
            line, get = self.put(indent, "return"), lambda env: None
        else:
            text, get = self.expr(scope, f.result)
            line = self.put(indent, f"return {text}")

        def run(env, r, call):
            r.begin(call, line)
            raise Leaves("returns", get(env))
        return run

    def call_statement(self, indent, scope, f, g, text, invoke):
        rng = self.rng
        spare, error = None, None
        if g.fails:
            if f.fails and rng.random() < 0.6:
                text += "?"
            elif g.result is None:
                text += " catch { e => {} }"
                spare, error = lambda env: None, self.fresh_key()
            else:
                e, spare = self.expr(scope, g.result)
                if rng.random() < 0.5:
                    text += f" else {{ {e} }}"
                else:
                    text += f" catch {{ e => {e} }}"
                    error = self.fresh_key()

        def get(env, r):
            try:
                return invoke(env, r)
            except Leaves as l:
                if l.how != "fails" or spare is None:
                    raise
                if error is not None:
                    call = r.calls[-1]
                    r.bind(call, "e", [l.what], call.last, error)
                return spare(env)
        if g.result is None:
            line = self.put(indent, text)

            def run(env, r, call):
                r.begin(call, line)
                get(env, r)
            return run, False
        v = Var(rng.choice(NAMES), g.result, rng.random() < 0.5)
        line = self.put(indent, f"{'var' if v.mutable else 'let'} {v.name} = {text}")
        key = self.fresh_key()

        def run(env, r, call):
            r.begin(call, line)
            env[v] = [get(env, r)]
            r.bind(call, v.name, env[v], line, key)
        scope.append(v)
        return run, False

    def nested(self, indent, scope, f, budget, loop):
        rng = self.rng
        p = rng.random()
        if p < 0.3:
            c = self.expr(scope, "bool")
            line = self.put(indent, f"if {c[0]} {{")
            then = self.block(indent + 1, scope, f, budget, loop)
            other = None
            if rng.random() < 0.5:
                self.put(indent, "} else {")
                other = self.block(indent + 1, scope, f, budget, loop)
            self.put(indent, "}")

            def run(env, r, call):
                r.begin(call, line)
                if c[1](env):
                    then(env, r, call)
                elif other:
                    other(env, r, call)
            return run, False
        if p < 0.45:
            kind = rng.choice(["Option<u16>", "Option<String>"])
            of = self.usable(scope, kind)
            if of:
                o = rng.choice(of)
                v = Var(rng.choice(NAMES), kind[7:-1], False)
                line = self.put(indent, f"if {o.name} is Some({v.name}) {{")
                key = self.fresh_key()
                o.busy = kind == "Option<String>"
                then = self.block(indent + 1, scope + [v], f, budget, loop)
                o.busy = False
                self.put(indent, "}")

                def run(env, r, call):
                    r.begin(call, line)
                    if env[o][0].name == "Some":
                        env[v] = [copied(env[o][0].fields[0])]
                        r.bind(call, v.name, env[v], line, key)
                        then(env, r, call)
                return run, False
        if p < 0.6 and self.usable(scope, "Shape"):
            o = rng.choice(self.usable(scope, "Shape"))
            line = self.put(indent, f"match {o.name} {{")
            o.busy = True
            arms = []
            for pattern, kinds in [("Line", ["i32"]), ("Line", ["i32"]), ("Box", ["u8", "u8"]), ("Named", ["String"]), ("_", [])]:
                names = rng.sample(NAMES, len(kinds))
                vs = [Var(n, k, False) for n, k in zip(names, kinds)]
                guard = None
                head = {"Line": f"Line({', '.join(names)})", "Named": f"Named({', '.join(names)})", "_": "_"}.get(pattern) or f"Box {{ w: {names[0]}, h: {names[1]} }}"
                if pattern == "Line" and not arms:
                    g = self.literal("i32")
                    guard = lambda env, v=vs[0], n=g[1]: env[v][0] < n
                    head += f" if {names[0]} < {g[0]}"
                at = self.put(indent + 1, head + " => {")
                arms.append((pattern, vs, guard, at, [self.fresh_key() for _ in vs], self.block(indent + 2, scope + vs, f, budget, loop)))
                self.put(indent + 1, "}")
            self.put(indent, "}")
            o.busy = False

            def run(env, r, call):
                r.begin(call, line)
                s = env[o][0]
                for pattern, vs, guard, at, keys, body in arms:
                    if pattern not in (s.name, "_"):
                        continue
                    for v, x in zip(vs, s.fields):
                        env[v] = [copied(x)]
                    for v, k in zip(vs, keys):
                        r.bind(call, v.name, env[v], at, k)
                    if guard and not guard(env):
                        continue
                    body(env, r, call)
                    return
            return run, False
        name = rng.choice(NAMES)
        key = self.fresh_key()
        if p < 0.78:
            of = self.usable(scope, "Vec<i32>")
            if of and rng.random() < 0.7:
                o = rng.choice(of)
                changes = o.mutable and rng.random() < 0.5
                v = Var(name, "i32", changes)
                head = f"for {'mut ' if changes else ''}{name} in {'mut ' if changes else ''}{o.name} {{"
            else:
                o, changes = None, False
                low, high = rng.randrange(3), rng.randrange(2, 5)
                v = Var(name, "i32", False)
                head = f"for {name} in {low}..{high}i32 {{"
            turn = Var(f"turn{key}", "i32", True)
            first, turn_key = self.put(indent, f"var {turn.name}: i32 = 0"), self.fresh_key()
            line = self.put(indent, head)
            step = self.put(indent + 1, f"{turn.name} += 1")
            if o:
                o.busy = True
            body = self.block(indent + 1, scope + [v], f, budget, True)
            if o:
                o.busy = False
            self.put(indent, "}")

            def run(env, r, call):
                r.begin(call, first)
                env[turn] = [0]
                r.bind(call, turn.name, env[turn], first, turn_key)
                r.begin(call, line)
                items = env[o][0] if o else list(range(low, high))
                for i in range(len(items)):
                    env[v] = Seat(items, i) if changes else [items[i]]
                    r.bind(call, name, env[v], line, key)
                    r.begin(call, step)
                    env[turn][0] += 1
                    try:
                        body(env, r, call)
                    except Leaves as l:
                        if l.how not in ("break", "continue"):
                            raise
                        r.begin(call, line)
                        if l.how == "break":
                            return
                        continue
                    r.begin(call, line)
            return run, False
        v = Var(f"turn{key}", "i32", True)
        first = self.put(indent, f"var {v.name}: i32 = 0")
        most = rng.randrange(1, 4)
        hidden = Var(v.name, "none", False)
        if rng.random() < 0.5:
            line = self.put(indent, f"while {v.name} < {most} {{")
            step = self.put(indent + 1, f"{v.name} += 1")
            body = self.block(indent + 1, scope + [hidden], f, budget, True)
            self.put(indent, "}")

            def run(env, r, call):
                r.begin(call, first)
                env[v] = [0]
                r.bind(call, v.name, env[v], first, key)
                while True:
                    r.begin(call, line)
                    if env[v][0] >= most:
                        return
                    r.begin(call, step)
                    env[v][0] += 1
                    try:
                        body(env, r, call)
                    except Leaves as l:
                        if l.how == "break":
                            return
                        if l.how != "continue":
                            raise
            return run, False
        self.put(indent, "loop {")
        step = self.put(indent + 1, f"{v.name} += 1")
        test = self.put(indent + 1, f"if {v.name} > {most} {{ break }}")
        body = self.block(indent + 1, scope + [hidden], f, budget, True)
        self.put(indent, "}")

        def run(env, r, call):
            r.begin(call, first)
            env[v] = [0]
            r.bind(call, v.name, env[v], first, key)
            while True:
                r.begin(call, step)
                env[v][0] += 1
                r.begin(call, test)
                if env[v][0] > most:
                    return
                try:
                    body(env, r, call)
                except Leaves as l:
                    if l.how == "break":
                        return
                    if l.how != "continue":
                        raise
        return run, False

    def function(self, k):
        rng = self.rng
        f = Function(k)
        f.recursive, f.fails = rng.random() < 0.4, rng.random() < 0.4
        f.result = self.kind() if rng.random() < 0.85 else None
        f.params, scope = [], []
        if f.recursive:
            f.params.append(("depth", "u8", "depth"))
        for n in rng.sample(NAMES, rng.randrange(0, 4)):
            f.params.append((n, self.kind(), "mut" if rng.random() < 0.25 else "read"))
        for n, kind, mode in f.params:
            v = Var(n, kind, mode == "mut")
            v.busy = n == "depth"
            scope.append(v)
        vars_ = list(scope)
        f.depth = vars_[0] if f.recursive else None
        inline = rng.choice(["", "", "@inline ", "@noinline "])
        if inline:
            self.put(0, inline.strip())
        clause = " needs Alloc" + (" fails Bad" if f.fails else "")
        line = self.put(0, f"fn {f.name}({', '.join(('mut ' if m == 'mut' else '') + f'{n}: {t}' for n, t, m in f.params)}){f' -> {f.result}' if f.result else ''}{clause} {{")
        f.line = line
        acts = []
        if f.recursive:
            text, low = self.literal(f.result) if f.result else ("", None)
            at = self.put(1, "if depth == 0 {")
            back = self.put(2, f"return {text}".rstrip())
            self.put(1, "}")

            def stop(env, r, call):
                r.begin(call, at)
                if env[f.depth][0] == 0:
                    r.begin(call, back)
                    raise Leaves("returns", copied(low))
            acts.append(stop)
        for _ in range(rng.randrange(1, 6)):
            acts.append(self.statement(1, scope, f, 3, False)[0])
        if f.result:
            text, get = self.expr(scope, f.result)
            end = self.put(1, text)

            def tail(env, r, call):
                r.begin(call, end)
                raise Leaves("returns", get(env))
            acts.append(tail)
        self.put(0, "}")

        def run(r, cells):
            env = dict(zip(vars_, cells))
            call = r.enter(f.name, line, 4, [(p[0], c) for p, c in zip(f.params, cells)])
            try:
                in_turn(acts, env, r, call)
            except Leaves as l:
                r.leave(call, l.how, l.what)
                if l.how == "fails":
                    raise
                return l.what
            r.leave(call, "returns", None)
            return None
        f.run = run
        self.functions.append(f)


def program(seed):
    rng = random.Random(seed)
    m = Maker(rng)
    for k in range(rng.randrange(6, 13)):
        m.function(k)
    main = Function(-1)
    main.recursive, main.fails, main.name = False, False, "main"
    m.put(0, "fn main() needs Out, Alloc {")
    scope, acts = [], []
    for f in m.functions:
        for _, kind, mode in f.params:
            if mode == "mut":
                text, get = m.literal(kind)
                v = Var(f"m{m.fresh_key()}", kind, True)
                line = m.put(1, f"var {v.name}: {kind} = {text}")
                scope.append(v)
                acts.append((line, lambda env, r, v=v, value=get: env.__setitem__(v, [copied(value)])))
        for _ in range(rng.randrange(1, 3)):
            made = m.call(1, scope, main)
            if made is None:
                continue
            g, text, invoke = made
            spare = " catch { e => {} }" if g.fails and not g.result else ""
            if g.fails and g.result:
                spare = f" else {{ {m.literal(g.result)[0]} }}"
            line = m.put(1, text + spare if not g.result else f"let _r{m.fresh_key()} = {text}{spare}")

            def act(env, r, invoke=invoke):
                try:
                    invoke(env, r)
                except Leaves as l:
                    assert l.how == "fails"
            acts.append((line, act))
    m.put(1, 'Out.println("end")')
    m.put(0, "}")
    r, env = Run(), {}
    for line, act in acts:
        before, r.steps = (len(r.out), set(r.met), copied([c[0] for c in env.values()])), 0
        try:
            act(env, r)
        except (OverflowError, RecursionError):
            m.lines[line - 1] = ""
            r.out, r.met, r.calls = r.out[:before[0]], before[1], []
            for c, v in zip(env.values(), before[2]):
                c[0] = v
    for f in m.functions:
        if f.name not in r.met:
            r.out.append(f"trace: `{f.name}` was never called")
    return "\n".join(m.lines) + "\n", "\n".join(r.out) + "\n", ",".join(f.name for f in m.functions)


def joined(text):
    lines = []
    for line in text.splitlines():
        now = re.match(r" *\d+: ", line)
        if now and lines and lines[-1].startswith(now[0]):
            lines[-1] += ", " + line[now.end():]
        else:
            lines.append(line)
    return lines


def judge(seed, folders):
    text, wanted, names = program(seed)
    folder = folders.get()
    with open(os.path.join(folder, "main.dream"), "w") as file:
        file.write(text)
    ran = subprocess.run([DREAM, "run", "main.dream", "--trace", names, "--limit", "100000"], capture_output=True, text=True, timeout=120, cwd=folder)
    folders.put(folder)
    said = ran.stderr
    if "error" in said and ran.returncode == 1:
        return "refused " + said[:300]
    lines = said.split("\n")
    said = "\n".join(lines[next((i for i, l in enumerate(lines) if re.match(r"f\d+\(|trace: ", l)), 0):])
    if (ran.returncode, ran.stdout, joined(said)) == (0, "end\n", joined(wanted)):
        return None
    if KEEP:
        os.makedirs(KEEP, exist_ok=True)
        for name, what in [("dream", text), ("wanted", wanted), ("got", said)]:
            with open(os.path.join(KEEP, f"traces{seed}.{name}"), "w") as file:
                file.write(what)
    a, b = joined(wanted), joined(said)
    k = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
    return f"seed {seed}: exit {ran.returncode}, line {k + 1}\nwanted\n" + "\n".join(a[max(0, k - 3):k + 3]) + "\ngot\n" + "\n".join(b[max(0, k - 3):k + 3])


def main():
    first, count = int(sys.argv[1]), int(sys.argv[2])
    jobs = int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    folders = queue.Queue()
    with tempfile.TemporaryDirectory() as folder, concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        for i in range(jobs):
            os.makedirs(os.path.join(folder, str(i)))
            folders.put(os.path.join(folder, str(i)))
        said = list(pool.map(lambda seed: judge(seed, folders), range(first, first + count)))
    refused = [s for s in said if s and s.startswith("refused")]
    wrong = [s for s in said if s and s not in refused]
    for w in wrong[:4]:
        print(w)
    for w in refused[:3]:
        print(w)
    print(f"{count} programs, {len(refused)} refused, {len(wrong)} wrong")
    sys.exit(bool(wrong))


main()
