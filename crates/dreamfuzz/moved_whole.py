import random
import struct

import handed_over
from handed_over import BITS, L, digest, mix, size_of

HEAD = """@trusted
use std.room.{Room, Space}
use std.task.TaskIo
trait Tells { fn tell(self, x: u64) -> u64 }
@noinline
fn seen<T: Copy>(x: T) -> T { x }
fn mix(h: u64, x: u64) -> u64 { ((h ^ x) *% 0x9e3779b97f4a7c15).rotate_left(23) }
HOW fn room_of<T: Copy, const N: usize>(xs: [T]) -> Room<T, N> {
    var r: Room<T, N> = Room.new()
    for x in xs { if r.left() > 0 { r.push(x) } }
    r
}
HOW fn space_of<T: Copy, const N: usize>(xs: [T]) -> Space<T, N> {
    var s: Space<T, N> = Space.new()
    for i in 0..min(xs.len, N) { s.spare()[i] = xs[i] }
    s
}
HOW fn both<A, B>(move a: A, move b: B) -> (B, A) { (move b, move a) }
HOW fn itself<A>(move a: A) -> A { move a }
HOW fn perhaps<A>(move a: A, yes: bool) -> A? { if yes { Some(move a) } else { None } }
struct Held<A, B> { at: B, it: A }
enum Way<A, B> { First(A), Second(B), Neither }
HOW fn way<A, B>(move a: A, move b: B, k: usize) -> Way<A, B> { if k == 0 { First(move a) } else if k == 1 { Second(move b) } else { Neither } }
HOW fn first<A, B>(move w: Way<A, B>) -> A? {
    match move w {
        First(a) => Some(move a)
        Second(b) => None
        Neither => None
    }
}
HOW fn pair<A>(move a: A, move b: A) -> [A; 2] { [move a, move b] }
HOW fn held<A, B>(move a: A, move b: B) -> Held<A, B> { Held { at: move b, it: move a } }
"""
LEAVES = ["u8", "u8", "u16", "u16", "u32", "u32", "u64", "i8", "i16", "f32", "f32", "f64"]


def name_of(t):
    kind = t[0]
    if kind in ("room", "space"):
        return f"{'Room' if kind == 'room' else 'Space'}<{t[1][1]}, {t[2]}>"
    if kind == "arr":
        return f"[{name_of(t[1])}; {t[2]}]"
    if kind == "tup":
        return "(" + ", ".join(map(name_of, t[1])) + ")"
    return name_of(t[1]) + "?" if kind == "opt" else t[1]


def bytes_of(t):
    kind = t[0]
    if kind in ("room", "space"):
        return size_of(t[1]) * t[2] + 8 * (kind == "room")
    parts = {"leaf": lambda: [], "arr": lambda: [t[1]] * t[2], "struct": lambda: [x for _, x in t[2]], "tup": lambda: t[1], "opt": lambda: [t[1]], "enum": lambda: [x for _, ts in t[2] for x in ts]}[kind]()
    return size_of(t) if kind == "leaf" else sum(map(bytes_of, parts))


def says(t, v, h):
    kind = t[0]
    if kind in ("room", "space"):
        h = mix(h, len(v))
        for x in v:
            h = mix(h, x)
        return h
    if kind == "leaf":
        return digest(t, v, h)
    if kind == "opt":
        return mix(h, 77) if v is None else says(t[1], v[0], mix(h, 78))
    if kind == "enum":
        h, parts = mix(h, 90 + v[0]), zip(t[2][v[0]][1], v[1])
    else:
        parts = ((t[1], x) for x in v) if kind == "arr" else zip([x for _, x in t[2]] if kind == "struct" else t[1], v)
    for x, y in parts:
        h = says(x, y, h)
    return h


class Program:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.count, self.types, self.functions, self.digests, self.names = 0, [], [], {}, []
        self.inlined = self.r.choice([0, 0.4, 1])
        self.lines, self.want, self.h = [], [], 1
        self.variables = []
        for i, t in enumerate(self.some_types()):
            for k in range(2):
                v = self.value(t)
                name = f"v{2 * i + k}"
                self.lines.append(f"var {name}: {name_of(t)} = {self.made(t, v)}")
                self.variables.append([name, t, v])
        for x in self.variables:
            self.tell(x)
        for _ in range(14):
            a = self.r.choice(self.variables)
            b = next(x for x in self.variables if x[1] is a[1] and x is not a)
            self.r.choice(KINDS)(self, self.new("f"), a, b, self.r.choice([x for x in self.variables if x is not a]))
        for x in self.variables:
            self.tell(x)
        self.halfway()
        body = "\n    ".join(self.lines)
        main = f"fn main(args: [str])\n    needs Alloc, Out\n{{\n    let z = args.len - args.len\n    provide Io = TaskIo.new()\n    var h = 1u64\n    {body}\n}}\n"
        self.source = HEAD.replace("HOW", self.how()) + "\n".join(self.types + self.functions) + "\n" + main
        self.expected = "".join(f"{x}\n" for x in self.want)

    def new(self, prefix):
        self.count += 1
        return f"{prefix}{self.count}"

    def how(self):
        return "" if self.r.random() < self.inlined else "@noinline "

    def unsaid(self):
        leaf = ("leaf", self.r.choice(LEAVES))
        size = max(BITS[leaf[1]] // 8, 1)
        if self.r.random() < 0.5:
            return ("space", leaf, self.r.randrange(1, 24 // size + 1))
        return ("room", leaf, self.r.randrange(1, max(16 // size, 1) + 1))

    def some_types(self):
        found = [self.unsaid()]
        while len(found) < 3:
            t = self.around(self.unsaid())
            if bytes_of(t) <= 64:
                found.append(t)
        return found

    def around(self, t):
        r = self.r
        beside = lambda: [("leaf", r.choice(LEAVES)) if r.random() < 0.8 else self.unsaid() for _ in range(r.choice([0, 1, 1, 2]))]
        parts = [t, *beside()]
        r.shuffle(parts)
        kind = r.choice(["struct", "struct", "tup", "opt", "enum", "arr"])
        if kind == "struct":
            name = self.new("S")
            fields = [(f"a{i}", x) for i, x in enumerate(parts)]
            self.types.append(f"{r.choice(['', '', '@ordered '])}struct {name} {{ " + ", ".join(f"{f}: {name_of(x)}" for f, x in fields) + " }")
            t = ("struct", name, fields)
        elif kind == "tup" and len(parts) > 1:
            t = ("tup", parts)
        elif kind == "opt":
            t = ("opt", t)
        elif kind == "arr":
            t = ("arr", t, r.choice([1, 2, 2, 3]))
        else:
            forms = [(self.new("V"), parts), (self.new("V"), beside()), (self.new("V"), [])][: r.choice([2, 3])]
            r.shuffle(forms)
            name = self.new("E")
            self.types.append(f"enum {name} {{ " + ", ".join(v + (f"({', '.join(map(name_of, ts))})" if ts else "") for v, ts in forms) + " }")
            t = ("enum", name, forms)
        return self.around(t) if r.random() < 0.3 else t

    def value(self, t):
        r, kind = self.r, t[0]
        if kind == "leaf":
            return r.getrandbits(BITS[t[1]])
        if kind in ("room", "space"):
            return [self.value(t[1]) for _ in range(t[2] if kind == "space" else r.choice([0, t[2], t[2], r.randrange(t[2] + 1)]))]
        if kind == "arr":
            return [self.value(t[1]) for _ in range(t[2])]
        if kind in ("struct", "tup"):
            return [self.value(x) for x in ([x for _, x in t[2]] if kind == "struct" else t[1])]
        if kind == "opt":
            return None if r.random() < 0.2 else [self.value(t[1])]
        i = r.randrange(len(t[2]))
        return (i, [self.value(x) for x in t[2][i][1]])

    def number(self, name, v):
        bits = BITS[name]
        text = f"{name}.from_bits(0x{v:x}u{bits})" if name[0] == "f" else f"(0x{v:x}u{bits} as {name})" if name[0] == "i" else f"0x{v:x}{name}"
        return f"seen({text})" if self.r.random() < 0.6 else text

    def written(self, t, v):
        kind = t[0]
        if kind == "leaf":
            return self.number(t[1], v)
        if kind in ("room", "space"):
            given = v or [self.value(t[1])]
            text = "[" + ", ".join(self.number(t[1][1], x) for x in given) + "]" + ("" if v else "[..0]")
            return f"{kind}_of<{t[1][1]}, {t[2]}>({text})"
        if kind == "arr":
            return "[" + ", ".join(self.written(t[1], x) for x in v) + "]"
        if kind == "struct":
            return t[1] + " { " + ", ".join(f"{f}: {self.written(x, y)}" for (f, x), y in zip(t[2], v)) + " }"
        if kind == "tup":
            return "(" + ", ".join(self.written(x, y) for x, y in zip(t[1], v)) + ")"
        if kind == "opt":
            return "None" if v is None else f"Some({self.written(t[1], v[0])})"
        form, ts = t[2][v[0]]
        return form + (f"({', '.join(self.written(x, y) for x, y in zip(ts, v[1]))})" if ts else "")

    def function(self, name, signature, *body):
        self.names.append(name)
        lines = "\n    ".join(body)
        self.functions.append(f"{self.how()}fn {name}{signature} {{\n    {lines}\n}}")

    def made(self, t, v):
        if self.r.random() < 0.5:
            return self.written(t, v)
        name = self.new("made")
        self.function(name, f"() -> {name_of(t)}", self.written(t, v))
        return f"{name}()"

    def digest_of(self, t):
        key = name_of(t)
        if key in self.digests:
            return self.digests[key]
        name = self.digests[key] = self.new("dig")
        kind = t[0]
        bits = lambda n, x: {"f32": f"{x}.to_bits() as u64", "f64": f"{x}.to_bits()"}.get(n, f"{x} as u{n[1:]} as u64")
        if kind == "leaf":
            body = [f"mix(h, {bits(t[1], 'x')})"]
        elif kind in ("room", "space"):
            given = "x.as_slice()" if kind == "room" else f"x.filled({t[2]})"
            body = [f"var g = mix(h, {given}.len as u64)", f"for y in {given} {{ g = mix(g, {bits(t[1][1], 'y')}) }}", "g"]
        elif kind == "opt":
            body = [f"match x {{ Some(y) => {self.digest_of(t[1])}(mix(h, 78), y), None => mix(h, 77) }}"]
        elif kind == "enum":
            arms = []
            for i, (form, ts) in enumerate(t[2]):
                e = f"mix(h, {90 + i})"
                for j, x in enumerate(ts):
                    e = f"{self.digest_of(x)}({e}, y{j})"
                arms.append(form + (f"({', '.join(f'y{j}' for j in range(len(ts)))})" if ts else "") + f" => {e}")
            body = ["match x { " + ", ".join(arms) + " }"]
        else:
            parts = [(f"x[{i}]", t[1]) for i in range(t[2])] if kind == "arr" else [(f"x.{f}", y) for f, y in t[2]] if kind == "struct" else [(f"x.{i}", y) for i, y in enumerate(t[1])]
            body = ["var g = h", *(f"g = {self.digest_of(y)}(g, {p})" for p, y in parts), "g"]
        lines = "\n    ".join(body)
        self.functions.append(f"{self.how()}fn {name}(h: u64, x: {key}) -> u64 {{\n    {lines}\n}}")
        return name

    def tell(self, x):
        self.h = says(x[1], x[2], self.h)
        self.want.append(self.h)
        self.lines += [f"h = {self.digest_of(x[1])}(h, {x[0]})", 'Out.println("{h}")']

    def steps(self):
        r, n = self.r, self.new("steps")
        leaves = [r.choice(LEAVES) for _ in range(r.choice([0, 1, 1, 2, 2, 3, 4]))]
        now, count = [r.getrandbits(8) for _ in leaves], r.randrange(3, 12)
        bits = lambda x, name: {"f32": f"{name}.to_bits() as u64", "f64": f"{name}.to_bits()"}.get(x, f"{name} as u{x[1:]} as u64")
        params = [f"p{i}: {x}" for i, x in enumerate(leaves)] + ["n: u8"]
        r.shuffle(params)
        body = [f"var v{i} = p{i}" for i in range(len(leaves))] + ["for i in 0..n {", "    var h = i as u64"]
        for i, x in enumerate(leaves):
            body += [f"    v{i} " + ("+= 1.0" if x[0] == "f" else "= v%d *%% 5 +%% 3" % i), f"    h = mix(h, {bits(x, f'v{i}')})"]
        lines = "\n    ".join(body + ["    yield h", "}"])
        self.functions.append(f"fn {n}({', '.join(params)}) -> Iter<u64> {{\n    {lines}\n}}")
        given = {f"p{i}": f"{v}.0{x}" if x[0] == "f" else f"seen({v}u8) as {x}" for i, (x, v) in enumerate(zip(leaves, now))} | {"n": str(count)}
        if any(x == "i8" for x in leaves):
            given |= {f"p{i}": f"seen({v}u8) as i8" for i, (x, v) in enumerate(zip(leaves, now)) if x == "i8"}
        will = []
        for k in range(count):
            h = k
            for i, x in enumerate(leaves):
                now[i] = now[i] + 1 if x[0] == "f" else (now[i] * 5 + 3) % (1 << BITS[x])
                raw = now[i] if x[0] != "f" else int.from_bytes(struct.pack("<f" if x == "f32" else "<d", now[i]), "little")
                h = mix(h, raw)
            will.append(h)
        return self.named("iter", f"{n}({', '.join(given[p.split(':')[0]] for p in params)})", will)

    def named(self, kind, made, will):
        name = self.new("it")
        self.lines.append(f"var {name}{': any Tells' if kind == 'any Tells' else ''} = {made}")
        return [name, kind, will, made]

    def around_a_value(self, kind):
        _, t, _ = self.r.choice(self.variables)
        v, held, dig = self.value(t), self.new("held"), self.digest_of(t)
        self.lines.append(f"let {held}: {name_of(t)} = {self.made(t, v)}")
        if kind == "task":
            return self.named(kind, f"Io.spawn(move || {dig}(5, {held}))", says(t, v, 5))
        if kind == "closure":
            return self.named(kind, f"move |x: u64| {dig}(x, {held})", (t, v))
        name = self.new("T")
        self.types.append(f"struct {name} {{ it: {name_of(t)}, at: u8 }}\nimpl Tells for {name} {{ fn tell(self, x: u64) -> u64 {{ {dig}(x, self.it) }} }}")
        return self.named("any Tells", f"{name} {{ it: move {held}, at: 3 }}", (t, v))

    def step(self, it, count):
        name, kind, will, _ = it
        for _ in range(count):
            if kind == "task":
                return
            if kind == "iter":
                said, call = will.pop(0) if will else 7, f"{name}.next() else {{ 7 }}"
            else:
                x = self.r.getrandbits(16)
                said, call = says(*will, x), f"{name}.tell({x})" if kind == "any Tells" else f"{name}({x})"
            self.said(call, said)

    def said(self, call, said):
        self.h = mix(self.h, said)
        self.want.append(self.h)
        self.lines += [f"h = mix(h, {call})", 'Out.println("{h}")']

    def halfway(self):
        r = self.r
        its = [self.steps()] + [self.steps() if k == "iter" else self.around_a_value(k) for k in r.choices(["iter", "closure", "any Tells", "task"], k=2)]
        for _ in range(8):
            r.shuffle(its)
            (a, kind, will, made), (b, *_) = its[:2]
            c, d, x = self.new("it"), self.new("it"), r.choice(LEAVES)
            other = self.number(x, r.getrandbits(BITS[x]))
            if r.random() < 0.3:
                _, t, v = r.choice(self.variables)
                e, given = self.new("other"), self.made(t, v)
                self.lines.append(f"let {e}: {name_of(t)} = {given}")
                other = f"move {e}"
            way = r.randrange(6) if kind != "task" else r.choice([0, 1, 5])
            if way == 0:
                self.lines.append(f"var ({d}, {c}) = both(move {a}, move {b})")
                its[1][0] = d
            elif way == 1:
                self.lines.append(f"var {c} = itself(move {a})")
            elif way == 2:
                self.lines.append(f'var {c} = perhaps(move {a}, z == 0) else {{ panic("gone") }}')
            elif way == 3:
                self.lines.append(f'var {c} = first(way(move {a}, {other}, z)) else {{ panic("gone") }}')
            elif way == 4 and kind == "iter":
                pair = [f"move {a}", made]
                at = r.randrange(2)
                self.lines += [f"let [{d}, {d}b] = pair({', '.join(pair[::-1] if at else pair)})", f"var {c} = move {d}{'b' if at else ''}"]
            else:
                self.lines += [f"var {d} = held(move {a}, {other})", f"var {c} = move {d}.it"]
            its[0][0] = c
            self.step(its[0], r.choice([0, 1, 1, 2]))
            self.step(its[1], r.choice([0, 0, 1]))
        for it in its:
            if it[1] == "task":
                self.said(f"Io.wait(move {it[0]})", it[2])
            else:
                self.step(it, len(it[2]) + 1)

    def same(self, n, a, b, c):
        t = name_of(a[1])
        self.function(n, f"(move x: {t}) -> {t}", "x")
        self.lines.append(f"{a[0]} = {n}(move {a[0]})")
        self.tell(a)

    def two(self, n, a, b, c):
        t, u, p, q = name_of(a[1]), name_of(c[1]), self.new("p"), self.new("q")
        if self.r.random() < 0.3:
            n = "both"
        else:
            self.function(n, f"(move x: {t}, move y: {u}) -> ({u}, {t})", "(move y, move x)")
        self.lines += [f"let ({q}, {p}) = {n}(move {a[0]}, move {c[0]})", f"{a[0]} = move {p}", f"{c[0]} = move {q}"]
        self.tell(a)
        self.tell(c)

    def beside_many(self, n, a, b, c):
        t, p, g, given = name_of(a[1]), self.new("p"), self.new("g"), [("leaf", self.r.choice(LEAVES)) for _ in range(self.r.randrange(1, 11))]
        at, values, sum_, body = self.r.randrange(len(given) + 1), [self.value(x) for x in given], 5, ["var g = 5u64"]
        params, args = [], []
        for i, (x, v) in enumerate(zip(given, values)):
            params.append(f"p{i}: {x[1]}")
            args.append(self.number(x[1], v))
            body.append(f"g = {self.digest_of(x)}(g, p{i})")
            sum_ = digest(x, v, sum_)
        params.insert(at, f"move x: {t}")
        args.insert(at, f"move {a[0]}")
        self.function(n, f"({', '.join(params)}) -> ({t}, u64)", *body, "(move x, g)")
        self.lines += [f"let ({p}, {g}) = {n}({', '.join(args)})", f"{a[0]} = move {p}"]
        self.tell(a)
        self.tell((g, L, sum_))

    def maybe(self, n, a, b, c):
        t, k, p = name_of(a[1]), self.r.randrange(2), self.new("p")
        self.function(n, f"(move x: {t}, n: usize) -> {t}?", "if n == 1 { return None }", "Some(move x)")
        self.lines += [f"match {n}(move {a[0]}, z + {k}) {{", f"    Some({p}) => {{ {a[0]} = move {p} }}", f"    None => {{ {a[0]} = {self.written(b[1], b[2])} }}", "}"]
        if k:
            a[2] = b[2]
        self.tell(a)

    def fails(self, n, a, b, c):
        t, u, bad, k, p, q = name_of(a[1]), name_of(c[1]), self.new("Bad"), self.r.randrange(2), self.new("p"), self.new("q")
        self.types.append(f"struct {bad} {{ at: {u}, code: u8 }}")
        self.function(n, f"(move x: {t}, move y: {u}, n: usize) -> ({t}, {u})\n    fails {bad}\n", f"if n == 1 {{ fail {bad} {{ at: move y, code: 9 }} }}", "(move x, move y)")
        again = self.written(a[1], a[2])
        self.lines += [f"let ({p}, {q}) = {n}(move {a[0]}, move {c[0]}, z + {k}) catch {{ {bad} {{ at, code }} => ({again}, move at) }}", f"{a[0]} = move {p}", f"{c[0]} = move {q}"]
        self.tell(a)
        self.tell(c)

    def put_in(self, n, a, b, c):
        t, p = name_of(a[1]), self.new("p")
        self.function(n, f"(mut x: {t}, move y: {t}) -> {t}", "replace(mut x, move y)")
        self.lines += [f"let {p} = {n}(mut {a[0]}, move {b[0]})", f"{b[0]} = move {p}"]
        a[2], b[2] = b[2], a[2]
        self.tell(a)
        self.tell(b)

    def by_callback(self, n, a, b, c):
        t = name_of(a[1])
        self.function(n, f"(f: fn(move {t}) -> {t}, move x: {t}) -> {t}", "f(move x)")
        self.lines.append(f"{a[0]} = {n}(|move x| x, move {a[0]})")
        self.tell(a)

    def out_of_a_list(self, n, a, b, c):
        t, p, q = name_of(a[1]), self.new("p"), self.new("q")
        self.function(n, f"(move x: {t}, move y: {t}) -> ({t}?, {t}?)\n    needs Alloc\n", f"var xs: Vec<{t}> = [move x, move y]", "let last = xs.pop()", "(xs.pop(), move last)")
        self.lines += [f"let ({p}, {q}) = {n}(move {a[0]}, move {b[0]})", f"{a[0]} = {p} else {{ return }}", f"{b[0]} = {q} else {{ return }}"]
        self.tell(a)
        self.tell(b)


P = Program
KINDS = [P.same, P.two, P.two, P.beside_many, P.beside_many, P.maybe, P.fails, P.put_in, P.by_callback, P.out_of_a_list]

if __name__ == "__main__":
    handed_over.main(Program)
