import concurrent.futures
import copy
import os
import pathlib
import platform
import random
import shutil
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

HERE = pathlib.Path(__file__).resolve().parent
DREAM = os.environ.get("DREAM") or str(HERE.parents[1] / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-handed-over-"))
FULL = 2**64 - 1
BITS = {"f32": 32, "f64": 64, "u8": 8, "u16": 16, "u32": 32, "u64": 64, "i8": 8, "i16": 16, "i32": 32, "i64": 64, "bool": 1}
SMALL = ["u8", "u16", "i8", "bool", "u32", "u16"]
ODD = {
    "f32": [0x80000000, 0x7FC00000, 0x7FA00001, 0xFFC12345, 0x7F800000, 0xFF800000, 1, 0x3F800000, 0, 0x7F800001],
    "f64": [1 << 63, 0x7FF8000000000000, 0x7FF4000000000001, 0xFFF8000012345678, 0x7FF0000000000000, 1, 0x3FF0000000000000, 0, 0x36A0000000000000],
}
F, D, B, W, L = [("leaf", x) for x in ("f32", "f64", "u8", "u32", "u64")]
SIDES = [[D], [F, F], [F], [W, F], [F, W], [B, F, F], [D, F], [F, F, F], [L], [("arr", F, 3)], [("arr", F, 2)], [("arr", D, 2)], [B, D], [("arr", F, 4), B], []]
HEAD = """use std.cpu.has_newer_cpu
struct Empty {}
@noinline
fn seen<T: Copy>(x: T) -> T { x }
fn mix(h: u64, x: u64) -> u64 { ((h ^ x) *% 0x9e3779b97f4a7c15).rotate_left(23) }
"""


def flags_of_the_processor():
    try:
        return set(pathlib.Path("/proc/cpuinfo").read_text().partition("flags")[2].partition("\n")[0].split())
    except OSError:
        return set()


def ways():
    found = [(m, ()) for m in (["--debug"], ["-O"], ["--small"], ["--interp"])]
    if platform.machine().lower() in ("x86_64", "amd64"):
        found += [([m, "--cpu=x86-64-v2"], ()) for m in ("-O", "--small")]
        found += [(["-O", f"--cpu={cpu}"], ()) for cpu, flag in (("x86-64-v3", "avx2"), ("znver4", "avx512_bf16"), ("znver5", "avx512_vp2intersect")) if flag in flags_of_the_processor()]
    for machine in ("aarch64", "riscv64"):
        if shutil.which(f"qemu-{machine}"):
            found += [([m, f"--target={machine}-linux"], (f"qemu-{machine}",)) for m in ("-O", "--small", "--debug")]
    if shutil.which("node"):
        found += [([m, "--target=wasm32-wasi"], ("node", "--no-warnings", str(HERE / "wasi.mjs"))) for m in ("-O", "--small", "--debug")]
    return found + [([m, what], ()) for what in ("BREAK", "NOISE") for m in ("-O", "--small")]


def mix(h, x):
    h = (h ^ x) * 0x9E3779B97F4A7C15 & FULL
    return (h << 23 | h >> 41) & FULL


def name_of(t):
    kind = t[0]
    if kind == "arr":
        return f"[{name_of(t[1])}; {t[2]}]"
    if kind == "tup":
        return "(" + ", ".join(map(name_of, t[1])) + ")"
    return name_of(t[1]) + "?" if kind == "opt" else t[1]


def size_of(t):
    kind = t[0]
    if kind == "leaf":
        return max(BITS[t[1]] // 8, 1)
    if kind == "arr":
        return size_of(t[1]) * t[2]
    if kind == "struct":
        return sum(size_of(x) for _, x in t[2])
    if kind == "tup":
        return sum(map(size_of, t[1]))
    if kind == "opt":
        return 1 + size_of(t[1])
    return 1 + max(sum(map(size_of, ts)) for _, ts in t[2]) if kind == "enum" else 0


def digest(t, v, h):
    kind = t[0]
    if kind == "leaf":
        return mix(h, v)
    if kind == "opt":
        return mix(h, 77) if v is None else digest(t[1], v[0], mix(h, 78))
    if kind == "enum":
        h, parts = mix(h, 90 + v[0]), zip(t[2][v[0]][1], v[1])
    elif kind == "arr":
        parts = ((t[1], x) for x in v)
    elif kind == "struct":
        parts = zip((x for _, x in t[2]), v)
    else:
        parts = zip(t[1], v) if kind == "tup" else ()
    for x, y in parts:
        h = digest(x, y, h)
    return h


def part_at(v, at):
    for a in at:
        v = v[a]
    return v


def with_part(v, at, x):
    if not at:
        return copy.deepcopy(x)
    v = list(v)
    v[at[0]] = with_part(v[at[0]], at[1:], x)
    return v


class Variable:
    def __init__(self, name, type_, value):
        self.name, self.type, self.value = name, type_, value


class Program:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.count, self.types, self.functions, self.digests, self.names = 0, [], [], {}, []
        self.inlined = self.r.choice([0, 0.4, 1])
        self.small = self.r.random() < 0.4
        self.lines, self.want, self.h = [], [], 1
        steps = [self.step(k, types) for types in [self.four_types()] for k in range(4)]
        calls = "".join(f"    h = step{k}(h, z)\n" for k in range(4))
        main = f"fn main(args: [str])\n    needs Alloc, Io, Out\n{{\n    let z = args.len - args.len\n    var h = 1u64\n{calls}    Out.println(\"end {{h}}\")\n}}\n"
        self.source = HEAD + "\n".join(self.types + self.functions + steps) + "\n" + main
        self.expected = "".join(f"{x}\n" for x in self.want) + f"end {self.h}\n"

    def new(self, prefix):
        self.count += 1
        return f"{prefix}{self.count}"

    def four_types(self):
        found = []
        while len(found) < 4:
            t = self.any_type(3)
            if t[0] != "leaf" and (4 <= size_of(t) <= 56 or self.r.random() < 0.1 and size_of(t) < 200):
                found.append(t)
        return found

    def leaf(self):
        others = ["u8", "bool", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "u8", "bool"]
        return ("leaf", self.r.choice(["f32"] * 9 + ["f64"] * 5 + others + SMALL * 3 * self.small))

    def enum(self, forms):
        name, forms = self.new("E"), [(self.new("V"), ts) for ts in forms]
        self.types.append(f"enum {name} {{ " + ", ".join(v + (f"({', '.join(map(name_of, ts))})" if ts else "") for v, ts in forms) + " }")
        return ("enum", name, forms)

    def any_type(self, depth):
        r = self.r
        if depth and r.random() < 0.15:
            return self.enum(r.sample(SIDES, r.choice([2, 2, 3, 4])))
        k = r.random()
        if depth == 0 or k < 0.38:
            return self.leaf()
        if k < 0.62:
            return ("arr", self.any_type(depth - 1) if r.random() < 0.3 else self.leaf(), r.choice([1, 2, 2, 3, 3, 4, 4, 5, 6, 7]))
        if k < 0.80:
            name = self.new("S")
            fields = [(f"a{i}", self.any_type(depth - 1)) for i in range(r.choice([1, 2, 2, 3, 3, 4, 5]))]
            for chance, field in ((0.2, ("e", ("unit", "Empty"))), (0.1, ("z", ("arr", F, 0)))):
                if r.random() < chance:
                    fields.insert(r.randrange(len(fields) + 1), field)
            order = r.choice(["", "", "", "@ordered "])
            self.types.append(f"{order}struct {name} {{ " + ", ".join(f"{f}: {name_of(t)}" for f, t in fields) + " }")
            return ("struct", name, fields)
        if k < 0.86:
            return ("tup", [self.any_type(depth - 1) for _ in range(r.choice([2, 2, 3, 4]))])
        if k < 0.93:
            return ("opt", self.any_type(depth - 1))
        return self.enum([[self.any_type(depth - 1) for _ in range(r.choice([0, 1, 1, 2, 3]))] for _ in range(r.choice([2, 2, 3, 4]))])

    def value(self, t):
        r, kind = self.r, t[0]
        if kind == "leaf":
            if t[1] in ODD and r.random() < 0.5:
                return r.choice(ODD[t[1]])
            bits = BITS[t[1]]
            return r.choice([0, (1 << bits) - 1, 1 << bits - 1, r.getrandbits(bits), r.getrandbits(bits)])
        if kind == "arr":
            return [self.value(t[1]) for _ in range(t[2])]
        if kind == "struct":
            return [self.value(x) for _, x in t[2]]
        if kind == "tup":
            return [self.value(x) for x in t[1]]
        if kind == "opt":
            return None if r.random() < 0.25 else [self.value(t[1])]
        if kind == "unit":
            return []
        i = r.randrange(len(t[2]))
        return (i, [self.value(x) for x in t[2][i][1]])

    def number(self, name, v):
        bits = BITS[name]
        if name[0] == "f":
            text = f"{name}.from_bits(0x{v:x}u{bits})"
        elif name == "bool":
            text = "true" if v else "false"
        elif name[0] == "i" and v >> bits - 1:
            text = f"{name}.MIN" if v == 1 << bits - 1 else f"(-{(1 << bits) - v}{name})"
        else:
            text = f"{v}{name}"
        return f"seen({text})" if self.r.random() < 0.6 else text

    def written(self, t, v):
        kind = t[0]
        if kind == "leaf":
            return self.number(t[1], v)
        if kind == "unit":
            return t[1] + " {}"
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

    def how(self):
        return "" if self.r.random() < self.inlined else "@noinline\n"

    def function(self, name, signature, body, how=None):
        self.names.append(name)
        lines = "\n    ".join(body)
        self.functions.append(f"{self.how() if how is None else how}fn {name}{signature} {{\n    {lines}\n}}")

    def digest_of(self, t):
        key = name_of(t)
        if key in self.digests:
            return self.digests[key]
        name = self.digests[key] = self.new("dig")
        kind = t[0]
        if kind == "leaf":
            n = t[1]
            bits = {"f32": "x.to_bits() as u64", "f64": "x.to_bits()", "bool": "if x { 1u64 } else { 0u64 }"}.get(n, f"x as u{n[1:]} as u64")
            body = [f"mix(h, {bits})"]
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
        elif kind == "arr" and t[2] and self.r.random() < 0.5:
            body = ["var g = h", f"for i in 0..{t[2]} {{ g = {self.digest_of(t[1])}(g, x[i]) }}", "g"]
        else:
            parts = {"arr": lambda: [(f"x[{i}]", t[1]) for i in range(t[2])], "struct": lambda: [(f"x.{f}", y) for f, y in t[2]], "tup": lambda: [(f"x.{i}", y) for i, y in enumerate(t[1])], "unit": list}[kind]()
            body = ["var g = h", *(f"g = {self.digest_of(y)}(g, {p})" for p, y in parts), "g"] if parts else ["h"]
        lines = "\n    ".join(body)
        self.functions.append(f"{self.how()}fn {name}(h: u64, x: {key}) -> u64 {{\n    {lines}\n}}")
        return name

    def path(self, t):
        text, at, index = "", [], None
        while t[0] in ("arr", "struct", "tup") and (not at or self.r.random() < 0.8):
            count = t[2] if t[0] == "arr" else len(t[2] if t[0] == "struct" else t[1])
            if count == 0:
                break
            i = self.r.randrange(count)
            at.append(i)
            if t[0] == "arr":
                if index is None and self.r.random() < 0.6:
                    index, text = i, text + "[i]"
                else:
                    text += f"[{i}]"
                t = t[1]
            elif t[0] == "struct":
                text, t = f"{text}.{t[2][i][0]}", t[2][i][1]
            else:
                text, t = f"{text}.{i}", t[1][i]
            if t[0] == "unit":
                return None
        return (text, t, at, index) if at else None

    def says(self, t, call, value):
        name = self.new("r")
        self.h = digest(t, value, self.h)
        self.want.append(self.h)
        self.lines += [f"let {name} = {call}", f"h = {self.digest_of(t)}(h, {name})", 'Out.println("{h}")']

    def step(self, k, types):
        r, self.lines, variables = self.r, [], []
        for i in range(5):
            t = types[(k + i) % 4]
            v = self.value(t)
            text = self.written(t, v)
            self.lines.append(f"var v{i}: {name_of(t)} = " + (f"seen({text})" if r.random() < 0.3 else text))
            variables.append(Variable(f"v{i}", t, v))
        self.lines.append("var h = h0")
        for _ in range(7):
            a = r.choice(variables)
            b = r.choice([x for x in variables if x.type == a.type])
            self.variables = variables
            r.choice(KINDS)(self, self.new("f"), a, b, r.choice(variables))
        for x in variables:
            self.says(x.type, x.name, x.value)
        lines = "\n    ".join([*self.lines, "h"])
        return f"@noinline\nfn step{k}(h0: u64, z: usize) -> u64\n    needs Alloc, Io, Out\n{{\n    {lines}\n}}"

    def same(self, n, a, b, c):
        t = name_of(a.type)
        self.function(n, f"(x: {t}) -> {t}", self.r.choice([["x"], ["let y = x", "y"]]))
        self.says(a.type, f"{n}({a.name})", a.value)

    def one_of_two(self, n, a, b, c):
        t, k = name_of(a.type), self.r.randrange(2)
        self.function(n, f"(n: usize, x: {t}, y: {t}) -> {t}", ["if n == 0 { x } else { y }"])
        self.says(a.type, f"{n}(z + {k}, {a.name}, {b.name})", [a, b][k].value)

    def many_arguments(self, n, a, b, c):
        r = self.r
        given = [r.choice(self.variables) if r.random() < 0.5 else None for _ in range(r.randrange(3, 13))]
        back = r.randrange(len(given))
        given[back] = a
        params, values, body, g = [], [], ["var g = 5u64"], 5
        for i, x in enumerate(given):
            t = x.type if x else self.leaf()
            v = x.value if x else self.value(t)
            params.append(f"p{i}: {name_of(t)}")
            values.append(x.name if x else self.written(t, v))
            body.append(f"g = {self.digest_of(t)}(g, p{i})")
            g = digest(t, v, g)
        self.function(n, f"({', '.join(params)}) -> ({name_of(a.type)}, u64)", [*body, f"(p{back}, g)"])
        self.says(("tup", [a.type, L]), f"{n}({', '.join(values)})", [a.value, g])

    def reads_a_part(self, n, a, b, c):
        found = self.path(a.type)
        if found:
            text, t, at, index = found
            self.function(n, f"(x: {name_of(a.type)}, i: usize) -> {name_of(t)}", ["let _ = i"] * (index is None) + [f"x{text}"])
            self.says(t, f"{n}({a.name}, z + {index or 0})", part_at(a.value, at))

    def sets_a_part(self, n, a, b, c):
        found = self.path(a.type)
        if not found:
            return
        text, t, at, index = found
        part, v, old = name_of(t), self.value(t), part_at(a.value, at)
        a.value = with_part(a.value, at, v)
        if self.r.random() < 0.5:
            self.function(n, f"(mut x: {name_of(a.type)}, i: usize, v: {part}) -> {part}", ["let _ = i"] * (index is None) + [f"let old = x{text}", f"x{text} = v", "old"])
            call = f"{n}(mut {a.name}, z + {index or 0}, {self.written(t, v)})"
        else:
            self.function(n, f"(mut x: {part}, v: {part}) -> {part}", ["let old = x", "x = v", "old"])
            call = f"{n}(mut {a.name}{text.replace('[i]', f'[z + {index}]')}, {self.written(t, v)})"
        self.says(t, call, old)

    def for_newer_processors(self, n, a, b, c):
        t, u, plain = name_of(a.type), name_of(c.type), self.new("f")
        signature, body = f"(x: {t}, y: {u}) -> ({u}, {t}, u64)", [f"let g = {self.digest_of(a.type)}({self.digest_of(c.type)}(4, y), x)", "(y, x, g)"]
        self.function(n, signature, body, "@newer_cpu\n@noinline\n")
        self.function(plain, signature, body, "@noinline\n")
        g = digest(a.type, a.value, digest(c.type, c.value, 4))
        self.says(("tup", [c.type, a.type, L]), f"if has_newer_cpu() {{ {n}({a.name}, {c.name}) }} else {{ {plain}({a.name}, {c.name}) }}", [c.value, a.value, g])

    def exchanges(self, n, a, b, c):
        if a is not b:
            t = name_of(a.type)
            self.function(n, f"(mut x: {t}, mut y: {t})", ["let old = x", "x = y", "y = old"])
            self.lines.append(f"{n}(mut {a.name}, mut {b.name})")
            a.value, b.value = b.value, a.value

    def fails(self, n, a, b, c):
        t, u, bad, inner, k = name_of(a.type), name_of(c.type), self.new("Bad"), self.new("f"), self.r.randrange(2)
        self.types.append(f"struct {bad} {{ at: {u}, code: u8 }}")
        self.function(inner, f"(x: {t}, y: {u}, n: usize) -> {t}\n    fails {bad}\n", [f"if n == 1 {{ fail {bad} {{ at: y, code: 9 }} }}", "x"])
        self.function(n, f"(mut keep: {t}, x: {t}, y: {u}, n: usize) -> {t}\n    fails {bad}\n", ["let old = keep", "keep = x", f"let got = {inner}(x, y, n)?", "keep = old", "got"])
        seen, got = self.new("o"), self.new("q")
        self.lines.append(f"var {seen}: {u}? = None")
        self.lines.append(f"let {got} = {n}(mut {a.name}, {b.name}, {c.name}, z + {k}) catch {{ {bad} {{ at, code }} => {{ if code == 9 {{ {seen} = Some(at) }}\n    {b.name} }} }}")
        told, error = b.value, c.value
        if k:
            a.value = b.value
        self.says(a.type, got, told)
        self.says(("opt", c.type), seen, [error] if k else None)

    def gives_none(self, n, a, b, c):
        t, u, inner, k = name_of(a.type), name_of(c.type), self.new("f"), self.r.randrange(2)
        self.function(inner, f"(x: {t}, n: usize) -> {t}?", ["if n == 1 { return None }", "Some(x)"])
        self.function(n, f"(x: {t}, y: {u}, n: usize) -> ({u}, {t})?", [f"let got = {inner}(x, n)?", "Some((y, got))"])
        self.says(("opt", ("tup", [c.type, a.type])), f"{n}({a.name}, {c.name}, z + {k})", None if k else [[c.value, a.value]])

    def calls_back(self, n, a, b, c):
        t, u, k = name_of(a.type), name_of(c.type), self.r.randrange(3)
        self.function(n, f"(f: fn({t}, {u}) -> {t}, x: {t}, y: {u}) -> {t}", ["f(x, y)"], "@noinline\n" * (self.r.random() < 0.7))
        back = "|x, y| x"
        if k == 1:
            kept = self.new("k")
            self.lines.append(f"let {kept} = {b.name}")
            back = f"|x, y| if z == 1 {{ x }} else {{ {kept} }}"
        elif k == 2:
            back = self.new("g")
            self.function(back, f"(x: {t}, y: {u}) -> {t}", ["x"])
        self.says(a.type, f"{n}({back}, {a.name}, {c.name})", b.value if k == 1 else a.value)

    def kept_function(self, n, a, b, c):
        t, u, kept, held, whole = name_of(a.type), name_of(c.type), self.new("Kept"), self.new("k"), self.new("k")
        self.types.append(f"struct {kept} {{ f: move fn({u}) -> {t}, k: {u} }}")
        self.function(n, f"(k: {kept}) -> {t}", ["(k.f)(k.k)"], "@noinline\n")
        self.lines += [f"let {held} = {a.name}", f"let {whole} = {kept} {{ f: move |y: {u}| {held}, k: {c.name} }}"]
        self.says(a.type, f"{n}({whole})", a.value)

    def through_a_trait(self, n, a, b, c):
        t, u, trait, one, two, is_two, held = name_of(a.type), name_of(c.type), self.new("Tr"), self.new("Im"), self.new("Im"), self.r.randrange(2), self.new("g")
        give, put = f"fn give(self, x: {t}, y: {u}) -> ({u}, {t})", f"fn put(mut self, x: {t}) -> {t}"
        puts = f"    {put} {{\n        let old = self.p\n        self.p = x\n        old\n    }}\n"
        self.types.append(f"trait {trait} {{\n    {give}\n    {put}\n}}\nstruct {one} {{ p: {t}, k: u8 }}\nstruct {two} {{ q: {u}, p: {t} }}")
        self.types.append(f"impl {trait} for {one} {{\n    {give} {{ (y, self.p) }}\n{puts}}}\nimpl {trait} for {two} {{\n    {give} {{ (self.q, x) }}\n{puts}}}")
        self.lines.append(f"var {held}: any {trait} = " + (f"{two} {{ q: {c.name}, p: {a.name} }}" if is_two else f"{one} {{ p: {a.name}, k: 3 }}"))
        self.says(a.type, f"{held}.put({b.name})", a.value)
        self.says(("tup", [c.type, a.type]), f"{held}.give({a.name}, {c.name})", [c.value, a.value if is_two else b.value])

    def calls_itself(self, n, a, b, c):
        t, k = name_of(a.type), self.r.randrange(5)
        again = f"let got = {n}(n - 1, y, x, {self.digest_of(a.type)}(g, x))"
        self.function(n, f"(n: usize, x: {t}, y: {t}, g: u64) -> ({t}, u64)", ["if n == 0 { return (x, g) }", again, "(got.0, got.1 +% 1)"])
        x, y, g = a.value, b.value, 3
        for _ in range(k):
            x, y, g = y, x, digest(a.type, x, g)
        self.says(("tup", [a.type, L]), f"{n}(z + {k}, {a.name}, {b.name}, 3)", [x, g + k & FULL])

    def in_a_task(self, n, a, b, c):
        t, u, task, one, two = name_of(a.type), name_of(c.type), self.new("t"), self.new("k"), self.new("k")
        self.function(n, f"(x: {t}, y: {u}) -> ({u}, {t})", ["(y, x)"])
        self.lines += [f"let ({one}, {two}) = ({a.name}, {c.name})", f"let {task} = Io.spawn(|| {n}({one}, {two}))"]
        self.says(("tup", [c.type, a.type]), f"Io.wait(move {task})", [c.value, a.value])

    def generic(self, n, a, b, c):
        self.function(n, "<A: Copy, B: Copy>(a: A, b: B) -> (B, A)", ["(b, a)"], self.r.choice(["@noinline\n", ""]))
        self.says(("tup", [c.type, a.type]), f"{n}({a.name}, {c.name})", [c.value, a.value])

    def out_of_a_list(self, n, a, b, c):
        t, i, g = name_of(a.type), self.r.randrange(3), 9
        self.function(n, f"(xs: [{t}], i: usize, n: usize) -> (u64, {t})", ["var g = 9u64", f"for x in xs {{ g = {self.digest_of(a.type)}(g, x) }}", "(g, if n == 0 { xs[i] } else { xs[0] })"])
        for x in (a, b, a):
            g = digest(a.type, x.value, g)
        self.says(("tup", [L, a.type]), f"{n}([{a.name}, {b.name}, {a.name}], z + {i}, z)", [g, [a, b, a][i].value])

    def asks_a_service(self, n, a, b, c):
        t, u, service, holder = name_of(a.type), name_of(c.type), self.new("Sv"), self.new("Hd")
        self.types.append(f"service {service} {{ fn ask(x: {t}, y: {u}) -> {t} }}\nstruct {holder} {{ q: {t} }}\nimpl {service} for {holder} {{\n    fn ask(self, x: {t}, y: {u}) -> {t} {{ self.q }}\n}}")
        self.function(n, f"(x: {t}, y: {u}) -> ({t}, {u})\n    needs {service}\n", [f"({service}.ask(x, y), y)"])
        self.lines.append(f"provide {service} = {holder} {{ q: {b.name} }}")
        self.says(("tup", [a.type, c.type]), f"{n}({a.name}, {c.name})", [b.value, c.value])

    def in_a_loop(self, n, a, b, c):
        t, k = name_of(a.type), self.r.randrange(1, 9)
        self.function(n, f"(x: {t}, y: {t}, n: usize) -> {t}", ["var (a, b) = (x, y)", "for _ in 0..n {", "    let old = a", "    a = b", "    b = old", "}", "a"])
        self.says(a.type, f"{n}({a.name}, {b.name}, z + {k})", [a, b][k % 2].value)

    def method(self, n, a, b, c):
        if a.type[0] == "struct":
            t, old = name_of(a.type), a.value
            self.types.append(f"impl {t} {{\n    @noinline\n    fn {n}(mut self, other: {t}) -> {t} {{\n        let old = self\n        self = other\n        old\n    }}\n}}")
            a.value = b.value
            self.says(a.type, f"{a.name}.{n}({b.name})", old)


P = Program
ONCE = [P.same, P.one_of_two, P.exchanges, P.kept_function, P.calls_itself, P.in_a_task, P.generic, P.out_of_a_list, P.asks_a_service, P.in_a_loop, P.method]
KINDS = ONCE + 2 * [P.many_arguments, P.reads_a_part, P.sets_a_part, P.sets_a_part, P.fails, P.gives_none, P.calls_back, P.through_a_trait, P.for_newer_processors]


def judged(p, folder, mode, runner, broken):
    source, program = folder / "p.dream", folder / "p.out"
    env = dict(os.environ, NO_COLOR="1")
    if "BREAK" in mode:
        env.pop("DREAM_VERIFY")
        mode, env["DREAM_BREAK"] = mode[:1], f"middle:p.{broken}"
    if "NOISE" in mode:
        mode, env["DREAM_NOISE"] = mode[:1], "1"
    if "--interp" in mode:
        ran = subprocess.run([DREAM, "run", "--no-cache", *mode, source], cwd=folder, env=env, capture_output=True, text=True, errors="replace", timeout=200)
    else:
        built = subprocess.run([DREAM, "build", "--no-cache", "-j1", *mode, source, "-o", program], cwd=folder, env=env, capture_output=True, text=True, errors="replace", timeout=200)
        if built.returncode and "is broken on purpose" in built.stderr:
            return ""
        if built.returncode:
            return f"does not build: {built.stderr[:900]}"
        ran = subprocess.run([*runner, program], cwd=folder, capture_output=True, text=True, errors="replace", timeout=100)
    if ran.stdout == p.expected and ran.returncode == 0:
        return ""
    said, wanted = ran.stdout.splitlines(), p.expected.splitlines()
    first = next((i for i, (x, y) in enumerate(zip(said, wanted)) if x != y), min(len(said), len(wanted)))
    return f"ends with {ran.returncode}, line {first + 1} of {len(wanted)} is {said[first:first + 1]} and not {wanted[first:first + 1]}: {ran.stderr[-300:]}"


def one(kind, seed, chosen):
    p, folder = kind(seed), KEEP / f"{seed}"
    shutil.rmtree(folder, ignore_errors=True)
    folder.mkdir(parents=True)
    (folder / "p.dream").write_text(p.source)
    (folder / "expected").write_text(p.expected)
    broken, wrong = random.Random(seed).choice(p.names), []
    for mode, runner in chosen:
        try:
            said = judged(p, folder, mode, runner, broken)
        except subprocess.TimeoutExpired:
            said = "does not end"
        if said:
            wrong.append(f"{' '.join(mode)}: {said}")
    if not wrong:
        shutil.rmtree(folder)
    return seed, wrong


def main(kind):
    if len(sys.argv) < 3:
        sys.exit(f"usage: {pathlib.Path(sys.argv[0]).name} FIRST_SEED COUNT [WAYS_FOR_EACH]")
    first, count = int(sys.argv[1]), int(sys.argv[2])
    known = ways()
    each = int(sys.argv[3]) if len(sys.argv) > 3 else len(known)
    chosen = lambda seed: known if each >= len(known) else [known[(seed * each + i) % len(known)] for i in range(each)]
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("DREAM_FUZZ_JOBS") or os.cpu_count())) as pool:
        wrong = [x for x in pool.map(lambda seed: one(kind, seed, chosen(seed)), range(first, first + count)) if x[1]]
    print(f"{count - len(wrong)} right, {len(wrong)} wrong, {min(each, len(known))} of {len(known)} ways for each")
    for seed, said in wrong[:20]:
        print(f"{KEEP / str(seed)}: " + "\n".join(said))
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main(Program)
