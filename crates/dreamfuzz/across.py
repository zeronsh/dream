import collections
import concurrent.futures
import os
import pathlib
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
os.environ.setdefault("DREAM_VERIFY", "1")

HERE = pathlib.Path(__file__).resolve().parent
QEMU, NODE = shutil.which("qemu-aarch64"), shutil.which("node")
INTS = ["u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64", "usize"]
FLOATS = ["f32", "f64"]
NUMBERS = INTS + FLOATS
SIZE = {"u8": 1, "i8": 1, "u16": 2, "i16": 2, "u32": 4, "i32": 4, "f32": 4, "u64": 8, "i64": 8, "f64": 8, "usize": 8}
ARM, WASM = "--target=aarch64-linux", "--target=wasm32-wasi"
FAMILIES = {
    "here": [["--small"], ["--interp"], ["-O"], ["--release"], ["--release", "--cpu=x86-64-v2"], ["--release", "--small"]],
    "arm": [["--debug", ARM], ["--small", ARM], ["-O", ARM], ["--release", ARM], ["--release", ARM, "--cpu=neoverse-v1"], ["--release", ARM, "--cpu=apple-m1"]],
    "wasm": [["--debug", WASM], ["--small", WASM], ["-O", WASM], ["--release", WASM], ["--release", WASM, "--cpu=wasm-relaxed"]],
}
FLAGS = set(pathlib.Path("/proc/cpuinfo").read_text().split()) if os.path.exists("/proc/cpuinfo") else set()
if {"avx2", "bmi2", "fma"} <= FLAGS:
    FAMILIES["here"].append(["--release", "--cpu=x86-64-v3"])
HEAD = """fn none<T>() -> Option<T> { None }
fn bits32(x: f32) -> u32 { if x.is_nan() { 7 } else { x.to_bits() } }
fn bits64(x: f64) -> u64 { if x.is_nan() { 7 } else { x.to_bits() } }
fn mix(h: u64, x: u64) -> u64 { ((h ^ x) *% 0x9e3779b97f4a7c15).rotate_left(23) }
fn sign32(x: f32, y: f32) -> f32 { if x.is_nan() || y.is_nan() { x } else { x.copysign(y) } }
fn sign64(x: f64, y: f64) -> f64 { if x.is_nan() || y.is_nan() { x } else { x.copysign(y) } }
"""


class Program:
    def __init__(self, seed, narrow=False):
        self.narrow = narrow
        self.r = random.Random(seed)
        self.count = 0
        self.made, self.structs, self.enums = [], {}, {}
        self.stops = self.r.random() < 0.2
        self.vectors = self.r.random() < 0.6
        self.vars, self.loops, self.back, self.alone = [], [], None, False
        text = [HEAD]
        for t in NUMBERS:
            text.append(f"fn bump_{t}(mut x: {t}, by: {t}) -> {t} {{ let was = x; x = {'x + by' if t in FLOATS else 'x +% by'}; was }}\n")
        for k in range(self.r.choice([1, 2, 3])):
            fields = [(f"x{i}", self.plain() if self.r.random() < 0.85 or not self.structs else self.r.choice(list(self.structs))) for i in range(self.r.choice([1, 2, 3, 5]))]
            text.append(f"@derive(Debug)\nstruct S{k} {{\n" + "".join(f"    {n}: {t}\n" for n, t in fields) + "}\n")
            self.structs[f"S{k}"] = fields
        for k in range(self.r.choice([1, 2, 2, 3])):
            made = []
            for i in range(self.r.choice([2, 3, 4, 6])):
                kind = self.r.choice(["none", "few", "few", "named"])
                fields = [] if kind == "none" else [(f"y{j}", self.r.choice([self.plain(), self.plain(), self.r.choice(list(self.structs) + list(self.enums))])) for j in range(self.r.choice([1, 1, 2, 3]))]
                made.append((f"V{i}", kind, fields))
            text.append(f"@derive(Debug)\nenum E{k} {{\n" + "".join(f"    {n}{'' if kind == 'none' else '(' + ', '.join(t for _, t in f) + ')' if kind == 'few' else ' { ' + ', '.join(f'{a}: {t}' for a, t in f) + ' }'}\n" for n, kind, f in made) + "}\n")
            self.enums[f"E{k}"] = made
        self.table = [(f"T{k}", t, self.r.choice([4, 8, 16])) for k, t in enumerate(self.r.sample(NUMBERS, 3))]
        text += [f"const {n}: [{t}; {c}] = [{', '.join(self.literal(t) for _ in range(c))}]\n" for n, t, c in self.table]
        for k in range(self.r.choice([5, 8, 11])):
            text.append(self.function(k))
        self.vars = []
        calls = []
        for name, takes, gives in self.made:
            for _ in range(5):
                shown = "{x:?}" if not self.vector(gives) else "{x.to_array():?}"
                calls.append(f"    {{ let x = {name}({', '.join(['mut h'] + [self.expr(t, 1) for t in takes])}); Out.println(\"{name} {shown} {{h}}\") }}\n")
        text.append("fn main()\n    needs Out\n{\n    var h = 1u64\n" + "".join(calls) + "}\n")
        self.text = "".join(text)
        if narrow:
            self.text = re.sub(r"(?<![a-z_])usize\b|(?<=\d)usize\b", "u32", self.text)
        self.text = re.sub(r"\bIndex\b", "usize", self.text)

    def name(self, start="v"):
        self.count += 1
        return f"{start}{self.count}"

    def bits(self, t):
        return 32 if self.narrow and t == "usize" else 8 * SIZE[t]

    def plain(self):
        return self.r.choice(INTS + FLOATS * 3 + ["bool", "u8", "i8", "u16", "i16"])

    def vector(self, t):
        found = re.fullmatch(r"Simd<(\w+), (\d+)>", t)
        return found and (found[1], int(found[2]))

    def some_vector(self):
        t = self.r.choice(NUMBERS[:8] + FLOATS * 2)
        return f"Simd<{t}, {self.r.choice([16, 16, 16, 32, 64]) // SIZE[t]}>"

    def some_type(self):
        r = self.r
        k = r.random()
        if k < 0.55:
            return self.plain()
        if k < 0.65:
            return r.choice(list(self.structs))
        if k < 0.75:
            return r.choice(list(self.enums))
        if k < 0.82:
            return f"Option<{self.plain()}>"
        if k < 0.9 or not self.vectors:
            return f"({self.plain()}, {self.plain()})"
        return self.some_vector()

    def literal(self, t):
        r = self.r
        if t == "bool":
            return r.choice(["true", "false"])
        if t in FLOATS:
            return self.float(t)
        bits = self.bits(t)
        low = -(1 << bits - 1) if t[0] == "i" else 0
        high = low + (1 << bits) - 1
        halfway = 1 << r.randrange(54, bits - 1) if bits == 64 else 1
        halfway = halfway | halfway >> r.choice([24, 53]) | r.choice([0, 1])
        n = r.choice([halfway] * (bits == 64) + [r.randrange(10), r.randrange(10), r.randrange(100), r.randint(low, high), low, high, high - 1, low + 1, high // 2, min(high, 1 << r.randrange(bits - 1)), min(high, (1 << r.randrange(1, bits)) - 1)] + [-1, -r.randrange(1, 20)] * (t[0] == "i"))
        return f"{t}.MIN" if n == low < 0 else f"({n}{t})" if n < 0 else f"{n}{t}"

    def float(self, t):
        r = self.r
        x = r.choice([f"{r.randrange(-40, 40) / 4}", f"{r.randrange(-40, 40) / 4}", f"{r.randrange(1000)}.0", "0.0", "0.0", "-0.0", "-0.0", "1.0", "0.1", "-1.5e-3", "3.0e9", "-9.0e18", "2.0e19", "1.0e-40", "300.5", "-129.0", "0.5", "2.5", "16777217.0", "NAN", "INFINITY", "-INFINITY", "MAX", "MIN"])
        if x.lstrip("-").isalpha():
            return f"({'-' * x.startswith('-')}{t}.{x.lstrip('-')})"
        return f"({x}{t})" if x.startswith("-") else f"{x}{t}"

    def known(self, t, own=False):
        return [n for n, x, o in self.vars if x == t and (o or not own)]

    def leaf(self, t):
        names = self.known(t)
        if names and self.r.random() < 0.85:
            return self.r.choice(names)
        for want in self.r.sample(self.vars, min(3, len(self.vars))):
            if want[1] in self.structs:
                fields = [n for n, x in self.structs[want[1]] if x == t]
                if fields:
                    return f"{want[0]}.{self.r.choice(fields)}"
            if want[1].startswith("("):
                for k, x in enumerate(want[1][1:-1].split(", ")):
                    if x == t:
                        return f"{want[0]}.{k}"
        near = [v for v in self.vars if v[1] in NUMBERS]
        if t in NUMBERS and near and self.r.random() < 0.6:
            return f"({self.r.choice(near)[0]} as {t})"
        return self.literal(t) if t in NUMBERS or t == "bool" else self.expr(t, 0)

    def expr(self, t, d):
        r = self.r
        if t in self.structs or t in self.enums or t.startswith(("(", "Option", "Simd")):
            names = self.known(t)
            if names and r.random() < (0.45 if d > 0 else 0.9):
                return r.choice(names)
            if d > 1 and r.random() < 0.3:
                return self.shared(t, d)
        if self.vector(t):
            return self.lanes(t, d)
        if t in self.structs:
            return f"({t} {{ {', '.join(f'{n}: {self.expr(x, d - 1)}' for n, x in self.structs[t])} }})"
        if t in self.enums:
            name, kind, fields = r.choice(self.enums[t] if d > 0 else self.enums[t][:1])
            if kind == "none":
                return f"{t}.{name}"
            parts = [(n, self.expr(x, d - 1)) for n, x in fields]
            return f"{t}.{name}({', '.join(x for _, x in parts)})" if kind == "few" else f"({t}.{name} {{ {', '.join(f'{n}: {x}' for n, x in parts)} }})"
        if t.startswith("Option"):
            inner = t[7:-1]
            if inner in INTS and d > 0 and r.random() < 0.4:
                return f"{self.expr(inner, d - 1)}.{r.choice(['checked_add', 'checked_sub', 'checked_mul'])}({self.expr(inner, d - 1)})"
            return r.choice([f"none<{inner}>()", f"Some({self.expr(inner, d - 1)})", f"Some({self.expr(inner, d - 1)})"])
        if t.startswith("("):
            a, b = t[1:-1].split(", ")
            if a in INTS and b == "bool" and r.random() < 0.6:
                return f"{self.expr(a, d - 1)}.{r.choice(['overflowing_add', 'overflowing_sub', 'overflowing_mul'])}({self.expr(a, d - 1)})"
            return f"({self.expr(a, d - 1)}, {self.expr(b, d - 1)})"
        if d <= 0:
            return self.leaf(t)
        if r.random() < 0.22:
            return self.shared(t, d)
        if t == "bool":
            return self.test(d)
        return self.real(t, d) if t in FLOATS else self.whole(t, d)

    def shared(self, t, d):
        r = self.r
        k = r.randrange(7)
        if k == 0:
            return f"(if {self.test(d - 1)} {{ {self.expr(t, d - 1)} }} else {{ {self.expr(t, d - 1)} }})"
        if k <= 2:
            return self.matched(t, d, lambda depth: self.expr(t, depth))
        if k == 3:
            fits = [m for m in self.made if m[2] == t]
            if fits and not self.alone:
                name, takes, _ = r.choice(fits)
                return f"{name}({', '.join(['mut h'] + [self.expr(x, d - 1) for x in takes])})"
        if k == 4:
            names = self.known(f"Option<{t}>")
            return f"({r.choice(names) if names else self.expr(f'Option<{t}>', d - 1)} else {{ {self.expr(t, d - 1)} }})"
        if k == 5:
            x, a = self.name(), self.plain()
            held, alone, closed = self.vars, self.alone, r.random() < 0.5
            self.alone = alone or closed
            value = self.expr(a, d - 1)
            self.vars = held + [(x, a, False)]
            body = self.expr(t, d - 1)
            self.vars, self.alone = held, alone
            return f"(|{x}: {a}| {body})({value})" if closed else f"{{ let {x}: {a} = {value}; {body} }}"
        return self.expr(t, d - 1)

    def count_of(self, t, d):
        most = self.bits(t)
        if self.stops and self.r.random() < 0.1:
            return f"({self.expr('u8', d - 1)} & {2 * most - 1})"
        return str(self.r.randrange(most)) if self.r.random() < 0.5 else f"({self.expr(self.r.choice(INTS), d - 1)} & {most - 1})"

    def whole(self, t, d):
        r = self.r
        a = lambda: self.expr(t, d - 1)
        if self.stops and r.random() < 0.12:
            return f"({a()} {r.choice(['+', '-', '*', '/', '%'])} {a()})"
        k = r.randrange(17)
        if k < 4:
            return f"({a()} {r.choice(['+%', '-%', '*%', '&', '|', '^', '+|', '-|', '&', '*%'])} {a()})"
        if k == 4:
            return f"({a()} {r.choice('/%')} ({a()} & 7 | {r.choice([1, 2, 3])}))"
        if k == 5:
            return f"({a()} {r.choice('/%')} {r.choice([2, 3, 5, 7, 8, 10, 16, 60, 100, 127])}{t})"
        if k in (6, 7):
            return f"({a()} {r.choice(['<<', '>>', '>>', '<<%'])} {self.count_of(t, d)})"
        if k in (8, 9, 10):
            return f"({self.expr(r.choice(NUMBERS), d - 1)} as {t})"
        if k == 11:
            return f"({r.choice(['bits32(' + self.expr('f32', d - 1) + ')', 'bits64(' + self.expr('f64', d - 1) + ')', self.expr('bool', d - 1)])} as {t})"
        if k == 12:
            return f"{a()}.{r.choice(['rotate_left', 'rotate_right'])}({r.randrange(self.bits(t))})"
        if k == 13:
            return f"{a()}.{r.choice(['swap_bytes()', 'reverse_bits()'])}" if r.random() < 0.5 else f"({self.expr(r.choice(INTS), d - 1)}.{r.choice(['leading_zeros', 'trailing_zeros', 'count_ones'])}() as {t})"
        if k == 14:
            return r.choice([f"{r.choice(['min', 'max'])}({a()}, {a()})", f"({a()}.abs_diff({a()}) as {t})", f"{a()}.saturating_mul({a()})", f"{a()}.{r.choice(['div_floor', 'rem_floor', 'div_euclid', 'rem_euclid'])}({a()} & 15 | 1)"])
        if k == 15:
            if self.vectors and r.random() < 0.6:
                return self.lowered(t, d)
            return self.indexed(t, d)
        names = self.known(t, True)
        return f"bump_{t}(mut {r.choice(names)}, {self.literal(t)})" if names and not self.alone and r.random() < 0.4 else f"(~{a()})"

    def indexed(self, t, d):
        n, x, c = self.r.choice(self.table)
        at = f"{n}[({self.expr('usize', d - 1)} & {c * 2 - 1 if self.stops and self.r.random() < 0.1 else c - 1}) as Index]"
        return at if x == t else f"({at} as {t})"

    def lowered(self, t, d):
        r = self.r
        v = self.some_vector()
        x, n = self.vector(v)
        e = self.expr(v, d - 1)
        part = r.choice([f"{e}.lane({r.randrange(n)})", f"{e}.lane(({self.expr('usize', 0)} & {n - 1}) as Index)", f"{e}.sum()", f"{e}.least()", f"{e}.greatest()"] + ([f"{e}.lanes_{r.choice(['lt', 'gt', 'eq', 'ne', 'le', 'ge'])}({self.expr(v, d - 1)}).mask()"] if n <= 32 else []))
        return f"({part} as {t})"

    def real(self, t, d):
        r = self.r
        a = lambda: self.expr(t, d - 1)
        k = r.randrange(16)
        if k < 5:
            return f"({a()} {r.choice(['+', '-', '*', '/', '+', '-', '*', '%'])} {a()})"
        if k == 5:
            return f"(-{a()})"
        if k in (6, 7):
            return f"({self.expr(r.choice(NUMBERS), d - 1)} as {t})"
        if k == 8:
            return f"{a()}.{r.choice(['min', 'max'])}({a()})" if r.random() < 0.5 else f"{r.choice(['min', 'max'])}({a()}, {a()})"
        if k == 9:
            return f"{a()}.{r.choice(['floor', 'ceil', 'trunc', 'round', 'round_even', 'abs', 'sqrt', 'fract'])}()"
        if k == 10:
            return f"{a()}.mul_add({a()}, {a()})"
        if k == 11:
            return f"sign{t[1:]}({a()}, {a()})"
        if k == 12:
            return f"{t}.from_bits({self.expr('u' + t[1:], d - 1)})"
        if k == 13:
            if self.vectors and r.random() < 0.6:
                return self.lowered(t, d)
            return self.indexed(t, d)
        if k == 14:
            return f"{a()}.{r.choice(['sin', 'cos', 'exp', 'ln', 'tanh', 'atan', 'cbrt', 'log2', 'exp2', 'log10', 'exp_m1', 'ln_1p'])}()" if r.random() < 0.5 else f"{a()}.{r.choice(['pow', 'atan2', 'hypot', 'rem_euclid', 'div_euclid'])}({a()})"
        return f"({a()} {r.choice('*/')} {r.choice([2, 4, 0.5, 3, 10, 0.1])}{t})".replace(" 2f", " 2.0f").replace(" 4f", " 4.0f").replace(" 3f", " 3.0f").replace(" 10f", " 10.0f")

    def test(self, d):
        r = self.r
        if d <= 0:
            names = self.known("bool")
            if names and r.random() < 0.6:
                return r.choice(names)
        k = r.randrange(10)
        if k < 5 or d <= 0:
            t = r.choice(NUMBERS)
            return f"({self.expr(t, d - 1)} {r.choice(['<', '>', '<=', '>=', '==', '!='])} {self.expr(t, d - 1)})"
        if k < 7:
            return f"({self.test(d - 1)} {r.choice(['&&', '||'])} {self.test(d - 1)})"
        if k == 7:
            return f"(!{self.test(d - 1)})"
        if k == 8:
            return f"{self.expr(r.choice(FLOATS), d - 1)}.is_{r.choice(['nan', 'finite'])}()"
        if self.vectors and r.random() < 0.5:
            v = self.some_vector()
            return f"{self.expr(v, d - 1)}.lanes_{r.choice(['lt', 'gt', 'eq', 'ne', 'le', 'ge'])}({self.expr(v, d - 1)}).{r.choice(['any', 'all'])}()"
        return self.leaf("bool")

    def lanes(self, t, d):
        r = self.r
        x, n = self.vector(t)
        if d <= 0:
            return f"{t}.splat({self.leaf(x)})" if r.random() < 0.5 else f"{t}.load([{', '.join(self.literal(x) for _ in range(n))}])"
        a = lambda: self.expr(t, d - 1)
        k = r.randrange(13)
        if k < 3:
            return f"({a()} {r.choice(['+', '-', '*'] + (['/'] if x in FLOATS else ['&', '|', '^']))} {a()})"
        if k == 3:
            return f"{a()}.{r.choice(['min', 'max'])}({a()})"
        if k == 4:
            return f"{a()}.lanes_{r.choice(['lt', 'gt', 'eq', 'ne', 'le', 'ge'])}({a()}).select({a()}, {a()})"
        if k == 5:
            others = [y for y in NUMBERS[:8] + FLOATS if SIZE[y] == SIZE[x]]
            return f"{self.expr(f'Simd<{r.choice(others)}, {n}>', d - 1)}.to<{x}>()"
        if k == 6:
            return r.choice([f"{a()}.reversed()", f"{a()}.interleave_low({a()})", f"{a()}.interleave_high({a()})", f"{a()}.evens({a()})", f"{a()}.odds({a()})", f"{a()}.slide({a()}, {r.randrange(n + 1)})"])
        if k == 7:
            return f"{a()}.with_lane({r.randrange(n)}, {self.expr(x, d - 1)})"
        if k == 8:
            if x in FLOATS:
                return r.choice([f"{a()}.{r.choice(['sqrt', 'floor', 'ceil', 'trunc', 'round', 'abs'])}()", f"{a()}.mul_add({a()}, {a()})"])
            return r.choice([f"{a()}.add_saturating({a()})", f"{a()}.sub_saturating({a()})"]) if SIZE[x] <= 2 else f"({a()} +  {t}.steps())"
        if k == 9 and x in INTS:
            return f"({a()} {r.choice(['<<', '>>'])} {r.randrange(self.bits(x))})"
        if k == 10:
            return f"{t}.splat({self.expr(x, d - 1)})"
        if k == 11:
            return f"{t}.load([{', '.join(self.leaf(x) for _ in range(n))}])"
        return a()

    def numeral(self, t):
        x = self.literal(t).strip("()")
        return x if t in FLOATS or x.endswith("MIN") else re.sub(r"[iu]\w+$", "", x)

    def pattern(self, t, names, d):
        r = self.r
        k = r.random()
        if k < 0.25:
            return "_"
        if k < 0.5 or t in FLOATS or t.startswith("Simd"):
            x = self.name()
            names.append((x, t, False))
            return x
        if t == "bool":
            return r.choice(["true", "false"])
        if t in INTS:
            values = sorted(r.randrange(0, 128) if r.random() < 0.7 or t[0] == "u" else -r.randrange(1, 100) for _ in range(2))
            return r.choice([str(values[0]), f"{values[0]}..={values[1]}", f"{values[0]} | {values[1]}" if values[0] != values[1] else str(values[0]), f"{values[0]}.."])
        if t.startswith("("):
            return f"({', '.join(self.pattern(x, names, d - 1) for x in t[1:-1].split(', '))})"
        if t.startswith("Option"):
            return "None" if r.random() < 0.3 else f"Some({self.pattern(t[7:-1], names, d - 1)})"
        if t in self.structs:
            some = r.sample(self.structs[t], r.randrange(1, len(self.structs[t]) + 1))
            return f"{t} {{ {', '.join(f'{n}: {self.pattern(x, names, d - 1)}' for n, x in some)}{', ..' if len(some) < len(self.structs[t]) else ''} }}"
        name, kind, fields = r.choice(self.enums[t])
        if kind == "none":
            return f"{t}.{name}"
        parts = [(n, self.pattern(x, names, d - 1)) for n, x in fields]
        return f"{t}.{name}({', '.join(p for _, p in parts)})" if kind == "few" else f"{t}.{name} {{ {', '.join(f'{n}: {p}' for n, p in parts)} }}"

    def matched(self, t, d, body):
        r = self.r
        on = r.choice(INTS + list(self.enums) * 5 + list(self.structs) + [f"({self.plain()}, {self.plain()})"] * 3 + [f"Option<{self.plain()}>"] * 3)
        arms, held = [], self.vars
        value = self.expr(on, d - 1)
        for _ in range(r.choice([1, 2, 3, 5])):
            names = []
            p = self.pattern(on, names, 2)
            if p == "_" or len(names) == 1 and names[0][0] == p:
                continue
            self.vars = held + names
            guard = f" if {self.test(min(d - 1, 1))}" if r.random() < 0.3 else ""
            arms.append(f"{p}{guard} => {body(d - 1)}")
            self.vars = held
        arms.append(f"_ => {body(d - 1)}")
        return f"match {value} {{ {', '.join(arms)} }}"

    def block(self, d, pad):
        r = self.r
        held = self.vars
        out = "".join(self.statement(d, pad) for _ in range(r.choice([1, 2, 3])))
        self.vars = held
        return out

    def statement(self, d, pad):
        r = self.r
        if r.random() < 0.25:
            t = r.choice([v[1] for v in self.vars if v[1] in NUMBERS + ["bool"]] or NUMBERS)
            e = self.expr(t, 1)
            return f"{pad}h = mix(h, {f'bits{t[1:]}({e})' if t in FLOATS else e} as u64)\n"
        k = r.randrange(14)
        own = [v for v in self.vars if v[2]]
        if k < 3 or not own:
            t = self.some_type()
            x, e, changes = self.name(), self.expr(t, 2), r.random() < 0.6
            self.vars = self.vars + [(x, t, changes)]
            return f"{pad}{'var' if changes else 'let'} {x}: {t} = {e}\n"
        if k < 7 or d <= 0:
            x, t, _ = r.choice(own)
            if t in self.structs and r.random() < 0.7:
                n, f = r.choice(self.structs[t])
                return f"{pad}{x}.{n} = {self.expr(f, 2)}\n"
            if t in NUMBERS and r.random() < 0.4:
                op = r.choice(["+", "-", "*"] if t in FLOATS else ["+%", "-%", "*%", "^", "|", "&"])
                return f"{pad}{x} {op}= {self.expr(t, 2)}\n"
            return f"{pad}{x} = {self.expr(t, 2)}\n"
        if k == 7:
            return f"{pad}if {self.test(1)} {{\n{self.block(d - 1, pad + '    ')}{pad}}}" + (f" else {{\n{self.block(d - 1, pad + '    ')}{pad}}}\n" if r.random() < 0.6 else "\n")
        if k in (8, 9):
            i, t = self.name("n"), r.choice(["usize", "usize", "u8", "i16", "u32"])
            held, self.vars = self.vars, self.vars + [(i, t, False)]
            label = f"'{self.name('l')}: " if r.random() < 0.3 else ""
            self.loops.append(label[:-2])
            body = self.block(d - 1, pad + "    ")
            self.loops.pop()
            self.vars = held
            return f"{pad}{label}for {i} in 0..{r.choice([1, 3, 8, 17])}{t} {{\n{body}{pad}}}\n"
        if k == 10:
            i = self.name("n")
            self.loops.append("")
            held, self.vars = self.vars, self.vars + [(i, "u8", False)]
            body = self.block(d - 1, pad + "    ")
            self.loops.pop()
            self.vars = held
            return f"{pad}var {i} = 0u8\n{pad}while {i} < {r.randrange(1, 12)} && {self.test(1)} {{\n{pad}    {i} += 1\n{body}{pad}}}\n"
        if k == 11:
            if self.loops and r.random() < 0.6:
                to = r.choice(self.loops)
                return f"{pad}if {self.test(1)} {{ {r.choice(['break', 'continue'])}{' ' + to if to else ''} }}\n"
            return f"{pad}if {self.test(1)} {{ return {self.expr(self.back, 1)} }}\n"
        if k == 12:
            return pad + self.matched(None, 2, lambda depth: "{\n" + self.block(0, pad + "    ") + pad + "}") + "\n"
        t = f"Option<{self.plain()}>"
        names = []
        x = self.name()
        value = self.expr(t, 2)
        held, self.vars = self.vars, self.vars + [(x, t[7:-1], False)]
        if r.random() < 0.5:
            return f"{pad}let Some({x}) = {value} else {{ return {self.simple(held)} }}\n"
        body = self.block(d - 1, pad + "    ")
        self.vars = held
        return f"{pad}if {value} is Some({x}) {{\n{body}{pad}}}\n"

    def simple(self, held):
        now, self.vars = self.vars, held
        e = self.expr(self.back, 1)
        self.vars = now
        return e

    def function(self, k):
        r = self.r
        takes, self.back = [self.some_type() for _ in range(r.choice([1, 2, 3, 4]))], self.some_type()
        self.vars = [(f"p{i}", t, False) for i, t in enumerate(takes)]
        body = "".join(self.statement(2, "    ") for _ in range(r.choice([2, 4, 6])))
        text = f"{r.choice(['@noinline', '@noinline', '@inline', ''])}\nfn f{k}({', '.join(['mut h: u64'] + [f'p{i}: {t}' for i, t in enumerate(takes)])}) -> {self.back} {{\n{body}    {self.expr(self.back, 2)}\n}}\n"
        self.made.append((f"f{k}", takes, self.back))
        return text.lstrip("\n")


def finished(command, folder, seconds=60):
    try:
        p = subprocess.run(command, cwd=folder, capture_output=True, stdin=subprocess.DEVNULL, timeout=seconds, env={**os.environ, "DREAM_DIAGNOSTICS": "text", "DREAM_WAITS_FOR_STD": "1"})
    except subprocess.TimeoutExpired:
        return "no end", "", ""
    return p.returncode, p.stdout.decode(errors="replace"), p.stderr.decode(errors="replace")


def ran(dream, way, path, folder):
    stem = "-".join([path.stem, *(x.strip("-").replace("=", "_") for x in way)])
    if "--interp" in way:
        code, out, said = finished([dream, "run", "--no-cache", "-j1", "--interp", str(path)], folder)
    else:
        built = finished([dream, "build", "--no-cache", "-j1", *way, "-o", stem, str(path)], folder)
        if built[0]:
            return "refused", "", built[2]
        run = [QEMU] if ARM in way else [NODE, "--no-warnings", str(HERE / "wasi.mjs")] if WASM in way else []
        code, out, said = finished([*run, f"{folder}/{stem}"], folder)
        os.unlink(f"{folder}/{stem}")
    stop = next((l for l in said.split("\n") if l.startswith("panic: ")), "") if code else ""
    return "stop" if stop else code, out, stop.split(" at ")[0] if stop else said[:300] if code else ""


def judged(dream, families, seed, folder, ways):
    path = pathlib.Path(folder) / f"{seed}.dream"
    path.write_text(Program(seed, "wasm" in families).text)
    right = ran(dream, ["--debug"], path, folder)
    if right[0] == "refused":
        return "refused", seed, right[2]
    if right[0] == "no end":
        return "no end", seed, ""
    kept = "stops" if right[0] == "stop" else "right"
    all = [w for f in families for w in FAMILIES[f]]
    for way in random.Random(seed).sample(all, min(ways, len(all))):
        got = ran(dream, way, path, folder)
        if got[:2] != right[:2]:
            a, b = right[1].split("\n"), got[1].split("\n")
            at = next((k for k, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
            return "wrong", seed, f"{' '.join(way)}: line {at + 1}: {(a + [''])[at][:200]} | {(b + [''])[at][:200]}; {right[0]} {right[2][:150]} | {got[0]} {got[2][:400]}"
    path.unlink()
    return kept, seed, ""


def main():
    if len(sys.argv) < 3 or any(f not in FAMILIES for f in sys.argv[2].split(",")):
        sys.exit("usage: across.py COMPILER here,arm,wasm [SECONDS] [SEED]")
    dream, families = str(pathlib.Path(sys.argv[1]).resolve()), sys.argv[2].split(",")
    seconds, seed = float((sys.argv + ["60"])[3] if len(sys.argv) > 3 else 60), int(sys.argv[4]) if len(sys.argv) > 4 else random.randrange(1 << 30)
    missing = [f for f, tool in (("arm", QEMU), ("wasm", NODE)) if f in families and not tool]
    if missing:
        sys.exit(f"left out, no machine for it: {', '.join(missing)}")
    folder = os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-across-")
    os.makedirs(folder, exist_ok=True)
    jobs, count, ways = int(os.environ.get("JOBS") or os.cpu_count()), int(os.environ.get("PROGRAMS") or 0), int(os.environ.get("WAYS") or 3)
    seen, finds, until = collections.Counter(), [], time.time() + seconds
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        waiting, next_seed = set(), seed
        while waiting or time.time() < until and not (count and next_seed >= seed + count):
            while len(waiting) < 2 * jobs and time.time() < until and not (count and next_seed >= seed + count):
                waiting.add(pool.submit(judged, dream, families, next_seed, folder, ways))
                next_seed += 1
            done, waiting = concurrent.futures.wait(waiting, return_when=concurrent.futures.FIRST_COMPLETED)
            for x in done:
                what, at, said = x.result()
                seen[what] += 1
                if what in ("wrong", "refused"):
                    finds.append((what, at, said))
                    if what == "wrong" or os.environ.get("SHOW_REFUSED"):
                        print(f"{what} {at}: {said}", flush=True)
    print(f"{next_seed - seed} programs from seed {seed}: " + ", ".join(f"{n} {what}" for what, n in sorted(seen.items())))
    if finds:
        print("programs kept in", folder)
    return finds


if __name__ == "__main__":
    sys.exit(any(what == "wrong" for what, _, _ in main()))
