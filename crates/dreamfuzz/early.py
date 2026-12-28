import concurrent.futures
import json
import os
import pathlib
import random
import re
import shutil
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-early-"))
FUNCTIONS = int(os.environ.get("FUNCTIONS_IN_A_PROGRAM") or 14)
NODE = shutil.which("node")
WASM = "--target=wasm32-wasi"
MODES = [[], ["-O"], ["--interp"]] + ([[WASM], ["-O", WASM]] if NODE else [])
ELSEWHERE = ["aarch64-linux", "riscv64-linux", "x86_64-windows", "aarch64-macos"]

SIGNED = ["i8", "i16", "i32", "i64", "isize"]
UNSIGNED = ["u8", "u16", "u32", "u64", "usize"]
INTS = SIGNED + UNSIGNED
FLOATS = ["f32", "f64"]
BITS = {t: 64 if t.endswith("size") else int(t[1:]) for t in INTS + FLOATS}
TEXTS = ["", "a", "Grüße", "12", "-7", "x,y,,z", "  pad ", "3.25", "0x1f", "日本", "\\n\\t", "1e400", "naN", "ß", "\\u{1F600}!", "255", "256"]
LANES = [("u8", 16), ("i16", 8), ("u32", 4), ("i32", 8), ("f32", 4), ("f64", 2), ("i64", 2)]

HEAD = """@derive(Eq, Clone, Debug)
enum Kind { Nothing, One(i32), Flag(bool), Two { a: u8, b: Option<bool> }, Text(String), Many(Vec<u16>) }

@derive(Eq, Clone, Debug)
struct Point { x: i16, y: u64, on: bool, z: Option<char> }

@derive(Debug)
enum Wrong { Small, Large { by: u64 }, Named(String) }

impl Display for Wrong {
    fn fmt(self, mut out: Fmt) { out.write("{self:?}") }
}

trait Weigh {
    const BASE: u32
    fn weigh(self) -> u32
}
impl Weigh for u8 {
    const BASE: u32 = 7
    fn weigh(self) -> u32 { self as u32 * 3 }
}
impl Weigh for i64 {
    const BASE: u32 = 1 << 20
    fn weigh(self) -> u32 { (self ^ (self >> 7)) as u32 }
}
fn weighed<T: Weigh + Copy, const N: usize>(x: T) -> u32 {
    var sum = T.BASE
    for i in 0..N { sum = sum *% 31 +% x.weigh() +% i as u32 }
    sum
}
fn applied(f: fn(i64) -> i64, times: u8, start: i64) -> i64 {
    var x = start
    for _ in 0..times % 6 { x = f(x) }
    x
}
fn counted(n: u8) -> Iter<u32> {
    var a = 1u32
    for i in 0..n % 20 {
        yield a
        a = a *% 5 +% i as u32
    }
}
fn checked(x: u64) -> u64
    fails Wrong
    needs Alloc
{
    if x % 5 == 0 { fail Small }
    if x % 7 == 0 { fail Large { by: x / 7 } }
    if x % 11 == 0 { fail Named("n{x % 100}") }
    x / 3
}
fn halved(x: u64) -> u64
    requires x % 2 == 0
    ensures result * 2 == x
{ x / 2 }
"""

SHOWN = """
trait Shown {
    fn shown(self, mut out: String)
        needs Alloc
}
impl Shown for f64 {
    fn shown(self, mut out: String)
        needs Alloc
    { if self != self { out.push_str("nan") } else { out.push_str("{self.to_bits():x}/{self}") } }
}
impl Shown for f32 {
    fn shown(self, mut out: String)
        needs Alloc
    { if self != self { out.push_str("nan") } else { out.push_str("{self.to_bits():x}/{self}") } }
}
impl<T: Shown> Shown for Vec<T> {
    fn shown(self, mut out: String)
        needs Alloc
    { for x in self { x.shown(mut out)
        out.push(';') } }
}
impl<T: Shown> Shown for Option<T> {
    fn shown(self, mut out: String)
        needs Alloc
    { match self { Some(x) => { out.push('+')
        x.shown(mut out) }
        None => out.push('-') } }
}
impl<A: Shown, B: Shown> Shown for (A, B) {
    fn shown(self, mut out: String)
        needs Alloc
    { self.0.shown(mut out)
      out.push('&')
      self.1.shown(mut out) }
}
impl<T: Shown, const N: usize> Shown for [T; N] {
    fn shown(self, mut out: String)
        needs Alloc
    { for x in self { x.shown(mut out)
        out.push(';') } }
}
"""
PLAIN = ["bool", "char", "String", "str", "Kind", "Point"] + INTS


def shown_plain():
    return "".join(f"impl Shown for {t} {{\n    fn shown(self, mut out: String)\n        needs Alloc\n    {{ out.push_str(\"{{self:?}}\") }}\n}}\n" for t in PLAIN)


class Writer:
    def __init__(self, r):
        self.r = r
        self.vars = []
        self.count = 0
        self.traps = r.random() < 0.35

    def some(self, *choices):
        return self.r.choice(choices)

    def of(self, t, changes=False):
        return [n for n, k, m in self.vars if k == t and (m or not changes)]

    def fresh(self, t, changes=False):
        self.count += 1
        name = f"v{self.count}"
        self.vars.append((name, t, changes))
        return name

    def literal(self, t):
        r = self.r
        if t in INTS:
            bits = 32 if t.endswith("size") else BITS[t]
            low, high = (-(1 << bits - 1), (1 << bits - 1) - 1) if t[0] == "i" else (0, (1 << bits) - 1)
            n = r.choice([low, high, 0, 1, high // 2, r.randint(low, high), r.randint(max(low, -9), 99), 1 << r.randrange(bits - 1)])
            return f"{t}.MIN" if n == low and low and not t.endswith("size") else f"({n}{t})" if n < 0 else f"{n}{t}"
        if t in FLOATS:
            n = r.choice(["0.0", "1.0", "0.1", "1.5", "2.5", "3.4028235e38", "1e-45", "1e-310" if t == "f64" else "1e-40", "16777217.0", "1e16", "123456.789", "0.3", "1e22", "5e-324" if t == "f64" else "7e-46", f"{r.uniform(-1e3, 1e3)!r}", f"{t}.NAN", f"{t}.INFINITY", f"{t}.MAX", f"{t}.EPSILON"])
            if n.startswith(t):
                return self.some(n, f"(-{n})")
            return f"({n.replace('(', '')} as {t})" if t == "f32" and not n.startswith("-") else f"(-{n.lstrip('-')} as {t})" if t == "f32" else self.some(n, f"(-{n.lstrip('-')})")
        if t == "bool":
            return self.some("true", "false")
        if t == "char":
            return self.some("'a'", "'Z'", "'7'", "'é'", "'日'", "'\\u{10ffff}'", "' '", "'\\n'")
        if t == "str":
            return '"' + r.choice(TEXTS) + '"'
        if t == "Kind":
            return self.some("Kind.Nothing", "Kind.One(-1)", "Kind.Flag(true)", "Kind.Two { a: 255, b: None }")
        if t == "Vec":
            return self.some("listed([1, 2, 3])", "listed([7])")
        if t == "String":
            return '"plain".to_string()'
        if t == "Point":
            return "Point { x: -1, y: 2, on: true, z: None }"
        if t.startswith("Option<"):
            return f"Some({self.literal(t[7:-1])})"
        if t.startswith("Vec<"):
            return f"[{self.literal(t[4:-1])}]"
        if t[0] == "(":
            return f"({', '.join(self.literal(x) for x in t[1:-1].split(', '))})"
        if t[0] == "[":
            inner, n = t[1:-1].split("; ")
            return f"[{', '.join(self.literal(inner) for _ in range(int(n)))}]"
        raise KeyError(t)

    def pick(self, t):
        o = self.of(t)
        return self.r.choice(o) if o and self.r.random() < 0.85 else self.literal(t)

    def value(self, t, d):
        r = self.r
        if d <= 0 and t[-1] not in ">)]":
            return self.pick(t)
        v = lambda k: self.value(k, d - 1)
        p = self.pick
        k = r.random()
        if k < 0.15:
            return p(t)
        if k < 0.22:
            return f"(if {v('bool')} {{ {v(t)} }} else {{ {v(t)} }})"
        if t in INTS:
            other = r.choice(INTS)
            ways = [
                lambda: f"({v(t)} {self.some('+%', '-%', '*%', '+|', '-|', '&', '|', '^')} {v(t)})",
                lambda: f"({v(t)} {self.some('+%', '-%', '*%', '^')} {v(t)})",
                lambda: f"({v(other)} as {t})",
                lambda: f"({v(self.some(*FLOATS))} as {t})",
                lambda: f"({v(t)} {self.some('/', '%')} ({v(t)} | 1).{'max(1)' if t[0] == 'u' else 'max(3)'})",
                lambda: f"({v(t)} {self.some('<<', '>>')} ({v('u8')} % {8 if t.endswith('8') else 16 if '16' in t else 32}) as {t})",
                lambda: f"{v(t)}.{self.some('min', 'max')}({v(t)})",
                lambda: f"({v(t)}.{self.some('count_ones', 'leading_zeros', 'trailing_zeros')}() as {t})",
                lambda: f"{v(t)}.{self.some('rotate_left', 'rotate_right')}({r.randrange(8)})",
                lambda: f"{v(t)}.{self.some('swap_bytes', 'reverse_bits')}()",
                lambda: f"({v(t)}.{self.some('checked_add', 'checked_sub', 'checked_mul')}({v(t)}) else {{ {p(t)} }})",
                lambda: f"({v('char')} as u32 as {t})",
                lambda: f"({v('bool')} as {t})",
                lambda: f"({v('str')}.to_{t}() else {{ {p(t)} }})",
                lambda: f"({v('str')}.len as {t})",
                lambda: f"({v('Vec')}.iter().map(|q| q as {t}).fold({p(t)}, |a, b| a *% 3 +% b))",
                lambda: f"({v('Vec')}.len as {t})",
                lambda: f"(weighed<{self.some('u8', 'i64')}, {r.randrange(5)}>(ARG) as {t})",
                lambda: f"(~{v(t)})",
                lambda: f"(applied(|x| x {self.some('*%', '+%', '^')} {self.pick('i64')}, {v('u8')}, {v('i64')}) as {t})",
                lambda: f"(counted({v('u8')}).{self.some('map(|x| x & 0xffff).sum()', 'count()', 'filter(|x| x % 3 == 1).count()')} as {t})",
                lambda: f"((checked({v('u64')}) catch {{ Small => 1, Large {{ by }} => by, Named(n) => n.len as u64 }}) as {t})",
                lambda: f"(halved({v('u64')} % 5000 * 2) as {t})",
            ]
            if self.traps:
                ways += [
                    lambda: f"({v(t)} {self.some('+', '-', '*')} {v(t)})",
                    lambda: f"({v(t)} {self.some('/', '%')} {v(t)})",
                    lambda: f"({v('Vec')}[{v('usize')} % 9] as {t})",
                ] * 2
            text = r.choice(ways)()
            if "ARG" in text:
                text = text.replace("ARG", v("u8" if "<u8" in text else "i64"))
            return text
        if t in FLOATS:
            other = "f32" if t == "f64" else "f64"
            return r.choice([
                lambda: f"({v(t)} {self.some('+', '-', '*', '/')} {v(t)})",
                lambda: f"({v(t)} {self.some('+', '-', '*', '/', '%')} {v(t)})",
                lambda: f"({v(r.choice(INTS))} as {t})",
                lambda: f"({v(other)} as {t})",
                lambda: f"{v(t)}.{self.some('min', 'max')}({v(t)})",
                lambda: f"{v(t)}.copysign((-1e30).max({v(t)}))",
                lambda: f"{v(t)}.{self.some('sqrt', 'abs', 'floor', 'ceil', 'trunc', 'round')}()",
                lambda: f"{v(t)}.{self.some('exp', 'ln', 'sin', 'cos', 'tan', 'atan', 'cbrt', 'log2', 'log10', 'exp2', 'tanh', 'asin')}()",
                lambda: f"{v(t)}.{self.some('pow', 'hypot', 'atan2')}({v(t)})",
                lambda: f"{v(t)}.mul_add({v(t)}, {v(t)})",
                lambda: f"(-{v(t)})",
                lambda: f"({v('str')}.to_{t}() else {{ {p(t)} }})",
            ])()
        if t == "bool":
            k = r.choice(INTS + FLOATS + ["char", "str"])
            return r.choice([
                lambda: f"({v(k)} {self.some('<', '<=', '>', '>=', '==', '!=')} {v(k)})",
                lambda: f"({v('bool')} {self.some('&&', '||', '==', '!=')} {v('bool')})",
                lambda: f"(!{v('bool')})",
                lambda: f"{v('str')}.{self.some('contains', 'starts_with', 'ends_with')}({v('str')})",
                lambda: f"{v('char')}.{self.some('is_ascii', 'is_digit', 'is_space', 'is_ascii_alpha')}()",
                lambda: f"{v('Vec')}.contains({v('u32')})",
                lambda: f"({v('Kind')} == {v('Kind')})",
                lambda: f"({v('Kind')} is {self.some('Nothing', 'One(_)', 'Two { b: Some(true), .. }', 'Two { b: None, .. }', 'Many(_)')})",
            ])()
        if t == "char":
            return r.choice([
                lambda: f"({v('u8')} as char)",
                lambda: f"(char.from_u32({v('u32')}) else {{ {p('char')} }})",
                lambda: f"({v('str')}.{self.some('first_char', 'last_char')}() else {{ {p('char')} }})",
                lambda: f"{v('char')}.{self.some('to_ascii_upper', 'to_ascii_lower')}()",
            ])()
        if t == "str":
            return r.choice([
                lambda: f"{v('str')}.{self.some('trim', 'trim_start', 'trim_end')}()",
                lambda: f"{v('str')}.first_chars({r.randrange(5)})",
                lambda: f"{v('str')}.{self.some('to_upper', 'to_lower')}().leak()",
                lambda: f"({v('str')}.split_once({self.some(chr(39) + ',' + chr(39), chr(34) + 'x' + chr(34))}) else {{ ({v('str')}, \"\") }}).{r.randrange(2)}",
            ])()
        if t == "String":
            k = r.choice(INTS)
            f = r.choice(FLOATS)
            return r.choice([
                lambda: '"{' + v(k) + ':' + self.some("", "x", "#x", "08x", "b", ">12", "<9", "^7", "+", "05", "o") + '}"',
                lambda: '"{' + v(f) + ':' + self.some("", ".0", ".2", ".7", "e", ".3e", ">12", "+", "?", "08.2") + '}|{' + v("char") + ':?}"',
                lambda: '"{' + v("str") + ':' + self.some("", "?", ">6", "<6", "^5", ".2") + '}{' + v("bool") + '}"',
                lambda: '"{' + v("Kind") + ':?} {' + v("Vec") + ':?}"',
                lambda: f"{v('str')}.replace({self.some(chr(34) + ',' + chr(34), chr(34) + 'a' + chr(34))}, {v('str')})",
                lambda: f"{v('str')}.repeat({r.randrange(4)})",
                lambda: f"{v('str')}.to_string()",
            ])()
        if t == "Vec":
            return r.choice([
                lambda: f"listed([{', '.join(v('u32') for _ in range(r.randrange(1, 6)))}])",
                lambda: f"listed([{v('u32')}; {r.randrange(40)}])",
                lambda: f"doubled({v('Vec')}, {v('u32')})",
                lambda: f"sorted({v('Vec')})",
                lambda: f"collected({v('u32')}, {v('u8')})",
                lambda: f"mapped({v('Vec')}, {v('u32')})",
                lambda: f"laned{r.randrange(len(LANES))}({v('Vec')})",
            ])()
        if t == "Kind":
            return r.choice([
                lambda: f"Kind.One({v('i32')})",
                lambda: f"Kind.Flag({v('bool')})",
                lambda: f"Kind.Two {{ a: {v('u8')}, b: {self.some('None', 'Some(' + v('bool') + ')')} }}",
                lambda: f"Kind.Text({v('String')})",
                lambda: f"Kind.Many([{v('u16')}; {r.randrange(4)}])",
            ])()
        if t == "Point":
            return f"Point {{ x: {v('i16')}, y: {v('u64')}, on: {v('bool')}, z: {self.some('None', 'Some(' + v('char') + ')')} }}"
        if t.startswith("Option<"):
            return self.some("None", f"Some({v(t[7:-1])})", f"Some({v(t[7:-1])})")
        if t.startswith("Vec<"):
            return f"[{', '.join(v(t[4:-1]) for _ in range(r.randrange(4)))}]"
        if t.startswith("["):
            inner, n = t[1:-1].split("; ")
            return f"[{', '.join(v(inner) for _ in range(int(n)))}]"
        if t.startswith("("):
            a, b = t[1:-1].split(", ")
            return f"({v(a)}, {v(b)})"
        raise KeyError(t)


    def statements(self, depth):
        r = self.r
        out = []
        kept = len(self.vars)
        for _ in range(r.randrange(1, 5)):
            t = r.choice(INTS + FLOATS + ["u32", "u64", "f64", "bool", "char", "str"])
            targets = [(n, k) for n, k, m in self.vars if m]
            what = r.random()
            if what < 0.45 or not targets:
                changes = r.random() < 0.5
                text = self.value(t, 2)
                out.append(f"{'var' if changes else 'let'} {self.fresh(t, changes)}: {t} = {text}")
            elif what < 0.7:
                n, k = r.choice(targets)
                out.append(f"{n} = {self.value(k, 2)}")
            elif what < 0.85 and depth:
                out.append(f"if {self.value('bool', 1)} {{\n{self.statements(depth - 1)}\n}} else {{\n{self.statements(depth - 1)}\n}}")
            elif depth:
                self.count += 1
                name = f"i{self.count}"
                self.vars.append((name, "u32", False))
                inner = self.statements(depth - 1)
                self.vars = [x for x in self.vars if x[0] != name]
                out.append(f"for {name} in 0..{r.randrange(1, 12)}u32 {{\n{inner}\n}}")
        self.vars = self.vars[:kept] if depth < 2 else self.vars
        return "\n".join(out)


HELPERS = """
fn listed(xs: [u32]) -> Vec<u32>
    needs Alloc
{ var v: Vec<u32> = []
  v.extend(xs)
  v }
fn doubled(xs: [u32], by: u32) -> Vec<u32>
    needs Alloc
{ var v: Vec<u32> = []
  for x in xs.iter().take(20) { v.push(x +% by)
    v.push(x) }
  v }
fn sorted(xs: [u32]) -> Vec<u32>
    needs Alloc
{ var v: Vec<u32> = []
  v.extend(xs)
  v.sort()
  v.dedup()
  v }
fn collected(a: u32, n: u8) -> Vec<u32>
    needs Alloc
{ var m: Map<u32, u32> = Map.new()
  var s: Set<String> = Set.new()
  for i in 0..n % 30 { m.update((a >> (i % 32) as u32) % 17, 1) |mut x| { x = x *% 3 +% i as u32 }
    s.insert("k{i % 11}") }
  var v: Vec<u32> = []
  for (k, x) in m.iter() { v.push(k *% 1000 +% x) }
  v.push(s.len() as u32)
  for t in s.iter() { v.push(t.bytes()[t.len - 1] as u32) }
  v }
fn mapped(xs: [u32], by: u32) -> Vec<u32>
    needs Alloc
{ let room = within(xs, by)
  xs.iter().map(|x| x / 3 +% room).filter(|x| x % 2 == 0).collect() }
fn within(xs: [u32], by: u32) -> u32 {
  provide Alloc = Arena(1.kib)
  var words: Vec<String> = []
  for x in xs { words.push("{x ^ by}") }
  var sum = 0u32
  for w in words { sum = sum *% 7 +% w.len as u32 +% w.bytes()[0] as u32 }
  sum }
"""


def helpers():
    text = HELPERS
    for i, (t, n) in enumerate(LANES):
        text += f"""fn laned{i}(xs: [u32]) -> Vec<u32>
    needs Alloc
{{ var a = [1 as {t}; {n}]
  for i in 0..{n}usize {{ if i < xs.len {{ a[i] = xs[i] as {t} }} }}
  let x: Simd<{t}, {n}> = Simd.load(a)
  let y = (x + x) * Simd.splat(3 as {t})
  let z = y.to_array()
  var v: Vec<u32> = []
  for q in z {{ v.push({'q.to_bits() as u32' if t[0] == 'f' else 'q as u32'}) }}
  v.push(x.lanes_eq(y).mask().count_ones() as u32)
  v }}
"""
    return text


KINDS = INTS + FLOATS + ["bool", "char", "String", "Vec", "Kind", "Point", "Option<u8>", "Option<bool>", "Option<char>", "Option<f32>", "Vec<f64>", "Vec<Kind>", "Vec<String>", "Vec<Point>", "Option<Kind>", "Option<Point>", "[u16; 3]", "[f32; 2]", "[bool; 5]", "[Kind; 2]", "(u8, u64)", "(f32, bool)", "(Kind, i8)", "(str, i16)", "[str; 2]", "Vec<char>"]


def written(t):
    return "Vec<u32>" if t == "Vec" else t


class Function:
    def __init__(self, r, k):
        w = Writer(r)
        self.k = k
        self.params = [(f"p{i}", r.choice(INTS + FLOATS + ["bool", "char", "str"])) for i in range(r.randrange(1, 4))]
        w.vars = [(n, t, False) for n, t in self.params]
        self.ret = r.choice(KINDS)
        body = w.statements(2)
        tail = w.value(self.ret, 3)
        shape = Writer(r)
        self.args = [shape.literal(t) for _, t in self.params]
        self.way = r.randrange(3)
        self.text = f"fn f{k}({', '.join(f'{n}: {t}' for n, t in self.params)}) -> {written(self.ret)}\n    needs Alloc\n{{\n{body}\n{tail}\n}}\n"

    def early(self):
        call = f"f{self.k}({', '.join(self.args)})"
        return f"const C{self.k}: {written(self.ret)} = {'comptime ' if self.way == 1 else ''}{call}\n" if self.way < 2 else ""

    def program(self, early, late):
        args = []
        lets = []
        for i, ((_, t), a) in enumerate(zip(self.params, self.args)):
            lets.append(f"let a{i}: {t} = " + (f"if hidden > 9 {{ {Writer(random.Random(i)).literal(t)} }} else {{ {a} }}"))
            args.append(f"a{i}")
        text = f"@noinline\nfn turn{self.k}(hidden: usize, only: bool)\n    needs Out, Alloc\n{{\n" + "\n".join(lets) + "\n"
        if early:
            what = f"C{self.k}" if self.way < 2 else f"(comptime f{self.k}({', '.join(self.args)}))"
            text += f"var a: String = \"\"\n{what}.shown(mut a)\n"
        if late:
            text += f"let late = f{self.k}({', '.join(args)})\nvar b: String = \"\"\nlate.shown(mut b)\n"
        if early and late:
            text += f"if a != b {{ Out.println(\"f{self.k}: while compiling {{a}}, when run {{b}}\") }}\n"
        if late:
            text += f"if only {{ Out.println(b) }}\n"
        return text + "}\n"


def source(functions, stopping):
    text = HEAD + SHOWN + shown_plain() + helpers()
    for f in functions:
        early = f.k not in stopping
        text += f.text + (f.early() if early else "") + f.program(early, True)
    calls = "\n".join(f"    if only == {f.k} || only == 999 && {str(f.k not in stopping).lower()} {{ turn{f.k}(args.len, only != 999) }}" for f in functions)
    return text + f"fn main(args: [str])\n    needs Out, Alloc\n{{\n    let only = if args.at(1) is Some(a) {{ a.to_usize() else {{ 999 }} }} else {{ 999 }}\n{calls}\n}}\n"


def told(text):
    return re.sub(r"not possible at compile time: ", "", text).strip()


def run(path, mode, *args):
    out = f"{path}.{'wasm' if WASM in mode else 'bin'}{'O' if '-O' in mode else ''}"
    if "--interp" in mode:
        return [DREAM, "run", "--diagnostics=json", "--no-cache", "--interp", path, *args]
    return ([NODE, "--no-warnings", str(ROOT / "crates/dreamfuzz/wasi.mjs")] if WASM in mode else []) + [out, *args]


def call(command, seconds=120):
    try:
        return subprocess.run(command, capture_output=True, text=True, timeout=seconds, errors="replace")
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(command, 124, "", "TIMEOUT")


def build(path, mode):
    if "--interp" in mode:
        return call([DREAM, "check", "--diagnostics=json", "--no-cache", "-j", "1", path])
    out = run(path, mode)[-1]
    return call([DREAM, "build", "--diagnostics=json", "--no-cache", "-j", "1", *mode, "-o", out, path])


def errors(text):
    found = []
    for line in text.splitlines():
        try:
            d = json.loads(line)
        except ValueError:
            continue
        if isinstance(d, dict) and d.get("severity") == "error":
            found.append(d)
    return found


def told_errors(text):
    return "; ".join(f"line {d['location']['line']}: {d['code']} {d['message']}" for d in errors(text))[:600] or text[-600:]


def refused(text, program):
    found = {}
    lines = program.split("\n")
    for d in errors(text):
        k = None
        for at in range(d["location"]["line"] - 1, -1, -1):
            hit = re.match(r"const C(\d+)|fn turn(\d+)|fn f(\d+)", lines[at])
            if hit:
                k = int(hit[1] or hit[2] or hit[3])
                break
        found.setdefault(k, (d["code"], d["message"]))
    return found


def one(seed):
    r = random.Random(seed)
    functions = [Function(r, k) for k in range(FUNCTIONS)]
    path = str(KEEP / f"{seed}.dream")
    bad = []
    counts = [0, 0]
    dropped = 0
    for _ in range(30):
        text = source(functions, set(range(FUNCTIONS)))
        pathlib.Path(path).write_text(text)
        b = call([DREAM, "check", "--diagnostics=json", "--no-cache", "-j", "1", path])
        if not b.returncode:
            break
        wrong = refused(b.stderr, text)
        if None in wrong or not wrong:
            return seed, [f"CHECK {told_errors(b.stderr)}"], counts, dropped
        if os.environ.get("EARLY_SHOWS_REFUSED"):
            print(seed, wrong, file=sys.stderr)
        dropped += len(wrong)
        functions = [f for f in functions if f.k not in wrong]
    stops = {}
    for mode in MODES:
        where = WASM in mode
        if where not in stops:
            stopping = {}
            for _ in range(FUNCTIONS + 1):
                text = source(functions, stopping)
                pathlib.Path(path).write_text(text)
                b = build(path, [WASM] if where else [])
                if not b.returncode:
                    break
                wrong = refused(b.stderr, text)
                if None in wrong or not wrong or any(k in stopping for k in wrong) or any(c != "E0903" for c, _ in wrong.values()):
                    return seed, [f"BUILD {mode} {told_errors(b.stderr)}"], counts, dropped
                stopping.update(wrong)
            stops[where] = stopping
            counts[0] += len(functions) - len(stopping)
            counts[1] += len(stopping)
        stopping = stops[where]
        pathlib.Path(path).write_text(source(functions, stopping))
        b = build(path, mode)
        if b.returncode:
            bad.append(f"BUILD {mode} {told_errors(b.stderr)}")
            continue
        q = call(run(path, mode))
        if q.returncode or q.stdout:
            bad.append(f"{mode} status {q.returncode} {q.stdout[:500]} {q.stderr[:300]}")
        for k, (_, why) in stopping.items():
            q = call(run(path, mode, str(k)))
            said = q.stderr if not where else q.stderr + q.stdout
            if told(why) not in said:
                bad.append(f"{mode} f{k}: while compiling: {why}; when run: status {q.returncode} {q.stdout[:200]} {said[:300]}")
    if not bad and os.environ.get("EARLY_ELSEWHERE"):
        for target in ELSEWHERE:
            text = source(functions, stops[False])
            pathlib.Path(path).write_text(text)
            b = call([DREAM, "build", "--diagnostics=json", "--no-cache", "-j", "1", f"--target={target}", "-o", f"{path}.other", path])
            if b.returncode:
                bad.append(f"BUILD {target} {told_errors(b.stderr)}")
    for p in KEEP.glob(f"{seed}.dream*"):
        if not bad or p.suffix != ".dream":
            p.unlink()
    return seed, bad, counts, dropped


def main():
    if len(sys.argv) not in (3, 4):
        sys.exit("usage: early.py FIRST_SEED COUNT [JOBS]")
    first, count = int(sys.argv[1]), int(sys.argv[2])
    jobs = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    KEEP.mkdir(parents=True, exist_ok=True)
    failed, same, stopped, dropped = [], 0, 0, 0
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        for seed, bad, counts, lost in pool.map(one, range(first, first + count)):
            same += counts[0]
            stopped += counts[1]
            dropped += lost
            if bad:
                failed.append(seed)
                print(f"seed {seed}:", *bad[:3], sep="\n  ", flush=True)
    print(f"{len(failed)} bad of {count} programs; functions called both ways: {same}, that stop both ways: {stopped}, refused by the checker: {dropped}")
    if failed:
        print("programs kept in", KEEP)
    sys.exit(bool(failed))


main()
