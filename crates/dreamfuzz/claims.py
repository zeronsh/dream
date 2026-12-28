import concurrent.futures
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile
import time
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-claims-"))
KEEP.mkdir(parents=True, exist_ok=True)
FUNCTIONS = 60
CALLS = 7

PRELUDE = """@derive(Eq)
enum E { A(i64, u8), B(u8), D(i64), C }
@derive(Eq)
struct S { n: i64, e: E, xs: [u8; 3] }
@derive(Eq)
struct P { x: f64, n: i64 }

trait Shape {
    fn size(self) -> i64
    fn grow(mut self, by: u8)
        ensures self.size() >= old(self.size()) || self.size() <= 100
}
struct Square { side: i64 }
struct Pair { a: i64, b: u8 }
impl Shape for Square {
    fn size(self) -> i64 { self.side }
    fn grow(mut self, by: u8) { self.side = self.side +| by as i64 }
}
impl Shape for Pair {
    fn size(self) -> i64 { self.a & 63 }
    fn grow(mut self, by: u8) { self.a = self.a +% by as i64; self.b = by }
}

service Tally {
    fn add(n: i64) -> i64
    fn seen() -> i64
}
struct Kept { sum: mut i64, last: i64 }
impl Tally for Kept {
    fn add(mut self, n: i64) -> i64 { self.last = self.sum; self.sum = self.sum +% n; self.last }
    fn seen(self) -> i64 { self.sum }
}

fn bump(mut x: i64)
    ensures x == old(x) +% 1
{ x = x +% 1 }
fn unseen(mut x: i64) { x = x ^ 1 }
fn wipe(mut e: E)
    ensures e is C || e is B(0)
{ if e is A(_, k) { e = if k == 0 { C } else { B(0) } } else { e = C } }
fn turn(mut e: E) { match e { A(mut n, _) | D(mut n) => n = n +% 1, B(mut k) => k = 7, C => e = B(3) } }
fn at(mut xs: [u8; 3], i: usize) -> mut u8 from xs { xs[i % 3] }
fn part(mut s: S, c: bool) -> mut i64 from s { if c { return s.n }; if s.e is A(mut n, _) { return n }; s.n }
fn first(mut v: Vec<i64>) -> mut i64 from v
    requires v.len > 0
    ensures v.len == old(v.len)
{ v[0] }
fn level(mut v: Vec<i64>, by: i64)
    ensures v.len == old(v.len) && forall i in 0..v.len: v[i] == by
{
    for i in 0..v.len
        invariant v.len == old(v.len) && forall j in 0..i: v[j] == by
    { v[i] = by }
}
fn cap(mut v: Vec<i64>, most: i64)
    ensures v.len == old(v.len) && forall i in 0..v.len: v[i] <= most && v[i] <= old(v)[i]
{
    for i in 0..v.len
        invariant v.len == old(v.len) && forall j in 0..v.len: v[j] <= old(v)[j] && (j < i implies v[j] <= most)
    { if v[i] > most { v[i] = most } }
}
fn holds(v: [i64], x: i64) -> bool
    ensures result == exists i in 0..v.len: v[i] == x
{
    for i in 0..v.len
        invariant forall j in 0..i: v[j] != x
    { if v[i] == x { return true } }
    false
}
fn twice(f: fn(i64)) { f(1); f(2) }
fn on(mut x: i64, f: fn(mut i64)) { f(mut x) }
fn shape_of(mut s: any Shape, by: u8) -> i64 { s.grow(by); s.size() }
fn same(e: E) -> E
    ensures result == e
{ e }
"""

BITS = {"i64": 64, "u8": 8, "usize": 64, "i8": 8, "u16": 16, "i32": 32, "u64": 64}
NUMBERS = list(BITS)
COPIES = ["i64", "u8", "usize", "bool", "E", "S", "O", "T", "X", "i8", "u16", "i32", "u64", "f64", "P", "str"]
NAMES = {"f64": "f64", "P": "P", "str": "str", **{t: t for t in NUMBERS}, "bool": "bool", "E": "E", "S": "S", "O": "Option<i64>", "T": "(i64, E)", "X": "[u8; 3]", "V": "Vec<i64>"}
STARTS = {
    "i64": ["0", "1", "2", "-1", "7", "100", "i64.MAX", "i64.MIN"],
    "u8": ["0", "1", "2", "3", "7", "255", "128"],
    "usize": ["0", "1", "2", "3", "5"],
    "bool": ["true", "false"],
    "i8": ["0", "1", "-1", "2", "-2", "-7", "100", "127", "-128"],
    "u16": ["0", "1", "3", "255", "256", "32768", "65535"],
    "i32": ["0", "1", "-1", "-3", "8", "-256", "i32.MAX", "i32.MIN"],
    "u64": ["0", "1", "2", "9", "256", "u64.MAX", "(u64.MAX / 2)"],
    "f64": ["0.0", "-0.0", "1.0", "0.5", "(0.0 / 0.0)", "(1.0 / 0.0)", "1e300"],
    "str": ['""', '"a"', '"ab"', '"ba"', '"abc"', '"\\u{e9}"', '"b"'],
}


class Grow:
    def __init__(self, r, at):
        self.r = r
        self.lines = []
        self.at = at
        self.names = 0
        self.claims = 0
        self.deep = 0
        self.kept = []

    def name(self, start):
        self.names += 1
        return f"{start}{self.names}"

    def say(self, text):
        self.lines.append("    " * (self.deep + 1) + text)

    def leaves(self, name, t, reads=True):
        if t == "S":
            return [(f"{name}.n", "i64")] + [(f"{name}.xs[{i}]", "u8") for i in range(3)] + ([(f"{name}.e", "E"), (f"{name}.xs", "X")])
        if t == "T":
            return [(f"{name}.0", "i64"), (f"{name}.1", "E")]
        if t == "P":
            return [(f"{name}.x", "f64"), (f"{name}.n", "i64")]
        if t == "str":
            return [(f"{name}.len", "usize")] if reads else []
        if t == "X":
            return [(f"{name}[{i}]", "u8") for i in range(3)] + ([(f"{name}.len", "usize")] if reads else [])
        if t == "V":
            return [(f"{name}.len", "usize")] if reads else []
        return []

    def places(self, scope, reads=True):
        out = []
        for name, t, changes in scope:
            if reads or changes:
                out.append((name, t))
                out.extend(self.leaves(name, t, reads))
        return out

    def place(self, scope, t, reads=True):
        fitting = [p for p, k in self.places(scope, reads) if k == t]
        if t == "u8":
            at = [n for n, k, _ in scope if k == "usize"]
            lists = [p for p, k in self.places(scope, reads) if k == "X"]
            if at and lists and self.r.random() < 0.3:
                fitting.append(f"{self.r.choice(lists)}[{self.r.choice(at)} % 3]")
        if not fitting:
            return None
        if self.r.random() < 0.5:
            return self.r.choice(fitting[-4:])
        return self.r.choice(fitting)

    def expr(self, scope, t, d=2):
        r = self.r
        if r.random() < 0.45 or d == 0:
            p = self.place(scope, t)
            if p and r.random() < 0.8:
                return p
            d = 0
        if t in STARTS and d == 0:
            v = r.choice(STARTS[t])
            return f"({v})" if v[0] == "-" else v
        if t in NUMBERS:
            k = r.randrange(13)
            if k < 4:
                op = r.choice(["+%", "-%", "*%", "&", "|", "^", "+|", "-|"])
                return f"({self.expr(scope, t, d - 1)} {op} {self.expr(scope, t, d - 1)})"
            if k == 4:
                return f"({self.expr(scope, t, d - 1)} {r.choice(['/', '%'])} {r.choice(['2', '3', '7', '8', '16', '100'])})"
            if k == 5:
                return f"({self.expr(scope, t, d - 1)} {r.choice(['>>', '>>', '<<'])} {r.choice([1, 2, 3, BITS[t] - 1])})"
            if k == 6:
                return f"(if {self.expr(scope, 'bool', d - 1)} {{ {self.expr(scope, t, d - 1)} }} else {{ {self.expr(scope, t, d - 1)} }})"
            if k in (7, 8):
                return f"({self.expr(scope, r.choice(NUMBERS), d - 1)} as {t})"
            if k == 9:
                return f"({self.expr(scope, t, d - 1)} {r.choice(['&', '|', '^'])} {r.choice(['1', '3', '6', '7', '15', '64', '127', '126'])})"
            if k == 10:
                by = f"({self.expr(scope, t, d - 1)} & {r.choice(['3', '7', '1'])})"
                return f"({r.choice([self.expr(scope, t, d - 1), '1'])} {r.choice(['<<', '>>'])} {by})" if "(1 " not in by else by
            if k == 11:
                return f"({self.expr(scope, t, d - 1)} {r.choice(['/', '%'])} (({self.expr(scope, t, d - 1)} & 7) + 1))"
            e = self.place(scope, "E")
            if e and t in ("i64", "u8"):
                arms = "A(n, _) | D(n) => n, B(_) => 5, C => 6" if t == "i64" else "A(_, k) | B(k) => k, D(_) => 5, C => 6"
                return f"(match {e} {{ {arms} }})"
            return self.expr(scope, t, 0)
        if t == "f64":
            if r.random() < 0.3:
                return f"({self.expr(scope, r.choice(NUMBERS), d - 1)} as f64)"
            return f"({self.expr(scope, t, d - 1)} {r.choice(['+', '-', '*', '/'])} {self.expr(scope, t, d - 1)})"
        if t == "str":
            c = self.expr(scope, "bool", 0)
            return f"(if {c} {{ {self.expr(scope, t, d - 1)} }} else {{ {self.expr(scope, t, d - 1)} }})"
        if t == "P":
            return f"P {{ x: {self.expr(scope, 'f64', max(d - 1, 0))}, n: {self.expr(scope, 'i64', max(d - 1, 0))} }}"
        if t == "bool":
            return self.claim(scope, d - 1)
        if t == "E":
            return r.choice([lambda: f"A({self.expr(scope, 'i64', d - 1)}, {self.expr(scope, 'u8', d - 1)})", lambda: f"B({self.expr(scope, 'u8', d - 1)})", lambda: f"D({self.expr(scope, 'i64', d - 1)})", lambda: "C"])() if d else r.choice(["C", "B(3)", "D(0)", "A(1, 2)"])
        d = max(d - 1, 0)
        if t == "S":
            return f"S {{ n: {self.expr(scope, 'i64', d)}, e: {self.expr(scope, 'E', d)}, xs: {self.expr(scope, 'X', d)} }}"
        if t == "O":
            return r.choice(["None", f"Some({self.expr(scope, 'i64', d)})"])
        if t == "T":
            return f"({self.expr(scope, 'i64', d)}, {self.expr(scope, 'E', d)})"
        if t == "X":
            return f"[{self.expr(scope, 'u8', d)}, {self.expr(scope, 'u8', d)}, {self.expr(scope, 'u8', d)}]"
        return f"[{self.expr(scope, 'i64', d)}, {self.expr(scope, 'i64', d)}]"

    def small(self, scope, d):
        r = self.r
        if d == 0 or r.random() < 0.15:
            t = r.choice(["u8", "i8", "u8", "i8", "u16"])
            p = self.place(scope, t)
            return f"({p} as i64)" if p else r.choice(["3", "(-5)", "17"])
        x = self.small(scope, d - 1)
        k = r.randrange(12)
        if k < 3:
            return f"({x} {r.choice(['+', '-'])} {self.small(scope, d - 1)})"
        if k < 5:
            return f"({x} {r.choice(['*', '+', '-'])} {r.choice(['2', '3', '4', '8', '15'])})"
        if k < 7:
            return f"({x} {r.choice(['/', '%'])} {r.choice(['2', '3', '4', '8', '10'])})"
        if k == 7:
            return f"({x} {r.choice(['/', '%'])} (({self.small(scope, 0)} & 7) + 1))"
        if k < 10:
            return f"({x} {r.choice(['&', '|', '^'])} {r.choice(['1', '3', '6', '8', '15', '12', self.small(scope, d - 1)])})"
        if k == 10:
            t = r.choice(["i8", "u8", "u16"])
            return f"(({x} as {t}) as i64)"
        return f"({x} {r.choice(['>>', '<<'])} {r.choice(['1', '2', '3', f'({self.small(scope, 0)} & 3)'])})"

    def about_numbers(self, scope):
        r = self.r
        x = self.small(scope, r.randrange(1, 4))
        k = r.random()
        if k < 0.4:
            within = re.findall(r"\(\w[\w.\[\]]* as i64\)", x)
            y = r.choice(within) if within else "0"
        elif k < 0.8:
            y = r.choice(["0", "0", "1", "(-1)", "2", "7", "(-8)", "15", "127", "255", "256", "(-128)", "65535"])
        else:
            y = self.small(scope, r.randrange(1, 3))
        return f"({x} {r.choice(['==', '!=', '<', '<=', '<=', '>=', '>=', '>'])} {y})"

    def of_a_bit(self, scope):
        r = self.r
        t = r.choice(["i64", "u8", "u64", "i32"])
        k = r.choice(["0", "1", "3", "7", f"({self.expr(scope, 'usize', 0)} & 7)"])
        a, b = self.expr(scope, t, 0), self.expr(scope, t, 1)
        bit = lambda x: f"({x} >> {k} & 1)"
        whole = f"({a} {r.choice('&|^')} {b})"
        return r.choice([
            f"({bit(a)} {r.choice(['==', '!='])} {r.choice(['0', '1', bit(b)])})",
            f"({bit(whole)} {r.choice(['==', '!=', '<=', '>='])} {r.choice(['0', '1', bit(a), bit(b)])})",
            f"({bit(a)} != {r.choice('01')} || {bit(b)} != {r.choice('01')} || {bit(whole)} == {r.choice('01')})",
            f"({a} & (1 << {k}) {r.choice(['==', '!='])} 0 || {bit(a)} == {r.choice('01')})",
        ])

    def of_a_part(self, scope):
        r = self.r
        lists = [(n, t) for n, t in self.places(scope) if t in "XV" and "[" not in n]
        if not lists:
            return None
        v, t = r.choice(lists)
        lo, more, at = r.randrange(3), r.randrange(1, 3), r.randrange(2)
        whole = f"{v}[{lo}..{lo + more}]"
        is_long = f"{v}.len < {lo + more}"
        other = f"{v}[{r.choice(['0', '1', '2', str(lo + at)])}]"
        return r.choice([
            f"({is_long} || {v}.len < 3 || {at} >= {more} || {whole}[{at}] {r.choice(['==', '==', '!='])} {other})",
            f"({is_long} || {whole}.len {r.choice(['==', '!='])} {r.choice('123')})",
            f"({is_long} || {v}.len < 3 || {whole} == {v}[{r.randrange(2)}..{r.randrange(2, 4)}])",
        ])

    def of_a_text(self, scope):
        r = self.r
        a, b = self.expr(scope, "str", 0), self.expr(scope, "str", 0)
        return r.choice([
            f"({a} {r.choice(['==', '!=', '<', '<='])} {b})",
            f"({a}.starts_with({b}) {r.choice(['&&', '||'])} {a}.len {r.choice(['<', '>=', '=='])} {b}.len)",
            f"({a}.len {r.choice(['==', '<', '>='])} {r.choice(['0', '1', '2', f'{b}.len'])})",
            f"({a}.find({b}) is {r.choice(['None', 'Some(0)', 'Some(1)'])})",
            f"({a}.is_empty() {r.choice(['==', '!='])} ({b}.len == 0))",
        ])

    def claim(self, scope, d=1):
        r = self.r
        if d > 0 and r.random() < 0.12:
            said = r.choice([self.of_a_bit, self.of_a_part, self.of_a_text])(scope)
            if said:
                return said
        if d > 0 and r.random() < 0.2:
            return self.about_numbers(scope)
        k = r.random()
        if d > 0 and r.random() < 0.45:
            roots = {n for n, _, _ in scope}
            kept = [(p, was, t) for p, was, t in self.kept if {m for m in re.findall(r"(?<![\w.])[a-z]\w*", p + " " + was) if m[-1].isdigit()} <= roots]
            if kept:
                p, was, t = r.choice(kept[-6:])
                op = r.choice(["==", "==", "==", "!=", "<=", ">="] if t in NUMBERS else ["==", "==", "!="])
                return f"({p} {op} {was})"
        lists = [n for n, t, _ in scope if t == "V"]
        if lists and r.random() < 0.35:
            v = r.choice(lists)
            at = r.choice(["0", "1", "2", self.expr(scope, "usize", 0)])
            what = r.choice(["0", "1", "7", f"{v}[0]", self.expr(scope, "i64", 0)])
            guard = f"{at} >= {v}.len" + (f" || {v}.len == 0" if what == f"{v}[0]" else "")
            return r.choice([f"({guard} || {v}[{at}] {r.choice(['==', '==', '!=', '<', '>='])} {what})", f"({v}.len {r.choice(['==', '<', '<=', '>', '!='])} {r.choice(['0', '1', '2', '3', r.choice(lists) + '.len'])})"])
        if k < 0.12 and d > 0:
            return f"({self.claim(scope, d - 1)} {r.choice(['||', '||', '&&'])} {self.claim(scope, d - 1)})"
        if k < 0.35:
            e = self.place(scope, "E")
            if e:
                pat = r.choice(["A(_, _)", "B(_)", "D(_)", "C", f"A({r.choice(['0', '1', '2'])}, _)", f"A(_, {r.choice(['0', '1', '2'])})", f"B({r.choice(['0', '3', '7'])})", "D(1)"])
                return f"{r.choice(['', '', '!'])}({e} is {pat})"
        if k < 0.42:
            o = self.place(scope, "O")
            if o:
                return f"({o} is {r.choice(['None', 'Some(_)', 'Some(0)', 'Some(1)'])})"
        t = r.choice(["i64", "i64", "i64", "u8", "u8", "usize", "i8", "u16", "i32", "u64", "E", "E", "S", "X", "T", "O", "V", "f64", "P"])
        x = self.place(scope, t)
        if not x:
            t = r.choice(NUMBERS)
            x = self.expr(scope, t, d)
        y = self.place(scope, t) if r.random() < 0.6 else self.expr(scope, t, d)
        y = y or x
        op = r.choice(["==", "==", "!=", "<", "<=", ">=", ">"]) if t in NUMBERS or t == "f64" else r.choice(["==", "==", "!="])
        return f"({x} {op} {y})"

    def keep(self, scope):
        t = self.r.choice(COPIES)
        p = self.place(scope, t)
        if p:
            name = self.name("k")
            self.say(f"let {name}: {NAMES[t]} = {p}")
            scope.append((name, t, False))
            self.kept.append((p, name, t))

    def ask(self, scope, often=0.6):
        while self.r.random() < often:
            self.claims += 1
            self.say(f"CLAIM{self.claims}[{self.claim(scope)}]")
            often *= 0.7

    def block(self, scope, n, depth):
        self.deep += 1
        self.stmts(list(scope), n, depth)
        self.deep -= 1

    def without(self, scope, place):
        root = re.match(r"\w+", place)[0]
        return [s for s in scope if s[0] != root]

    def stmts(self, scope, n, depth):
        for _ in range(n):
            if self.r.random() < 0.35:
                self.keep(scope)
            self.stmt(scope, depth)
            self.ask(scope)

    def stmt(self, scope, depth):
        r = self.r
        k = r.randrange(35)
        if k < 3:
            t = r.choice(COPIES)
            name = self.name("v")
            by = self.expr(scope, t)
            self.say(f"var {name}: {NAMES[t]} = {by}")
            scope.append((name, t, True))
            self.kept.append((name, by, t))
        elif k < 5:
            self.keep(scope)
        elif k < 9:
            t = r.choice(COPIES)
            p = self.place(scope, t, False)
            if p:
                op = r.choice(["=", "=", "=", "+%=", "-%="]) if t in NUMBERS else "="
                by = self.expr(scope, t)
                self.say(f"{p} {op} {by}")
                if op == "=" and re.match(r"\w+", p)[0] not in by:
                    self.kept.append((p, by, t))
        elif k < 13:
            p = self.place(scope, "E", False)
            if p:
                rest = self.without(scope, p)
                pat, more = r.choice([("A(mut n, _)", [("n", "i64", True)]), ("A(mut n, mut k)", [("n", "i64", True), ("k", "u8", True)]), ("B(mut k)", [("k", "u8", True)]), ("D(mut n)", [("n", "i64", True)]), ("A(_, mut k) | B(mut k)", [("k", "u8", True)]), ("A(mut n, _) | D(mut n)", [("n", "i64", True)])])
                rename = {m[0]: self.name(m[0]) for m in more}
                pat = re.sub(r"\b[nk]\b", lambda m: rename[m[0]], pat)
                self.say(f"if {p} is {pat} {{")
                self.block(rest + [(rename[a], b, c) for a, b, c in more], r.randrange(1, 3), 0)
                self.say("}")
        elif k < 15:
            t = r.choice(["i64", "u8", "E", "X", "S"])
            p = self.place(scope, t, False)
            if p and depth:
                name = self.name("p")
                self.say("{")
                self.deep += 1
                self.say(f"let {name} = mut {p}")
                self.deep -= 1
                self.block(self.without(scope, p) + [(name, t, True)], r.randrange(1, 4), depth - 1)
                self.say("}")
        elif k < 17 and depth:
            self.say(f"if {self.claim(scope)} {{")
            self.block(scope, r.randrange(1, 4), depth - 1)
            if r.random() < 0.15:
                self.deep += 1
                self.say("return")
                self.deep -= 1
            elif r.random() < 0.6:
                self.say("} else {")
                self.block(scope, r.randrange(1, 3), depth - 1)
                if r.random() < 0.3:
                    self.deep += 1
                    self.say("return")
                    self.deep -= 1
            self.say("}")
        elif k < 19 and depth:
            i = self.name("i")
            self.say(f"for {i} in 0..{r.choice(['2', '3', '4'])} {{")
            self.block(scope + [(i, "usize", False)], r.randrange(1, 4), depth - 1)
            if r.random() < 0.2:
                self.deep += 1
                self.say(f"if {self.claim(scope)} {{ {r.choice(['break', 'continue'])} }}")
                self.deep -= 1
            self.say("}")
        elif k == 19:
            t, f = r.choice([("i64", "bump"), ("i64", "unseen"), ("E", "wipe"), ("E", "turn")])
            p = self.place(scope, t, False)
            if p:
                self.say(f"{f}(mut {p})")
        elif k == 20:
            x, s = self.place(scope, "X", False), self.place(scope, "S", False)
            if x and r.random() < 0.5:
                self.say(f"at(mut {x}, {self.expr(scope, 'usize', 1)}) = {self.expr(self.without(scope, x), 'u8', 1)}")
            elif s:
                self.say(f"part(mut {s}, {self.claim(self.without(scope, s), 0)}) = {self.expr(self.without(scope, s), 'i64', 1)}")
        elif k == 21:
            p = self.place(scope, "i64", False)
            if p:
                n = self.name("n")
                rest = self.without(scope, p)
                self.say(r.choice([f"twice(|{n}| {{ {p} = {p} {r.choice(['+%', '-%', '^'])} {n} }})", f"on(mut {p}, |mut {n}| {{ {n} = {self.expr(rest + [(n, 'i64', True)], 'i64', 1)} }})"]))
        elif k == 22:
            t = r.choice(["i64", "u8", "E", "S"])
            p, q = self.place(scope, t, False), self.place(scope, t, False)
            if p and q and p not in q and q not in p and re.match(r"\w+", p)[0] != re.match(r"\w+", q)[0]:
                self.say(f"swap(mut {p}, mut {q})")
        elif k == 23:
            v = self.name("a")
            by = self.expr(scope, "u8", 0)
            self.say(r.choice([f"var {v} = Square {{ side: {self.expr(scope, 'i64', 1)} }}", f"var {v} = Pair {{ a: {self.expr(scope, 'i64', 1)}, b: 1 }}"]))
            o = self.name("k")
            self.say(f"let {o} = shape_of(mut {v}, {by})")
            scope.append((o, "i64", False))
        elif k == 24:
            v = [n for n, t, c in scope if t == "V" and c]
            if v:
                v = r.choice(v)
                e = self.expr(scope, "i64", 1)
                i = self.expr(scope, "usize", 0)
                j = self.expr(scope, "usize", 0)
                other = r.choice([n for n, t, c in scope if t == "V"])
                x = self.name("k")
                self.say(r.choice([
                    f"{v}.push({e})",
                    f"level(mut {v}, {e})",
                    f"cap(mut {v}, {self.expr(scope, 'i64', 0)})",
                    f"let {x} = if holds({v}, {e}) {{ 1 }} else {{ 0 }}",
                    f"let {x} = if {i} < {v}.len {{ {v}[{i}] }} else {{ 0 }}",
                    f"let {x} = if {i} < {v}.len && {j} < {v}.len {{ {v}[{i}] = 1; {v}[{j}] = 2; {v}[{i}] }} else {{ 0 }}",
                    f"if {i} < {v}.len {{ {v}[{i}] = {e} }}",
                    f"if {v}.len > 0 {{ first(mut {v}) = {self.expr(self.without(scope, v), 'i64', 1)} }}",
                    f"for mut x in mut {v} {{ x = x +% 1 }}",
                    f"{v}.clear()",
                    f"{v}.truncate({i})",
                    f"if {i} <= {v}.len {{ {v}.insert({i}, {e}) }}",
                    f"if {i} < {v}.len {{ {v}.swap({i}, 0) }}",
                    f"if {v}.len > 1 {{ {v}.swap(1, 0) }}",
                    f"let {x} = if {i} < {v}.len {{ {v}.remove({i}) }} else {{ 0 }}",
                    f"let {x} = if {i} < {v}.len {{ {v}.swap_remove({i}) }} else {{ 0 }}",
                    f"let {x} = {v}.pop()",
                    f"{v}.extend([{e}, 1])",
                    f"{v}.reverse()",
                    f"if {v}.len > 1 {{ {v}[1..].fill({e}) }}",
                ] + ([f"{v}.extend({other})"] if other != v else [])))
                if self.lines[-1].lstrip().startswith("let "):
                    scope.append((x, "O" if ".pop()" in self.lines[-1] else "i64", False))
            else:
                v = self.name("w")
                self.say(f"var {v}: Vec<i64> = {self.expr(scope, 'V')}")
                scope.append((v, "V", True))
        elif k == 25 and depth:
            h, o = self.name("h"), self.name("k")
            self.say(f"var {h}: i64 = {self.expr(scope, 'i64', 1)}")
            self.say("{")
            self.deep += 1
            self.say(f"provide Tally = Kept {{ sum: mut {h}, last: 0 }}")
            self.say(f"let {o} = Tally.add({self.expr(scope, 'i64', 1)})")
            self.say(f"let {o}s = Tally.seen()")
            self.deep -= 1
            self.block(scope + [(o, "i64", False), (o + "s", "i64", False)], r.randrange(1, 3), depth - 1)
            self.say("}")
            self.say(f"let {o}e = {h}")
            scope.append((o + "e", "i64", False))
        elif k in (26, 27):
            t = r.choice(["i64", "u8", "E", "S"])
            p = self.place(scope, t, False)
            if p:
                name = self.name("p")
                q = self.name("q")
                rest = self.without(scope, p)
                other = self.place(rest, t, False)
                form = r.randrange(4 if other else 3)
                made, inside, close = [
                    (f"var {name} = (mut {p}, {self.expr(rest, 'i64', 0)})", f"{name}.0", []),
                    (f"var {name} = Some(mut {p})", q, [f"if {name} is Some(mut {q}) {{"]),
                    (f"let {name} = [mut {p}]", f"{name}[0]", []),
                    (f"let {name} = [mut {p}, mut {other}]", f"{name}[{r.randrange(2)}]", []),
                ][form]
                self.say("{")
                self.deep += 1
                self.say(made)
                for c in close:
                    self.say(c)
                for _ in range(r.randrange(1, 3)):
                    self.say(f"{inside} = {self.expr(rest, t, 1)}")
                    self.ask(rest + ([(inside, t, False)] if t != "S" else []), 0.4)
                for c in close:
                    self.say("}")
                self.deep -= 1
                self.say("}")
        elif k in (28, 29):
            p = self.place(scope, "i64", False)
            if p:
                f, n = self.name("f"), self.name("n")
                e = self.place(scope, "E", False)
                body = [
                    f"{p} = {p} {r.choice(['+%', '-%', '^'])} {n}",
                    f"bump(mut {p})",
                    f"var o = (mut {p}, 1); o.0 = {n}",
                    f"let o = [mut {p}]; o[0] = {n}",
                    f"let o = mut {p}; o = {n}",
                    f"var o = Some(mut {p}); if o is Some(mut q) {{ q = {n} }}",
                ] + ([f"wipe(mut {e})", f"if {e} is A(mut q, _) {{ q = {n} }}"] if e else [])
                self.say(f"let {f} = |{n}: i64| {{ {r.choice(body)} }}")
                way = r.randrange(4)
                if way == 0:
                    self.say(f"{f}({self.expr([], 'i64', 0)})")
                elif way == 1:
                    self.say(f"for i in 0..{r.choice('123')} {{ {f}(i as i64) }}")
                elif way == 2:
                    self.say(f"twice({f})")
                else:
                    g = self.name("g")
                    self.say(f"let {g} = || {{ {f}(3) }}")
                    self.say(f"{g}()")
        elif k == 31:
            self.over_a_list(scope)
        elif k == 32:
            self.ways(scope, depth)
        elif k == 33 and depth:
            self.turns(scope, depth)
        elif k == 34:
            p = self.place(scope, "X", False)
            if p:
                self.say(r.choice([f"{p}.swap(0, 2)", f"{p}[1..].fill({self.expr(scope, 'u8', 0)})", f"{p}[..2].swap(0, 1)", f"{p}[1..][0] = {self.expr(scope, 'u8', 0)}", f"{p}.reverse()"]))
        elif k == 30:
            v = self.name("t")
            p = self.place(scope, "i64", False)
            if p:
                self.say(f"var {v} = (0..{r.choice('0123')}).iter().map(|x| {{ {p} = {p} +% 1; x }})")
                self.say(r.choice([f"{v}.next()", f"for x in mut {v} {{ }}", f"let {v}n = {v}.count()"]))

    def numbers(self):
        r = self.r
        params = [(self.name("q"), r.choice(["i8", "u8", "i8", "u8", "u16", "i32", "i64", "u64"]), False) for _ in range(r.randrange(1, 4))]
        scope = list(params)
        for _ in range(r.randrange(3)):
            t = r.choice(["i8", "u8", "u16", "i32", "i64", "u64"])
            name = self.name("k")
            self.say(f"let {name}: {t} = {self.expr(scope, t)}")
            scope.append((name, t, False))
        for _ in range(r.randrange(20, 40)):
            self.claims += 1
            self.say(f"CLAIM{self.claims}[{self.about_numbers(scope) if r.random() < 0.7 else self.claim(scope)}]")
        requires = [self.about_numbers(params)] if r.random() < 0.3 else []
        return params, requires, ", ".join(f"{n}: {t}" for n, t, _ in params), "\n".join(self.lines)

    def over_a_list(self, scope):
        r = self.r
        v = self.place([s for s in scope if s[1] in "XV"], r.choice("XV"))
        if not v:
            return
        t = "u8" if any(n == re.match(r"\w+", v)[0] and k != "V" for n, k, _ in scope) else "i64"
        i, x, y = self.name("i"), self.name("k"), self.name("k")
        way = r.randrange(5)
        head, more = [
            (f"for ({i}, {x}) in {v}.iter().enumerate()", [(i, "usize", False), (x, t, False)]),
            (f"for ({x}, {y}) in {v}.iter().zip({v}.iter())", [(x, t, False), (y, t, False)]),
            (f"for ({x}, {y}) in {v}.iter().zip({v}.iter().skip(1))", [(x, t, False), (y, t, False)]),
            (f"for ({i}, {x}) in {v}.iter().filter(|x| x > 1).enumerate()", [(i, "usize", False), (x, t, False)]),
            (f"for {x} in {v}", [(x, t, False)]),
        ][way]
        self.say(head + " {")
        inner = scope + more
        self.deep += 1
        if way in (0, 3):
            self.claims += 1
            self.say(f"CLAIM{self.claims}[({i} >= {v}.len || {v}[{i}] == {x})]")
        if way in (1, 2):
            self.claims += 1
            self.say(f"CLAIM{self.claims}[({x} == {y})]")
        self.deep -= 1
        self.block(inner, r.randrange(1, 3), 0)
        self.say("}")

    def ways(self, scope, depth):
        r = self.r
        t = r.choice(["E", "i64", "O"])
        p = self.place(scope, t)
        if not p:
            return
        n = self.name("n")
        guard = lambda more: f" if {self.claim(scope + more, 0)}" if r.random() < 0.5 else ""
        arms = {
            "E": [(f"A({n}, 0)", [(n, "i64", False)]), (f"A({n}, _) | D({n})", [(n, "i64", False)]), ("B(3)", []), ("C", []), (f"B({n})", [(n, "u8", False)])],
            "i64": [("0", []), ("1..=7", []), ("i64.MIN..=-1", []), (n, [(n, "i64", False)])],
            "O": [("None", []), ("Some(0)", []), (f"Some({n})", [(n, "i64", False)])],
        }[t]
        r.shuffle(arms)
        self.say(f"match {p} {{")
        self.deep += 1
        for pat, more in arms[:r.randrange(1, len(arms) + 1)]:
            self.say(f"{pat}{guard(more)} => {{")
            self.block(scope + more, r.randrange(1, 3), 0)
            self.say("}")
        self.say("_ => {")
        self.block(scope, 1, 0)
        self.say("}")
        self.deep -= 1
        self.say("}")

    def turns(self, scope, depth):
        r = self.r
        i = self.name("i")
        self.say(f"var {i}: i64 = {r.choice(['0', '1', '-1', '5'])}")
        up = r.random() < 0.6
        self.say(f"while {i} {'<' if up else '>'} {r.choice('3456') if up else r.choice(['0', '-2'])} {{")
        inner = scope + [(i, "i64", False)]
        first = r.random() < 0.5
        self.deep += 1
        step = f"{i} {'+=' if up else '-='} {r.choice('112')}"
        if first:
            self.say(step)
        self.deep -= 1
        self.block(inner, r.randrange(1, 4), depth - 1)
        self.deep += 1
        if r.random() < 0.3:
            self.say(f"if {self.claim(inner)} {{ break }}")
        if not first:
            self.say(step)
        self.deep -= 1
        self.say("}")
        scope.append((i, "i64", False))

    def function(self):
        r = self.r
        if r.random() < 0.25:
            return self.numbers()
        params = [(self.name("q"), r.choice(["i64", "u8", "usize", "bool", "E", "E", "S", "S", "O", "T", "X", "V", "V", "i8", "u16", "i32", "u64", "f64", "P", "str"]), r.random() < 0.5) for _ in range(r.randrange(2, 5))]
        requires = [self.claim(params, 0)] if r.random() < 0.25 else []
        scope = list(params)
        self.ask(scope, 0.3)
        self.stmts(scope, r.randrange(3, 9), 2)
        listed = ", ".join(f"{'mut ' if m else ''}{n}: {NAMES[t]}" for n, t, m in params)
        body = "\n".join(self.lines)
        return params, requires, listed, body


def value(r, t, d=0):
    if t in STARTS:
        return r.choice(STARTS[t])
    if t == "E":
        return r.choice([f"A({value(r, 'i64')}, {value(r, 'u8')})", f"B({value(r, 'u8')})", f"D({value(r, 'i64')})", "C"])
    if t == "S":
        return f"S {{ n: {value(r, 'i64')}, e: {value(r, 'E')}, xs: {value(r, 'X')} }}"
    if t == "P":
        return f"P {{ x: {value(r, 'f64')}, n: {value(r, 'i64')} }}"
    if t == "O":
        return r.choice(["None", f"Some({value(r, 'i64')})"])
    if t == "T":
        return f"({value(r, 'i64')}, {value(r, 'E')})"
    if t == "X":
        return f"[{value(r, 'u8')}, {value(r, 'u8')}, {value(r, 'u8')}]"
    return "[" + ", ".join(value(r, "i64") for _ in range(r.randrange(0, 4))) + "]"


def text_of(functions, r, stated):
    out = ["use std.mem.swap", PRELUDE]
    calls = []
    for i, (params, requires, listed, body) in functions.items():
        clauses = "".join(f"\n    requires {c}" for c in requires)
        head = f"@noinline\nfn f{i}({listed}, which: u32) needs Out, Alloc{clauses}\n{{"
        claim = (lambda m: f"if which == {m[1]} {{ assert {m[2]} }}") if stated else (lambda m: f"if !({m[2]}) {{ Out.println(\"FALSE\") }}")
        out.append(head + "\n" + re.sub(r"CLAIM(\d+)\[(.*)\]$", claim, body, flags=re.M) + "\n}")
        for _ in range(CALLS):
            given = []
            line = ["    {"]
            for n, t, m in params:
                line.append(f"        {'var' if m else 'let'} {n}: {NAMES[t]} = {value(r, t)}")
                given.append(("mut " if m else "") + n)
            call = f"f{i}({', '.join([*given, '0'])})"
            line.append(f"        if {' && '.join(requires)} {{ {call} }}" if requires else f"        {call}")
            line.append("    }")
            calls.append("\n".join(line))
    out.append("fn main() needs Out, Alloc {\n" + "\n".join(calls) + "\n}\n")
    return "\n".join(out)


def numbered(text):
    return "\n".join(line.replace('"FALSE"', f'"FALSE {at}"') for at, line in enumerate(text.split("\n"), 1))


def run(*args, seconds=120):
    try:
        p = subprocess.run([DREAM, *args], capture_output=True, text=True, timeout=seconds, cwd=KEEP, errors="replace")
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return None, ""


def owners(text):
    out, now = {}, None
    for at, line in enumerate(text.split("\n"), 1):
        m = re.match(r"fn f(\d+)\(", line)
        if m:
            now = int(m[1])
        elif line.startswith("fn main"):
            now = None
        out[at] = now
        c = re.search(r"\bf(\d+)\(", line)
        if now is None and c:
            out[at] = int(c[1])
    return out


def batch(seed):
    r = random.Random(seed)
    functions = {}
    claims = 0
    for i in range(FUNCTIONS):
        g = Grow(r, i)
        functions[i] = g.function()
    name = f"claims{seed}"
    dropped = 0
    for turn in range(12):
        state = r.getstate()
        stated = text_of(functions, r, True)
        (KEEP / f"{name}.dream").write_text(stated)
        code, said = run("check", "--release", "--no-cache", "--emit=checks", f"{name}.dream")
        if code is None:
            return seed, 0, 0, dropped, [f"endless {name}"]
        errors = {int(m) for m in re.findall(rf"^{name}\.dream:(\d+):\d+: error", said, re.M)}
        for also in re.findall(r"also at ([\d:, ]+)", said):
            errors |= {int(x.split(":")[0]) for x in also.split(", ") if x.strip()}
        if code == 0:
            break
        if not errors:
            return seed, 0, 0, dropped, [f"stopped {name}: {said[:300]}"]
        who = owners(stated)
        bad = {who[e] for e in errors if who.get(e) is not None}
        if os.environ.get("SHOW"):
            print(said[:3000])
        if not bad:
            return seed, 0, 0, dropped, [f"lost {name}: {said[:300]}"]
        dropped += len(bad)
        functions = {i: f for i, f in functions.items() if i not in bad}
        r.setstate(state)
    else:
        return seed, 0, 0, dropped, []
    open_at = {int(m) for m in re.findall(rf"^{name}\.dream:(\d+):\d+ assert", said, re.M)}
    asked = {at for at, line in enumerate(stated.split("\n"), 1) if "{ assert " in line}
    r.setstate(state)
    checked = numbered(text_of(functions, r, False))
    (KEEP / f"{name}_run.dream").write_text(checked)
    code, said = run("run", "--no-cache", f"{name}_run.dream")
    if code is None:
        return seed, len(asked), len(asked - open_at), dropped, [f"runs on {name}"]
    found = {int(m) for m in re.findall(r"^FALSE (\d+)", said, re.M)}
    wrong = sorted(found & (asked - open_at))
    lines = stated.split("\n")
    told = [f"FALSE PROOF {name}.dream:{w}: {lines[w - 1].strip()}" for w in wrong]
    if code != 0:
        told.append(f"stops {name}_run: {code} {said[-300:]}")
    if not told and not os.environ.get("ALL"):
        for end in (".dream", "_run.dream"):
            (KEEP / f"{name}{end}").unlink(missing_ok=True)
    return seed, len(asked), len(asked - open_at), dropped, told


def main():
    count, first, jobs = (int(x) for x in (sys.argv[1:4] + ["1", "1", "4"][len(sys.argv) - 1:]))
    start = time.time()
    asked = proven = dropped = 0
    bad = False
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        for seed, a, p, d, told in pool.map(batch, range(first, first + count)):
            asked, proven, dropped = asked + a, proven + p, dropped + d
            for t in told:
                bad |= t.startswith("FALSE")
                print(t, flush=True)
    print(f"{asked} claims, {proven} proven, {dropped} functions refused, {time.time() - start:.0f} s, kept in {KEEP}")
    sys.exit(bad)


main()
