import collections
import concurrent.futures
import copy
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile

import leaves
from apart import ODD, apart

os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-refilled-"))
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug --release --small --interp").split()
FUNCTIONS = 24
WORD = (1 << 64) - 1

PRELUDE = """use std.alloc.Heap
use std.thread.threads

enum Bad { Odd(u64) }

struct Two {
    a: String
    b: Vec<u64>
    n: u64
}

struct Kept { run: move fn(u64) -> u64 }
struct Own<F> { body: F }
struct Beside { run: move fn(u64) -> u64, n: u64 }
struct Plus { n: u64 }

impl Plus {
    fn with(self, f: fn(u64) -> u64, n: u64) -> u64 { f(n) +% self.n }
}

fn text(n: u64) -> String needs Alloc { "text {n} in a block" }
fn list(n: u64) -> Vec<u64> needs Alloc { [n; (n % 5 + 1) as usize] }
fn two(n: u64) -> Two needs Alloc { Two { a: text(n), b: list(n +% 1), n } }
fn map(n: u64) -> Map<u64, u64> needs Alloc {
    var m: Map<u64, u64> = Map.new()
    grow_map(mut m, n)
    m
}
fn trio(n: u64) -> [u64; 3] { [n, n +% 1, n ^ 5] }
fn word(n: u64) -> u64 { n }

fn of_list(v: [u64]) -> u64 {
    var all = 7u64
    for x in v { all = all *% 31 +% x }
    all
}
fn of_text(s: str) -> u64 {
    var all = 3u64
    for b in s.bytes() { all = all *% 33 +% b as u64 }
    all
}
fn of_map(m: view Map<u64, u64>) -> u64 {
    var all = m.len as u64
    for (k, v) in m.iter() { all +%= k *% 31 ^ v }
    all
}
fn of_two(t: Two) -> u64 { (of_text(t.a) *% 5 +% of_list(t.b)) *% 5 +% t.n }
fn of_trio(t: [u64; 3]) -> u64 { of_list(t[..]) }
fn of_word(n: u64) -> u64 { n }

fn grow_list(mut v: Vec<u64>, n: u64) needs Alloc { for i in 0..n % 9 + 1 { v.push(i) } }
fn grow_text(mut s: String, n: u64) needs Alloc { for _ in 0..n % 9 + 1 { s.push_str(" more") } }
fn grow_two(mut t: Two, n: u64) needs Alloc {
    grow_text(mut t.a, n)
    grow_list(mut t.b, n)
    t.n +%= n
}
fn grow_map(mut m: Map<u64, u64>, n: u64) needs Alloc { for i in 0..n % 9 + 1 { m.insert(n *% 7 +% i, i) } }
fn grow_trio(mut t: [u64; 3], n: u64) { t[(n % 3) as usize] +%= n }
fn grow_word(mut t: u64, n: u64) { t = t *% 3 +% n }

fn eat_text(move s: String) -> u64 { of_text(s) }
fn eat_list(move s: Vec<u64>) -> u64 { of_list(s) }
fn eat_map(move s: Map<u64, u64>) -> u64 { of_map(s) }
fn eat_two(move s: Two) -> u64 { of_two(s) }
fn once_with(f: once fn(u64) -> u64, n: u64) -> u64 { f(n) }
fn later<F: move fn(u64) -> u64>(move f: F, n: u64) -> u64 { f(n) }
fn run<F: move fn(u64) -> u64>(own: Own<F>, n: u64) -> u64 { (own.body)(n) }
fn twice_with(f: fn(u64) -> u64, n: u64) -> u64 { f(n) *% 3 +% f(n +% 1) }

trait Listed {
    fn made(n: u64) -> Self needs Alloc
    fn read(self) -> u64
    fn grow(mut self, n: u64) needs Alloc
}
impl Listed for Vec<u64> {
    fn made(n: u64) -> Vec<u64> needs Alloc { list(n) }
    fn read(self) -> u64 { of_list(self) }
    fn grow(mut self, n: u64) needs Alloc { grow_list(mut self, n) }
}
struct TwoOf<L> { a: String, b: L, n: u64 }
fn two_any<L: Listed>(n: u64) -> TwoOf<L> needs Alloc { TwoOf { a: text(n), b: L.made(n +% 1), n } }
fn of_list_any<L: Listed>(v: L) -> u64 { v.read() }
fn of_two_any<L: Listed>(t: TwoOf<L>) -> u64 { (of_text(t.a) *% 5 +% t.b.read()) *% 5 +% t.n }
fn grow_list_any<L: Listed>(mut v: L, n: u64) needs Alloc { v.grow(n) }
fn grow_two_any<L: Listed>(mut t: TwoOf<L>, n: u64) needs Alloc {
    grow_text(mut t.a, n)
    t.b.grow(n)
    t.n +%= n
}
fn eat_list_any<L: Listed>(move s: L) -> u64 { s.read() }
fn eat_two_any<L: Listed>(move s: TwoOf<L>) -> u64 { of_two_any(s) }

fn risky(n: u64) -> u64 fails Bad {
    if n % 7 == 3 { fail Bad.Odd(n) }
    n
}
fn once_or(f: once fn(u64) -> u64 fails Bad, n: u64) -> u64 fails Bad { f(n)? }
fn later_or<F: move fn(u64) -> u64 fails Bad>(move f: F, n: u64) -> u64 fails Bad { f(n)? }
fn twice_or(f: fn(u64) -> u64 fails Bad, n: u64) -> u64 fails Bad { f(n)? *% 3 +% f(n +% 1)? }
"""


ANY = ((r"\b(of|grow|eat)_(list|two)\(", r"\1_\2_any("), (r"\blist\(", "L.made("), (r"\btwo\(", "two_any<L>("), (r"\bVec<u64>", "L"), (r"\bTwo\b", "TwoOf<L>"))


class Missing(Exception):
    pass


class Failed(Exception):
    pass


GONE = object()
KINDS = ["text", "text", "list", "list", "two", "two", "map", "trio", "word"]
OWNED = {"text", "list", "two", "map"}


def made(kind, n):
    match kind:
        case "text":
            return f"text {n} in a block"
        case "list":
            return [n] * (n % 5 + 1)
        case "two":
            return {"a": made("text", n), "b": made("list", n + 1 & WORD), "n": n}
        case "map":
            return grown("map", {}, n)
        case "trio":
            return [n, n + 1 & WORD, n ^ 5]
    return n


def digest(kind, x):
    if x is GONE:
        raise Missing
    match kind:
        case "text":
            all = 3
            for b in x.encode():
                all = all * 33 + b & WORD
            return all
        case "list" | "trio":
            all = 7
            for y in x:
                all = all * 31 + y & WORD
            return all
        case "map":
            return len(x) + sum((k * 31 & WORD) ^ v for k, v in x.items()) & WORD
        case "two":
            return ((digest("text", x["a"]) * 5 + digest("list", x["b"])) * 5 + x["n"]) & WORD
    return x


def grown(kind, x, n):
    if x is GONE:
        raise Missing
    match kind:
        case "text":
            return x + " more" * (n % 9 + 1)
        case "list":
            return x + list(range(n % 9 + 1))
        case "two":
            return {"a": grown("text", x["a"], n), "b": grown("list", x["b"], n), "n": x["n"] + n & WORD}
        case "map":
            return x | {n * 7 + i & WORD: i for i in range(n % 9 + 1)}
        case "trio":
            return [y + n & WORD if i == n % 3 else y for i, y in enumerate(x)]
    return x * 3 + n & WORD


BESIDE = {
    "once": " = once_with(",
    "later": " = later(",
    "twice": " = twice_with(",
    "nested": " = later(",
    "method": " = Plus { n: 5 }.with(",
    "struct": " = Beside { run: ",
    "tuple": ": (move fn(u64) -> u64, u64) = (",
}
FIELDS = {"a": "text", "b": "list", "n": "word"}


class Place:
    def __init__(self, name, kind, field=None):
        self.name, self.field = name, field
        self.kind = FIELDS[field] if field else kind

    def __str__(self):
        return f"{self.name}.{self.field}" if self.field else self.name

    def load(self, env):
        x = env[self.name][0]
        if self.field:
            if x is GONE:
                raise Missing
            x = x[self.field]
        return x

    def store(self, env, value):
        cell = env[self.name]
        if self.field:
            if cell[0] is GONE:
                raise Missing
            cell[0][self.field] = value
        else:
            cell[0] = value


class Closure:
    def __init__(self, name, body, takes, own, kept, once):
        self.name, self.body, self.takes, self.own, self.kept, self.once = name, body, takes, own, kept, once
        self.beside, self.when, self.ends = None, None, ""


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.names, self.may_fail, self.inside = 0, True, 0
        self.starts_threads = seed % 2 == 0

    def fresh(self, start):
        self.names += 1
        return f"{start}{self.names}"

    def number(self, names):
        r = self.r
        return r.choice([("just", r.randrange(100)), ("plus", r.choice(names), r.randrange(100)), ("plus", r.choice(names), r.randrange(100))])

    def place(self, vars):
        name, kind = self.r.choice(vars)
        return Place(name, kind, self.r.choice("abn") if kind == "two" and self.r.random() < 0.5 else None)

    def step(self, vars, numbers, deep, asked=()):
        r, p = self.r, self.place(vars)
        if asked and r.random() < 0.4:
            return ("ask", r.choice(asked), self.number(numbers))
        if self.may_fail and r.random() < 0.12:
            return ("risk", self.number(numbers))
        k = r.randrange(12 if deep else 10)
        if k < 3:
            return ("read", p)
        if k < 5:
            return ("grow", p, self.number(numbers))
        if k < 6:
            return ("fill", p, self.number(numbers))
        if k < 9 and p.kind in OWNED:
            w = self.fresh("w")
            how = r.choice(["eat", "read", "drop", "eat"])
            before = [("grow", self.place(rest), self.number(numbers))] if (rest := [v for v in vars if v[0] != p.name]) and r.random() < 0.3 else []
            if self.may_fail and not self.inside and r.random() < 0.3:
                before.append(("risk", self.number(numbers)))
            return ("take", p, w, how, before, self.number(numbers), r.random() < 0.3)
        if k < 10:
            return ("if", self.number(numbers), [self.step(vars, numbers, 0, asked)], [self.step(vars, numbers, 0, asked)])
        if r.random() < 0.3:
            return self.with_another(vars, numbers, deep - 1)
        return ("block", self.closure(vars, numbers, deep - 1, asked, True))

    def with_another(self, vars, numbers, deep):
        r = self.r
        mine = r.sample(vars, r.randrange(1, min(len(vars), 3) + 1))
        n = self.fresh("n")
        may, self.may_fail = self.may_fail, False
        c = Closure(self.fresh("h"), (n, [self.look(mine, [n]) for _ in range(r.randrange(1, 3))]), True, mine, r.choice(["let", "var", "typed"]), None)
        self.may_fail = may
        fills = [("fill", Place(*v), self.number(numbers)) for v in mine if v[1] in OWNED or r.random() < 0.6]
        return ("another", c, fills, self.closure(vars, numbers, deep, [c.name]), self.number(numbers))

    def look(self, vars, numbers, asked=()):
        if self.may_fail and self.inside and self.r.random() < 0.2:
            return ("risk", self.number(numbers))
        if asked and self.r.random() < 0.5:
            return ("ask", self.r.choice(asked), self.number(numbers))
        reads = [("read", self.place(vars)) for _ in range(3)]
        return ("if", self.number(numbers), reads[:1], reads[1:]) if self.r.random() < 0.25 else reads[0]

    def closure(self, *given):
        may = self.may_fail
        made = self.closure_with(*given)
        self.may_fail = may
        return made

    def closure_with(self, vars, numbers, deep, asked=(), is_inside=False):
        r = self.r
        mine = r.sample(vars, r.randrange(1, min(len(vars), 3) + 1))
        n = self.fresh("n")
        takes = r.random() < 0.35
        asked = () if takes and is_inside else asked
        may, risky = self.may_fail, r.random() < 0.35
        self.may_fail, self.inside = risky, self.inside + 1
        steps = [self.look(mine, [n], asked) if takes else self.step(mine, [n], deep, asked) for _ in range(r.randrange(1, 4))]
        once = None
        owned = [v for v in mine if v[1] in OWNED]
        if owned and r.random() < 0.15:
            once = r.choice(owned)
            steps.append(("lose", Place(*once), self.number([n]) if r.random() < 0.4 and not takes else None, self.number([n]) if risky and r.random() < 0.6 else None))
        if risky:
            steps.insert(r.randrange(len(steps) + (not once)), ("risk", self.number([n])))
        self.may_fail, self.inside = may, self.inside - 1
        ways = ["let", "let", "var", "given"] + ["spawn"] * (not risky) + ["typed", "struct", "own", "list"] * (takes and not once and not risky) + ["thread"] * 2 * (self.starts_threads and takes and not once and not any(mentions(steps, name) for name in asked))
        c = Closure(self.fresh("f"), (n, steps), takes, mine, r.choice(ways), once)
        may = self.may_fail = may and not (self.inside and (takes or once))
        if risky:
            c.ends = "?" if may and r.random() < 0.5 else " catch { Odd(m) => m *% 3 }"
        if takes and r.random() < 0.3:
            c.kept, c.beside = "beside", r.choice(["once"] if once else ["later", "twice", "nested"] + ["method", "struct", "tuple"] * (not risky))
            if c.beside not in ("struct", "tuple") and r.random() < 0.4:
                c.when = self.number(numbers)
            return c, [("outside", mine, self.outside(mine, numbers)) for _ in range(r.randrange(1, 4))], self.number(numbers)
        if c.kept in ("given", "spawn"):
            self.may_fail = may and c.kept == "given"
            uses = [("outside", mine, self.outside(mine, numbers)) for _ in range(r.randrange(0, 3))] if takes else []
            self.may_fail = may
            return c, uses, self.number(numbers)
        if c.kept == "thread":
            before = [("outside", mine, self.outside(mine, numbers)) for _ in range(r.randrange(0, 2))]
            self.may_fail = False
            meanwhile = [("outside", mine, self.outside(mine, numbers)) for _ in range(r.randrange(0, 3))]
            self.may_fail = may
            return c, [*before, ("start", sorted({u[2][1].name for u in meanwhile})), *meanwhile, ("joined",)], self.number(numbers)
        uses = []
        for _ in range(1 if once else r.randrange(1, 4)):
            if takes:
                uses += [("outside", mine, self.outside(mine, numbers)) for _ in range(r.randrange(0, 3))]
            how = r.choice(["call", "handed"] if once else ["call"] if c.kept in ("struct", "own", "list") else ["call", "call", "call", "twice"])
            uses.append(("call", how, self.number(numbers)))
        if takes and r.random() < 0.3:
            uses.append(("outside", mine, self.outside(mine, numbers)))
        return c, uses, None

    def outside(self, vars, numbers):
        name, kind = self.r.choice(vars)
        p = Place(name, kind)
        if self.may_fail and self.r.random() < 0.15:
            return ("risk", p, self.number(numbers))
        return (self.r.choice(["fill", "fill", "read", "grow"]), p, self.number(numbers))

    def function(self, k):
        r = self.r
        vars = [(self.fresh("v"), r.choice(KINDS)) for _ in range(r.randrange(1, 4))]
        starts = [r.randrange(100) for _ in vars]
        steps = []
        for _ in range(r.randrange(1, 4)):
            k_ = r.random()
            steps.append(("block", self.closure(vars, ["k"], 1)) if k_ < 0.7 else self.with_another(vars, ["k"], 1) if k_ < 0.88 else self.step(vars, ["k"], 0))
        return k, vars, starts, steps


def spelled(n):
    return f"{n[1]}" if n[0] == "just" else f"({n[1]} +% {n[2]})"


class Run:
    def __init__(self):
        self.lines, self.at, self.sum = [], 1, 0

    def say(self, line):
        self.lines.append("    " * self.at + line)


class Text(Run):
    def steps(self, steps, sum, gone):
        for s in steps:
            self.step(s, sum, gone)

    def refill(self, gone, name, kind):
        if name in gone:
            gone.discard(name)
            self.say(f"{name} = {kind}(1)")

    def step(self, s, sum, gone):
        match s:
            case ("read", p):
                self.say(f"{sum} = {sum} *% 7 +% of_{p.kind}({p})")
            case ("grow", p, n):
                self.say(f"grow_{p.kind}(mut {p}, {spelled(n)})")
            case ("fill", p, n):
                self.say(f"{p} = {p.kind}({spelled(n)})")
            case ("risk", n):
                self.say(f"{sum} = {sum} *% 7 +% risky({spelled(n)})?")
            case ("take", p, w, how, before, n, late):
                self.say(f"let {w} = move {p}")
                self.steps(before, sum, gone)
                used = {"eat": f"eat_{p.kind}(move {w})", "read": f"of_{p.kind}({w})", "drop": "1"}[how]
                lines = [f"{sum} = {sum} *% 7 +% {used}", f"{p} = {p.kind}({spelled(n)})"]
                for line in lines[::-1] if late else lines:
                    self.say(line)
            case ("lose", p, n, risk):
                if n or risk:
                    self.say(f"let lost = move {p}")
                    self.say(f"{sum} = {sum} *% 7 +% of_{p.kind}(lost)")
                if risk:
                    self.step(("risk", risk), sum, gone)
                if n:
                    self.say(f"if {spelled(n)} % 2 == 0 {{ {p} = {p.kind}({spelled(n)}) }}")
                elif not risk:
                    self.say(f"{sum} = {sum} *% 7 +% eat_{p.kind}(move {p})")
            case ("if", n, yes, no):
                self.say(f"if {spelled(n)} % 3 == 0 {{")
                self.at += 1
                self.steps(yes, sum, gone)
                self.at -= 1
                self.say("} else {")
                self.at += 1
                self.steps(no, sum, gone)
                self.at -= 1
                self.say("}")
            case ("ask", name, n):
                self.say(f"{sum} = {sum} *% 13 +% {name}({spelled(n)})")
            case ("another", c, fills, block, n):
                self.say("{")
                self.at += 1
                self.made(c)
                self.steps(fills, sum, gone)
                self.step(("block", block), sum, gone)
                if not (block[0].takes and mentions(block[0].body[1], c.name)):
                    self.step(("ask", c.name, n), sum, gone)
                self.at -= 1
                self.say("}")
            case ("block", (c, uses, alone)):
                self.say("{")
                self.at += 1
                kinds = dict(c.own)
                gone = {name for name, kind in c.own if c.takes and kind in OWNED}
                task, beside = c.kept == "spawn", c.kept == "beside"
                self.made(c, sum, alone)
                self.at += beside
                for u in uses:
                    if u[0] == "start":
                        for name in u[1]:
                            self.refill(gone, name, kinds[name])
                        self.say(f"var {c.name}g = 0u64")
                        self.say("threads(|mut t| {")
                        self.at += 1
                        self.say(f"t.start(|| {{ {c.name}g = {c.name}({spelled(alone)}){'?' * bool(c.ends)} }})")
                    elif u[0] == "joined":
                        self.at -= 1
                        self.say("})" + (c.ends if c.ends in ("", "?") else f" catch {{ Odd(m) => {{ {c.name}g = m *% 3 }} }}"))
                        self.say(f"{sum} = {sum} *% 11 +% {c.name}g")
                    elif u[0] == "outside" and u[2][0] == "risk":
                        self.step(("risk", u[2][2]), sum, gone)
                    elif u[0] == "outside":
                        what, p, m = u[2]
                        if p.name in gone and what != "fill":
                            self.refill(gone, p.name, kinds[p.name])
                        gone.discard(p.name)
                        self.step(("read", p) if what == "read" else (what, p, m), sum, gone)
                    else:
                        given = spelled(u[2])
                        name = {"struct": f"({c.name}.run)", "list": f"{c.name}[0]"}.get(c.kept, c.name)
                        call = {"call": f"run({name}, {given})" if c.kept == "own" else f"{name}({given})", "handed": f"once_with({name}, {given})", "twice": f"twice_with({name}, {given})"}[u[1]]
                        self.say(f"{sum} = {sum} *% 11 +% {self.ended(c, call)}")
                if beside:
                    self.say(spelled(alone))
                    self.at -= 1
                    self.say({"nested": "}))", "struct": "} }"}.get(c.beside, "})") + c.ends + " }" * bool(c.when))
                    given = {"struct": f"({c.name}.run)({c.name}.n)", "tuple": f"({c.name}.0)({c.name}.1)"}.get(c.beside, c.name)
                    self.say(f"{sum} = {sum} *% 11 +% {given}")
                if task:
                    self.say(f"{sum} = {sum} *% 11 +% Io.wait(move {c.name})")
                self.at -= 1
                self.say("}")
                if not c.takes:
                    gone = {c.once[0]} if c.once else set()
                for name in sorted(gone):
                    self.refill(gone, name, kinds[name])

    def ended(self, c, call):
        if not c.ends:
            return call
        call = call.replace("_with(", "_or(") + c.ends
        return call if c.ends == "?" else f"({call})"

    def on_a_way(self, c):
        start = BESIDE.get(c.beside, "")
        if c.ends:
            start = start.replace("later(", "later_or(").replace("_with(", "_or(")
        return f" = match {spelled(c.when)} % 3 {{ 0 => 1, _ => {start[3:]}" if c.when else start

    def made(self, c, sum=None, alone=None):
        n, body = c.body
        moves = "move " if c.takes else ""
        starts = {
            "let": f"let {c.name} = {moves}|{n}: u64| {{",
            "var": f"var {c.name} = {moves}|{n}: u64| {{",
            "typed": f"let {c.name}: move fn(u64) -> u64 = {moves}|{n}| {{",
            "struct": f"let {c.name} = Kept {{ run: {moves}|{n}| {{",
            "own": f"let {c.name} = Own {{ body: {moves}|{n}: u64| {{",
            "list": f"let {c.name}: Vec<move fn(u64) -> u64> = [{moves}|{n}| {{",
            "given": f"let {c.name} = {('once' if c.once else 'later' if c.takes else 'twice') + ('_or' if c.ends else '' if c.takes and not c.once else '_with')}({moves}|{n}| {{",
            "spawn": f"let {c.name} = Io.spawn({moves}|| {{",
            "thread": f"let {c.name} = {moves}|{n}: u64| {{",
            "beside": f"let {c.name}{self.on_a_way(c)}{moves}|{n}| {{",
        }
        if c.kept == "spawn":
            self.say(f"let {n} = {spelled(alone)}")
        self.say(starts[c.kept])
        self.at += 1
        inner = f"s{n[1:]}"
        self.say(f"var {inner} = {n}")
        self.steps(body, inner, set())
        self.say(inner)
        self.at -= 1
        self.say("}" + {"struct": " }", "own": " }", "list": "]", "spawn": ")", "given": f", {spelled(alone)}){c.ends}" if alone else "", "beside": {"nested": ", word({", "struct": ", n: {"}.get(c.beside, ", {")}.get(c.kept, ""))
        if c.kept == "given":
            self.say(f"{sum} = {sum} *% 11 +% {c.name}")


def mentions(steps, name):
    return any(s[:2] == ("ask", name) or s[0] == "if" and mentions([*s[2], *s[3]], name) for s in steps)


class Model:
    def number(self, n, numbers):
        return n[1] if n[0] == "just" else numbers[n[1]] + n[2] & WORD

    def steps(self, steps, sum, env, numbers):
        for s in steps:
            sum = self.step(s, sum, env, numbers)
        return sum

    def step(self, s, sum, env, numbers):
        match s:
            case ("read", p):
                return sum * 7 + digest(p.kind, p.load(env)) & WORD
            case ("grow", p, n):
                p.store(env, grown(p.kind, p.load(env), self.number(n, numbers)))
            case ("fill", p, n):
                p.store(env, made(p.kind, self.number(n, numbers)))
            case ("risk", n):
                m = self.number(n, numbers)
                if m % 7 == 3:
                    raise Failed(m)
                return sum * 7 + m & WORD
            case ("take", p, w, how, before, n, late):
                x = p.load(env)
                sum = self.steps(before, sum, env, numbers)
                used = 1 if how == "drop" else digest(p.kind, x)
                p.store(env, made(p.kind, self.number(n, numbers)))
                return sum * 7 + used & WORD
            case ("lose", p, n, risk):
                sum = sum * 7 + digest(p.kind, p.load(env)) & WORD
                p.store(env, GONE)
                return self.step(("risk", risk), sum, env, numbers) if risk else sum
            case ("if", n, yes, no):
                return self.steps(yes if self.number(n, numbers) % 3 == 0 else no, sum, env, numbers)
            case ("ask", name, n):
                return sum * 13 + env[name](self.number(n, numbers)) & WORD
            case ("another", c, fills, block, n):
                own = {name: [copy.deepcopy(env[name][0])] for name, _ in c.own}
                at, body = c.body
                env = {**env, c.name: lambda m: self.steps(body, m, {**own}, {at: m})}
                sum = self.steps(fills, sum, env, numbers)
                sum = self.step(("block", block), sum, env, numbers)
                if block[0].takes and mentions(block[0].body[1], c.name):
                    return sum
                return self.step(("ask", c.name, n), sum, env, numbers)
            case ("block", (c, uses, alone)):
                n, body = c.body
                own = {name: [copy.deepcopy(env[name][0])] for name, _ in c.own} if c.takes else env

                def call(m):
                    return self.steps(body, m, {**env, **own}, {**numbers, n: m})

                def result(m, twice=False):
                    try:
                        return call(m) * 3 + call(m + 1 & WORD) & WORD if twice else call(m)
                    except Failed as e:
                        if c.ends in ("", "?"):
                            raise
                        return e.args[0] * 3 & WORD

                gone = {name for name, kind in c.own if c.takes and kind in OWNED}
                kinds = dict(c.own)
                if alone and c.kept not in ("beside", "thread"):
                    given = result(self.number(alone, numbers), c.kept == "given" and not c.once and not c.takes)
                    if c.kept == "given":
                        sum = sum * 11 + given & WORD
                runs = not c.when or self.number(c.when, numbers) % 3 != 0
                for u in uses:
                    if u[0] == "start":
                        for name in gone.intersection(u[1]):
                            env[name][0] = made(kinds[name], 1)
                        gone.difference_update(u[1])
                        continue
                    if u[0] == "joined":
                        sum = sum * 11 + result(self.number(alone, numbers)) & WORD
                    elif u[0] == "outside" and u[2][0] == "risk":
                        if runs:
                            sum = self.step(("risk", u[2][2]), sum, env, numbers)
                    elif u[0] == "outside" and not runs:
                        gone.discard(u[2][1].name)
                    elif u[0] == "outside":
                        what, p, m = u[2]
                        if p.name in gone:
                            env[p.name][0] = made(kinds[p.name], 1)
                            gone.discard(p.name)
                        sum = self.step(("read", p) if what == "read" else (what, p, m), sum, env, numbers)
                    else:
                        sum = sum * 11 + result(self.number(u[2], numbers), u[1] == "twice") & WORD
                if c.kept == "beside" and not runs:
                    sum = sum * 11 + 1 & WORD
                elif c.kept == "beside":
                    given = result(self.number(alone, numbers), c.beside == "twice")
                    sum = sum * 11 + given + (5 if c.beside == "method" else 0) & WORD
                if c.kept == "spawn":
                    sum = sum * 11 + given & WORD
                if not c.takes:
                    gone = {c.once[0]} if c.once else set()
                for name in gone:
                    env[name][0] = made(kinds[name], 1)
        return sum


def program(seed):
    g = Gen(seed)
    parts, expected = [PRELUDE], []
    calls, called = [], []
    for k in range(FUNCTIONS):
        k, vars, starts, steps = g.function(k)
        t = Text()
        t.say("var sum = k")
        for (name, kind), at in zip(vars, starts):
            t.say(f"var {name} = {kind}({at})")
        t.steps(steps, "sum", set())
        for name, kind in vars:
            t.say(f"sum = sum *% 5 +% of_{kind}({name})")
        t.say("sum")
        lines, of, its = "\n".join(t.lines), "", ""
        if random.Random(f"{seed} {k} generic").random() < 0.5:
            for what, by in ANY:
                lines = re.sub(what, by, lines)
            of, its = "<L: Listed>", "<Vec<u64>>"
        parts.append(f"\nfn made{k}{of}(k: u64) -> u64 needs Alloc, Io fails Bad {{\n{lines}\n}}\n")
        called.append(f"made{k}{its}")
        for i in range(3):
            env = {name: [made(kind, at)] for (name, kind), at in zip(vars, starts)}
            m = Model()
            try:
                sum = m.steps(steps, i, env, {"k": i})
                for name, kind in vars:
                    sum = sum * 5 + digest(kind, env[name][0]) & WORD
            except Failed as e:
                sum = f"ended by {e.args[0]}"
            expected.append(f"{k} {i} {sum}")
        calls.append(f"    for i in 0..3u64 {{ match try {called[-1]}(i) {{ Ok(n) => Out.println(\"{k} {{i}} {{n}}\"), Err(Odd(n)) => Out.println(\"{k} {{i}} ended by {{n}}\") }} }}")
    parts += [f'\ntest "{k}"\n{{\n    provide Alloc = Heap {{}}\n    for i in 0..3u64 {{ match try {called[k]}(i) {{ Ok(_) => {{}}, Err(_) => {{}} }} }}\n}}\n' for k in range(FUNCTIONS)]
    parts.append("\nfn main() needs Alloc, Out, Io {\n    provide Alloc = Heap {}\n" + "\n".join(calls) + "\n}\n")
    return "".join(parts), "\n".join(expected) + "\n"


def judge(seed):
    text, expected = program(seed)
    path = KEEP / f"{seed}.dream"
    path.write_text(apart(text, seed) + ODD)
    for mode in MODES:
        if mode == "--interp" and "threads(|" in text:
            continue
        job = [DREAM, "run", "--no-cache", *([] if mode == "--debug" else [mode]), str(path)]
        try:
            done = subprocess.run(job, capture_output=True, text=True, timeout=120)
        except subprocess.TimeoutExpired:
            return seed, f"failed: takes too long with {mode}", ""
        if done.returncode and "error E" in done.stderr:
            return seed, f"failed: refused, {done.stderr.split('error ')[1][:5]}", done.stderr[:900]
        if done.returncode or done.stdout != expected:
            wrong = [f"{a!r} instead of {b!r}" for a, b in zip(done.stdout.splitlines(), expected.splitlines()) if a != b]
            return seed, f"failed: {'ends with ' + str(done.returncode) if done.returncode else 'something else'} with {mode}", "\n".join(wrong[:3]) + done.stderr[-300:]
    ran = subprocess.run([DREAM, "test", "--no-cache", str(path)], capture_output=True, text=True, timeout=120)
    if ran.returncode:
        left = leaves.left(ran.stdout + ran.stderr)
        lines, lines_of = {d["location"]["line"] for d in leaves.said_of(path) if d["code"] == "W0526"}, leaves.reached(text)
        silent = [f"test {t}: {left[t][0]}" for t in left if not lines & lines_of(t)]
        if silent or not left:
            return seed, "failed: memory stays in a heap and nothing says so" if left else "failed: a test ends", "\n".join(silent[:3]) or (ran.stdout + ran.stderr)[-900:]
        path.unlink()
        return seed, "right, and memory stays as `check --leaks` says", ""
    path.unlink()
    return seed, "right", ""


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: refilled.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    KEEP.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        results = list(pool.map(judge, range(first, first + count)))
    for said, n in collections.Counter(x[1] for x in results).most_common():
        print(f"{n} times {said}")
    bad = [x for x in results if x[1].startswith("failed")]
    for seed, said, more in bad[:10]:
        print(f"{KEEP / f'{seed}.dream'}: {said}\n{more}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
