import collections
import concurrent.futures
import copy
import os
import pathlib
import random
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-refilled-"))
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug --release --small --interp").split()
FUNCTIONS = 24
WORD = (1 << 64) - 1

PRELUDE = """use std.alloc.Heap

struct Two {
    a: String
    b: Vec<u64>
    n: u64
}

fn text(n: u64) -> String needs Alloc { "text {n} in a block" }
fn list(n: u64) -> Vec<u64> needs Alloc { [n; (n % 5 + 1) as usize] }
fn two(n: u64) -> Two needs Alloc { Two { a: text(n), b: list(n +% 1), n } }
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
fn grow_trio(mut t: [u64; 3], n: u64) { t[(n % 3) as usize] +%= n }
fn grow_word(mut t: u64, n: u64) { t = t *% 3 +% n }

fn eat_text(move s: String) -> u64 { of_text(s) }
fn eat_list(move s: Vec<u64>) -> u64 { of_list(s) }
fn eat_two(move s: Two) -> u64 { of_two(s) }
fn once_with(f: once fn(u64) -> u64, n: u64) -> u64 { f(n) }
fn twice_with(f: fn(u64) -> u64, n: u64) -> u64 { f(n) *% 3 +% f(n +% 1) }
"""


class Missing(Exception):
    pass


GONE = object()
KINDS = ["text", "text", "list", "list", "two", "two", "trio", "word"]
OWNED = {"text", "list", "two"}


def made(kind, n):
    match kind:
        case "text":
            return f"text {n} in a block"
        case "list":
            return [n] * (n % 5 + 1)
        case "two":
            return {"a": made("text", n), "b": made("list", n + 1 & WORD), "n": n}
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
        case "trio":
            return [y + n & WORD if i == n % 3 else y for i, y in enumerate(x)]
    return x * 3 + n & WORD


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
    def __init__(self, name, body, takes, own, word, once):
        self.name, self.body, self.takes, self.own, self.word, self.once = name, body, takes, own, word, once


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.names = 0

    def fresh(self, start):
        self.names += 1
        return f"{start}{self.names}"

    def number(self, names):
        r = self.r
        return r.choice([("just", r.randrange(100)), ("plus", r.choice(names), r.randrange(100)), ("plus", r.choice(names), r.randrange(100))])

    def place(self, vars):
        name, kind = self.r.choice(vars)
        return Place(name, kind, self.r.choice("abn") if kind == "two" and self.r.random() < 0.5 else None)

    def step(self, vars, numbers, deep):
        r, p = self.r, self.place(vars)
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
            return ("take", p, w, how, before, self.number(numbers), r.random() < 0.3)
        if k < 10:
            return ("if", self.number(numbers), [self.step(vars, numbers, 0)], [self.step(vars, numbers, 0)])
        return ("block", self.closure(vars, numbers, deep - 1))

    def look(self, vars, numbers):
        reads = [("read", self.place(vars)) for _ in range(3)]
        return ("if", self.number(numbers), reads[:1], reads[1:]) if self.r.random() < 0.25 else reads[0]

    def closure(self, vars, numbers, deep):
        r = self.r
        mine = r.sample(vars, r.randrange(1, min(len(vars), 3) + 1))
        n = self.fresh("n")
        takes = r.random() < 0.35
        steps = [self.look(mine, [n]) if takes else self.step(mine, [n], deep) for _ in range(r.randrange(1, 4))]
        once = None
        owned = [v for v in mine if v[1] in OWNED]
        if owned and r.random() < 0.15:
            once = r.choice(owned)
            steps.append(("lose", Place(*once), self.number([n]) if r.random() < 0.4 and not takes else None))
        c = Closure(self.fresh("f"), (n, steps), takes, mine, r.choice(["let", "let", "var"]), once)
        uses = []
        for _ in range(1 if once else r.randrange(1, 4)):
            if takes:
                uses += [("outside", mine, self.outside(mine, numbers)) for _ in range(r.randrange(0, 3))]
            how = r.choice(["call", "call", "call", "twice"] if not once else ["call", "handed"])
            uses.append(("call", how, self.number(numbers)))
        if takes and r.random() < 0.3:
            uses.append(("outside", mine, self.outside(mine, numbers)))
        return c, uses

    def outside(self, vars, numbers):
        name, kind = self.r.choice(vars)
        p = Place(name, kind)
        return (self.r.choice(["fill", "fill", "read", "grow"]), p, self.number(numbers))

    def function(self, k):
        r = self.r
        vars = [(self.fresh("v"), r.choice(KINDS)) for _ in range(r.randrange(1, 4))]
        starts = [r.randrange(100) for _ in vars]
        steps = []
        for _ in range(r.randrange(1, 4)):
            steps.append(("block", self.closure(vars, ["k"], 1)) if r.random() < 0.85 else self.step(vars, ["k"], 0))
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
            case ("take", p, w, how, before, n, late):
                self.say(f"let {w} = move {p}")
                self.steps(before, sum, gone)
                used = {"eat": f"eat_{p.kind}(move {w})", "read": f"of_{p.kind}({w})", "drop": "1"}[how]
                lines = [f"{sum} = {sum} *% 7 +% {used}", f"{p} = {p.kind}({spelled(n)})"]
                for line in lines[::-1] if late else lines:
                    self.say(line)
            case ("lose", p, n):
                if n:
                    self.say(f"let lost = move {p}")
                    self.say(f"{sum} = {sum} *% 7 +% of_{p.kind}(lost)")
                    self.say(f"if {spelled(n)} % 2 == 0 {{ {p} = {p.kind}({spelled(n)}) }}")
                else:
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
            case ("block", (c, uses)):
                n, body = c.body
                self.say("{")
                self.at += 1
                self.say(f"{c.word} {c.name} = {'move ' if c.takes else ''}|{n}: u64| {{")
                self.at += 1
                inner = f"s{n[1:]}"
                self.say(f"var {inner} = {n}")
                self.steps(body, inner, set())
                self.say(inner)
                self.at -= 1
                self.say("}")
                gone = {name for name, kind in c.own if c.takes and kind in OWNED}
                kinds = dict(c.own)
                for u in uses:
                    if u[0] == "outside":
                        what, p, m = u[2]
                        if p.name in gone and what != "fill":
                            self.refill(gone, p.name, kinds[p.name])
                        gone.discard(p.name)
                        self.step(("read", p) if what == "read" else (what, p, m), sum, gone)
                    else:
                        given = spelled(u[2])
                        call = {"call": f"{c.name}({given})", "handed": f"once_with({c.name}, {given})", "twice": f"twice_with({c.name}, {given})"}[u[1]]
                        self.say(f"{sum} = {sum} *% 11 +% {call}")
                self.at -= 1
                self.say("}")
                if not c.takes:
                    gone = {c.once[0]} if c.once else set()
                for name in sorted(gone):
                    self.refill(gone, name, kinds[name])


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
            case ("take", p, w, how, before, n, late):
                x = p.load(env)
                sum = self.steps(before, sum, env, numbers)
                used = 1 if how == "drop" else digest(p.kind, x)
                p.store(env, made(p.kind, self.number(n, numbers)))
                return sum * 7 + used & WORD
            case ("lose", p, n):
                sum = sum * 7 + digest(p.kind, p.load(env)) & WORD
                p.store(env, GONE)
            case ("if", n, yes, no):
                return self.steps(yes if self.number(n, numbers) % 3 == 0 else no, sum, env, numbers)
            case ("block", (c, uses)):
                n, body = c.body
                own = {name: [copy.deepcopy(env[name][0])] for name, _ in c.own} if c.takes else env

                def call(m):
                    return self.steps(body, m, {**env, **own}, {**numbers, n: m})

                gone = {name for name, kind in c.own if c.takes and kind in OWNED}
                kinds = dict(c.own)
                for u in uses:
                    if u[0] == "outside":
                        what, p, m = u[2]
                        if p.name in gone:
                            env[p.name][0] = made(kinds[p.name], 1)
                            gone.discard(p.name)
                        sum = self.step(("read", p) if what == "read" else (what, p, m), sum, env, numbers)
                    else:
                        m = self.number(u[2], numbers)
                        sum = sum * 11 + ((call(m) * 3 + call(m + 1 & WORD)) if u[1] == "twice" else call(m)) & WORD
                if not c.takes:
                    gone = {c.once[0]} if c.once else set()
                for name in gone:
                    env[name][0] = made(kinds[name], 1)
        return sum


def program(seed):
    g = Gen(seed)
    parts, expected = [PRELUDE], []
    calls = []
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
        parts.append(f"\nfn made{k}(k: u64) -> u64 needs Alloc {{\n" + "\n".join(t.lines) + "\n}\n")
        for i in range(3):
            env = {name: [made(kind, at)] for (name, kind), at in zip(vars, starts)}
            m = Model()
            sum = m.steps(steps, i, env, {"k": i})
            for name, kind in vars:
                sum = sum * 5 + digest(kind, env[name][0]) & WORD
            expected.append(f"{k} {i} {sum}")
        calls.append(f"    for i in 0..3u64 {{ Out.println(\"{k} {{i}} {{made{k}(i)}}\") }}")
    parts.append("\nfn main() needs Alloc, Out {\n    provide Alloc = Heap {}\n" + "\n".join(calls) + "\n}\n")
    return "".join(parts), "\n".join(expected) + "\n"


def judge(seed):
    text, expected = program(seed)
    path = KEEP / f"{seed}.dream"
    path.write_text(text)
    for mode in MODES:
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
