import collections
import concurrent.futures
import os
import pathlib
import random
import subprocess
import sys
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM", str(ROOT / "target/debug/dream"))
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP", ROOT / "target/closures"))
MOST_CALLS = 3000

HEAD = """struct Q { y: i64 }
struct P { x: i64, q: Q, z: u8 }

fn apply(mut f: fn(i64) -> i64, x: i64) -> i64 { f(x) }

@noinline
fn twice(mut f: fn(i64) -> i64, x: i64, y: i64) {
    let _ = f(x)
    let _ = f(y)
}

fn deep(n: i64, mut f: fn(i64) -> i64, x: i64) -> i64 {
    if n == 0 { x } else { deep(n - 1, mut f, x +% f(x)) }
}

fn main()
    needs Out, Alloc
{
"""
DECLARED = {
    "a": "var a = [1, 2, 3]",
    "v": "var v: Vec<i64> = []",
    "p": "var p = P { x: 7, q: Q { y: 8 }, z: 9 }",
    "t": 'var t = "".to_string()',
}
READS = {
    "a": ["a[0]", "a[1]", "a[2]"],
    "v": ["(v.len as i64)", "v.iter().sum()"],
    "p": ["p.x", "p.q.y", "(p.z as i64)"],
    "t": ["(t.len as i64)"],
}
WRITES = {
    "a": ["a[0]", "a[1]", "a[2]"],
    "v": ["push", "pop"],
    "p": ["p.x", "p.q.y", "p.z"],
    "t": ["text"],
}
HOLDS = {"==": lambda a, b: a == b, "!=": lambda a, b: a != b, "<=": lambda a, b: a <= b, ">=": lambda a, b: a >= b, ">": lambda a, b: a > b}


def wrapped(x):
    x %= 1 << 64
    return x - (1 << 64) if x >> 63 else x


def remainder(x, m):
    return abs(x) % m * (1 if x >= 0 else -1)


class Stopped(Exception):
    pass


class TooLong(Exception):
    pass


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.numbers = [f"n{i}" for i in range(self.r.randint(1, 3))]
        self.all = set(self.numbers) | {x for x in DECLARED if self.r.random() < 0.55}
        self.readable, self.writable, self.was_read = set(self.all), set(), set()
        self.names = 0
        self.callable = []
        self.program = []
        self.build()

    def pick(self, *xs):
        return self.r.choice(xs)

    def reads(self, names):
        out = list(names)
        for x in sorted(self.readable):
            out += READS.get(x, [x])
        self.was_read |= self.readable
        return out or ["0"]

    def value(self, names, depth=0):
        k = self.r.random()
        if depth > 2 or k < 0.3:
            return ("number", self.r.randint(-9, 9))
        if k < 0.65:
            return ("read", self.pick(*self.reads(names)))
        if self.callable and k < 0.75:
            return ("call", self.pick(*self.callable), self.value(names, depth + 1))
        if k < 0.95:
            return ("both", self.pick("+", "-", "*"), self.value(names, depth + 1), self.value(names, depth + 1))
        return ("if", self.value(names, depth + 1), self.value(names, depth + 1), self.value(names, depth + 1))

    def quiet(self, names, depth=0):
        callable, self.callable = self.callable, []
        out = self.value(names, depth)
        self.callable = callable
        return out

    def claim(self, names):
        kept = ("read", self.pick(*names)) if names and self.r.random() < 0.6 else self.quiet(names, 2)
        return (self.pick("==", "<=", ">=", "!=", ">"), ("read", self.pick(*self.reads(names))), kept)

    def steps(self, names, closures, depth, inside, count):
        return [self.step(names, closures, depth, inside) for _ in range(count)]

    def step(self, names, closures, depth, inside):
        k = self.r.random()
        if closures and k < 0.42:
            how = self.pick("call", "call", "call", "apply", "twice", "each", "deep")
            value = self.value if how == "call" else self.quiet
            return ("run", self.pick(*closures), how, value(names), value(names))
        if k < 0.5:
            return ("print", self.value(names))
        if k < 0.53:
            return ("assert", self.claim(names))
        if k < 0.6 and depth < 2:
            claim = self.claim(names)
            return ("given", claim, [*self.steps(list(names), closures, depth + 1, inside, 2), ("assert", claim)])
        if k < 0.67:
            value = self.value(names)
            self.names += 1
            names.append(f"k{self.names}")
            return ("let", names[-1], value)
        if inside and k < 0.92 and self.writable:
            x = self.pick(*sorted(self.writable))
            return ("change", self.pick(*WRITES.get(x, [x])), self.r.random() < 0.5, self.value(names))
        if depth < 2 and k < 0.96:
            return ("if", self.value(names), self.steps(list(names), closures, depth + 1, inside, 2), self.steps(list(names), closures, depth + 1, inside, 1))
        if depth < 2:
            return ("for", self.r.randint(1, 3), self.steps(list(names), closures, depth + 1, inside, 2))
        return ("print", self.value(names))

    def build(self):
        names, roots, owned, shared = [], [], {}, {}
        for i in range(self.r.randint(1, 4)):
            name = f"f{i}"
            inner = [c for c in roots if self.r.random() < 0.6]
            taken = set().union(*(owned[c] for c in roots))
            below = set().union(*(owned[c] for c in inner))
            lent = set().union(*(shared[c] for c in roots))
            self.writable = {x for x in sorted(self.all - taken - lent) if self.r.random() < 0.6}
            self.readable = self.writable | below | self.all - taken
            self.was_read = set()
            own = ["x"]
            self.callable = inner
            body = self.steps(own, inner, 1, True, self.r.randint(1, 4))
            closure = (name, body, self.value(own))
            owned[name] = self.writable | below
            shared[name] = (self.was_read - owned[name]).union(*(shared[c] for c in inner))
            self.readable, self.writable, self.callable = set(self.all), set(), roots
            if roots:
                self.program += self.steps(names, roots, 0, False, self.r.randint(0, 2))
            self.program.append(("closure", closure))
            roots = [c for c in roots if c not in inner] + [name]
            self.callable = roots
        self.program += self.steps(names, roots, 0, False, self.r.randint(3, 9))
        self.program += [("print", ("read", x)) for x in self.reads([])]

    def text(self):
        out = [f"    var {x} = {i + 1}\n" for i, x in enumerate(self.numbers)]
        out += [f"    {line}\n" for x, line in DECLARED.items() if x in self.all]
        return HEAD + "".join(out) + shown(self.program, "    ") + "}\n"


def spelled(e):
    match e:
        case ("number", n):
            return str(n) if n >= 0 else f"({n})"
        case ("read", x):
            return x
        case ("call", f, a):
            return f"{f}({spelled(a)})"
        case ("both", op, a, b):
            return f"({spelled(a)} {op}% {spelled(b)})"
        case ("if", c, a, b):
            return f"(if {spelled(c)} > 0 {{ {spelled(a)} }} else {{ {spelled(b)} }})"


def change(x, adds, value):
    v = spelled(value)
    match x:
        case "push":
            return f"if v.len < 40 {{ v.push({v} % 1000) }}"
        case "pop":
            return "let _ = v.pop()"
        case "text":
            return f'if t.len < 60 {{ t.push_str("{{{v} % 100}}") }}'
        case "p.z":
            return f"p.z = {v} as u8"
        case _:
            return f"{x} = {x} +% {v}" if adds else f"{x} = {v}"


def shown(steps, at):
    out = ""
    more = at + "    "
    for step in steps:
        match step:
            case ("closure", (name, body, result)):
                out += f"{at}var {name} = |x: i64| {{\n{shown(body, more)}{more}{spelled(result)}\n{at}}}\n"
            case ("run", f, "call", a, _):
                out += f'{at}Out.println("{{{f}({spelled(a)})}}")\n'
            case ("run", f, "apply", a, _):
                out += f'{at}Out.println("{{apply(mut {f}, {spelled(a)})}}")\n'
            case ("run", f, "deep", a, _):
                out += f'{at}Out.println("{{deep(3, mut {f}, {spelled(a)})}}")\n'
            case ("run", f, "twice", a, b):
                out += f"{at}twice(mut {f}, {spelled(a)}, {spelled(b)})\n"
            case ("run", f, "each", a, b):
                out += f"{at}[{spelled(a)}, {spelled(b)}].iter().each(|y| {{ let _ = {f}(y) }})\n"
            case ("print", e):
                out += f'{at}Out.println("{{{spelled(e)}}}")\n'
            case ("assert", (op, a, b)):
                out += f"{at}assert {spelled(a)} {op} {spelled(b)}\n"
            case ("given", (op, a, b), body):
                out += f"{at}if {spelled(a)} {op} {spelled(b)} {{\n{shown(body, more)}{at}}}\n"
            case ("let", name, e):
                out += f"{at}let {name} = {spelled(e)}\n"
            case ("change", x, adds, value):
                out += f"{at}{change(x, adds, value)}\n"
            case ("if", c, a, b):
                out += f"{at}if {spelled(c)} > 0 {{\n{shown(a, more)}{at}}} else {{\n{shown(b, more)}{at}}}\n"
            case ("for", n, body):
                out += f"{at}for _ in 0..{n} {{\n{shown(body, more)}{at}}}\n"
    return out


class Model:
    def __init__(self, numbers):
        self.at = {"a[0]": 1, "a[1]": 2, "a[2]": 3, "p.x": 7, "p.q.y": 8, "p.z": 9}
        self.at |= {x: i + 1 for i, x in enumerate(numbers)}
        self.v, self.t = [], ""
        self.closures, self.out, self.calls = {}, [], 0

    def read(self, x, names):
        match x:
            case "0":
                return 0
            case "(v.len as i64)":
                return len(self.v)
            case "v.iter().sum()":
                return sum(self.v)
            case "(p.z as i64)":
                return self.at["p.z"]
            case "(t.len as i64)":
                return len(self.t)
            case _:
                return names[x] if x in names else self.at[x]

    def value(self, e, names):
        match e:
            case ("number", n):
                return n
            case ("read", x):
                return self.read(x, names)
            case ("call", f, a):
                return self.call(f, self.value(a, names))
            case ("both", op, a, b):
                a, b = self.value(a, names), self.value(b, names)
                return wrapped(a + b if op == "+" else a - b if op == "-" else a * b)
            case ("if", c, a, b):
                return self.value(a if self.value(c, names) > 0 else b, names)

    def holds(self, claim, names):
        op, a, b = claim
        return HOLDS[op](self.value(a, names), self.value(b, names))

    def call(self, f, x):
        self.calls += 1
        if self.calls > MOST_CALLS:
            raise TooLong
        body, result = self.closures[f]
        names = {"x": x}
        self.steps(body, names)
        return self.value(result, names)

    def run(self, f, how, a, b, names):
        x = self.value(a, names)
        if how in ("call", "apply"):
            self.out.append(self.call(f, x))
        elif how == "deep":
            for _ in range(3):
                x = wrapped(x + self.call(f, x))
            self.out.append(x)
        else:
            y = self.value(b, names)
            self.call(f, x)
            self.call(f, y)

    def change(self, x, adds, value, names):
        if x == "pop":
            del self.v[-1:]
        elif x == "push":
            if len(self.v) < 40:
                self.v.append(remainder(self.value(value, names), 1000))
        elif x == "text":
            if len(self.t) < 60:
                self.t += str(remainder(self.value(value, names), 100))
        elif x == "p.z":
            self.at[x] = self.value(value, names) % 256
        else:
            self.at[x] = wrapped((self.at[x] if adds else 0) + self.value(value, names))

    def steps(self, steps, names):
        for step in steps:
            match step:
                case ("closure", (name, body, result)):
                    self.closures[name] = (body, result)
                case ("run", f, how, a, b):
                    self.run(f, how, a, b, names)
                case ("print", e):
                    self.out.append(self.value(e, names))
                case ("assert", claim):
                    if not self.holds(claim, names):
                        raise Stopped
                case ("given", claim, body):
                    if self.holds(claim, names):
                        self.steps(body, dict(names))
                case ("let", name, e):
                    names[name] = self.value(e, names)
                case ("change", x, adds, value):
                    self.change(x, adds, value, names)
                case ("if", c, a, b):
                    self.steps(a if self.value(c, names) > 0 else b, dict(names))
                case ("for", n, body):
                    for _ in range(n):
                        self.steps(body, dict(names))


def judge(seed):
    gen = Gen(seed)
    model = Model(gen.numbers)
    stopped = 0
    try:
        model.steps(gen.program, {})
    except Stopped:
        stopped = 101
    except TooLong:
        return seed, "too long", ""
    path = KEEP / f"{seed}.dream"
    path.write_text(gen.text())
    want = "".join(f"{x}\n" for x in model.out)
    for mode in ["--debug", "--release", "--interp"]:
        try:
            ran = subprocess.run([DREAM, "run", mode, "--no-cache", str(path)], capture_output=True, text=True, timeout=120)
        except subprocess.TimeoutExpired:
            return seed, f"failed: {mode} takes too long", ""
        if (ran.returncode, ran.stdout) != (stopped, want):
            return seed, "failed: rejected" if "error E" in ran.stderr else f"failed: {mode} differs", ran.stderr[:500]
    path.unlink()
    return seed, "agreed, an assert stops it" if stopped else "agreed", ""


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: closures.py FIRST_SEED COUNT [JOBS]")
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
