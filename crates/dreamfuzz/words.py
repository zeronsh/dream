import concurrent.futures
import operator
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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-words-"))
KEEP.mkdir(parents=True, exist_ok=True)
FUNCTIONS = 8
CLAIMS = 4
STEPS = 3000
LAST = {"u8": 255, "u16": 65535, "u32": 2**32 - 1, "u64": 2**64 - 1}
NUMBERS = [0, 1, 1, 2, 3, 5, 7, 8, 10, 16, 100]
ASKED = [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 16, 100, 101]
SAYS = {"<=": operator.le, ">=": operator.ge, "<": operator.lt, ">": operator.gt, "==": operator.eq, "!=": operator.ne}
ELSE = {"!=": "==", "==": "!=", "<": ">=", ">=": "<", ">": "<=", "<=": ">"}
DOES = {"+": operator.add, "-": operator.sub, "/": operator.floordiv, "%": operator.mod, ">>": operator.rshift}
DOES |= {"^": operator.xor, "&": operator.and_, "|": operator.or_}


class NoValue(Exception):
    pass


class Function:
    def __init__(self, r, name, ty, before):
        self.r, self.name, self.ty, self.before = r, name, ty, before
        self.start = r.choice(["n", "n", str(r.choice(NUMBERS))])
        self.requires = self.test("n") if r.random() < 0.15 else None
        self.invariant = r.choice(["x <= n", "x >= n"]) if self.start == "n" and r.random() < 0.3 else None
        self.goes_on, step, self.decreases = self.loop_that_ends() if r.random() < 0.75 else self.any_loop()
        aside = self.test()
        self.body = [("set", step)]
        if r.random() < 0.4:
            kind = r.choice(["return", "break", "if"])
            self.body.insert(r.randint(0, 1), (kind, aside, self.step() if kind == "if" else r.choice(["x", "n", str(r.choice(NUMBERS))])))
        if before and r.random() < 0.2:
            self.body.insert(r.randint(0, 1), ("call", r.choice(before)))
        self.again = r.random() < 0.08
        a, says, b = self.goes_on.split()
        behind = f"{a} {ELSE[says]} {b}".replace("x", "result")
        others = [aside.replace("x", "result"), f"result {r.choice(list(SAYS))} {r.choice(NUMBERS)}", f"result {r.choice(list(SAYS))} n", self.test("n")]
        parts = [behind if r.random() < 0.6 else r.choice(others) for _ in range(r.choice([1, 1, 2]))]
        self.ensures = r.choice([" && ", " || "]).join(parts)

    def loop_that_ends(self):
        r, k = self.r, self.r.choice([3, 5, 8, 10, 16, 100])
        goes_on, step, decreases = r.choice([
            ("x != 0", r.choice(["x / 2", "x >> 1", "x - 1", "x / 3", "x & 0"]), "x"),
            (f"x < {k}", r.choice(["x + 1", "x + 2", "x + 7", "x | 1", "x +% 1"]), f"{k} - x"),
            (f"x > {k}", r.choice(["x - 1", "x / 2", "x -% 1", "x - 3"]), "x"),
            (f"x >= {k}", r.choice(["x % 3", "x - 1", "x >> 2"]), "x"),
        ])
        chance = r.random()
        return self.test() if chance < 0.1 else goes_on, self.step() if 0.1 < chance < 0.2 else step, None if 0.2 < chance < 0.35 else decreases

    def any_loop(self):
        return self.test(), self.step(), self.r.choice([None, "x", "n", f"{LAST[self.ty]} - x"])

    def test(self, of=None):
        return f"{of or self.r.choice('xxn')} {self.r.choice(list(SAYS))} {self.r.choice(NUMBERS)}"

    def step(self):
        does = self.r.choice(["+", "+%", "-", "-%", "/", "%", ">>", "^", "&", "|", None])
        k = self.r.randint(0, 3) if does == ">>" else self.r.choice(NUMBERS)
        return f"x {does} {max(k, 1) if does in ('/', '%') else k}" if does else self.r.choice("xn")

    def text(self):
        lines = [f"fn {self.name}(n: {self.ty}) -> {self.ty}"]
        lines += [f"    requires {self.requires}"] if self.requires else []
        lines += [f"    ensures {self.ensures}", "{", f"    var x: {self.ty} = {self.start}", f"    while {self.goes_on}"]
        lines += [f"        invariant {self.invariant}"] if self.invariant else []
        lines += [f"        decreases {self.decreases}"] if self.decreases else []
        lines.append("    {")
        for kind, *of in self.body:
            if kind == "set":
                lines.append(f"        x = {of[0]}")
            elif kind == "call":
                lines.append(f"        x = {of[0].name}(x)")
            else:
                does = {"return": f"return {of[1]}", "break": "break", "if": f"x = {of[1]}"}[kind]
                lines.append(f"        if {of[0]} {{ {does} }}")
        return "\n".join(lines + ["    }", f"    {self.name}(x)" if self.again else "    x", "}"])

    def number(self, text, x, n):
        parts = text.split()
        of = [{"x": x, "n": n}.get(p) if p in "xn" else int(p) for p in parts[::2]]
        if len(of) == 1:
            return of[0]
        does, last = parts[1], LAST[self.ty]
        v = DOES[does.rstrip("%") or "%"](*of)
        if does in ("+%", "-%"):
            return v & last
        if not 0 <= v <= last:
            raise NoValue
        return v

    def holds(self, text, x, n):
        a, says, b = text.split()
        named = {"x": x, "result": x, "n": n}
        return SAYS[says](named[a], named[b] if b in named else int(b))

    def result(self, x, n):
        way = any if "||" in self.ensures else all
        if not way(self.holds(part, x, n) for part in re.split(r" && | \|\| ", self.ensures)):
            raise NoValue
        return x

    def run(self, n, fuel):
        if self.requires and not self.holds(self.requires, 0, n):
            raise NoValue
        x = self.number(self.start, 0, n)
        while self.holds(self.goes_on, x, n):
            fuel[0] -= 1
            if fuel[0] < 0:
                raise NoValue
            for kind, *of in self.body:
                if kind == "set":
                    x = self.number(of[0], x, n)
                elif kind == "call":
                    x = of[0].run(x, fuel)
                elif self.holds(of[0], x, n):
                    if kind == "return":
                        return self.result(self.number(of[1], x, n), n)
                    if kind == "break":
                        return self.result(self.last(x, fuel), n)
                    x = self.number(of[1], x, n)
        return self.result(self.last(x, fuel), n)

    def last(self, x, fuel):
        fuel[0] -= 20
        if fuel[0] < 0:
            raise NoValue
        return self.run(x, fuel) if self.again else x


def program(seed):
    r = random.Random(seed)
    ty, functions, claims = r.choice(list(LAST)), [], {}
    for i in range(FUNCTIONS):
        functions.append(Function(r, f"f{i}", ty, list(functions)))
    lines = [f.text() for f in functions]
    for f in functions:
        for _ in range(CLAIMS):
            n = r.choice(ASKED + [LAST[ty]])
            try:
                v = f.run(n, [STEPS])
            except NoValue:
                v = None
            says, k = r.choice(list(SAYS)), v if v is not None and r.random() < 0.6 else r.randint(0, 12)
            said = f"{f.name}({n}) == 1 && {f.name}({n}) == 2" if v is None else f"{f.name}({n}) {says} {k}"
            lines.append(f"ghost fn claim{len(claims)}()\n    ensures {said}\n{{}}")
            claims[len(claims)] = v is not None and SAYS[says](v, k)
            lines.append(f"ghost fn claim{len(claims)}(n: {ty})\n    requires n == {n}\n    ensures {f.name}(n) == 3 && {f.name}(n) == 4\n{{}}")
            claims[len(claims)] = False
    return "\n".join(lines + ["fn main() {}", ""]), claims


def batch(seed):
    text, claims = program(seed)
    path = KEEP / f"words{seed}.dream"
    path.write_text(text)
    done = subprocess.run([DREAM, "check", "--release", "--no-cache", "--json", str(path)], capture_output=True, text=True, timeout=300)
    said = done.stdout + done.stderr
    if '"severity":"error"' not in said or "panicked" in said:
        return len(claims), 0, 0, [f"BROKEN {path}: {said[:400]}"]
    within, name = [], None
    for line in text.split("\n"):
        head = re.match(r"(?:ghost )?fn (?:claim)?(\w+)", line)
        name = head[1] if head else name
        within.append(name)
    left = {within[int(n) - 1] for n in re.findall(r'"line":(\d+)', said)}
    false = [f"FALSE {path}: claim{c}" for c, true in claims.items() if str(c) not in left and not true]
    if not false:
        path.unlink()
    return len(claims), sum(str(c) not in left for c in claims), sum(claims.values()), false


def main():
    count, first, jobs = (int(x) for x in (sys.argv[1:4] + ["40", "1", "4"][len(sys.argv) - 1:]))
    start = time.time()
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        found = list(pool.map(batch, range(first, first + count)))
    told = [t for f in found for t in f[3]]
    print("\n".join(told[:40]))
    claims, proven, true = (sum(f[i] for f in found) for i in range(3))
    print(f"{claims} claims, {true} true, {proven} proven, {len(told)} wrong, {time.time() - start:.0f} s, kept in {KEEP}")
    sys.exit(bool(told))


main()
