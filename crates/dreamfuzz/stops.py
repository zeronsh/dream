import concurrent.futures
import os
import pathlib
import random
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-stops-"))
BUILDS = {
    "debug": ([], []),
    "release": (["-O"], []),
    "small": (["-O", "--small"], []),
    "arm-debug": (["--target=aarch64-linux"], ["qemu-aarch64"]),
    "arm": (["-O", "--target=aarch64-linux"], ["qemu-aarch64"]),
    "arm-small": (["-O", "--small", "--target=aarch64-linux"], ["qemu-aarch64"]),
    "riscv-debug": (["--target=riscv64-linux"], ["qemu-riscv64"]),
    "riscv": (["-O", "--target=riscv64-linux"], ["qemu-riscv64"]),
    "riscv-small": (["-O", "--small", "--target=riscv64-linux"], ["qemu-riscv64"]),
}
USED = os.environ.get("STOPS_BUILDS", "debug,release,small").split(",")
KINDS = {"u8": (8, 0), "u16": (16, 0), "u32": (32, 0), "u64": (64, 0), "i8": (8, 1), "i16": (16, 1), "i32": (32, 1), "i64": (64, 1), "usize": (64, 0)}
OVER, BOUNDS, ZERO, SHIFT = "integer overflow", "index out of bounds", "division by zero", "shift amount out of range"
LENGTH = 24
CASES = 12


def told(build, report):
    return report if build.endswith("debug") else report.split(" at ")[0]


class Stop(Exception):
    pass


class Leave(Exception):
    pass


def fits(kind, v):
    bits, signed = KINDS[kind]
    return -(1 << bits - 1) <= v < 1 << bits - 1 if signed else 0 <= v < 1 << bits


def wrap(kind, v):
    bits, signed = KINDS[kind]
    v &= (1 << bits) - 1
    return v - (1 << bits) if signed and v >> bits - 1 else v


class Text:
    def __init__(self):
        self.parts, self.line, self.column = [], 1, 1

    def put(self, s):
        self.parts.append(s)
        lines = s.count("\n")
        self.line += lines
        self.column = len(s) - s.rfind("\n") if lines else self.column + len(s)

    def here(self):
        return self.line, self.column


class Node:
    def __init__(self, what, kind, *parts):
        self.what, self.kind, self.parts, self.at = what, kind, parts, None


def show(t, e):
    w, p = e.what, e.parts
    if w == "number":
        t.put(f"{p[0]}{e.kind}" if p[0] >= 0 else f"({p[0]}{e.kind})")
    elif w == "name":
        t.put(p[0])
    elif w == "two":
        t.put("(")
        e.at = t.here()
        show(t, p[1])
        t.put(f" {p[0]} ")
        show(t, p[2])
        t.put(")")
    elif w == "minus":
        t.put("(")
        e.at = t.here()
        t.put("-")
        show(t, p[0])
        t.put(")")
    elif w == "as":
        t.put("(")
        show(t, p[0])
        t.put(f" as {e.kind})")
    elif w == "item":
        e.at = t.here()
        t.put(f"{p[0]}[")
        show(t, p[1])
        t.put("]")
    elif w == "call":
        t.put(f"{p[0].name}(")
        for k, a in enumerate(p[1]):
            t.put(", " if k else "")
            show(t, a)
        t.put(")")
    elif w == "if":
        t.put("(if ")
        show(t, p[1])
        t.put(f" {p[0]} ")
        show(t, p[2])
        t.put(" { ")
        show(t, p[3])
        t.put(" } else { ")
        show(t, p[4])
        t.put(" })")


class World:
    def __init__(self):
        self.said, self.steps = [], 0

    def stop(self, why, at):
        raise Stop(f"{why} at main.dream:{at[0]}:{at[1]}")

    def two(self, op, kind, a, b, at):
        bits, _ = KINDS[kind]
        if op in ("/", "%"):
            if b == 0:
                self.stop(ZERO, at)
            q = abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)
            if not fits(kind, q):
                self.stop(OVER, at)
            return q if op == "/" else a - q * b
        if op in ("<<", ">>"):
            if b >= bits:
                self.stop(SHIFT, at)
            return wrap(kind, a << b if op == "<<" else a >> b)
        v = {"+": lambda: a + b, "-": lambda: a - b, "*": lambda: a * b, "&": lambda: a & b, "|": lambda: a | b, "^": lambda: a ^ b}[op[0]]()
        if op[1:] == "%":
            return wrap(kind, v)
        if not fits(kind, v):
            self.stop(OVER, at)
        return v

    def value(self, e, env):
        w, p = e.what, e.parts
        self.steps += 1
        if w == "number":
            return p[0]
        if w == "name":
            return env[p[0]]
        if w == "two":
            a = self.value(p[1], env)
            return self.two(p[0], e.kind, a, self.value(p[2], env), e.at)
        if w == "minus":
            return self.two("-", e.kind, 0, self.value(p[0], env), e.at)
        if w == "as":
            return wrap(e.kind, self.value(p[0], env))
        if w == "item":
            i = self.value(p[1], env)
            if i >= len(env[p[0]]):
                self.stop(BOUNDS, e.at)
            return env[p[0]][i]
        if w == "call":
            return p[0].run(self, [self.value(a, env) for a in p[1]])
        a, b = self.value(p[1], env), self.value(p[2], env)
        yes = {"<": a < b, "==": a == b, ">=": a >= b, "!=": a != b}[p[0]]
        return self.value(p[3] if yes else p[4], env)

    def do(self, body, env):
        for s in body:
            self.steps += 1
            w = s[0]
            if w in ("let", "var"):
                env[s[1]] = self.value(s[3], env)
            elif w == "set":
                _, name, op, e, place = s
                v = self.value(e, env)
                env[name] = self.two(op, e.kind if op not in ("<<", ">>") else s[5], env[name], v, place["at"]) if op else v
            elif w == "put":
                _, name, index, op, e, kind, place = s
                if not op:
                    v = self.value(e, env)
                i = self.value(index, env)
                if op and i >= len(env[name]):
                    self.stop(BOUNDS, place["at"])
                if op:
                    v = self.value(e, env)
                if i >= len(env[name]):
                    self.stop(BOUNDS, place["at"])
                env[name][i] = self.two(op, kind, env[name][i], v, place["at"]) if op else v
            elif w == "say":
                self.said.append(f"{s[1]} {self.value(s[2], env)}")
            elif w == "for":
                _, name, low, high, inner = s
                lo, hi = self.value(low, env), self.value(high, env)
                for i in range(lo, hi):
                    env[name] = i
                    self.do(inner, env)
            elif w == "each":
                _, name, xs, low, high, inner, place = s
                lo, hi = self.value(low, env), self.value(high, env)
                if lo > hi or hi > len(env[xs]):
                    self.stop(BOUNDS, place["at"])
                for v in env[xs][lo:hi]:
                    env[name] = v
                    self.do(inner, env)
            elif w == "if":
                _, op, a, b, inner = s
                a, b = self.value(a, env), self.value(b, env)
                if {"<": a < b, "==": a == b, ">=": a >= b, "!=": a != b}[op]:
                    self.do(inner, env)
            elif w == "panic":
                _, text, e, place = s
                said = f"{text} {self.value(e, env)}" if e else text
                self.stop(said, place["at"])
            elif w == "give":
                raise Leave(self.value(s[1], env))
            if self.steps > 200000:
                raise TimeoutError


def write(t, body, pad):
    for s in body:
        w = s[0]
        t.put("    " * pad)
        if w in ("let", "var"):
            t.put(f"{w} {s[1]}: {s[2]} = ")
            show(t, s[3])
        elif w == "set":
            s[4]["at"] = t.here()
            t.put(f"{s[1]} {s[2]}= ")
            show(t, s[3])
        elif w == "put":
            s[6]["at"] = t.here()
            t.put(f"{s[1]}[")
            show(t, s[2])
            t.put(f"] {s[3]}= ")
            show(t, s[4])
        elif w == "say":
            t.put(f'Out.println("{s[1]} {{')
            show(t, s[2])
            t.put('}")')
        elif w == "for":
            t.put(f"for {s[1]} in ")
            show(t, s[2])
            t.put("..")
            show(t, s[3])
            t.put(" {\n")
            write(t, s[4], pad + 1)
            t.put("    " * pad + "}")
        elif w == "each":
            t.put(f"for {s[1]} in ")
            s[6]["at"] = t.here()
            t.put(f"{s[2]}[")
            show(t, s[3])
            t.put("..")
            show(t, s[4])
            t.put("] {\n")
            write(t, s[5], pad + 1)
            t.put("    " * pad + "}")
        elif w == "if":
            t.put("if ")
            show(t, s[2])
            t.put(f" {s[1]} ")
            show(t, s[3])
            t.put(" {\n")
            write(t, s[4], pad + 1)
            t.put("    " * pad + "}")
        elif w == "panic":
            s[3]["at"] = t.here()
            t.put(f'panic("{s[1]}')
            if s[2]:
                t.put(" {")
                show(t, s[2])
                t.put("}")
            t.put('")')
        elif w == "give":
            show(t, s[1])
        t.put("\n")


class Function:
    def __init__(self, name, params, kind, body, mark):
        self.name, self.params, self.kind, self.body, self.mark = name, params, kind, body, mark

    def write(self, t):
        t.put(f"{self.mark}fn {self.name}({', '.join(f'{n}: {k}' for n, k in self.params)}) -> {self.kind}\n    needs Out\n{{\n")
        write(t, self.body, 1)
        t.put("}\n\n")

    def run(self, world, given):
        try:
            world.do(self.body, dict(zip([n for n, _ in self.params], given)))
        except Leave as left:
            return left.args[0]


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.names = 0
        self.functions = []
        self.kinds = self.r.sample(sorted(KINDS), 2) + ["i64"]

    def fresh(self, prefix):
        self.names += 1
        return f"{prefix}{self.names}"

    def number(self, kind):
        bits, signed = KINDS[kind]
        r = self.r
        low, high = (-(1 << bits - 1), (1 << bits - 1) - 1) if signed else (0, (1 << bits) - 1)
        return Node("number", kind, r.choice([0, 1, 1, 2, 3, 5, 7, 11, 40, high, high - r.randrange(30), high // 2 + r.randrange(20), high // 7, max(low + 1, -3), low + 1 + r.randrange(20)]))

    def leaf(self, kind, scope):
        r = self.r
        own = [n for n, k in scope.items() if k == kind]
        others = [(n, k) for n, k in scope.items() if k in KINDS and k != kind]
        c = r.random()
        if own and c < 0.65:
            return Node("name", kind, r.choice(own))
        if others and c < 0.8:
            n, k = r.choice(others)
            return Node("as", kind, Node("name", k, n))
        return self.number(kind)

    def index(self, scope, tame=None):
        r = self.r
        e = self.leaf("usize", scope)
        if e.what == "number":
            e = Node("number", "usize", r.randrange(LENGTH + 2))
        c = r.random()
        if c < 0.3:
            return e
        if c < 0.6:
            return Node("two", "usize", r.choice(["+", "-", "+%"]), e, Node("number", "usize", r.choice([0, 1, 2, 5, 9])))
        return Node("two", "usize", "%", e, Node("number", "usize", r.choice([LENGTH, LENGTH, LENGTH + 1, 7, 16])))

    def value(self, kind, scope, depth=2):
        r = self.r
        c = r.random()
        if depth == 0 or c < 0.2:
            return self.leaf(kind, scope)
        if c < 0.55:
            return Node("two", kind, r.choice(["+", "+", "-", "-", "*", "+%", "^", "&"]), self.value(kind, scope, depth - 1), self.value(kind, scope, depth - 1))
        if c < 0.62:
            return Node("two", kind, r.choice("/%"), self.value(kind, scope, depth - 1), self.leaf(kind, scope))
        if c < 0.67:
            return Node("two", kind, r.choice(["<<", ">>"]), self.value(kind, scope, depth - 1), Node("as", "u32", self.leaf(kind, scope)) if r.random() < 0.3 else Node("two", "u32", "&", Node("as", "u32", self.leaf(r.choice(self.kinds), scope)), Node("number", "u32", 63)))
        if c < 0.7 and KINDS[kind][1]:
            return Node("minus", kind, self.leaf(kind, scope))
        lists = [(n, k[1:-1]) for n, k in scope.items() if k[0] == "["]
        if c < 0.88 and lists:
            n, k = r.choice(lists)
            item = Node("item", k, n, self.index(scope))
            return item if k == kind else Node("as", kind, item)
        if c < 0.94 and self.functions:
            f = r.choice(self.functions)
            made = Node("call", f.kind, f, [self.value(k, scope, depth - 1) for _, k in f.params])
            return made if f.kind == kind else Node("as", kind, made)
        return Node("if", kind, r.choice(["<", "==", ">=", "!="]), a := self.leaf(kind, scope), self.leaf(a.kind, scope), self.value(kind, scope, depth - 1), self.value(kind, scope, depth - 1))

    def block(self, scope, changed, depth, room):
        r = self.r
        scope = dict(scope)
        out = []
        for _ in range(room):
            c = r.random()
            kind = r.choice(self.kinds)
            if c < 0.25:
                n = self.fresh("v")
                out.append(("let", n, kind, self.value(kind, scope)))
                scope[n] = kind
            elif c < 0.45 and changed:
                n = r.choice(changed)
                k = scope[n]
                if k[0] == "[":
                    k = k[1:-1]
                    op = r.choice(["", "", "+", "-", "*", "^"])
                    out.append(("put", n, self.index(scope), op, self.value(k, scope), k, {}))
                else:
                    op = r.choice(["", "+", "+", "-", "*", "+%", "^", "/"])
                    out.append(("set", n, op, self.value(k, scope), {}))
            elif c < 0.55:
                out.append(("say", self.fresh("s"), self.value(kind, scope, 1)))
            elif c < 0.8 and depth:
                n = self.fresh("i")
                high = r.choice([Node("number", "usize", r.choice([3, 8, 17, LENGTH, LENGTH, LENGTH + 1])), Node("name", "usize", "n")])
                inner = {**scope, n: "usize"}
                out.append(("for", n, Node("number", "usize", r.choice([0, 0, 0, 1])), high, self.block(inner, changed, depth - 1, r.randrange(1, 5))))
            elif c < 0.88 and depth:
                lists = [(x, k[1:-1]) for x, k in scope.items() if k[0] == "["]
                if lists:
                    n = self.fresh("x")
                    xs, k = r.choice(lists)
                    out.append(("each", n, xs, Node("number", "usize", r.choice([0, 0, 2])), r.choice([Node("number", "usize", LENGTH), Node("name", "usize", "n")]), self.block({**scope, n: k}, [c for c in changed if c != xs], depth - 1, r.randrange(1, 4)), {}))
            elif c < 0.96 and depth:
                a = self.leaf(kind, scope)
                out.append(("if", r.choice(["<", "==", ">=", "!="]), a, self.leaf(kind, scope), self.block(scope, changed, depth - 1, r.randrange(1, 3))))
            elif c >= 0.96:
                a = self.leaf(kind, scope)
                out.append(("if", "==", a, self.leaf(kind, scope), [("panic", r.choice(["bad", "worse"]), r.choice([None, self.leaf(kind, scope)]), {})]))
        return out or [("say", self.fresh("s"), self.leaf("i64", scope))]

    def function(self, last):
        r = self.r
        name = "work" if last else self.fresh("f")
        params = [("n", "usize"), ("k", "i64")] if last else [(self.fresh("a"), r.choice(self.kinds)) for _ in range(r.randrange(1, 4))]
        kind = "i64" if last else r.choice(self.kinds)
        scope = dict(params)
        scope.setdefault("n", "usize")
        body = []
        if "n" not in dict(params):
            body.append(("let", "n", "usize", Node("two", "usize", "&", Node("as", "usize", Node("name", params[0][1], params[0][0])), Node("number", "usize", 15))))
        changed = []
        for _ in range(r.randrange(1, 3)):
            n, k = self.fresh("w"), r.choice(self.kinds)
            body.append(("var", n, k, self.leaf(k, scope)))
            scope[n] = k
            changed.append(n)
        for _ in range(r.randrange(1, 4) if last else r.randrange(2)):
            n, k = self.fresh("l"), r.choice(self.kinds)
            body.append(("list", n, k, [self.number(k).parts[0] if r.random() < 0.15 else r.randrange(9) for _ in range(LENGTH)]))
            scope[n] = f"[{k}]"
            changed.append(n)
        body += self.block(scope, changed, 3 if last else 1, r.randrange(2, 7) if last else r.randrange(1, 4))
        body.append(("give", Node("as", kind, Node("name", scope[changed[0]], changed[0]))))
        self.functions.append(Function(name, params, kind, body, r.choice(["", "@noinline\n"])))
        return self.functions[-1]


CALLS = {
    "plain": ("", "    Out.println(\"end {work(n, k)}\")\n", []),
    "closure": ("", "    let f = |x: usize| work(x, k)\n    Out.println(\"end {f(n)}\")\n", []),
    "task": ("", "    Io.scope |mut tasks| {\n        tasks.spawn || { Out.println(\"end {work(n, k)}\") }\n    }\n", ["Io"]),
    "handler": ("service Work {\n    fn work_on(n: usize, k: i64) -> i64\n}\n\nstruct Worker { base: i64 }\n\nimpl Work for Worker {\n    fn work_on(self, n: usize, k: i64) -> i64\n        needs Out\n    {\n        work(n, k + self.base)\n    }\n}\n\n@noinline\nfn ask(n: usize, k: i64) -> i64\n    needs Work\n{\n    Work.work_on(n, k)\n}\n\n", "    provide Work = Worker { base: 0 }\n    Out.println(\"end {ask(n, k)}\")\n", []),
}
INPUTS = [(0, 0), (LENGTH, 1), (LENGTH, 7), (LENGTH - 1, -1), (LENGTH + 1, 3), (5, 40), (9, 1 << 62), (16, -(1 << 63)), (17, 100)]


def program(seed):
    g = Gen(seed)
    for _ in range(g.r.randrange(3)):
        g.function(False)
    work = g.function(True)
    before, call, needs = CALLS[g.r.choice(sorted(CALLS))]
    t = Text()
    for f in g.functions:
        f.write(t)
    t.put(before)
    t.put(f"fn main(args: [str])\n    needs {', '.join(['Alloc', 'Out'] + needs)}\n{{\n    let n = args[1].to_usize() else {{ 0 }}\n    let k = args[2].to_i64() else {{ 0 }}\n    Out.println(\"start\")\n{call}}}\n")
    runs = []
    for n, k in INPUTS:
        world = World()
        try:
            end = work.run(world, [n, k])
            runs.append((n, k, 0, "\n".join(["start"] + world.said + [f"end {end}", ""]), ""))
        except Stop as stop:
            runs.append((n, k, 101, "\n".join(["start"] + world.said + [""]), f"panic: {stop}\n"))
        except TimeoutError:
            pass
    return "".join(t.parts), runs


write_plain, do_plain = write, World.do


def write(t, body, pad):
    for s in body:
        if s[0] == "list":
            t.put("    " * pad + f"var {s[1]}: [{s[2]}; {LENGTH}] = [{', '.join(map(str, s[3]))}]\n")
        else:
            write_plain(t, [s], pad)


def do(self, body, env):
    for s in body:
        if s[0] == "list":
            env[s[1]] = list(s[3])
        else:
            do_plain(self, [s], env)


World.do = do


def judge(seed):
    text, runs = program(seed)
    folder = KEEP / str(seed)
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "main.dream").write_text(text)
    wrong, stops = [], 0
    for build in USED:
        flags, runner = BUILDS[build]
        made = folder / build
        done = subprocess.run([DREAM, "build", "--no-cache", *flags, "main.dream", "-o", build], cwd=folder, capture_output=True, text=True, env={**os.environ, "DREAM": ""})
        if done.returncode:
            return seed, "rejected", done.stderr[:600], 0
        for n, k, code, out, err in runs:
            try:
                ran = subprocess.run([*runner, f"./{build}", str(n), str(k)], cwd=folder, capture_output=True, text=True, timeout=30)
                got = ran.returncode, ran.stdout, ran.stderr
            except subprocess.TimeoutExpired:
                got = None, "", "never ends"
            stops += code != 0
            if got[:2] != (code, out) or told(build, got[2]) != told(build, err):
                what = "output" if got[1] != out else "report"
                wrong.append(f"{build} {n} {k}: {what}: exit {got[0]} {got[2].strip()!r}, wanted {code} {err.strip()!r}" + (f"\n  got  {got[1][-150:]!r}\n  want {out[-150:]!r}" if what == "output" else ""))
        made.unlink()
    if wrong:
        return seed, "wrong", "\n".join(wrong[:6]), stops
    (folder / "main.dream").unlink()
    folder.rmdir()
    return seed, "agreed", "", stops


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: stops.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    with concurrent.futures.ProcessPoolExecutor(jobs) as pool:
        results = list(pool.map(judge, range(first, first + count), chunksize=4))
    bad = [x for x in results if x[1] == "wrong"]
    rejected = [x for x in results if x[1] == "rejected"]
    print(f"{count} programs: {count - len(bad) - len(rejected)} agreed, {len(rejected)} rejected, {len(bad)} wrong, {sum(x[3] for x in results)} runs that stop")
    for seed, _, said, _ in bad[:12] + rejected[:3]:
        print(f"{KEEP / str(seed)}: {said}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
