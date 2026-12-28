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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-machine-"))
KEEP.mkdir(parents=True, exist_ok=True)
TARGETS = {64: [], 32: ["--target=wasm32-wasi"]}
FUNCTIONS = 40
CLAIMS = 8
INPUTS = 160
TYPES = ["u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64", "usize", "isize"]


class Trap(Exception):
    pass


def size(t, word):
    return word if t.endswith("size") else int(t[1:])


def edges(t, word):
    n = size(t, word)
    return (0, (1 << n) - 1) if t[0] == "u" else (-(1 << n - 1), (1 << n - 1) - 1)


def wrap(x, t, word):
    n = size(t, word)
    x &= (1 << n) - 1
    return x - (1 << n) if t[0] == "i" and x >> n - 1 else x


def fits(x, t, word):
    lo, hi = edges(t, word)
    if not lo <= x <= hi:
        raise Trap
    return x


def quotient(x, y):
    q = abs(x) // abs(y)
    return q if (x < 0) == (y < 0) else -q


def machine(op, t, x, y, word):
    n = size(t, word)
    lo, hi = edges(t, word)
    if op in ("+%", "-%", "*%", "+", "-", "*", "+|", "-|"):
        r = x + y if op[0] == "+" else x - y if op[0] == "-" else x * y
        if op[1:] == "|":
            return max(lo, min(hi, r))
        return wrap(r, t, word) if op[1:] else fits(r, t, word)
    if op in ("/", "%"):
        if y == 0:
            raise Trap
        q = fits(quotient(x, y), t, word)
        return q if op == "/" else x - q * y
    if op in ("&", "|", "^"):
        return wrap(x & y if op == "&" else x | y if op == "|" else x ^ y, t, word)
    if op in ("<<", ">>") and y >= n:
        raise Trap
    y %= n
    return wrap(x << y, t, word) if op[0] == "<" else x >> y


COMPARED = {"<": lambda x, y: x < y, "<=": lambda x, y: x <= y, "==": lambda x, y: x == y, "!=": lambda x, y: x != y, ">": lambda x, y: x > y, ">=": lambda x, y: x >= y}
BITS = {
    "count_ones": lambda x, n: bin(x & (1 << n) - 1).count("1"),
    "leading_zeros": lambda x, n: n - (x & (1 << n) - 1).bit_length(),
    "trailing_zeros": lambda x, n: n if x == 0 else ((x & -x)).bit_length() - 1,
}


class Text(str):
    pass


def made(text, run, checked=None):
    out = Text(text)
    out.run, out.checked = run, checked or run
    return out


class Grow:
    def __init__(self, r, word, ghosts):
        self.r, self.word, self.ghosts, self.names = r, word, ghosts, 0

    def name(self, start):
        self.names += 1
        return f"{start}{self.names}"

    def number(self, t):
        lo, hi = edges(t, self.word)
        n = size(t, self.word)
        k = self.r.randrange(n)
        x = self.r.choice([0, 1, 2, 3, 7, 8, 10, 100, hi, hi - 1, lo, lo + 1, 1 << k, (1 << k) - 1, -1, -2, -(1 << k), n, n - 1])
        x = min(max(x, lo), hi)
        if x < 0:
            return made(f"({t}.MIN)" if x == lo else f"({x})", lambda e: x)
        return made(f"{x}{t}", lambda e: x)

    def of(self, scope, t):
        names = [n for n, k in scope if k == t]
        if names and self.r.random() < 0.8:
            n = self.r.choice(names)
            return made(n, lambda e: e[n])
        others = [x for x in scope]
        if others and self.r.random() < 0.7:
            n, k = self.r.choice(others)
            return made(f"({n} as {t})", lambda e: wrap(e[n], t, self.word))
        return self.number(t)

    def code(self, scope, t, deep):
        r, word = self.r, self.word
        if deep == 0 or r.random() < 0.15:
            return self.of(scope, t)
        k = r.random()
        if k < 0.6:
            op = r.choice(["+%", "-%", "*%", "+", "-", "*", "+|", "-|", "/", "%", "&", "|", "^"])
            a, b = self.code(scope, t, deep - 1), self.code(scope, t, deep - 1)
            return made(f"({a} {op} {b})", lambda e: machine(op, t, a.run(e), b.run(e), word))
        if k < 0.75:
            op = r.choice(["<<", ">>", "<<%", ">>%"])
            a, b = self.code(scope, t, deep - 1), self.code(scope, "u32", deep - 1)
            if r.random() < 0.6:
                inner, m = b, size(t, word) - 1
                b = made(f"({inner} & {m})", lambda e: inner.run(e) & m)
            return made(f"({a} {op} {b})", lambda e: machine(op, t, a.run(e), b.run(e), word))
        if k < 0.85:
            u = r.choice(TYPES)
            a = self.code(scope, u, deep - 1)
            return made(f"({a} as {t})", lambda e: wrap(a.run(e), t, word))
        if k < 0.9 and t == "u32":
            u, f = r.choice(TYPES), r.choice(list(BITS))
            a = self.code(scope, u, deep - 1)
            return made(f"{a}.{f}()", lambda e: BITS[f](a.run(e), size(u, word)))
        if k < 0.93 and t[0] == "i":
            a = self.code(scope, t, deep - 1)
            return made(f"(-{a})", lambda e: fits(-a.run(e), t, word))
        if k < 0.95:
            a = self.code(scope, t, deep - 1)
            return made(f"(~{a})", lambda e: wrap(~a.run(e), t, word))
        c, a, b = self.condition(scope, deep - 1), self.code(scope, t, deep - 1), self.code(scope, t, deep - 1)
        return made(f"(if {c} {{ {a} }} else {{ {b} }})", lambda e: a.run(e) if c.run(e) else b.run(e))

    def condition(self, scope, deep):
        t = self.r.choice([k for _, k in scope] or TYPES)
        a, b, op = self.code(scope, t, deep), self.code(scope, t, max(deep - 1, 0)), self.r.choice(list(COMPARED))
        c = made(f"{a} {op} {b}", lambda e: COMPARED[op](a.run(e), b.run(e)))
        if deep and self.r.random() < 0.3:
            d, both = self.condition(scope, 0), self.r.random() < 0.6
            return made(f"({c} {'&&' if both else '||'} {d})", (lambda e: c.run(e) and d.run(e)) if both else (lambda e: c.run(e) or d.run(e)))
        return c

    def counted(self, scope, t, deep):
        r, word = self.r, self.word
        if deep == 0 or r.random() < 0.2:
            return self.of(scope, t)
        k = r.random()
        if k < 0.6:
            op = r.choice(["+", "-", "+", "-", "*"])
            a, b = self.counted(scope, t, deep - 1), self.counted(scope, t, deep - 1)
            return made(f"({a} {op} {b})", lambda e: a.run(e) + b.run(e) if op == "+" else a.run(e) - b.run(e) if op == "-" else a.run(e) * b.run(e), lambda e: machine(op, t, a.checked(e), b.checked(e), word))
        if k < 0.85:
            u = r.choice(TYPES)
            a = self.counted(scope, u, deep - 1)
            return made(f"({a} as {t})", lambda e: wrap(a.run(e), t, word), lambda e: wrap(a.checked(e), t, word))
        with_result = [g for g in self.ghosts if g[2] == t]
        if with_result:
            name, params, _, body = r.choice(with_result)
            given = [self.of(scope, p) for _, p in params]
            return made(f"{name}({', '.join(given)})", lambda e: body.run({n: g.run(e) for (n, _), g in zip(params, given)}))
        return self.of(scope, t)

    def claim(self, scope):
        r = self.r
        k = r.random()
        if k < 0.15:
            c = self.condition(scope, 0)
            d = self.claim(scope)
            return made(f"({c} implies {d})", lambda e: not c.run(e) or d.run(e))
        t = r.choice([k for _, k in scope])
        op = r.choice(["<", "<=", "<=", "==", "!=", ">=", ">=", ">"])
        a, b = self.counted(scope, t, r.randrange(3)), self.counted(scope, t, r.randrange(2))
        return made(f"{a} {op} {b}", lambda e: COMPARED[op](a.run(e), b.run(e)), lambda e: COMPARED[op](a.checked(e), b.checked(e)))

    def given(self, scope):
        ghosts, self.ghosts = self.ghosts, []
        t = self.r.choice([k for _, k in scope])
        op = self.r.choice(["<", "<=", "==", ">=", ">"])
        a, b = self.counted(scope, t, self.r.randrange(1, 3)), self.counted(scope, t, self.r.randrange(2))
        self.ghosts = ghosts
        return made(f"{a} {op} {b}", None, lambda e: COMPARED[op](a.checked(e), b.checked(e))), a, b, op, t

    def after(self, scope):
        first, a, b, op, t = self.given(scope)
        k = self.r.random()
        if k < 0.3:
            return first, self.claim(scope)
        if k < 0.6:
            n = self.r.choice([0, 0, 1, 2])
            return first, made(f"{a} - {n} {op} {b}", lambda e: COMPARED[op](a.run(e) - n, b.run(e)))
        u = self.r.choice(["i64", "u64", "usize", "isize", t])
        x = self.r.choice([a, b])
        low, high = edges(t, self.word)
        if k < 0.8:
            return first, self.within(x, t, low, high)
        return first, made(f"({x} as {u}) as {t} == {x}", lambda e: wrap(wrap(x.run(e), u, self.word), t, self.word) == x.run(e))

    def within(self, x, t, low, high):
        if self.r.random() < 0.5:
            return made(f"{x} <= {t}.MAX", lambda e: x.run(e) <= high)
        return made(f"{x} >= {t}.MIN", lambda e: x.run(e) >= low)

    def body(self, scope, deep, ind):
        r, p = self.r, "    " * ind
        out = []
        for _ in range(r.randrange(2, 5)):
            t = r.choice([k for _, k in scope] if r.random() < 0.6 else TYPES)
            changed = [(n, k) for n, k in scope if n[0] == "m"]
            k = r.random()
            if k < 0.55 or not changed and k < 0.75:
                n = self.name(r.choice("vvm"))
                x = self.code(scope, t, 2)
                scope.append((n, t))
                out.append((f"{p}{'let' if n[0] == 'v' else 'var'} {n}: {t} = {x}", lambda e, n=n, x=x: e.__setitem__(n, x.run(e))))
            elif k < 0.75:
                n, t = r.choice(changed)
                x = self.code(scope, t, 2)
                out.append((f"{p}{n} = {x}", lambda e, n=n, x=x: e.__setitem__(n, x.run(e))))
            elif k < 0.9 and deep:
                c = self.condition(scope, 1)
                if r.random() < 0.4:
                    out.append((f"{p}if {c} {{ return }}", lambda e, c=c: (_ for _ in ()).throw(Trap()) if c.run(e) else None))
                    continue
                a, b = self.body(scope[:], deep - 1, ind + 1), self.body(scope[:], deep - 1, ind + 1)
                text = f"{p}if {c} {{\n" + "\n".join(x[0] for x in a) + f"\n{p}}} else {{\n" + "\n".join(x[0] for x in b) + f"\n{p}}}"
                out.append((text, lambda e, c=c, a=a, b=b: [x[1](e) for x in (a if c.run(e) else b)]))
            elif deep:
                n, u = self.name("at"), r.choice(TYPES)
                a, b = self.of(scope, u), self.of(scope, u)
                if r.random() < 0.6:
                    first, by = a, r.randrange(1, 6)
                    b = made(f"({first} +| {by})", lambda e, u=u, first=first, by=by: machine("+|", u, first.run(e), by, self.word))
                inner = self.body(scope + [(n, u)], deep - 1, ind + 1)
                text = f"{p}for {n} in {a}..{b} {{\n" + "\n".join(x[0] for x in inner) + f"\n{p}}}"

                def turn(e, a=a, b=b, inner=inner, n=n):
                    lo, hi = a.run(e), b.run(e)
                    if hi - lo > 300:
                        raise Trap
                    for i in range(lo, hi):
                        e[n] = i
                        for x in inner:
                            x[1](e)

                out.append((text, turn))
        return out or [(f"{p}{{}}", lambda e: None)]


def holds(first, e):
    try:
        return first.checked(e)
    except Trap:
        return False


def ghost(r, word, at):
    g = Grow(r, word, [])
    params = [(f"p{i}", r.choice(TYPES)) for i in range(r.randrange(1, 3))]
    t = r.choice([k for _, k in params])
    return f"g{at}", params, t, g.counted(params, t, 2)


def around(r, t, word, numbers):
    lo, hi = edges(t, word)
    x = r.choice([0, 1, 2, 3, lo, lo + 1, hi, hi - 1, r.choice(numbers), r.choice(numbers) + 1, r.choice(numbers) - 1, 1 << r.randrange(size(t, word)), r.randrange(lo, hi + 1)])
    return x if lo <= x <= hi else wrap(x, t, word)


def batch(seed):
    r = random.Random(seed)
    word = 64 if seed % 2 else 32
    ghosts = [ghost(r, word, i) for i in range(8)]
    out, asked, wrong = [], {}, {}
    for name, params, t, body in ghosts:
        out.append(f"ghost fn {name}({', '.join(f'{n}: {k}' for n, k in params)}) -> {t} {{ {body} }}")
    for i in range(FUNCTIONS):
        g = Grow(r, word, ghosts)
        params = [(f"p{j}", r.choice(TYPES)) for j in range(r.randrange(1, 4))]
        scope = params[:]
        does = g.body(scope, 2, 1)
        claims = [g.after(scope) for _ in range(CLAIMS)]
        out.append(f"fn f{i}({', '.join(f'{n}: {k}' for n, k in params)}, which: u32) {{")
        out += "\n".join(x[0] for x in does).split("\n")
        places = []
        for j, (first, c) in enumerate(claims):
            out += [f"    if which == {j} {{"] + [f"        assert {first}"] * (j % 3 > 0) + [f"        assert {c}"]
            places.append(len(out))
            asked[len(out)] = (i, c)
            out.append("    }")
        out.append("}")
        numbers = [int(x) for x in re.findall(r"(?<![\w.])-?\d+(?![\w.]*\()", re.sub(r"[ui](8|16|32|64|size)", "", "\n".join(out[-CLAIMS * 4 - 40:])))] or [0]
        for _ in range(INPUTS):
            given = {n: around(r, k, word, numbers) for n, k in params}
            e = dict(given)
            try:
                for x in does:
                    x[1](e)
            except Trap:
                continue
            for j, (first, c) in enumerate(claims):
                at = places[j]
                if at not in wrong and not c.run(e) and (j % 3 == 0 or holds(first, e)):
                    wrong[at] = given
    out.append("fn main() {}")
    name = f"machine{seed}"
    refused = set()
    for turn in range(6):
        lines = ["        {}" if at in refused else x for at, x in enumerate(out, 1)]
        (KEEP / f"{name}.dream").write_text("\n".join(lines) + "\n")
        try:
            p = subprocess.run([DREAM, "check", "--release", "--no-cache", "--emit=checks", *TARGETS[word], f"{name}.dream"], capture_output=True, text=True, timeout=200, cwd=KEEP, errors="replace")
        except subprocess.TimeoutExpired:
            return seed, 0, 0, 0, [f"endless {name}"]
        said = p.stdout + p.stderr
        if p.returncode == 0:
            break
        new = {int(m) for m in re.findall(rf"^{name}\.dream:(\d+):\d+: error E0706", said, re.M)}
        for also in re.findall(r"also at ([\d:, ]+)", said):
            new |= {int(x.split(":")[0]) for x in also.split(", ") if x.strip()}
        new &= asked.keys()
        if set(re.findall(r"error (E\d+)", said)) - {"E0706"} or not new - refused:
            return seed, 0, 0, 0, [f"stopped {name}: {next((x for x in said.split(chr(10)) if 'error' in x and 'E0706' not in x), said[:300])}"]
        refused |= new
    else:
        return seed, 0, 0, 0, [f"refused again and again {name}"]
    open_at = refused | {int(m) for m in re.findall(rf"^{name}\.dream:(\d+):\d+ assert", said, re.M)}
    proven = [at for at in asked if at not in open_at]
    told = [f"FALSE PROOF {name}.dream:{at} of {word} bits: {asked[at][1]} for {wrong[at]}" for at in proven if at in wrong]
    if not told and not os.environ.get("ALL"):
        (KEEP / f"{name}.dream").unlink()
    return seed, len(asked), len(proven), len(wrong), told


def main():
    count, first, jobs = (int(x) for x in (sys.argv[1:4] + ["1", "1", "4"][len(sys.argv) - 1:]))
    start = time.time()
    asked = proven = wrong = 0
    bad = False
    with concurrent.futures.ProcessPoolExecutor(jobs) as pool:
        for seed, a, p, w, told in pool.map(batch, range(first, first + count)):
            asked, proven, wrong = asked + a, proven + p, wrong + w
            for t in told:
                bad = True
                print(t, flush=True)
    print(f"{asked} claims, {proven} proven, {wrong} false for some input, {time.time() - start:.0f} s, kept in {KEEP}")
    sys.exit(bad)


main()
