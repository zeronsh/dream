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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-tables-"))
KEEP.mkdir(parents=True, exist_ok=True)
CLAIMS = 24
ROWS = [1, 2, 3, 7, 31, 32, 33, 70, 120]
TEXTS = ["", "a", "bc", "def", "x y"]
INTS = {"u8": (0, 255), "i8": (-128, 127), "u16": (0, 65535), "u32": (0, 2**32 - 1), "i32": (-2**31, 2**31 - 1)}
INTS |= {"u64": (0, 2**64 - 1), "i64": (-2**63, 2**63 - 1), "usize": (0, 2**64 - 1)}
SAYS = {"<=": operator.le, ">=": operator.ge, "<": operator.lt, ">": operator.gt, "==": operator.eq, "!=": operator.ne}


class Table:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.types = {}
        self.near = {}
        self.item = self.some_type(3)
        self.rows = [self.value(self.item) for _ in range(self.r.choice(ROWS))]

    def some_type(self, depth):
        r = self.r
        kind = r.choices(["int", "bool", "str", "tuple", "struct", "array", "option", "enum"], [45, 7, 6, 12, 10, 8, 7, 5])[0]
        if depth == 0 or kind == "int":
            return r.choice(list(INTS))
        if kind in ("bool", "str"):
            return kind
        if kind == "tuple":
            return kind, [self.some_type(depth - 1) for _ in range(r.randint(2, 3))]
        if kind == "array":
            return kind, self.some_type(depth - 1), r.randint(1, 4)
        if kind == "option":
            return kind, self.some_type(depth - 1)
        name = f"T{len(self.types)}"
        self.types[name] = None
        if kind == "struct":
            fields = [self.some_type(depth - 1) for _ in range(r.randint(1, 4))]
            said = ", ".join(f"f{i}: {self.name(t)}" for i, t in enumerate(fields))
        else:
            fields = [[self.some_type(depth - 1) for _ in range(r.randint(0, 2))] for _ in range(r.randint(2, 4))]
            said = ", ".join(self.called(f"{name}V{i}", [self.name(t) for t in v]) for i, v in enumerate(fields))
        self.types[name] = f"{kind} {name} {{ {said} }}"
        return kind, name, fields

    def called(self, name, parts):
        return f"{name}({', '.join(parts)})" if parts else name

    def name(self, t):
        if isinstance(t, str):
            return t
        if t[0] == "tuple":
            return f"({', '.join(self.name(x) for x in t[1])})"
        if t[0] == "array":
            return f"[{self.name(t[1])}; {t[2]}]"
        return f"Option<{self.name(t[1])}>" if t[0] == "option" else t[1]

    def value(self, t):
        r = self.r
        if t in ("bool", "str"):
            return r.random() < 0.8 if t == "bool" else r.choice(TEXTS)
        if isinstance(t, str):
            lo, hi = INTS[t]
            about = self.near.setdefault(t, r.randint(lo, hi) if r.random() < 0.3 else r.randint(0, 60))
            return max(lo, min(hi, about + r.randint(-3, 9)))
        if t[0] == "tuple":
            return [self.value(x) for x in t[1]]
        if t[0] == "struct":
            return [self.value(x) for x in t[2]]
        if t[0] == "array":
            return [self.value(t[1]) for _ in range(t[2])]
        if t[0] == "option":
            return None if r.random() < 0.4 else [self.value(t[1])]
        i = r.randrange(len(t[2]))
        return i, [self.value(x) for x in t[2][i]]

    def shown(self, t, v):
        if isinstance(t, str):
            if t == "str":
                return f'"{v}"'
            return str(v).lower() if t == "bool" else "i64.MIN" if v == -2**63 else str(v)
        if t[0] == "tuple":
            return f"({', '.join(map(self.shown, t[1], v))})"
        if t[0] == "struct":
            return f"{t[1]} {{ {', '.join(f'f{i}: {self.shown(x, y)}' for i, (x, y) in enumerate(zip(t[2], v)))} }}"
        if t[0] == "array":
            return f"[{', '.join(self.shown(t[1], y) for y in v)}]"
        if t[0] == "option":
            return "None" if v is None else f"Some({self.shown(t[1], v[0])})"
        return self.called(f"{t[1]}V{v[0]}", [self.shown(x, y) for x, y in zip(t[2][v[0]], v[1])])

    def place(self, read, rows):
        t, tests = self.item, []
        while not isinstance(t, str):
            kind, parts = t[0], t[1] if t[0] == "tuple" else t[2] if t[0] == "struct" else None
            if parts or kind == "array":
                i = self.r.randrange(len(parts) if parts else t[2])
                read += f"[{i}]" if kind == "array" else f".{i}" if kind == "tuple" else f".f{i}"
                t, rows = parts[i] if parts else t[1], [v[i] for v in rows]
                continue
            held = f"o{len(tests)}"
            if kind == "option":
                tests.append(f"{read} is Some({held})")
                t, rows = t[1], [v[0] for v in rows if v is not None]
            else:
                full = [i for i, v in enumerate(t[2]) if v]
                if not full:
                    return None
                i = self.r.choice(full)
                k = self.r.randrange(len(t[2][i]))
                tests.append(f"{read} is {t[1]}V{i}({', '.join(held if j == k else '_' for j in range(len(t[2][i])))})")
                t, rows = t[2][i][k], [v[1][k] for v in rows if v[0] == i]
            read = held
        return t, read, rows, tests

    def claim(self):
        r, n = self.r, len(self.rows)
        at = r.randrange(n) if r.random() < 0.25 else None
        found = self.place("ALL[i]" if at is None else f"ALL[{at}]", self.rows if at is None else [self.rows[at]])
        if not found:
            return None
        t, read, values, tests = found
        says = r.choice(list(SAYS))
        if t == "bool":
            wanted = r.random() < 0.5
            said, holds = read if wanted else f"!{read}", all(v == wanted for v in values)
        elif t == "str":
            k = r.randint(0, 3)
            said, holds = f"{read}.len {says} {k}", all(SAYS[says](len(v), k) for v in values)
        else:
            lo, hi = INTS[t]
            about = r.choice([min(values), max(values), r.choice(values)]) if values else 0
            k = max(lo, min(hi, about + r.choice([0, 0, 0, 1, -1])))
            said, holds = f"{read} {says} {self.shown(t, k)}", all(SAYS[says](v, k) for v in values)
        said = f"assert {said}"
        for test in reversed(([f"i < {n}"] if at is None else []) + tests):
            said = f"if {test} {{ {said} }}"
        return said, holds

    def program(self):
        ty = f"[{self.name(self.item)}; {len(self.rows)}]"
        rows = f"[{', '.join(self.shown(self.item, v) for v in self.rows)}]"
        made = self.r.random() < 0.5
        lines = [t for t in self.types.values()]
        lines += [f"comptime fn made() -> {ty} {{ {rows} }}", f"const ALL: {ty} = made()"] if made else [f"const ALL: {ty} = {rows}"]
        holds = {}
        for c in filter(None, (self.claim() for _ in range(CLAIMS))):
            lines.append(f"fn claim{len(holds)}(i: usize) {{ {c[0]} }}")
            holds[len(lines)] = c[1]
        return "\n".join(lines + ["fn main() {}", ""]), holds


def batch(seed):
    text, holds = Table(seed).program()
    path = KEEP / f"tables{seed}.dream"
    path.write_text(text)
    done = subprocess.run([DREAM, "check", "--release", "--no-cache", "--emit=checks", str(path)], capture_output=True, text=True, timeout=300)
    said = done.stdout + done.stderr
    if done.returncode or "solver " not in said:
        return len(holds), 0, 0, [f"BROKEN {path}: {said[:400]}"]
    left = {int(n) for n in re.findall(rf"{re.escape(path.name)}:(\d+):\d+ assert:", said)}
    false = [f"FALSE {path}:{n}" for n, true in holds.items() if n not in left and not true]
    if not false:
        path.unlink()
    return len(holds), len(holds) - len(left), sum(holds[n] for n in left), false


def main():
    count, first, jobs = (int(x) for x in (sys.argv[1:4] + ["40", "1", "4"][len(sys.argv) - 1:]))
    start = time.time()
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        found = list(pool.map(batch, range(first, first + count)))
    told = [t for f in found for t in f[3]]
    print("\n".join(told[:40]))
    claims, proven, missed = (sum(f[i] for f in found) for i in range(3))
    print(f"{claims} claims, {proven} proven, {missed} true ones open, {len(told)} wrong, {time.time() - start:.0f} s, kept in {KEEP}")
    sys.exit(bool(told))


main()
