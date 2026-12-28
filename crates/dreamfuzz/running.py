import concurrent.futures
import os
import random
import subprocess
import sys
from pathlib import Path
os.environ.setdefault("DREAM_VERIFY", "1")

DREAM = os.environ.get("DREAM") or sys.exit("DREAM must name the compiler")
KEEP = Path(os.environ.get("DREAM_FUZZ_KEEP") or sys.exit("DREAM_FUZZ_KEEP must name a directory for the programs"))
CPU = os.environ.get("DREAM_FUZZ_CPU")
TARGET = os.environ.get("DREAM_FUZZ_TARGET")
RUNNER = os.environ.get("DREAM_FUZZ_RUNNER", "").split()
MODES = (["--debug"], ["--release"], ["--release", "--small"], *([["--release", f"--cpu={CPU}"]] if CPU else []))
LOOPS = 16
INTS = {f"{sign}{bits}": (sign == "i", bits) for sign in "iu" for bits in (8, 16, 32, 64)}
LENGTHS = [1, 7, 8, 9, 16, 31, 33, 64, 65, 100, 129, 255, 300]


class Overflow(Exception):
    pass


def bounds(t):
    signed, bits = INTS[t]
    return (-(1 << bits - 1), (1 << bits - 1) - 1) if signed else (0, (1 << bits) - 1)


def fit(v, t):
    signed, bits = INTS[t]
    v &= (1 << bits) - 1
    return v - (1 << bits) if signed and v >> (bits - 1) else v


class Loop:
    def __init__(self, r, k):
        self.r, self.k = r, k
        self.kept = r.choice(["i32", "i32", "u32", "i64", "u64", "u16", "i16", "u8"])
        self.read = r.choice([t for t in INTS if bounds(t)[0] >= bounds(self.kept)[0] and bounds(t)[1] <= bounds(self.kept)[1]])
        self.length = r.choice(LENGTHS)
        self.most = r.choice([1, 3, 10, 100])
        self.below = bounds(self.read)[0] < 0 and r.random() < 0.6
        self.steps = [r.randrange(1, 1 << 16) | 1, r.randrange(1 << 16)]
        self.key = r.randrange(self.most + 1)
        self.sort = r.choice(["+", "+", "+", "+%", "-", "-%", "min", "max", "^", "|", "&", "*%"])
        low, high = bounds(self.kept)
        near = r.choice([r.randrange(0, 5), r.randrange(0, 5), high - r.randrange(400), low + r.randrange(400), high // 2 + r.randrange(-3, 4)])
        self.start = max(low, min(high, near))
        self.body = self.block(r.choice([1, 1, 2, 3]))
        self.also = r.random() < 0.25

    def block(self, depth):
        r = self.r
        parts = []
        for _ in range(r.choice([1, 1, 1, 2])):
            if depth and r.random() < 0.7:
                parts.append(("if", self.cond(), self.block(depth - 1), self.block(depth - 1) if r.random() < 0.3 else []))
            else:
                parts.append(("step", self.sort if r.random() < 0.95 else r.choice(["+%", "max"]), self.term()))
        return parts

    def cond(self):
        r = self.r
        return r.choice(["==", "!=", "<", ">="]), r.choice(["x", "x", "y"]), r.choice([self.key, r.randrange(self.most + 1)])

    def term(self):
        r = self.r
        return r.choice([("one",), ("one",), ("x",), ("x",), ("number", r.randrange(2, 9))])

    def data(self, turn):
        a, b = self.steps
        v = (a * (turn + 7) * (turn + 3) // 5 + b * turn) % (self.most + 1)
        return -v if self.below and turn % 3 == 1 else v

    def said(self, body, depth):
        pad = "    " * depth
        lines = []
        for part in body:
            if part[0] == "if":
                _, (op, name, n), yes, no = part
                lines.append(f"{pad}if {name} {op} {n} {{")
                lines += self.said(yes, depth + 1)
                if no:
                    lines.append(f"{pad}}} else {{")
                    lines += self.said(no, depth + 1)
                lines.append(f"{pad}}}")
            else:
                _, op, term = part
                t = {"one": "1", "x": "x" if self.read == self.kept else f"(x as {self.kept})", "number": str(term[-1])}[term[0]]
                lines.append(f"{pad}c = c.{op}({t})" if op in ("min", "max") else f"{pad}c = c {op} {t}")
        return lines

    def turn(self, body, c, x, y):
        for part in body:
            if part[0] == "if":
                _, (op, name, n), yes, no = part
                v = x if name == "x" else y
                holds = {"==": v == n, "!=": v != n, "<": v < n, ">=": v >= n}[op]
                c = self.turn(yes if holds else no, c, x, y)
                continue
            _, op, term = part
            t = {"one": 1, "x": x, "number": term[-1]}[term[0]]
            v = {"min": min(c, t), "max": max(c, t), "^": c ^ t, "|": c | t, "&": c & t}.get(op)
            if v is None:
                v = c * t if op[0] == "*" else c + t if op[0] == "+" else c - t
            if fit(v, self.kept) != v and op in ("+", "-"):
                raise Overflow
            c = fit(v, self.kept)
        return c

    def expected(self):
        c, all = self.start, []
        try:
            for i in range(self.length):
                before = c
                c = self.turn(self.body, c, self.data(i), self.data(i + 5))
                all.append(before if self.also and i % 2 else c)
        except Overflow:
            return None
        return " ".join(map(str, [*all, c]))

    def text(self):
        t, e, k = self.kept, self.read, self.k
        kept = "        out[i] = if i % 2 == 1 { before } else { c }" if self.also else "        out[i] = c"
        before = "        let before = c\n" if self.also else ""
        a, b = self.steps
        made = f"((({a} * (i + 7) * (i + 3)) / 5 + {b} * i) % {self.most + 1})"
        made = f"(if i % 3 == 1 {{ -{made} }} else {{ {made} }})" if self.below else made
        body = "\n".join(self.said(self.body, 2))
        return (
            f"@noinline\nfn run{k}(a: [{e}], b: [{e}], start: {t}, mut out: [{t}]) -> {t} {{\n"
            f"    let (a, b) = (a[..out.len], b[..out.len])\n    var c = start\n    for i in 0..a.len {{\n        let (x, y) = (a[i], b[i])\n{before}{body}\n{kept}\n    }}\n    c\n}}\n\n"
            f"fn show{k}(start: {t})\n    needs Alloc, Out\n{{\n    var all: Vec<{e}> = []\n    for i in 0..{self.length + 5}i64 {{ all.push({made} as {e}) }}\n"
            f"    var out: Vec<{t}> = [0; {self.length}]\n    let last = run{k}(all, all[5..], start, mut out)\n"
            f"    for x in out {{ Out.print(\"{{x}} \") }}\n    Out.println(\"{{last}}\")\n}}\n"
        )


def judge(seed):
    r = random.Random(seed)
    loops = [Loop(r, k) for k in range(LOOPS)]
    calls = "".join(f"        {k} => show{k}(args[2].to_{x.kept}() else {{ 0 }})\n" for k, x in enumerate(loops))
    path = KEEP / f"running-{seed}.dream"
    path.write_text("\n".join(x.text() for x in loops) + f"\nfn main(args: [str])\n    needs Alloc, Out\n{{\n    match args[1].to_usize() else {{ 0 }} {{\n{calls}        _ => {{}}\n    }}\n}}\n")
    wanted = [x.expected() for x in loops]
    traps = sum(x is None for x in wanted)
    made = path.with_suffix(".out")
    for mode in MODES:
        said = f"{' '.join(mode)}"
        built = subprocess.run([DREAM, "build", "--no-cache", *mode, *([f"--target={TARGET}"] if TARGET else []), path, "-o", made], capture_output=True, text=True)
        if built.returncode:
            return seed, traps, f"{said}: {built.stderr[:1200]}"
        for k, x in enumerate(loops):
            try:
                done = subprocess.run([*RUNNER, made, str(k), str(x.start)], capture_output=True, text=True, timeout=60)
            except subprocess.TimeoutExpired:
                return seed, traps, f"{said}: loop {k} never ends"
            if wanted[k] is None:
                if done.returncode == 0:
                    return seed, traps, f"{said}: loop {k} does not stop at the overflow"
            elif done.returncode or done.stdout.strip() != wanted[k]:
                return seed, traps, f"{said}: loop {k}: exit {done.returncode}, {done.stdout.strip()[:400]} instead of {wanted[k][:400]} {done.stderr[:400]}"
    path.unlink()
    made.unlink()
    return seed, traps, None


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: running.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        done = list(pool.map(judge, range(first, first + count)))
    bad = [x for x in done if x[2]]
    print(f"{count} programs, {LOOPS * count} loops, {sum(x[1] for x in done)} that overflow: {len(bad)} failed")
    for seed, _, said in bad[:8]:
        print(f"{KEEP / f'running-{seed}'}.dream: {said}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
