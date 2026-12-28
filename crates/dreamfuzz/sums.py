import concurrent.futures
import os
import random
import subprocess
import sys
from pathlib import Path
os.environ.setdefault("DREAM_VERIFY", "1")

DREAM = os.environ.get("DREAM") or sys.exit("DREAM must name the compiler")
KEEP = Path(os.environ.get("DREAM_FUZZ_KEEP") or sys.exit("DREAM_FUZZ_KEEP must name a directory for the programs"))
MODES = (["--debug"], [], ["-O"], ["--small"])
LOOPS = 24
INTS = {f"{sign}{bits}": (sign == "i", bits) for sign in "iu" for bits in (8, 16, 32, 64)} | {"usize": (False, 64)}
FLOATS = ["f32", "f64"]
LENGTHS = [0, 1, 2, 3, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 47, 63, 64, 65, 100, 129, 200]


def fit(v, t):
    if t in FLOATS:
        return v
    signed, bits = INTS[t]
    v &= (1 << bits) - 1
    return v - (1 << bits) if signed and v >> (bits - 1) else v


class Loop:
    def __init__(self, r, k):
        self.r, self.k = r, k
        self.total = r.choice(["i32", "i64", "i64", "u32", "u64", "usize", *FLOATS])
        floats = self.total in FLOATS
        self.simple = r.random() < 0.6
        self.element = r.choice((FLOATS[:1] if self.total == "f32" else FLOATS) if floats and r.random() < 0.6 else [*INTS, "i16", "u16"])
        self.wide = r.choice([0, 1, 2, 2, 2, 2, 3, 4])
        self.wraps = not floats and r.random() < 0.35
        self.length = r.choice(LENGTHS[12:] if self.simple else LENGTHS)
        self.steps = [r.randrange(1, 1 << 20) | 1 for _ in range(3)]
        self.names = ["a", "b", "c"][: r.choice([2, 2, 2, 3])]
        self.begin = [r.randrange(0, 9) for _ in self.names]
        self.body = [self.statement(i) for i in range(len(self.names))]
        if r.random() < 0.3:
            r.shuffle(self.body)
        self.leaves = None if self.simple else r.choice([None, r.randrange(1, 90)])
        self.form = "each" if self.simple else r.choice(["each", "index", "while"])

    def data(self):
        most = 1 << 40 if self.wraps else 100
        a, b, c = self.steps
        return [[fit((i * a + j * b + c) % most, self.element) for j in range(max(self.wide, 1))] for i in range(self.length)]

    def seen(self):
        return ("seen", self.r.randrange(max(self.wide, 1)))

    def value(self, depth, totals):
        roll = self.r.random()
        if depth == 0 or roll < 0.3:
            return self.r.choice([self.seen(), self.seen(), ("name", self.r.randrange(totals)), ("number", self.r.randrange(1, 120))])
        op = self.r.choice(["+%", "+%", "-%", "*%", "^", "&", "|"])
        return (op, self.value(depth - 1, totals), self.value(depth - 1, totals))

    def statement(self, i):
        r, plain = self.r, [("+", self.seen(), self.seen()), ("*", self.seen(), self.seen()), self.seen(), self.seen(), self.seen()]
        cond = (r.choice(["<", ">=", "!="]), self.seen(), r.randrange(0, 100)) if not self.simple and r.random() < 0.4 else None
        if self.wraps:
            if i == 0 or r.random() < 0.4:
                return i, cond, (r.choice(["+%", "+%", "-%", "^"]), ("name", i), self.value(1, len(self.names)) if r.random() < 0.3 else self.seen())
            return i, cond, self.value(2, len(self.names))
        if i == 0 or r.random() < 0.25:
            return i, cond, ("+", ("name", i), r.choice(plain))
        if r.random() < 0.4:
            return i, cond, ("+", ("name", i - 1), self.seen())
        return i, cond, r.choice([("+", ("name", 0), self.seen()), ("+", ("name", 0), ("number", r.randrange(1, 9))), ("+", ("name", 0), ("*", self.seen(), ("number", 3))), self.seen(), ("name", 0)])

    def said(self, e):
        match e:
            case ("seen", j):
                at = f"x[{j}]" if self.wide else "x"
                return at if self.element == self.total else f"({at} as {self.total})"
            case ("name", i):
                return self.names[i]
            case ("number", n):
                return f"{n}.0" if self.total in FLOATS else str(n)
            case (op, a, b):
                return f"({self.said(a)} {op} {self.said(b)})"

    def known(self, e, x, now):
        match e:
            case ("seen", j):
                return fit(x[j], self.total)
            case ("name", i):
                return now[i]
            case ("number", n):
                return n
            case (op, a, b):
                a, b = self.known(a, x, now), self.known(b, x, now)
                v = {"+": a + b, "-": a - b, "*": a * b, "^": 0, "&": 0, "|": 0}[op[0]] if op[0] not in "^&|" else {"^": a ^ b, "&": a & b, "|": a | b}[op]
                return fit(v, self.total)

    def test(self, cond, x):
        op, seen, n = cond
        v = fit(x[seen[1]], self.total)
        return v < n if op == "<" else v >= n if op == ">=" else v != n

    def expected(self):
        now = list(self.begin)
        for x in self.data():
            if self.leaves is not None and fit(x[0], self.total) == self.leaves:
                break
            for i, cond, e in self.body:
                if cond is None or self.test(cond, x):
                    now[i] = self.known(e, x, now)
        return " ".join(map(str, now))

    def text(self):
        t, e = self.total, f"[{self.element}; {self.wide}]" if self.wide else self.element
        point = ".0" if t in FLOATS else ""
        lines = [f"if {self.said(('seen', 0))} == {self.leaves}{point} {{ break }}"] if self.leaves is not None else []
        for i, cond, v in self.body:
            said = f"{self.names[i]} = {self.said(v)}"
            lines.append(said if cond is None else f"if {self.said(cond[1])} {cond[0]} {cond[2]}{point} {{ {said} }}")
        head = {"each": "for x in all {", "index": "for i in 0..all.len {\n        let x = all[i]", "while": "var i = 0usize\n    while i < all.len {\n        let x = all[i]\n        i += 1"}[self.form]
        begin = "".join(f"    var {n}: {t} = {v}{point}\n" for n, v in zip(self.names, self.begin))
        shown = " ".join(f"{{r.{i}{' as i64' if t in FLOATS else ''}}}" for i in range(len(self.names)))
        types = ", ".join([t] * len(self.names))
        a, b, c = self.steps
        most = 1 << 40 if self.wraps else 100
        made = ", ".join(f"((i * {a} + {j * b + c}) % {most}) as {self.element}" for j in range(max(self.wide, 1)))
        made = f"[{made}]" if self.wide else made
        body = "".join(f"        {x}\n" for x in lines)
        return (
            f"@noinline\nfn run{self.k}(all: [{e}]) -> ({types}) {{\n{begin}    {head}\n{body}    }}\n    ({', '.join(self.names)})\n}}\n\n"
            f"fn show{self.k}()\n    needs Alloc, Out\n{{\n    var all: Vec<{e}> = Vec.new()\n    for i in 0..{self.length}u64 {{ all.push({made}) }}\n    let r = run{self.k}(all)\n    Out.println(\"{shown}\")\n}}\n"
        )


def judge(seed):
    r = random.Random(seed)
    loops = [Loop(r, k) for k in range(LOOPS)]
    calls = "".join(f"    show{k}()\n" for k in range(LOOPS))
    path = KEEP / f"sums-{seed}.dream"
    path.write_text("\n".join(x.text() for x in loops) + f"\nfn main()\n    needs Alloc, Out\n{{\n{calls}}}\n")
    wanted = [x.expected() for x in loops]
    for mode in MODES:
        try:
            done = subprocess.run([DREAM, "run", *mode, path], capture_output=True, text=True, timeout=300)
        except subprocess.TimeoutExpired:
            return seed, f"{mode}: never ends"
        got = done.stdout.splitlines()
        if done.returncode or got != wanted:
            wrong = [f"loop {k}: {b} instead of {a}" for k, (a, b) in enumerate(zip(wanted, got)) if a != b]
            return seed, f"{' '.join(mode)}: exit {done.returncode}, {'; '.join(wrong)} {done.stderr[:1200]}"
    path.unlink()
    return seed, None


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: sums.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        bad = [x for x in pool.map(judge, range(first, first + count)) if x[1]]
    print(f"{count} programs, {LOOPS * count} loops: {len(bad)} failed")
    for seed, said in bad[:8]:
        print(f"{KEEP / f'sums-{seed}'}.dream: {said}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
