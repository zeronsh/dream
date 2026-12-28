import concurrent.futures
import os
import pathlib
import random
import subprocess
import sys
os.environ.setdefault("DREAM_VERIFY", "1")

JUDGE = os.environ.get("DREAMFUZZ") or sys.exit("DREAMFUZZ must name the dreamfuzz binary")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or sys.exit("DREAM_FUZZ_KEEP must name a directory for the programs"))
AGREED = ("agreed, Exit(0)", "agreed, ", "failed, interpreter: ran out of fuel")


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.functions = []
        self.names = 0

    def fresh(self, prefix):
        self.names += 1
        return f"{prefix}{self.names}"

    def few(self, scalars):
        r = self.r
        return r.choice([str(r.choice([0, 1, 2, 3, 5, 7, 12, 40])), f"({r.choice(scalars)} & {r.choice([1, 3, 7, 15, 63])})"])

    def value(self, scalars, slices, depth=2):
        r = self.r
        if depth == 0 or r.random() < 0.3:
            return self.few(scalars)
        a, b = self.value(scalars, slices, depth - 1), self.value(scalars, slices, depth - 1)
        kind = r.randrange(9)
        if kind < 4:
            return f"({a} {r.choice(['+%', '-%', '*%', '^', '&', '|'])} {b})"
        if kind == 4:
            return f"({a} {r.choice(['+', '-', '*'])} {b})"
        if kind == 5:
            return f"({a} {r.choice(['/', '%'])} ({self.few(scalars)} + {r.choice([0, 1, 1, 1])}))"
        if kind == 6 and slices:
            xs = r.choice(slices)
            return f"{xs}[({self.few(scalars)}) as usize{r.choice(['', f' % {xs}.len', f' % {xs}.len'])}]"
        if kind == 7 and slices:
            return f"({r.choice(slices)}.len as i64)"
        return self.call(scalars, slices) or a

    def call(self, scalars, slices, wanted=lambda f: f[2] == "pure"):
        fs = [f for f in self.functions if wanted(f) and (slices or "S" not in f[1])]
        if not fs:
            return None
        name, params, _ = self.r.choice(fs)
        return f"{name}({', '.join(self.few(scalars) if p == 'I' else self.r.choice(slices) for p in params)})"

    def pure(self):
        r = self.r
        name = self.fresh("p")
        params = [r.choice("IIIS") for _ in range(r.randrange(1, 4))]
        if "I" not in params:
            params.append("I")
        named = [(f"a{k}", p) for k, p in enumerate(params)]
        ints, slices = [n for n, p in named if p == "I"], [n for n, p in named if p == "S"]
        ghosts = ints[:]
        body = []
        for _ in range(r.randrange(1, 4)):
            kind = r.randrange(7)
            v = self.fresh("v")
            if kind == 0:
                body.append(f"    var {v} = {self.few(ghosts)}\n    for i in 0..{self.few(ints)} {{ {v} = {v} *% 3 +% (i ^ {self.value(ghosts, slices, 1)}) }}\n")
            elif kind == 1:
                body.append(f"    var {v} = {self.few(ghosts)} + 1\n    var {v}n = 0i64\n    while {v} != 1 {{ {v} = if {v} % 2 == 0 {{ {v} / 2 }} else {{ {v} * 3 + 1 }}; {v}n += 1 }}\n")
                v += "n"
            elif kind == 2 and slices:
                body.append(f"    var {v} = 0i64\n    for x in {r.choice(slices)} {{ {v} = {v} {r.choice(['+%', '^', '+'])} x }}\n")
            elif kind == 3:
                body.append(f"    assert {self.few(ghosts)} {r.choice(['<', '!=', '<='])} {r.choice([5, 13, 41, 64])}\n")
                continue
            elif kind == 4:
                body.append(f"    if {self.few(ghosts)} == {self.few(ghosts)} {{ return {self.value(ghosts, slices, 1)} }}\n")
                continue
            elif kind == 5:
                again = ", ".join("less" if n == ints[0] else self.few(ints) if p == "I" else n for n, p in named)
                body.append(f"    let less = ({ints[0]} & 15) - 1\n    let {v} = if less < 0 {{ {self.few(ghosts)} }} else {{ {name}({again}) *% 5 }}\n")
                if any("let less" in b for b in body[:-1]):
                    body.pop()
                    continue
            else:
                body.append(f"    let {v} = {self.value(ghosts, slices)}\n")
            ghosts.append(v)
        shown = ", ".join(f"{n}: {'i64' if p == 'I' else '[i64]'}" for n, p in named)
        text = f"@noinline\nfn {name}({shown}) -> i64 {{\n{''.join(body)}    {self.value(ghosts, slices)} +% {ghosts[-1]}\n}}\n\n"
        self.functions.append((name, params, "pure"))
        return text

    def block(self, scalars, slices, depth, indent):
        r, out = self.r, []
        pad = "    " * indent
        said = []
        for _ in range(r.randrange(2, 6)):
            kind = r.randrange(11)
            v = self.fresh("v")
            if kind < 3 and (c := self.call(scalars, slices)):
                said.append(c)
                out.append(f"{pad}let {v} = {c}\n{pad}t = t *% 31 +% {v}\n")
                scalars = scalars + [v]
            elif kind == 3 and said:
                out.append(f"{pad}t = t *% 31 +% {r.choice(said)}\n")
            elif kind == 4:
                out.append(f"{pad}xs[({self.few(scalars)}) as usize % xs.len] = {self.value(scalars, slices, 1)}\n")
            elif kind == 5:
                out.append(f'{pad}Out.println("{{t}}")\n')
            elif kind == 6:
                out.append(f"{pad}t = t ^ {self.value(scalars, slices)}\n")
            elif kind == 7 and depth:
                out.append(f"{pad}if {self.few(scalars)} {r.choice(['<', '=='])} {self.few(scalars)} {{\n{self.block(scalars, slices, depth - 1, indent + 1)}{pad}}}\n")
            elif kind >= 8 and depth:
                i = self.fresh("i")
                out.append(f"{pad}for {i} in 0..{self.few(scalars)} {{\n{self.block(scalars + [i] * r.randrange(2), slices, depth - 1, indent + 1)}{pad}}}\n")
        return "".join(out) or f"{pad}t = t +% 1\n"

    def program(self):
        r = self.r
        text = "".join(self.pure() for _ in range(r.randrange(2, 6)))
        text += f"@noinline\nfn body(mut xs: [i64], ys: [i64], a: i64, b: i64) -> i64\n    needs Out\n{{\n    var t = a\n{self.block(['a', 'b'], ['xs', 'ys', 'ys'], 3, 1)}    t\n}}\n\n"
        runs = "".join(f'    Out.println("{{body(mut xs, ys, {r.randrange(64)}, {r.randrange(64)})}}")\n' for _ in range(3))
        xs, ys = ([r.randrange(-9, 60) for _ in range(r.randrange(4, 20))] for _ in range(2))
        return text + f"fn main()\n    needs Out\n{{\n    var xs = {xs}\n    let ys = {ys}\n{runs}    Out.println(\"{{xs:?}}\")\n}}\n"


def judge(seeds):
    out = []
    for seed in seeds:
        path = KEEP / f"{seed}.dream"
        path.write_text(Gen(seed).program())
        try:
            done = subprocess.run([JUDGE, path], capture_output=True, text=True, timeout=300)
            said = done.stdout.partition(": ")[2].strip() or "crashed " + done.stderr[-300:]
        except subprocess.TimeoutExpired:
            said = "never ends"
        if said.startswith(AGREED):
            os.remove(path)
        out.append((path, said))
    return out


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: calls.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    batches = [range(at, min(at + 5, first + count)) for at in range(first, first + count, 5)]
    with concurrent.futures.ProcessPoolExecutor(jobs) as pool:
        results = [x for batch in pool.map(judge, batches) for x in batch]
    agreed, ended = (sum(said.startswith(kinds) for _, said in results) for kinds in (AGREED, AGREED[0]))
    rejected = [x for x in results if x[1].startswith("rejected")]
    bad = [x for x in results if not x[1].startswith(AGREED) and x not in rejected]
    print(f"{count} programs: {agreed} agreed, {agreed - ended} of them on a trap, {len(rejected)} rejected, {len(bad)} failed")
    for path, said in bad[:12] + rejected[:8]:
        print(f"{path}: {' '.join(said.split())[:400]}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
