import collections
import concurrent.futures
import os
import pathlib
import random
import re
import shutil
import subprocess
import sys
import tempfile

os.environ.setdefault("DREAM_VERIFY", "1")

DREAM = os.environ.get("DREAM") or str(pathlib.Path(__file__).resolve().parents[2] / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or pathlib.Path(tempfile.gettempdir()) / "dreamfuzz-while-compiling")
WAYS = ["--debug", "-O", "--small"]
USES = 6
HEAD = """use std.alloc.{Arena, Heap}

struct Held<I> { it: I, name: String, n: i64 }
struct Bare<I> { n: i64, it: I }
enum Way<I> { Has(I), Not }

fn text(n: i64) -> String needs Alloc { "a text that is number {n}" }
fn ones(n: i64) -> Vec<i64> needs Alloc { var v: Vec<i64> = []; for i in 0..n % 5 + 1 { v.push(n + i) }; v }
fn all_of(v: Vec<i64>) -> i64 { var s = 0; for x in v { s = s *% 3 +% x }; s }

"""


class Generator:
    def __init__(self, r, k, before):
        self.r, self.name, self.count = r, f"g{k}", 0
        self.needs = r.random() < 0.7
        self.takes = r.choice(["", "", "", "v", "f"]) if self.needs else r.choice(["", "", "f"])
        self.others = [g for g in before if not g.takes and (self.needs or not g.needs)]
        self.values, self.lists, self.texts = ["n"], ["v"] if self.takes == "v" else [], []
        lines = self.steps(r.randint(2, 6), 1)
        lines += [f"    yield {self.value()}"] * (not any("yield" in line for line in lines))
        given = {"": "", "v": ", move v: Vec<i64>", "f": ", f: move fn(i64) -> i64"}[self.takes]
        self.code = f"fn {self.name}(n: i64{given}) -> Iter<i64>\n" + "    needs Alloc\n" * self.needs + "{\n" + "\n".join(lines) + "\n}\n"

    def new(self, of):
        self.count += 1
        return f"{of}{self.count}"

    def value(self):
        r = self.r
        some = [r.choice(self.values), r.choice(self.values), str(r.randint(0, 9))]
        some += [f"{v}[0]" for v in self.lists] + [f"all_of({v})" for v in self.lists] + [f"({s}.len as i64)" for s in self.texts]
        some += [f"f({r.choice(self.values)})"] * (2 * (self.takes == "f"))
        a, b = r.choice(some), r.choice(some)
        return r.choice([a, f"{a} +% {b}", f"{a} *% 3 -% {b}", f"({a} ^ {b})"])

    def steps(self, count, depth):
        r, lines, pad = self.r, [], "    " * depth
        known = len(self.values), len(self.lists), len(self.texts)
        for _ in range(count):
            what = r.choice(["yield", "yield", "yield", "let", "array", "if", "times"] + ["list", "list", "text", "other"] * self.needs + ["other"] * bool(self.others))
            if what == "yield":
                lines.append(f"{pad}yield {self.value()}")
            elif what == "let":
                x = self.new("x")
                lines.append(f"{pad}let {x} = {self.value()}")
                self.values.append(x)
            elif what == "array":
                a = self.new("a")
                lines.append(f"{pad}let {a} = [{', '.join(self.value() for _ in range(r.randint(2, 5)))}]")
                self.values.append(f"{a}[1]")
            elif what == "list":
                v = self.new("l")
                lines.append(f"{pad}{r.choice(['let', 'let', 'var'])} {v} = ones({r.choice(self.values)} & 3)")
                self.lists.append(v)
            elif what == "text":
                s = self.new("t")
                lines.append(f"{pad}let {s} = text({self.value()})")
                self.texts.append(s)
            elif what == "other" and self.others and depth < 3:
                x, g = self.new("y"), r.choice(self.others)
                self.values.append(x)
                inner = self.steps(r.randint(1, 2), depth + 1)
                self.values.pop()
                lines += [f"{pad}for {x} in {g.name}({self.values[0]} & 3) {{", f"{pad}    yield {x}", *inner, f"{pad}}}"]
            elif what in ("if", "times") and depth < 3:
                inner = self.steps(r.randint(1, 3), depth + 1)
                head = f"if {self.value()} & 1 == 0" if what == "if" else f"for {self.new('i')} in 0..{r.randint(1, 3)}"
                lines += [f"{pad}{head} {{", *inner, f"{pad}}}"]
        if depth > 1:
            del self.values[known[0]:], self.lists[known[1]:], self.texts[known[2]:]
        return lines


def use(r, k, generators):
    alloc = r.choice(["Heap {}", "Heap {}", "Arena(64.kib)", "Arena(64.kib)", ""])
    fit = [g for g in generators if alloc or not g.needs]
    if not fit:
        alloc, fit = "Heap {}", generators
    holds = ["plain", "plain", "array", "tuple", "bare", "closure", "way"] + ["held"] * 2 * bool(alloc)
    lines, reads = [], []

    def made(g):
        more = {"": "", "v": f", ones({r.randint(0, 6)})", "f": f", move |x| x *% {r.randint(2, 9)} {' +% extra' * bool(alloc)}"}[g.takes]
        return f"{g.name}({r.randint(0, 9)} +% n{more})"

    for i in range(r.randint(1, 3)):
        g, hold, x = r.choice(fit), r.choice(holds), f"h{i}"
        if hold == "plain":
            lines.append(f"var {x} = {made(g)}")
            reads.append(f"{x}.next()")
        elif hold == "array" and g.takes != "f":
            lines.append(f"var {x} = [{', '.join(made(g) for _ in range(3))}]")
            reads += [f"{x}[{j}].next()" for j in range(3)]
        elif hold == "tuple":
            lines.append(f"var {x} = ({made(g)}, {made(r.choice(fit))}, 7)")
            reads += [f"{x}.0.next()", f"{x}.1.next()"]
        elif hold == "bare":
            lines.append(f"var {x} = Bare {{ n: 3, it: {made(g)} }}")
            reads.append(f"{x}.it.next()")
        elif hold == "held":
            lines.append(f"var {x} = Held {{ it: {made(g)}, name: text({i}), n: 4 }}")
            reads.append(f"{x}.it.next()")
        elif hold == "way":
            lines.append(f"var {x} = Way.Has({made(g)})")
            reads.append(f"(match {x} {{ Has(mut it) => it.next(), Not => None }})")
        else:
            lines += [f"var {x}_it = {made(g)}", f"var {x} = || {x}_it.next()"]
            reads.append(f"{x}()")
    turns = r.randint(2, 9)
    r.shuffle(reads)
    steps = "\n".join(f"        s = s *% 31 +% ({x} else {{ {r.randint(0, 5)} }})" for x in reads)
    if r.random() < 0.3:
        g = r.choice(fit)
        lines.append(f"for x in {made(g)} {{ s = s *% 7 +% x }}")
    body = "\n".join(f"    {line}" for line in lines)
    first = f"    provide Alloc = {alloc}\n" if alloc else ""
    code = f"@noinline\nfn use{k}(n: i64) -> i64 {{\n{first}    let extra = n +% 1\n    var s = 1\n{body}\n    for turn in 0..{turns} {{\n{steps}\n    }}\n    s\n}}\n"
    n = r.randint(0, 9)
    known = f"@noinline\nfn known{k}() -> i64 {{ {'comptime ' if r.random() < 0.8 else ''}use{k}({n}) }}\n" if r.random() < 0.8 else f"const KNOWN{k}: i64 = use{k}({n})\n"
    asks = f"known{k}()" if known.startswith("@") else f"KNOWN{k}"
    return code + known, f'Out.println("{k} {{{asks}}} {{use{k}(n +% {n})}}")'


def program(seed):
    r = random.Random(seed)
    generators = []
    for k in range(r.randint(2, 5)):
        generators.append(Generator(r, k, generators))
    uses = [use(r, k, generators) for k in range(USES)]
    calls = "\n".join(f"    {call}" for _, call in uses)
    return HEAD + "\n".join(g.code for g in generators) + "\n" + "\n".join(code for code, _ in uses) + f"\n@noinline\nfn shown(n: i64)\n    needs Out\n{{\n{calls}\n}}\n\nfn main()\n    needs Out\n{{\n    shown(0)\n}}\n"


def judged(seed):
    file = KEEP / f"while_compiling_{seed}.dream"
    file.write_text(program(seed))
    ran = [subprocess.run([DREAM, "run", way, "--no-cache", file], capture_output=True, text=True, errors="replace", timeout=300) for way in WAYS]
    if "error E" in ran[0].stderr:
        return seed, "refused", re.sub(r"(?m)^.*(warning|also at).*\n", "", ran[0].stderr)[:700]
    for way, one in zip(WAYS, ran):
        wrong = [line for line in one.stdout.splitlines() if len({*line.split()[1:]}) != 1]
        said = [line[:300] for line in one.stderr.splitlines() if re.search("mistake|internal compiler error|panicked|laid out|fatal", line)]
        if one.returncode or wrong or said or one.stdout != ran[0].stdout or len(one.stdout.splitlines()) != USES:
            return seed, "differs", f"{way}: {wrong or said or one.stdout + one.stderr[-300:]}"
    file.unlink()
    return seed, "right", ""


def main():
    first, count = (int(a) for a in sys.argv[1:3])
    shutil.rmtree(KEEP, ignore_errors=True)
    KEEP.mkdir(parents=True)
    ends, told = collections.Counter(), []
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("DREAM_FUZZ_JOBS") or os.cpu_count())) as pool:
        for seed, end, why in pool.map(judged, range(first, first + count)):
            ends[end] += 1
            if end != "right":
                told.append(f"{KEEP}/while_compiling_{seed}.dream {end}: {why}")
    print(dict(ends))
    print("\n".join(told[:12]))
    sys.exit(bool(ends["differs"] or ends["refused"] * 4 > count))


main()
