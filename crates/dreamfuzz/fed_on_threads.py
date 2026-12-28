import concurrent.futures as cf
import os
import pathlib
import random
import subprocess
import sys
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM", str(ROOT / "target/debug/dream"))
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP", ROOT / "target/fed_on_threads"))
MODES = [["--debug"], ["-O"], ["--small"]]
HEAD = """use std.thread.threads

struct S { a: String, n: usize }

@noinline
fn text(n: usize) -> String needs Alloc { "a text that is owned {n}" }
fn some(n: usize) -> S needs Alloc { S { a: text(n), n } }
fn texts(n: usize) -> Vec<String> needs Alloc { var v: Vec<String> = []; for i in 0..n { v.push(text(i)) }; v }
fn structs(n: usize) -> Vec<S> needs Alloc { var v: Vec<S> = []; for i in 0..n { v.push(some(i)) }; v }
fn lists(n: usize) -> Vec<Vec<String>> needs Alloc { var v: Vec<Vec<String>> = []; for i in 0..n { v.push([text(i), text(i + 1)]) }; v }
fn on_another(f: once fn()) { threads(|mut t| { t.start(|| f()) }) }
fn handed_on(f: once fn()) { on_another(|| f()) }
fn beside(f: once fn(), g: once fn()) { threads(|mut t| { t.start(|| f()); g() }) }
fn each_of<T>(give: fn() -> T?, see: fn(T) -> usize) -> usize { var n = 0usize; while give() is Some(s) { n += see(s) }; n }
fn dropped<T>(give: fn() -> T?, most: usize) -> usize { var n = 0usize; for i in 0..most { let _ = give(); n += 1 }; n }
fn asked<T>(give: fn() -> T?) -> T? { let _ = give(); give() }
"""
KINDS = {
    "String": ("texts", "{0}.len", lambda i: len(f"a text that is owned {i}")),
    "S": ("structs", "({0}.a.len + {0}.n)", lambda i: len(f"a text that is owned {i}") + i),
    "Vec<String>": ("lists", "({0}.len + {0}[1].len)", lambda i: 2 + len(f"a text that is owned {i + 1}")),
}


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.made = 0

    def fresh(self, of):
        self.made += 1
        return f"{of}{self.made}"

    def source(self, lines):
        r = self.r
        kind = r.choice(list(KINDS))
        maker, seen, model = KINDS[kind]
        count, name, give = r.randrange(20, 400), self.fresh("v"), self.fresh("give")
        lines.append(f"var {name} = {maker}({count})")
        lines.append(f"let {give} = || {name}.pop()")
        for _ in range(r.randrange(3)):
            outer = self.fresh("give")
            lines.append(f"let {outer} = || {r.choice([f'{give}()', f'{{ let x = {give}(); x }}'])}")
            give = outer
        return {"give": give, "left": list(range(count)), "seen": seen, "model": model}

    def use(self, s):
        r = self.r
        give, left, seen, model = s["give"], s["left"], s["seen"], s["model"]
        x, k = self.fresh("x"), r.randrange(1, 30)
        passed = r.choice([give, f"|| {give}()"])

        def taken(n):
            out = [left.pop() for _ in range(min(n, len(left)))]
            return sum(model(i) for i in out)

        match r.randrange(8):
            case 0:
                return f"while {give}() is Some({x}) {{ sum += {seen.format(x)} }}", taken(len(left))
            case 1:
                return f"for i in 0..{k} {{ if {give}() is Some({x}) {{ sum += {seen.format(x)} }} }}", taken(k)
            case 2:
                return f"sum += each_of({passed}, |{x}| {seen.format(x)})", taken(len(left))
            case 3:
                taken(k)
                return f"sum += dropped({passed}, {k})", k
            case 4:
                taken(1)
                return f"if asked({passed}) is Some({x}) {{ sum += {seen.format(x)} }}", taken(1)
            case 5:
                taken(k)
                return f"for i in 0..{k} {{ let _ = {give}() }}", 0
            case 6:
                taken(1)
                return f"{{ var {x} = {give}(); {x} = {give}(); if {x} is Some(y) {{ sum += {seen.format('y')} }} }}", taken(1)
            case _:
                kept = self.fresh("kept")
                return f"{{ let {kept} = [{give}(), {give}()]; for {x} in {kept} {{ if {x} is Some(y) {{ sum += {seen.format('y')} }} }} }}", taken(2)

    def program(self):
        r = self.r
        lines, total = [], 0
        sources = [self.source(lines) for _ in range(r.randrange(1, 4))]
        lines += ["var sum = 0usize", "var wrong = 0usize", "var held: Vec<String> = []"]
        for turn in range(r.randrange(1, 5)):
            uses = [self.use(r.choice(sources)) for _ in range(r.randrange(1, 4))]
            total += sum(u[1] for u in uses)
            body = "; ".join(u[0] for u in uses)
            here = f"for i in 0..{r.choice([50, 400, 3000])} {{ held.push(text(i)) }}"
            lines.append(
                r.choice(
                    [
                        f"on_another(|| {{ {body} }})",
                        f"handed_on(|| {{ {body} }})",
                        f"beside(|| {{ {body} }}, || {{ {here} }})",
                        f"threads(|mut t| {{ t.start(|| {{ {body} }}); {here} }})",
                        f"threads(|mut t| {{ t.start(|| {{ {body} }}) }})",
                        body,
                    ]
                )
            )
            lines.append(f"for i in 0..held.len {{ if held[i] != text(i) {{ wrong += 1 }} }}")
            lines.append("held.clear()")
        for s in sources:
            if r.random() < 0.5:
                use, value = self.use(s)
                lines.append(use)
                total += value
        inner = "\n    ".join(line for part in lines for line in part.split("\n"))
        return f'{HEAD}\nfn main() needs Out {{\n    provide Alloc = Heap {{}}\n    {inner}\n    Out.println("{{sum}} {{wrong}}")\n}}\n', f"{total} 0"


def judge(seed):
    text, right = Gen(seed).program()
    path = KEEP / f"{seed}.dream"
    path.write_text(text)
    for mode in MODES:
        done = subprocess.run([DREAM, "run", "--no-cache", *mode, str(path)], capture_output=True, text=True, timeout=120)
        if done.returncode and "error E" in done.stderr:
            return seed, "refused", done.stderr[:300]
        if done.returncode or done.stdout.strip() != right:
            return seed, "failed", f"{path} {mode}: {done.returncode} {done.stdout.strip()} for {right} {done.stderr[:200]}"
    path.unlink()
    return seed, "agreed", ""


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: fed_on_threads.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    KEEP.mkdir(parents=True, exist_ok=True)
    with cf.ThreadPoolExecutor(jobs) as pool:
        results = list(pool.map(judge, range(first, first + count)))
    counts = {how: sum(r[1] == how for r in results) for how in ("agreed", "refused", "failed")}
    print(", ".join(f"{n} {how}" for how, n in counts.items()))
    for r in results:
        if r[1] == "failed":
            print(r[2])
    refused = [r for r in results if r[1] == "refused"]
    for r in refused[:3]:
        print(r[0], r[2])
    sys.exit(counts["failed"] > 0)


if __name__ == "__main__":
    main()
