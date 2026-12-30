import collections
import concurrent.futures
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
os.environ.setdefault("DREAM_VERIFY", "1")
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-loops-with-more-variables-"))
KEEP.mkdir(parents=True, exist_ok=True)
JOBS = int(os.environ.get("JOBS") or 6)

CORES = {
    "either": ("(a, b) = (n, m)", "", "if xs[j] < 5 { a = b }", "a <= n || a <= m", "if xs[j] < 5 { a = b + 1 }"),
    "bounded": ("(a, b) = (0usize, n)", "", "if a < b { a += 1 }", "a <= b", "if a <= b { a += 1 }"),
    "behind": ("(a, b) = (0usize, 0usize)", "", "a = b\n            b += 1", "a <= b", "b = a\n            a += 1"),
    "lifted": ("(a, b) = (n, n)", "", "b = max(b, xs[j] as usize)", "a <= b", "b = min(b, xs[j] as usize)"),
    "least": ("(a, b) = (n, m)", "a = b", "a = min(a, b)", "a <= m", "a = max(a, b) + 1"),
    "ordered": ("(a, b) = (0usize, n)", "", "b = max(a, b)\n            a = b", "a <= b", "b = max(a, b)\n            a = b + 1"),
    "swapped": ("(a, b) = (n, n)", "", "(a, b) = (b, a)", "a <= n && b <= n", "(a, b) = (b + 1, a)"),
    "grown": ("(a, b) = (n, n)", "", "if b < 5000 { b += 1 }", "a <= b", "if b > 0 { b -= 1 }"),
}


def program(case):
    core, more, is_wrong, seed = case
    r = random.Random(seed)
    first, before, step, claim, wrong = CORES[core]
    names = [f"v{i}" for i in range(more)]
    own = [f"{n} = {r.choice(['0usize', '1usize', 'n', 'm'])}" for n in names]
    others = own[: more // 2] + [first] + own[more // 2 :]

    def beside(at, count):
        out = []
        for _ in range(count if names else 0):
            x, y, z = r.choice(names), r.choice([*names, "a", "b"]), r.choice([*names, "a", "b"])
            out.append(r.choice([f"{x} = {y}", f"{x} = min({y}, {z})", f"{x} = max({x}, {y})", f"if {x} < {y} {{ {x} += 1 }}", f"if xs[{at}] < 5 {{ {x} = {y} }} else {{ {x} = {z} }}", f"if {x} < 1000 {{ {x} += 1 }}"]))
        return out

    def lines(all, deep):
        return "\n".join(" " * deep + line for line in all if line)

    inner = [*beside("j", r.randint(0, 3)), wrong if is_wrong else step, *beside("j", r.randint(0, 3))]
    leaves = r.choice(["", f"if {r.choice([*names, 'b'])} == 9 {{ break }}"])
    return f"""fn need(so: bool)
    requires so
{{}}

fn f(xs: [u8], n: usize, m: usize) -> usize
    requires n <= 1000 && m <= 1000
{{
    var i = 0usize
{lines(["var " + o for o in others], 4)}
    while i < xs.len
        decreases xs.len - i
    {{
{lines([*beside("i", r.randint(0, 2)), before], 8)}
        var j = i
        while j < xs.len
            decreases xs.len - j
        {{
{lines([*inner, leaves], 12)}
            j += 1
        }}
        need({claim})
        i = max(i, j) + 1
    }}
    {" ^ ".join(["a", "b", *names])}
}}

fn main() {{}}
"""


def look_at(job):
    at, case = job
    path = KEEP / f"loop_{at}.dream"
    path.write_text(program(case), encoding="utf-8")
    env = {**os.environ, "DREAM_DIAGNOSTICS": "short", "NO_COLOR": "1"}
    said = subprocess.run([DREAM, "check", "--no-cache", str(path)], capture_output=True, encoding="utf-8", errors="replace", timeout=100, env=env)
    errors = re.findall(r"error (E\d+): (.*)", said.stdout + said.stderr)
    if [e for e in errors if e[0] != "E0700"] or bool(errors) != bool(said.returncode):
        return "BROKEN", case, path, errors[:1]
    verdict = ("refused rightly" if errors else "PROVEN WRONGLY") if case[2] else ("NOT PROVEN" if errors else "proven")
    if verdict.islower():
        path.unlink()
    return verdict, case, path, ""


def main():
    cases = [(core, more, is_wrong, seed) for core in CORES for more in range(13) for is_wrong in (False, True) for seed in range(20)]
    random.Random(7).shuffle(cases)
    part, parts = map(int, (os.environ.get("PART") or "0/1").split("/"))
    counts = collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for verdict, case, path, why in pool.map(look_at, list(enumerate(cases))[part::parts]):
            counts[verdict] += 1
            if verdict.isupper():
                print(verdict, case, path, why)
    print(f"{sum(counts.values())} programs: {dict(counts)}")
    sys.exit(any(v.isupper() for v in counts))


main()
