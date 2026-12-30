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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-claims-behind-loops-"))
KEEP.mkdir(parents=True, exist_ok=True)
JOBS = int(os.environ.get("JOBS") or 6)
ASKED = "fn need(so: bool)\n    requires so\n{}\n"
TRIED = 'fn need(so: bool) { if !so { panic("the claim is false") } }\n'


def program(seed):
    r = random.Random(seed)
    names = [f"v{i}" for i in range(r.randint(3, 9))]
    first = [r.choice(["0usize", "0usize", "1usize", "n", "m"]) for _ in names]

    def step(at):
        x, y, z = (r.choice(names) for _ in range(3))
        return r.choice([
            f"{x} = {y}",
            f"{x} = {y}",
            f"{x} = min({y}, {z})",
            f"{x} = max({x}, {y})",
            f"if {x} < {y} {{ {x} += 1 }}",
            f"if xs[{at}] == {r.randint(0, 9)} {{ {x} = {y} }}",
            f"if xs[{at}] < 5 {{ {x} = {y} }} else {{ {x} = {z} }}",
            f"if {x} < 1000 {{ {x} += 1 }}",
            f"({x}, {y}) = ({y}, {x})" if x != y else f"{x} = {z}",
            f"{x} = 0",
        ])

    def steps(at, count, deep):
        return "".join(" " * deep + step(at) + "\n" for _ in range(count))

    x, y = r.sample(names, 2)
    claim = r.choice([f"{x} <= {y}", f"{x} <= n || {x} <= m || {x} <= 1000", "i <= j", f"{x} <= max(n, max(m, 1000))", f"s <= {x}", f"{x} >= s || {y} >= s"])
    leaves = r.choice(["", f"            if {r.choice(names)} == 9 {{ break }}\n"])
    return f"""{ASKED}
fn f(xs: [u8], n: usize, m: usize) -> usize
    requires n <= 1000 && m <= 1000
{{
    var i = 0usize
    var ({", ".join(names)}) = ({", ".join(first)})
    while i < xs.len
        decreases xs.len - i
    {{
        let s = {r.choice(names)}
{steps("i", r.randint(0, 4), 8)}        var j = i
        while j < xs.len
            decreases xs.len - j
        {{
{steps("j", r.randint(1, 4), 12)}{leaves}            {r.choice(["j += 1", "j = max(i, j) + 1", "j += 1 + xs[j] as usize % 2"])}
        }}
        need({claim})
        i = {r.choice(["i + 1", "max(i + 1, j)", "max(j, i) + 1"])}
    }}
    {names[0]}
}}
"""


def tried(text, seed):
    r = random.Random(seed)
    some = lambda: r.choice([0, 1, 2, 5, 1000, r.randint(0, 1000)])
    lists = [[r.choice([0, 1, 3, 5, 7, 9, r.randint(0, 255)]) for _ in range(r.randint(0, 12))] for _ in range(40)]
    calls = "".join(f"    sum = sum ^ f({xs}, {some()}, {some()})\n" for xs in lists)
    return text.replace(ASKED, TRIED) + f'\nfn main()\n    needs Out\n{{\n    var sum = 0usize\n{calls}    Out.println("{{sum}}")\n}}\n'


def look_at(seed):
    path = KEEP / f"claim_{seed}.dream"
    env = {**os.environ, "DREAM_DIAGNOSTICS": "short", "NO_COLOR": "1"}

    def dream(*how):
        return subprocess.run([DREAM, *how, "--no-cache", str(path)], capture_output=True, encoding="utf-8", errors="replace", timeout=100, env=env)

    text = program(seed)
    path.write_text(text + "\nfn main() {}\n", encoding="utf-8")
    said = dream("check")
    if [e for e in re.findall(r"error (E\d+)", said.stdout + said.stderr) if e != "E0700"]:
        return "BROKEN", seed, path, said.stdout[:300]
    if said.returncode:
        path.unlink()
        return "refused", seed, None, ""
    judged = dream("check", "--check-proofs")
    if judged.returncode:
        return "NOT JUDGED RIGHT", seed, path, judged.stderr[:300]
    path.write_text(tried(text, seed), encoding="utf-8")
    ran = dream("run")
    if "the claim is false" in ran.stderr:
        return "PROVEN AND FALSE", seed, path, ""
    if ran.returncode:
        return "BROKEN", seed, path, ran.stderr[:300]
    path.unlink()
    return "proven and never false", seed, None, ""


def main():
    counts = collections.Counter()
    part, parts = map(int, (os.environ.get("PART") or "0/10").split("/"))
    many = int(os.environ.get("MANY") or 100)
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for verdict, seed, path, why in pool.map(look_at, range(part * many, (part + 1) * many)):
            counts[verdict] += 1
            if verdict.isupper():
                print(verdict, seed, path, why)
    print(f"{sum(counts.values())} programs: {dict(counts)}")
    sys.exit(any(v.isupper() for v in counts))


main()
