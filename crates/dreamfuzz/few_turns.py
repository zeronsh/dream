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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or pathlib.Path(tempfile.gettempdir()) / "dreamfuzz-few-turns")
FUNCTIONS = 40
WAYS = ["-O", "--small"]
TYPES = ["u8", "u32", "u64", "i16", "i64"]


def loop(r, body, depth):
    i = "ij"[depth]
    first = r.choice([0, 0, 1, 2, 7, 2**63 - 1])
    turns = r.choice([1, 1, 2, 2, 3, 5])
    way = r.randrange(7)
    if way < 2:
        return f"for {i} in {first}u64..={first + turns - 1}u64 {{", "}"
    if way == 2:
        return f"for {i} in {first}u64..{first + turns}u64 {{", "}"
    if way == 3:
        return f"for {i} in ({first}u64..{first + turns}u64).rev() {{", "}"
    if way == 4:
        return f"for {i} in {first}u64..{first}u64 +% n {{", "}"
    if way == 5:
        return f"for {i} in 0u64..=n {{", "}"
    return f"var {i} = {first}u64\nloop {{\n{i} = {i} +% 1\nif {i} > {first + turns} {{ break }}", "}"


def body(r, length, depth):
    at = "ij"[:depth + 1]
    places = ["k", "k", f"(k + 1) % {length}", *[f"({i} % {length}) as usize" for i in at]]
    read = lambda: f"(xs[{r.choice(places)}] as u64)"

    def value():
        what = r.choice(["s", "last", "before", "x", "x", r.choice(at), "7u64", "n", "(last ^ s)", read()])
        return what + r.choice(["", "", "", " *% 31", " >> 1", f" +% {r.choice(at)}"])

    def step():
        return r.choice([f"s = s *% 31 +% ({value()})", f"last = ({value()}) +% ({value()})", "before = last", "last = x", "before = x", "before = s", "s = s *% 31 +% last", "s = s +% before", f"last = {value()}", f"xs[{r.choice(places)}] = ({value()}) as {{type}}"])

    def question():
        return r.choice(["last > before", "x > 40", "last == x", "before != x", f"{r.choice(at)} == {r.choice([1, 2, 8])}", "s & 1 == 0", f"{read()} == x", "x == 0 || last > 50"])

    steps = [step() for _ in range(r.randint(1, 5))]
    for _ in range(r.choice([0, 0, 1, 1, 2])):
        leaves = r.choice(["break", "continue", step(), step(), f"{step()}\n}} else {{\n{step()}"])
        steps.insert(r.randint(0, len(steps)), f"if {question()} {{\n{leaves}\n}}")
    if depth == 0 and r.random() < 0.25:
        steps.insert(r.randint(0, len(steps)), whole(r, length, 1))
    return "\n".join([f"let x = {read()}", *steps])


def whole(r, length, depth):
    head, end = loop(r, None, depth)
    return f"{head}\n{body(r, length, depth)}\n{end}"


def function(r, k):
    of, length = r.choice(TYPES), r.choice([5, 9, 13, 19])
    loops = "\n".join(whole(r, length, 0) for _ in range(r.choice([1, 1, 1, 2])))
    text = f"""@noinline
fn f{k}(mut xs: [{of}], n: u64, k: usize) -> u64 {{
var s = {r.choice([0, 1])}u64
var last = {r.choice([0, 5])}u64
var before = {r.choice([0, 3])}u64
{loops}
s *% 31 +% last *% 7 +% before
}}
""".replace("{type}", of)
    calls = "".join(f'Out.println("{k} {{f{k}(mut all[4..{4 + length}], {r.randint(0, 6)}, {r.randrange(length)})}}")\n' for _ in range(2))
    return text, f"{{\nvar all: Vec<{of}> = (0..32usize).iter().map(|i| (i *% 7 % 120) as {of}).collect()\n{calls}}}\n"


def program(seed):
    r = random.Random(seed)
    made = [function(r, k) for k in range(FUNCTIONS)]
    return "\n".join(text for text, _ in made) + "\nfn main()\n    needs Alloc, Out\n{\n" + "".join(call for _, call in made) + "}\n"


def judged(seed):
    file = KEEP / f"few_turns_{seed}.dream"
    file.write_text(program(seed))
    ran = [subprocess.run([DREAM, "run", way, "--no-cache", file], capture_output=True, text=True, errors="replace", timeout=300) for way in ["--debug", *WAYS]]
    plain = ran[0]
    if plain.returncode != 0:
        return seed, "refused", re.sub(r"(?m)^.*(warning|also at).*\n", "", plain.stderr)[:600]
    for way, other in zip(WAYS, ran[1:]):
        if (other.returncode, other.stdout) != (0, plain.stdout) or "made a mistake" in other.stderr:
            lines = zip(plain.stdout.splitlines(), other.stdout.splitlines())
            functions = sorted({"f" + a.split()[0] for a, b in lines if a != b})
            said = [line[:300] for line in other.stderr.splitlines() if "mistake" in line or "internal compiler error" in line or "panicked" in line]
            return seed, "differs", f"{way}: {functions or said or other.returncode}"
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
                told.append(f"{KEEP}/few_turns_{seed}.dream {end}: {why}")
    print(dict(ends))
    print("\n".join(told[:12]))
    sys.exit(bool(ends["differs"] or ends["refused"]))


main()
