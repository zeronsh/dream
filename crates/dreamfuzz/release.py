import collections
import concurrent.futures
import io
import json
import os
import pathlib
import random
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import urllib.request
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-release-"))
JOBS = int(os.environ.get("DREAM_JOBS") or os.cpu_count())
SECONDS = 900
FOLDERS = ["tests/run", "tests/prove", "tests/programs", "tests/guide", "tests/std", "tests/heaps", "tests/trusted", "tests/fail", "examples", "bench", "apps", "packages"]
MORE_WORK = 1.02
WORDS = {"u8": 8, "u16": 16, "u32": 32, "u64": 64, "usize": 64, "i32": 32, "i64": 64}


def git(*args):
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, check=True).stdout


def compiler_of(tag):
    place = ROOT / "target/release" / tag
    if not (place / "dream").exists():
        place.mkdir(parents=True, exist_ok=True)
        packed = urllib.request.urlopen(f"https://github.com/zeronsh/dream/releases/download/{tag}/dream-x86_64-linux.tar.gz").read()
        with tarfile.open(fileobj=io.BytesIO(packed)) as t:
            (place / "new").write_bytes(t.extractfile("dream").read())
        (place / "new").chmod(0o755)
        (place / "new").rename(place / "dream")
    return str(place / "dream")


def programs(folder):
    out = []
    for name in FOLDERS:
        for at, folders, files in os.walk(folder / name):
            at = pathlib.Path(at)
            if "dream.toml" in files and "main.dream" not in files:
                out.append(at)
                folders.clear()
                continue
            sources = sorted(f for f in files if f.endswith(".dream"))
            if "main.dream" in sources:
                out.append(at / "main.dream")
                folders[:] = [f for f in folders if any((at / f).rglob("main.dream"))]
            else:
                out += [at / f for f in sources if re.search(r"^(?:pub )?fn main\b", (at / f).read_text(errors="replace"), re.M)]
    return sorted(str(p.relative_to(folder)) for p in out)


def size(p):
    parts = [p] if p.is_file() and p.name != "main.dream" else (p if p.is_dir() else p.parent).rglob("*.dream")
    return sum(f.stat().st_size for f in parts)


class Shapes:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.out = []

    def word(self, t, w, m, other, d):
        r = self.r
        if d == 0:
            return r.choice([w, w, m, other])
        a, b = self.word(t, w, m, other, d - 1), self.word(t, w, m, other, r.randrange(d))
        by = r.choice([1, 2, WORDS[t] // 2, WORDS[t] - 1])
        return r.choice([
            f"({a} & {b})", f"({a} | {b})", f"({a} ^ {b})", f"({a} & ~{m})", f"({a} << {by})", f"({a} >> {by})", f"({a} +% {b})", f"({a} & {r.choice([1, 7, 15, 127])})",
            f"(if up {{ {a} }} else {{ {b} }})", f"(if {w} == {other} {{ {a} }} else {{ {b} }})", f"({a} / {r.choice([2, 8, 10])})", f"({a} % {r.choice([2, 8, 10])})",
        ])

    def one(self, i):
        r = self.r
        t = r.choice(list(WORDS))
        shown = self.word(t, "w", "m", "k", r.randrange(1, 4))
        size = r.choice(["now.list.len == was.list.len", "was.list.len == now.list.len"])
        rest = r.choice([
            "(forall a in 0..now.list.len: a != b implies now.list[a] == was.list[a])",
            "(forall a in 0..now.list.len: now.list[a] == if a == b { word } else { was.list[a] })",
            "(forall a in 0..b: now.list[a] == was.list[a]) && (forall a in b + 1..now.list.len: now.list[a] == was.list[a])",
        ])
        mask = r.choice([f"if up {{ low as {t} }} else {{ high as {t} }}", f"low as {t}", f"(low as {t}) & (high as {t})"])
        written = re.sub(r"\bw\b", "self.list[b]", shown)
        named = r.random() < 0.4
        code = f"let w = self.list[b]\n        self.list[b] = {shown}" if named else f"self.list[b] = {written}"
        after = r.choice(["", "self.count = self.count +% 1\n        ", "if up { self.count = 0 }\n        "])
        last = r.choice(["        assert only{0}(self, was, b, put{0}(was.list[b], m, k, up))", "        assert self.list[b] == put{0}(was.list[b], m, k, up)\n        assert only{0}(self, was, b, self.list[b])"]).format(i)
        ensures = r.random() < 0.3
        self.out.append(f"""struct S{i} {{ list: Vec<{t}> = [], count: u64 = 0 }}

ghost fn put{i}(w: {t}, m: {t}, k: {t}, up: bool) -> {t} {{ {shown} }}

ghost fn only{i}(now: S{i}, was: S{i}, b: usize, word: {t}) -> bool {{
    {size} && b < now.list.len && now.list[b] == word && {rest}
}}

impl S{i} {{
    fn go(mut self, b: usize, low: usize, high: usize, k: {t}, up: bool)
        requires b < self.list.len{f'''
        ensures self.list.len == old(self.list.len) && (forall a in 0..self.list.len: a != b implies self.list[a] == old(self.list)[a])''' if ensures else ''}
    {{
        ghost let was = self
        let m = {mask}
        {after}{code}
{last}
    }}
}}
""")

    def claims(self, i):
        r = self.r
        t = r.choice(list(WORDS))
        a, b = (self.word(t, "w", "m", "k", r.randrange(1, 3)) for _ in range(2))
        said = r.choice([
            f"{a} & {b} <= {b}", f"({a} | {b}) >= {a}", f"({a} ^ {b}) ^ {b} == {a}", f"{a} & ~{a} == 0", f"({a} & 7) < 8", f"{a} >> 1 == {a} / 2", f"{a} % 8 == {a} & 7",
            f"{a} == {b} implies {a} & w == {b} & w", f"{a} & 12 == 4 implies {a} & 4 == 4", f"({a} & 1) + ({b} & 1) <= 2",
        ])
        given = "w >= 0 && m >= 0 && k >= 0"
        self.out.append(f"ghost fn known{i}(w: {t}, m: {t}, k: {t}, up: bool)\n    requires {given}\n    ensures {said}\n{{}}\n")

    def text(self):
        for i in range(24):
            self.one(i)
        for i in range(40):
            self.claims(i)
        self.out.append("fn main() {}\n")
        return "\n".join(self.out)


Seen = collections.namedtuple("Seen", "errors other open work asked gave_up seconds")


def look(dream, folder, name):
    start = time.time()
    try:
        p = subprocess.run([dream, "check", "--release", "--no-cache", "--emit=checks", "--json", name], cwd=folder, capture_output=True, text=True, errors="replace", timeout=SECONDS)
        said = p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        said = f"{name}:0:0: error E0000: takes more than {SECONDS} seconds"
    said = said.replace(f"{folder}/", "")
    errors, other = set(), set()
    for line in said.split("\n"):
        if m := re.match(r"(\S+?):(\d+:\d+): error ([A-Z]\d+): (.*)$", line):
            at, code, what = f"{m[1]}:{m[2]}", m[3], m[4]
        elif line.startswith('{"severity":"error"'):
            d = json.loads(line)
            l = d["location"] or {"file": name, "line": 0, "column": 0}
            at, code, what = f"{l['file']}:{l['line']}:{l['column']}", d["code"] or "E0000", d["message"]
        else:
            continue
        (errors if code.startswith("E07") else other).add((at, code, what))
    open_at = set(re.findall(r"^(\S+:\d+:\d+) ([a-z ]+): ", said, re.M))
    counted = re.search(r"^solver +(\d+) questions +(\d+) given up +(\d+) work", said, re.M)
    asked, gave_up, work = (int(x) for x in counted.groups()) if counted else (0, 0, 0)
    return Seen(errors, other, open_at, work, asked, max(gave_up, said.count("ran out of budget")) if counted else said.count("ran out of budget"), time.time() - start)


def main():
    told = [a for a in sys.argv[1:] if "=" not in a]
    options = dict(a.split("=", 1) for a in sys.argv[1:] if "=" in a)
    tag = options.get("tag") or git("tag", "--sort=-v:refname", "--list", "v*").decode().split()[0]
    old = options.get("old") or compiler_of(tag)
    made, first = int(options.get("made", 40)), int(options.get("first", 1))
    sides = [KEEP / "old", KEEP / "new"]
    shutil.rmtree(KEEP, ignore_errors=True)
    sides[0].mkdir(parents=True)
    if made < 1 or not options.get("only"):
        with tarfile.open(fileobj=io.BytesIO(git("archive", tag, *FOLDERS, "std"))) as t:
            t.extractall(sides[0], filter="data")
        for trail in sides[0].rglob("dream.proofs"):
            trail.unlink()
    names = programs(sides[0]) if not options.get("only") else []
    generated = sides[0] / "generated"
    generated.mkdir()
    for seed in range(first, first + made):
        (generated / f"shapes{seed}.dream").write_text(Shapes(seed).text())
    for maker in ("claims", "laws") if made else ():
        subprocess.run([sys.executable, str(ROOT / f"crates/dreamfuzz/{maker}.py"), str(made), str(first), str(JOBS)], env={**os.environ, "DREAM": old, "DREAM_FUZZ_KEEP": str(generated), "ALL": "1"}, stdout=subprocess.DEVNULL)
    names += sorted(f"generated/{p.name}" for p in generated.glob("*.dream") if not p.name.endswith("_run.dream"))
    names = [n for n in names if not told or any(t in n for t in told)]
    shutil.copytree(sides[0], sides[1], symlinks=True)
    sizes = {n: size(sides[0] / n) for n in names}
    names.sort(key=lambda n: -sizes[n])
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        both = [(n, pool.submit(look, old, str(sides[0]), n), pool.submit(look, DREAM, str(sides[1]), n)) for n in names]
        both = [(n, a.result(), b.result()) for n, a, b in both]
    lost = won = refused = 0
    totals = [[0, 0, 0, 0.0], [0, 0, 0, 0.0]]
    heavier = []
    for n, a, b in both:
        if a.other != b.other:
            refused += 1
            if not n.startswith("tests/fail/"):
                print(f"differs {n}: {sorted(a.other ^ b.other)[:2]}")
            continue
        errors_before, errors_now = {e[0] for e in a.errors}, {e[0] for e in b.errors}
        gone = [f"{at} {code} {what}".strip() for at, code, what in sorted(b.errors) if at not in errors_before]
        if not b.errors or not gone:
            gone += [f"{at} {what}" for at, what in sorted(b.open - a.open) if not a.errors and len(b.open) > len(a.open)]
        if n.startswith("tests/fail/") and len(b.errors) <= len(a.errors):
            gone = []
        lost += len(gone)
        won += len(errors_before - errors_now) + (len(a.open - b.open) if not b.errors and not a.errors else 0)
        for g in gone:
            print(f"LOST {n}: {g}")
        for t, x in zip(totals, (a, b)):
            for i, v in enumerate((x.work, x.asked, x.gave_up, x.seconds)):
                t[i] += v
        if a.work and b.work > a.work * 1.5 + 20000:
            heavier.append((b.work - a.work, n, a.work, b.work))
    for more, n, before, now in sorted(heavier, reverse=True)[:20]:
        print(f"heavier {n}: {before} to {now}")
    for what, t in zip((options.get("old", tag), "this one"), totals):
        print(f"{what}: work {t[0]}, questions {t[1]}, given up {t[2]}, {t[3]:.0f} s")
    print(f"{len(names)} programs, {refused} that only one of the two accepts, {won} won, {lost} lost, kept in {KEEP}")
    grown = totals[0][0] and totals[1][0] > totals[0][0] * MORE_WORK
    if grown:
        print(f"GROWN: the solver works {totals[1][0] / totals[0][0]:.3f} times as much")
    sys.exit(bool(lost or grown))


main()
