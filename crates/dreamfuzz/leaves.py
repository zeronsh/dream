import collections
import concurrent.futures
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

os.environ["KEPT_IN"] = "Heap"
import kept

DREAM = os.environ.get("DREAM") or str(pathlib.Path(__file__).resolve().parents[2] / "target/fastrel/dream")
KEEP = pathlib.Path(tempfile.gettempdir()) / "dreamfuzz-leaves"
TESTS = 8
REPAIRS = 30
WORD = re.compile(r"[A-Za-z_]\w*")


class Gen(kept.Gen):
    def small(self, name):
        r = self.r
        self.gives = "String"
        self.owned, self.views, self.numbers, self.level, self.loops, self.floor, self.apart = [], ["given"], ["at"], 0, 0, 0, 0
        body = []
        if r.random() < 0.4:
            body.append(self.line("var held = holder(at)"))
            self.owned.append(("held", "Holder", 0))
        body += [self.statement(r.choice([1, 1, 2])) for _ in range(r.choice([1, 1, 2]))]
        ends = [self.line(f"sum = sum *% 31 +% {v}.sum()") for v, _, _ in self.owned] + [self.line(f"sum = sum *% 31 +% {v}.sum()") for v in self.views]
        head = f"\nfn {name}(at: usize, given: str, mut room: Room, mut sum: usize) -> String\n    fails Odd\n    needs Alloc, Log, Out, Io\n{{\n"
        head += "var chain: Ref<Link>? = None\nvar keep: Vec<move fn(usize) -> usize> = []\nvar seen: Vec<str> = []\n"
        tail = "for f in keep { sum = sum *% 31 +% f(3) }\nfor s in seen { sum = sum *% 31 +% s.sum() }\n"
        return kept.cat(head, *body, tail, *ends, "text(1)\n}\n")

    def program(self):
        parts = []
        for k in range(TESTS):
            parts.append(self.small(f"made{k}"))
            test = f'\ntest "{k}"\n{{\nprovide Alloc = Heap {{}}\nprovide Log = Lines {{}}\n'
            test += 'var room = Room { texts: [], by: Map.new(), last: word(1), seen: "", some: None }\nvar sum = 1usize\n'
            test += f'for i in 0..5usize {{\nmatch try made{k}(i, "given", mut room, mut sum) {{\nOk(r) => {{}}\nErr(e) => {{}}\n}}\n}}\n}}\n'
            parts.append(test)
        return kept.cat(kept.PRELUDE, *parts)


def said_of(path):
    env = {**os.environ, "DREAM_DIAGNOSTICS": "json"}
    said = subprocess.run([DREAM, "check", "--leaks", "--no-cache", str(path)], capture_output=True, text=True, timeout=120, env=env).stderr
    return [json.loads(line) for line in said.split("\n") if line.startswith("{")]


def left(said):
    found, test = {}, None
    for line in said.split("\n"):
        if line.startswith("FAILED "):
            test = line[7:].strip()
        elif test is not None and "never given back" in line:
            found.setdefault(test, []).append(line.strip())
    return found


def reached(text):
    parts, name = collections.defaultdict(list), None
    for at, line in enumerate(text.split("\n"), 1):
        if head := re.match(r'\s*(?:fn (\w+)|test "(\d+)")', line):
            name = head[1] or f'"{head[2]}"'
        elif re.match(r"(struct|enum|trait|impl|service|use|errors?) ", line):
            name = None
        if name:
            parts[name].append((at, set(WORD.findall(line))))
    calls = {n: set().union(*(w for _, w in lines)) & parts.keys() for n, lines in parts.items()}

    def lines_of(test):
        seen, open_ = set(), [f'"{test}"']
        while open_:
            n = open_.pop()
            if n not in seen:
                seen.add(n)
                open_ += calls.get(n, ())
        return {at for n in seen for at, _ in parts[n]}

    return lines_of


def judge(seed):
    path = KEEP / f"{seed}.dream"
    tree = Gen(seed).program()
    for _ in range(REPAIRS):
        text = kept.shown(tree)[0]
        path.write_text(text)
        said = said_of(path)
        wrong = [d for d in said if d["severity"] == "error"]
        if not wrong:
            break
        places = [f"error {d['message']}\n --> case.dream:{d['location']['line']}:{d['location']['column']}\n" for d in wrong if d.get("location")]
        if not kept.repaired(tree, "".join(places)):
            return seed, "rejected", " ".join(places)[:300], 0
    else:
        return seed, "rejected", "too often", 0
    lines = {d["location"]["line"] for d in said if d["code"] == "W0526"}
    ran = subprocess.run([DREAM, "test", str(path)], capture_output=True, text=True, timeout=120)
    said = ran.stdout + ran.stderr
    if not re.search(r"\d+ passed, \d+ failed", said):
        return seed, "failed", said[-400:], 0
    leaks, lines_of = left(said), reached(text)
    silent = [f'"{t}" leaves {made[0]}' for t, made in leaks.items() if not lines & lines_of(t)]
    other = [x for x in re.findall(r"^FAILED (.*)\n(?!panic: )", said, re.M) if x.strip() not in leaks]
    if silent or other:
        return seed, "failed", "; ".join(silent + [f"{x} fails" for x in other]), len(leaks)
    path.unlink()
    return seed, "agreed", "", len(leaks)


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: leaves.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    KEEP.mkdir(exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        results = list(pool.map(judge, range(first, first + count)))
    of = collections.Counter(how for _, how, _, _ in results)
    leaks = sum(n for _, _, _, n in results)
    print(f"{count} programs of {TESTS} tests: {of['agreed']} agreed, {of['rejected']} rejected, {of['failed']} failed; {leaks} tests leave something")
    for seed, _, said, _ in [x for x in results if x[1] == "rejected"][:3]:
        print(f"{seed} rejected: {' '.join(said.split())[:200]}")
    bad = [x for x in results if x[1] == "failed"]
    for seed, _, said, _ in bad[:20]:
        print(f"{KEEP / str(seed)}.dream: {said[:400]}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
