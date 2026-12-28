import concurrent.futures
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-laws-"))
KEEP.mkdir(parents=True, exist_ok=True)
LAWS = 60
CALLS = 16
STARTS = {
    "u8": ["0", "1", "2", "3", "7", "128", "254", "255"],
    "i8": ["0", "1", "-1", "2", "-2", "127", "-127", "-128"],
    "u32": ["0", "1", "2", "31", "32", "u32.MAX", "u32.MAX - 1"],
    "i64": ["0", "1", "-1", "2", "7", "i64.MAX", "i64.MIN", "i64.MIN + 1"],
    "u64": ["0", "1", "2", "3", "63", "64", "u64.MAX", "u64.MAX - 1"],
    "[u8]": ["[]", "[0]", "[1, 0]", "[2, 1, 255]", "[7, 7, 7, 7]"],
    "Option<u8>": ["None", "Some(0)", "Some(1)", "Some(255)"],
    "bool": ["true", "false"],
}
WHOLE = ["u8", "i8", "u32", "i64", "u64"]


class Law:
    def __init__(self, r):
        self.r = r
        self.params = [(n, r.choice(list(STARTS))) for n in "abcd"[: r.randrange(1, 4)]]
        self.scope = list(self.params)
        self.lines = []
        for i in range(r.randrange(1, 4)):
            self.name(f"v{i}")
        self.claims = [self.claim() for _ in range(r.randrange(1, 3))]

    def of(self, t, only=None):
        return [n for n, x in only or self.scope if x == t]

    def number(self, t, d=2):
        r, names = self.r, self.of(t)
        if d == 0 or r.random() < 0.3:
            return r.choice(names) if names and r.random() < 0.7 else r.choice(STARTS[t][:5])
        lists, some = self.of("[u8]"), self.of("Option<u8>")
        ways = [lambda: f"({self.number(t, d - 1)} {r.choice(['+', '-', '*', '/', '%', '&', '|', '^', '+%', '-%', '+|', '-|'])} {self.number(t, d - 1)})"] * 5
        ways.append(lambda: f"(if {self.truth(d - 1)} {{ {self.number(t, d - 1)} }} else {{ {self.number(t, d - 1)} }})")
        ways.append(lambda: f"{r.choice(['min', 'max'])}({self.number(t, d - 1)}, {self.number(t, d - 1)})")
        ways.append(lambda: f"({self.number(t, d - 1)} {r.choice(['<<', '>>'])} {self.number('u32', d - 1)})")
        ways.append(lambda: f"({self.number(r.choice(WHOLE), d - 1)} as {t})")
        if t[0] == "i":
            ways.append(lambda: f"(-{self.number(t, d - 1)})")
            ways.append(lambda: f"{self.number(t, 0)}.abs()" if names else self.number(t, 0))
        if t == "u8" and lists:
            ways += [lambda: f"{r.choice(lists)}[{self.number('u64', d - 1)} as usize]"] * 3
        if t == "u8" and some:
            ways += [lambda: f"{r.choice(some)}.unwrap()"] * 2
            ways.append(lambda: f"(match {r.choice(some)} {{ Some(q) => {self.r.choice(['q - 1', 'q + 1', '9 / q', 'q'])}, None => 0 }})")
        return r.choice(ways)()

    def truth(self, d, only=None):
        r = self.r
        scope = only or self.scope
        t = r.choice([x for _, x in scope])
        x = r.choice(self.of(t, scope))
        if t == "bool":
            return r.choice([x, f"!{x}"])
        if t == "[u8]":
            others = [n for n, y in scope if y in ("u64", "u32", "u8")]
            most = f"{r.choice(others)} as usize" if others and r.random() < 0.7 else str(r.randrange(4))
            return f"{x}.len {r.choice(['<', '>', '>=', '!=', '=='])} {most}"
        if t == "Option<u8>":
            return f"{x} {r.choice(['==', '!='])} {r.choice(STARTS[t])}"
        others = [n for n in self.of(t, scope) if n != x]
        y = r.choice(others) if others and r.random() < 0.6 else r.choice(STARTS[t])
        return f"{x} {r.choice(['<', '<=', '>', '>=', '!=', '=='])} {y}"

    def claim(self):
        first = self.truth(0, self.params)
        return self.r.choice([first, first, f"({first} || {self.truth(0, self.params)})", f"({self.truth(0, self.params)} implies {first})"])

    def name(self, name):
        r = self.r
        t = r.choice(WHOLE)
        if r.random() < 0.15 and self.of("[u8]"):
            xs = r.choice(self.of("[u8]"))
            self.lines.append(f"let {name}: [u8] = {xs}[{r.randrange(3)}..{self.number('u64', 1)} as usize]")
            self.scope.append((name, "[u8]"))
            return
        how = r.choice(["let", "let", "let", "var", "ghost let"])
        self.lines.append(f"{how} {name}: {t} = {self.number(t, r.randrange(1, 4))}")
        if how != "ghost let":
            self.scope.append((name, t))


def text_of(laws, r, stated):
    out, calls = [], []
    for i, law in laws.items():
        said = "\n    ".join([*law.lines, *law.claims])
        listed = ", ".join(f"{n}: {t}" for n, t in law.params)
        given = ", ".join(n for n, _ in law.params)
        if stated:
            out.append(f"law l{i} {{\n    any {listed}\n    {said}\n}}")
        body = "\n".join(f"    if which == {k} {{ assert {c} by l{i}({given}) }}" if stated else f"    if !({c}) {{ Out.println(\"FALSE {i} {k}\") }}" for k, c in enumerate(law.claims))
        out.append(f"@noinline\nfn f{i}({listed}, which: u32) needs Out\n{{\n{body}\n}}")
        for _ in range(CALLS):
            calls.append(f"    f{i}({', '.join(r.choice(STARTS[t]) for _, t in law.params)}, 9)")
    out.append("fn main() needs Out {\n" + "\n".join(calls) + "\n}\n")
    return "\n".join(out)


def run(*args):
    try:
        p = subprocess.run([DREAM, *args], capture_output=True, text=True, timeout=120, cwd=KEEP, errors="replace")
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return None, ""


def owners(text):
    out, now = {}, None
    for at, line in enumerate(text.split("\n"), 1):
        m = re.match(r"(?:fn f|law l)(\d+)\b", line)
        now = int(m[1]) if m else None if line.startswith("fn main") else now
        out[at] = now
    return out


def batch(seed):
    r = random.Random(seed)
    laws = {i: Law(r) for i in range(LAWS)}
    state = r.getstate()
    name = f"laws{seed}"
    for _ in range(12):
        text = text_of(laws, r, True)
        (KEEP / f"{name}.dream").write_text(text)
        code, said = run("check", "--release", "--no-cache", "--emit=checks", f"{name}.dream")
        if code is None:
            return 0, 0, [f"endless {name}"]
        if code == 0:
            break
        errors = {int(m) for m in re.findall(rf"^{name}\.dream:(\d+):\d+: error", said, re.M)}
        for also in re.findall(r"also at ([\d:, ]+)", said):
            errors |= {int(x.split(":")[0]) for x in also.split(", ") if x.strip()}
        who = owners(text)
        bad = {who[e] for e in errors if who.get(e) is not None}
        if not bad:
            return 0, 0, [f"stopped {name}: {said[:300]}"]
        laws = {i: x for i, x in laws.items() if i not in bad}
        r.setstate(state)
    else:
        return 0, 0, []
    open_at = {int(m) for m in re.findall(rf"^{name}\.dream:(\d+):\d+ assert", said, re.M)}
    who, proven = owners(text), set()
    for at, line in enumerate(text.split("\n"), 1):
        m = re.match(r"    if which == (\d+) \{ assert ", line)
        if m and at not in open_at:
            proven.add((who[at], int(m[1])))
    r.setstate(state)
    (KEEP / f"{name}_run.dream").write_text(text_of(laws, r, False))
    code, said = run("run", "--no-cache", f"{name}_run.dream")
    if code != 0:
        return len(laws), len(proven), [f"stops {name}_run: {code} {said[-300:]}"]
    false = {(int(a), int(b)) for a, b in re.findall(r"^FALSE (\d+) (\d+)", said, re.M)}
    told = [f"FALSE PROOF {name}.dream: law l{i}: {laws[i].lines} so {laws[i].claims[k]}" for i, k in sorted(false & proven)]
    if not told and not os.environ.get("ALL"):
        for end in (".dream", "_run.dream"):
            (KEEP / f"{name}{end}").unlink(missing_ok=True)
    return len(laws), len(proven), told


def main():
    count, first, jobs = (int(x) for x in (sys.argv[1:4] + ["1", "1", "4"][len(sys.argv) - 1:]))
    all_laws = proven = 0
    bad = False
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        for laws, p, told in pool.map(batch, range(first, first + count)):
            all_laws, proven = all_laws + laws, proven + p
            for t in told:
                bad |= t.startswith("FALSE")
                print(t, flush=True)
    print(f"{count * LAWS} laws, {all_laws} proven, {proven} claims rest on them, kept in {KEEP}")
    sys.exit(bad)


main()
