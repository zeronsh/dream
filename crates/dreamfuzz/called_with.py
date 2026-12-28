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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-called-with-"))
SITES = int(os.environ.get("SITES_IN_A_PROGRAM") or 30)
WIDTHS = [6, 8, 16, 24, 50]

HEAD = """struct Big { xs: [u32; WIDTH], k: u32 }
struct Inner { a: Big, many: Vec<Big>, text: String }
struct Deep { list: Vec<Big>, rows: [Big; 2], one: Big, two: Big, pair: (Big, Big), inner: Inner, some: Big?, n: u32 }

fn big(k: u32) -> Big { var b = Big { xs: [k; WIDTH], k }; b.xs[1] = k +% 1; b }

fn deep(k: u32) -> Deep
    needs Alloc
{
    Deep {
        list: [big(k), big(k + 1)],
        rows: [big(k + 2), big(k + 3)],
        one: big(k + 4),
        two: big(k + 5),
        pair: (big(k + 6), big(k + 7)),
        inner: Inner { a: big(k + 8), many: [big(k + 9), big(k + 10)], text: "ab".to_string() },
        some: Some(big(k + 11)),
        n: k,
    }
}

@noinline
fn seen(b: Big) -> u32 { b.k *% 7 +% b.xs[1] *% 31 +% b.xs[WIDTH - 1] }

@noinline
fn all_of(d: Deep) -> u32 {
    var t = d.n +% seen(d.one) +% seen(d.two) *% 3 +% seen(d.pair.0) *% 5 +% seen(d.pair.1) *% 7 +% seen(d.inner.a) *% 9
    for b in d.list { t = t *% 3 +% seen(b) }
    for b in d.rows { t = t *% 3 +% seen(b) }
    for b in d.inner.many { t = t *% 3 +% seen(b) }
    if d.some is Some(b) { t = t *% 3 +% seen(b) }
    t +% d.inner.text.len as u32
}

@noinline
fn itself(n: u32) -> u32 { n }

@noinline
fn overwrites(n: u32) -> u32 {
    var a = [n; 700]
    for mut x in mut a { x += n }
    a[7]
}
"""

LOOKS = {
    "Big": "seen(C)",
    "[Big; 2]": "seen(C[0]) *% 3 +% seen(C[1])",
    "(Big, Big)": "seen(C.0) *% 3 +% seen(C.1)",
    "[u32; WIDTH]": "C[1] *% 3 +% C[WIDTH - 1]",
    "Big?": "(if C is Some(y) { seen(y) } else { 4 })",
    "Vec<Big>": "(if C.len > 0 { seen(C[0]) } else { 5 }) +% C.len as u32",
    "String": "C.len as u32",
    "Inner": "seen(C.a) +% C.text.len as u32",
    "Deep": "all_of(C)",
}
PARTS = {"(Big, Big)": "C.0", "[Big; 2]": "C[1]", "Vec<Big>": "C[0]", "Inner": "C.a", "Deep": "C.one"}
COPIED = {"Big", "[Big; 2]", "(Big, Big)", "[u32; WIDTH]", "Big?"}
PLACES = [
    ("D.list[0]", "Big", ("list", "*")),
    ("D.list[1]", "Big", ("list", "*")),
    ("D.list", "Vec<Big>", ("list",)),
    ("D.list[1].xs", "[u32; WIDTH]", ("list", "*", "xs")),
    ("D.rows", "[Big; 2]", ("rows",)),
    ("D.rows[1]", "Big", ("rows", "*")),
    ("D.one", "Big", ("one",)),
    ("D.one.xs", "[u32; WIDTH]", ("one", "xs")),
    ("D.two", "Big", ("two",)),
    ("D.pair", "(Big, Big)", ("pair",)),
    ("D.pair.0", "Big", ("pair", "0")),
    ("D.pair.1", "Big", ("pair", "1")),
    ("D.inner", "Inner", ("inner",)),
    ("D.inner.a", "Big", ("inner", "a")),
    ("D.inner.many", "Vec<Big>", ("inner", "many")),
    ("D.inner.many[0]", "Big", ("inner", "many", "*")),
    ("D.inner.text", "String", ("inner", "text")),
    ("D.some", "Big?", ("some",)),
    ("D", "Deep", ()),
]
CHANGES = [
    ("D.list[0].k = 900", ("list", "*", "k")),
    ("D.list[1].xs[1] = 901", ("list", "*", "xs")),
    ("for mut x in mut D.list { x.k +%= 3; x.xs[1] = 5 }", ("list",)),
    ("D.list.clear()\nfor i in 5..8u32 { D.list.push(big(i)) }", ("list",)),
    ("D.list = [big(902); 9]", ("list",)),
    ("for i in 0..40u32 { D.list.push(big(i)) }", ("list",)),
    ("D.rows[1] = big(903)", ("rows", "*")),
    ("D.rows = [big(904); 2]", ("rows",)),
    ("D.one.k = 905", ("one", "k")),
    ("D.one.xs[1] = 906", ("one", "xs")),
    ("D.one = big(907)", ("one",)),
    ("D.two = big(908)", ("two",)),
    ("D.pair.0.k = 909", ("pair", "0", "k")),
    ("D.pair.1 = big(910)", ("pair", "1")),
    ("D.pair = (big(911), big(912))", ("pair",)),
    ("D.inner.a.k = 913", ("inner", "a", "k")),
    ("D.inner.many = [big(917), big(918)]", ("inner", "many")),
    ("D.inner.many[0] = big(914)", ("inner", "many", "*")),
    ("D.inner.text.push_str(\"cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd\")", ("inner", "text")),
    ("D.some = Some(big(915))", ("some",)),
    ("D.some = None", ("some",)),
    ("D.n +%= 1", ("n",)),
    ("D = deep(916)", ()),
]
READS = [("D.list.len as u32", ("list", "len")), ("seen(D.one)", ("one",)), ("seen(D.pair.1)", ("pair", "1")), ("seen(D.rows[0])", ("rows", "*")), ("D.n", ("n",)), ("seen(D.inner.a)", ("inner", "a"))]


def overlap(a, b):
    return all(x == y for x, y in zip(a, b))


class Site:
    def __init__(self, r, k):
        self.r, self.k = r, k
        self.owner = r.choice(["var", "var", "mut", "each", "within"])
        self.d = {"each": "x", "within": "w.0"}.get(self.owner, "d")
        text, self.type, self.path = r.choice(PLACES)
        self.given = text
        self.mode = r.choices(["", "mut ", "move "], [8, 3, 1])[0]
        if self.mode == "move " and self.type not in COPIED:
            self.mode = ""
        near = [c for c in CHANGES if overlap(c[1], self.path)]
        self.changes = r.sample(CHANGES, r.randrange(0, 3))
        if near and r.random() < 0.6:
            self.changes.append(r.choice(near))
        r.shuffle(self.changes)
        self.reads = r.sample(READS, r.randrange(0, 2))
        self.shape = r.choice(["plain", "plain", "inner", "outside", "twice_inside", "handed", "handed", "handed_last", "handed_on", "loop", "nested", "second"])
        self.part = self.type in PARTS and r.random() < 0.3
        self.late = r.random() < 0.3
        touched = [c[1] for c in self.changes]
        if self.mode == "mut ":
            touched = [t[: t.index("*")] if "*" in t and t[0] != "rows" else t for t in touched] + [x[1] for x in self.reads]
        self.meets = any(overlap(t, self.path) for t in touched)
        self.refused = self.meets and (self.mode == "mut " or self.mode == "" and self.type not in COPIED)

    def look(self, c):
        text = LOOKS[self.type].replace("C", c) if not self.part else "seen(p)"
        return text + (" +% overwrites(3)" if self.late else "")

    def body(self, d, c, inner=None):
        lines = [f"let p = {PARTS[self.type].replace('C', c)}"] if self.part else []
        lines += [inner] if inner else [x[0].replace("D", d) for x in self.changes]
        return "\n".join([*lines, " +% ".join([self.look(c), *(x[0].replace("D", d) for x in self.reads)])])

    def function(self, name, named):
        d, t = self.d, self.type
        given, before = self.given.replace("D", d), []
        if named and self.mode != "mut ":
            before = [f"let held = {given}"]
            given = "held"
        value = f"{'mut ' if self.mode == 'mut ' else ''}{given}"
        param = f"{self.mode}c: {t}"
        lines = []
        if self.shape == "inner":
            changing = "\n".join(x[0].replace("D", d) for x in self.changes) or "{}"
            lines = [f"let go = |{param}| {{", self.body(d, "c", f"let more = || {{\n{changing}\n}}\nmore()"), "}", *before, f"t = go({value})"]
        elif self.shape == "outside":
            changing = "\n".join(x[0].replace("D", d) for x in self.changes) or "{}"
            lines = [f"let more = || {{\n{changing}\n}}", f"let go = |{param}| {{", self.body(d, "c", "more()"), "}", *before, f"t = go({value})"]
        elif self.shape == "twice_inside":
            lines = ["let all = || {", f"let go = |{param}| {{", self.body(d, "c"), "}", *before, f"go({value})", "}", "t = all()"]
        elif self.shape in ("handed", "handed_last", "handed_on"):
            f = f"via{self.k}"
            args = f"go, {value}" if self.shape == "handed_last" else f"{value}, go"
            lines = [f"let go = |{param}| {{", self.body(d, "c"), "}", *before, f"t = {f}({args})"]
        elif self.shape == "loop":
            lines = [f"let go = |{param}| {{", self.body(d, "c"), "}", "for _ in 0..3 {", *before, f"t = t *% 13 +% go({value})", "}"]
        elif self.shape == "nested":
            lines = [f"let go = |{param}| {{", self.body(d, "c"), "}", *before, f"t = itself(go({value}))"]
        elif self.shape == "second":
            lines = [f"let go = |n: u32, {param}| {{", self.body(d, "c"), "}", *before, f"t = go(t, {value})"]
        else:
            lines = [f"let go = |{param}| {{", self.body(d, "c"), "}", *before, f"t = go({value})"]
        k = self.k * 20 + 100
        start = {"var": [f"var d = deep({k})"], "mut": [], "each": [f"var ds: Vec<Deep> = [deep({k})]", "for mut x in mut ds {"], "within": [f"var w = (deep({k}), 1u32)"]}[self.owner]
        end = {"each": ["t = t *% 17 +% all_of(x)", "}"], "within": ["t = t *% 17 +% all_of(w.0)"]}.get(self.owner, ["t = t *% 17 +% all_of(d)"])
        text = "\n".join(["var t = 0u32", *start, *lines, *end, "t"])
        params = "mut d: Deep" if self.owner == "mut" else ""
        inside = "".join(f"    {x}\n" for x in text.split("\n"))
        return f"@noinline\nfn {name}({params}) -> u32\n    needs Alloc\n{{\n{inside}}}\n"

    def helper(self):
        if not self.shape.startswith("handed"):
            return ""
        f, t, m = f"via{self.k}", self.type, self.mode
        given = {"": "c", "mut ": "mut c", "move ": "move c"}[m]
        params = [f"{m}c: {t}", f"f: fn({m}{t}) -> u32"]
        if self.shape == "handed_last":
            params.reverse()
        call = f"f({given})"
        if self.shape == "handed_on":
            return f"@noinline\nfn {f}n({', '.join(params)}) -> u32 {{ {call} }}\n@noinline\nfn {f}({', '.join(params)}) -> u32 {{ {f}n({given}, f) }}\n"
        return f"@noinline\nfn {f}({', '.join(params)}) -> u32 {{ {call} }}\n"


def written(sites, width, both):
    text, owner = [HEAD], []
    count = lambda: sum(x.count("\n") for x in text)
    main = ""
    for s in sites:
        text.append(s.helper())
        begin = count()
        for name in [f"f{s.k}", f"n{s.k}"][: 1 + both]:
            text.append(s.function(name, name[0] == "n"))
            if s.owner == "mut":
                main += f"    var d{name} = deep({s.k * 20 + 100})\n"
            main += f"    Out.println(\"{s.k} {{{name}({f'mut d{name}' if s.owner == 'mut' else ''})}}\")\n"
        owner.append((begin, count(), s))
    text.append(f"fn main()\n    needs Alloc, Out\n{{\n{main}}}\n")
    return "".join(text).replace("WIDTH", str(width)), owner


def ran(words):
    done = subprocess.run([str(w) for w in words], capture_output=True, text=True, timeout=300)
    return done.returncode, done.stdout, done.stderr


def refused(said, path, owner):
    lines = {int(x) for x in re.findall(re.escape(path.name) + r":(\d+):\d+: error E050", said)}
    blocks = [x for x in re.split(r"^(?=\S)", said, flags=re.M) if ": error E050" in x]
    lines |= {int(x) for block in blocks for more in re.findall(r"^  also at (.*)$", block, re.M) for x in re.findall(r"(\d+):\d+", more)}
    return [s for a, b, s in owner if any(a < x <= b for x in lines)]


def judge(seed):
    KEEP.mkdir(parents=True, exist_ok=True)
    r = random.Random(seed)
    width = r.choice(WIDTHS)
    sites = [Site(r, k) for k in range(SITES)]
    path = KEEP / f"c{seed}.dream"
    bad = lambda what: (0, 0, 0, f"{path}: {what}")
    try:
        wrong = [s for s in sites if s.refused]
        fine = [s for s in sites if not s.refused]
        text, owner = written(wrong, width, False)
        path.write_text(text)
        if wrong:
            said = ran([DREAM, "check", "--no-cache", path])[2]
            if "internal compiler error" in said:
                return bad(said[:600])
            told = refused(said, path, owner)
            left = [f"f{s.k}" for s in wrong if s not in told]
            if left:
                return bad(f"accepted, though the closure uses what it is given as `mut` or changes what it is lent: {left[:4]}")
        text, _ = written(fine, width, True)
        path.write_text(text)
        said = None
        for mode in [[], ["-O"], ["-O", "--small"], ["--interp"]]:
            code, now, err = ran([DREAM, "run", "--no-cache", *mode, path])
            if code:
                return bad(f"{mode} ends with {code}: {next((x for x in err.splitlines() if 'error' in x or 'undefined' in x or 'panic' in x), err[:300])}")
            lines = now.splitlines()
            other = [a for a, b in zip(lines[::2], lines[1::2]) if a != b]
            if other or len(lines) != 2 * len(fine):
                return bad(f"{mode}: with a name for what is given something else comes out: {other[:4]}")
            if now != (said := said or now):
                return bad(f"{mode}: {next(f'{a} is {b}' for a, b in zip(said.splitlines(), lines) if a != b)}")
        path.unlink()
        return len(fine), sum(s.meets for s in fine), len(wrong), None
    except subprocess.TimeoutExpired:
        return bad("never ends")


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: called_with.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        all = list(pool.map(judge, range(first, first + count)))
    bad = [x[3] for x in all if x[3]]
    print(f"{count} programs, {sum(x[0] for x in all)} calls, {sum(x[1] for x in all)} of them of closures that change what they are given, {sum(x[2] for x in all)} refused: {len(bad)} programs wrong")
    print("\n".join(bad[:12]))
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
