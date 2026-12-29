import collections
import concurrent.futures
import os
import pathlib
import random
import shutil
import subprocess
import sys
import tempfile

os.environ.setdefault("DREAM_VERIFY", "1")

HERE = pathlib.Path(__file__).resolve().parent
DREAM = os.environ.get("DREAM") or str(HERE.parents[1] / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or pathlib.Path(tempfile.gettempdir()) / "dreamfuzz-behind-conditions")
FUNCTIONS = 40
LONGEST = 100
QEMU, NODE = shutil.which("qemu-aarch64"), shutil.which("node")
ARM, WASM = "--target=aarch64-linux", "--target=wasm32-wasi"
HERE_WAYS = [["-O"], ["-O", "--cpu=x86-64-v2"], ["-O", "--cpu=x86-64-v3"], ["-O", "--cpu=skylake"], ["-O", "--cpu=native"], ["--small"]]
OTHER_WAYS = [["-O", ARM]] * bool(QEMU) + [["-O", WASM], ["-O", WASM, "--cpu=wasm-relaxed"]] * bool(NODE)
INTS = ["u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64"]
FLOATS = ["f32", "f64"]
BITS = {"u8": 8, "i8": 8, "u16": 16, "i16": 16, "u32": 32, "i32": 32, "u64": 64, "i64": 64, "f32": 32, "f64": 64}


def number(r, of):
    if of in FLOATS:
        return r.choice(["0.0", "1.5", "10.0", "-3.0"])
    if of[0] == "u":
        return str(r.choice([0, 1, 5, 20, 20, 30, 100, 200, 2 ** (BITS[of] - 1)]))
    return str(r.choice([0, 1, -1, 5, 20, -20, 30, 100, -100]))


class Function:
    def __init__(self, r, k):
        self.r, self.k = r, k
        self.x = r.choice(["u8", "i8", *INTS, *INTS[:4], *FLOATS])
        self.y = self.x if r.random() < 0.6 else r.choice(INTS + FLOATS)
        self.z = r.choice(INTS + FLOATS)
        self.sums = [self.sum_type() for _ in range(r.choice([1, 1, 1, 2, 2, 3]))]
        self.of_products = r.random() < 0.3
        if self.of_products:
            self.x, self.y, self.z = (r.choice(["i16", "i16", "u16", "u8", "i8"]) for _ in range(3))
            self.sums = [r.choice(["i32", "i32", "u32", "i64"]) for _ in self.sums]

    def sum_type(self):
        if self.x in FLOATS:
            return self.r.choice([self.x, self.x, "f64"])
        return self.r.choice(["i32", "u32", "i64", "u64", "i32", "i64", self.x, self.r.choice(INTS + FLOATS)])

    def read(self, of):
        name = self.r.choice("xxxxyyz")
        have = {"x": self.x, "y": self.y, "z": self.z}[name]
        if have in FLOATS and of not in FLOATS:
            name, have = "x", self.x
        if have in FLOATS and of not in FLOATS:
            return f"((x > 0.0) as {of})"
        return name if have == of else f"({name} as {of})"

    def product(self):
        r, n = self.r, self.r.randrange(len(self.sums))
        of = self.sums[n]
        a, b = self.read(of), self.read(of)
        return f"s{n} = s{n} {r.choice(['+%', '+%', '+%', '-%'])} {r.choice([f'({a} *% {b})', f'({a} *% {b})', f'({a} *% {a})', f'({a} *% {r.choice([3, 5, 7, 100])})'])}"

    def term(self, of, depth=1):
        r, a = self.r, self.read(of)
        if of in FLOATS:
            b = self.read(of)
            return r.choice([a, a, f"({a} * {b})", f"({a} * {a})", f"({a} - {b})", f"min({a}, {b})", f"({a} * 0.5)", "1.0"])
        b = self.read(of)
        c = r.choice([2, 3, 3, 5, 7, 9, 100])
        made = [a, f"({a} *% {c})", f"({a} *% {c})", f"({a} *% {b})", f"({a} *% {b})", f"({a} *% {a})", f"({a} +% {b})", f"({a} -% {b})", f"({a} & 15)", f"({a} >> 1)", f"(({a} +% {b} +% 1) >> 1)", f"min({a}, {b})", f"max({a}, {b})", f"(max({a}, {b}) -% min({a}, {b}))", f"({a} ^ {b})", "1"]
        if depth and r.random() < 0.3:
            return f"({self.term(of, 0)} {r.choice(['+%', '-%', '*%', '^'])} {self.term(of, 0)})"
        return r.choice(made)

    def step(self):
        r = self.r
        if self.of_products and r.random() < 0.9:
            return self.product()
        if r.random() < 0.2:
            k = r.randrange(2)
            of = ["i32", self.x][k]
            to = ["whole", "part"][k]
            value = self.term(of)
            return f"{to}[k] = {value}" if of in FLOATS or r.random() < 0.6 else f"{to}[k] = {to}[k] {r.choice(['+%', '^', '-%'])} {value}"
        n = r.randrange(len(self.sums))
        of, value = self.sums[n], None
        value = self.term(of)
        if of in FLOATS:
            return r.choice([f"s{n} += {value}", f"s{n} += {value}", f"s{n} -= {value}", f"s{n} = min(s{n}, {value})", f"s{n} = max(s{n}, {value})"])
        return r.choice([*[f"s{n} = s{n} {op} {value}" for op in ("+%", "+%", "+%", "+%", "-%", "^", "|", "&", "*%")], f"s{n} = min(s{n}, {value})", f"s{n} = max(s{n}, {value})", f"s{n} = s{n} +% 1"])

    def question(self):
        r = self.r
        name = r.choice("xxxyyz")
        of = {"x": self.x, "y": self.y, "z": self.z}[name]
        cc = r.choice(["<", ">=", ">", "<=", "==", "!="])
        first = f"{name} {cc} {number(r, of)}"
        if self.x == self.y and r.random() < 0.2:
            first = f"x {cc} y"
        if r.random() < 0.08:
            first = f"k {r.choice(['&', '%'])} {r.choice([1, 3])} == 0"
        return first

    def asked(self):
        r = self.r
        return r.choice([self.question(), self.question(), f"{self.question()} && {self.question()}", f"{self.question()} || {self.question()}"])

    def text(self):
        r = self.r
        steps = [self.step() for _ in range(r.choice([0, 0, 0, 1]))]
        for _ in range(r.choice([1, 1, 1, 2])):
            inside = [self.step() for _ in range(r.choice([1, 1, 1, 2]))]
            block = "\n".join(inside)
            way = r.randrange(12)
            if way < 4:
                steps.append(f"if {self.asked()} {{\n{block}\n}}")
            elif way < 6:
                steps.append(f"if {self.asked()} {{\n{block}\n}} else {{\n{self.step()}\n}}")
            elif way < 9:
                steps += [f"if {self.asked()} {{ continue }}", block]
            elif way == 9:
                steps.append(f"if {self.asked()} {{\n{self.step()}\nif {self.question()} {{\n{block}\n}}\n}}")
            elif way == 10:
                steps += [f"if {self.question()} && k > {r.choice([5, 17, 40, 64])} {{ break }}", block]
            else:
                steps.append(block)
        if r.random() < 0.2:
            steps.append(self.step())
        start = [r.choice(["0", "1", "7"]) if of not in FLOATS else r.choice(["0.0", "2.5"]) for of in self.sums]
        body = "\n".join(steps)
        lists = "xs: [{0.x}], ys: [{0.y}], zs: [{0.z}]".format(self)
        return f"""@noinline
fn f{self.k}({lists}, mut whole: [i32], mut part: [{self.x}]) -> u64 {{
{"".join(f"var s{n}: {of} = {start[n]}{chr(10)}" for n, of in enumerate(self.sums))}
for k in 0..min(xs.len, min(ys.len, min(zs.len, min(whole.len, part.len)))) {{
let (x, y, z) = (xs[k], ys[k], zs[k])
{body}
}}
var all = 0u64
{"".join(f"all = all *% 31 +% {bits(f's{n}', of)}{chr(10)}" for n, of in enumerate(self.sums))}all
}}
"""

    def call(self):
        item = lambda of, by, off: f"item_{of}(k *% {by} +% {off} +% round)"
        lists = "\n".join(f"let {n}s: Vec<{of}> = (0..{LONGEST}usize).iter().map(|k| {item(of, by, off)}).collect()" for n, of, by, off in [("x", self.x, 37, 0), ("y", self.y, 11, 5), ("z", self.z, 23, 9)])
        return f"""@noinline
fn call{self.k}() -> u64
    needs Alloc
{{
var all = 0u64
for round in 0usize..2 {{
{lists}
for n in 0..{LONGEST + 1}usize {{
var whole = [3i32; {LONGEST}]
var part = [{"3" if self.x not in FLOATS else "3.0"}{self.x if self.x not in FLOATS else ""}; {LONGEST}]
let first = if n % 3 == 0 {{ n / 3 }} else {{ 0 }}
all = all *% 31 +% f{self.k}(xs[first..n], ys[first..n], zs[first..n], mut whole[first..n], mut part[first..n])
for x in whole {{ all = all *% 31 +% x as u64 }}
for x in part {{ all = all *% 31 +% {bits("x", self.x)} }}
}}
}}
all
}}
"""


def bits(name, of):
    return f"{name} as u64" if of not in FLOATS else f"((if {name} == 0.0 {{ 0.0 }} else {{ {name} as f64 }}).to_bits())"


ITEMS = "".join(
    f"fn item_{of}(k: usize) -> {of} {{ {body} }}\n"
    for of, body in {
        **{of: f"if k % 13 == 0 {{ {of}.MAX -% (k % 5) as {of} }} else if k % 17 == 0 {{ {of}.MIN }} else {{ (k *% 7 % 90) as {of} {'-% 30' if of[0] == 'i' else ''} }}" for of in INTS},
        "f32": "((k *% 7 % 90) as f32 - 30.0) * 0.5",
        "f64": "((k *% 7 % 90) as f64 - 30.0) * 0.25",
    }.items()
)


def program(seed):
    r = random.Random(seed)
    made = [Function(r, k) for k in range(FUNCTIONS)]
    shown = "".join(f'Out.println("{k} {{call{k}()}}")\n' for k in range(FUNCTIONS))
    return ITEMS + "".join(f.text() + f.call() for f in made) + f"fn main()\n    needs Alloc, Out\n{{\n{shown}}}\n"


def ways(seed):
    if os.environ.get("CONDITIONS_EVERYWHERE"):
        return HERE_WAYS + OTHER_WAYS
    r = random.Random(~seed)
    return r.sample(HERE_WAYS, 3) + r.sample(OTHER_WAYS, min(1, len(OTHER_WAYS)))


def judged(seed):
    folder = KEEP / f"conditions_{seed}"
    folder.mkdir()
    (folder / "main.dream").write_text(program(seed))
    plain = None
    for way in [["--debug"], *ways(seed)]:
        out = folder / ("main.wasm" if WASM in way else "main.out")
        built = subprocess.run([DREAM, "build", "-j2", "--no-cache", *way, "main.dream", "-o", out], cwd=folder, capture_output=True, text=True, errors="replace", timeout=300)
        if built.returncode != 0 or "made a mistake" in built.stderr:
            return seed, "refused" if plain is None else "differs", f"{way}: {built.stderr[:500]}"
        by = [QEMU, "-cpu", "max"] if ARM in way else [NODE, "--no-warnings", str(HERE / "wasi.mjs")] if WASM in way else []
        ran = subprocess.run([*by, out], capture_output=True, text=True, errors="replace", timeout=300)
        out.unlink()
        if ran.returncode != 0:
            return seed, "refused" if plain is None else "differs", f"{way}: {ran.returncode} {ran.stderr[:300]}"
        if plain is None:
            plain = ran.stdout
        elif ran.stdout != plain:
            wrong = [a.split()[0] for a, b in zip(plain.splitlines(), ran.stdout.splitlines()) if a != b]
            return seed, "differs", f"{way}: " + " ".join(f"f{n}" for n in wrong)
    shutil.rmtree(folder)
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
                told.append(f"{KEEP}/conditions_{seed}/main.dream {end}: {why}")
    print(dict(ends))
    print("\n".join(told[:12]))
    sys.exit(bool(ends["differs"] or ends["refused"]))


main()
