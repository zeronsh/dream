import concurrent.futures as cf
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile
import time

os.environ.setdefault("DREAM_VERIFY", "1")

HEAD = """use std.alloc.{Arena, Heap}
use std.option.Option

trait Seen { fn seen(self, h: u64) -> u64 }
fn mix(h: u64, x: u64) -> u64 { (h ^ x) *% 1099511628211 ^ h >> 29 }

@noinline
fn dirty(n: usize)
    needs Alloc
{
    var blocks: Vec<Vec<u8>> = []
    for i in 1..9usize { blocks.push([255; n * i + 1]) }
}
@noinline
fn sum<T: Seen>(list: [T]) -> u64 {
    var h = 7u64
    for x in list { h = x.seen(h) }
    h
}
@noinline
fn pushed<T: Copy + Default>(n: usize) -> Vec<T>
    needs Alloc
{
    var all: Vec<T> = []
    for _ in 0..n { all.push(T.default()) }
    all
}
@noinline
fn many<T: Copy + Default>(n: usize) -> Vec<T> needs Alloc { [T.default(); n] }
@noinline
fn named<T: Copy + Default>(n: usize) -> Vec<T>
    needs Alloc
{
    let one = T.default()
    [one; n]
}
@noinline
fn longer<T: Copy + Default>(mut list: Vec<T>, n: usize) needs Alloc { list.resize(n, T.default()) }
@noinline
fn over<T: Copy + Default>(mut list: [T]) { list.fill(T.default()) }
"""
NUMBERS = ["u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64", "usize", "f32", "f64", "bool", "char"]
BITS = {"u8": 8, "i8": 8, "u16": 16, "i16": 16, "u32": 32, "i32": 32, "u64": 64, "i64": 64, "usize": 64}
MASK = (1 << 64) - 1


class Program:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.types = {}
        self.items = []
        self.roots = []
        self.count = 0

    def name(self, letter):
        self.count += 1
        return f"{letter}{self.count}"

    def number(self, t, plain):
        r = self.r
        zero = plain or r.random() < 0.93
        if t == "bool":
            return ("false", 0, True) if zero else ("true", 1, False)
        if t == "char":
            return ("'\\0'", 0, True) if zero else ("'a'", 97, False)
        if t[0] == "f":
            if zero:
                return r.choice(["0.0", "0"]), 0, True
            return r.choice([("-0.0", 1 << 63 if t == "f64" else 1 << 31, False), ("2.0", 0x4000000000000000 if t == "f64" else 0x40000000, False)])
        if zero:
            named = self.name("N")
            if r.random() < 0.15:
                self.items.append(f"const {named}: {t} = {r.choice(['0', '3 - 3', '5 * 0', '1 >> 1'])}")
                return named, 0, True
            return "0", 0, True
        return "3", 3, False

    def any_type(self, depth):
        r = self.r
        kind = r.random()
        if depth <= 0 or kind < 0.42:
            return r.choice(NUMBERS)
        if kind < 0.56:
            return ("array", self.any_type(depth - 1), r.choice([1, 2, 3, 5, 9, 16]))
        if kind < 0.66:
            return ("tuple", tuple(self.any_type(depth - 1) for _ in range(r.randint(2, 4))))
        if kind < 0.76:
            return ("option", self.any_type(depth - 1))
        if kind < 0.84:
            return self.enum(depth)
        return self.struct(depth)

    def shown(self, t):
        if isinstance(t, str):
            return t
        if t[0] == "array":
            return f"[{self.shown(t[1])}; {t[2]}]"
        if t[0] == "tuple":
            return f"({', '.join(self.shown(x) for x in t[1])})"
        return f"Option<{self.shown(t[1])}>"

    def of_std(self, t):
        if isinstance(t, str):
            return self.types[t]["std"] if t in self.types else (0, True)
        if t[0] == "array":
            inner = self.of_std(t[1])
            return [inner[0]] * t[2], inner[1]
        if t[0] == "tuple":
            parts = [self.of_std(x) for x in t[1]]
            return [p[0] for p in parts], together(p[1] for p in parts)
        return None, self.none_is_zeros(t)

    def none_is_zeros(self, t):
        return None

    def value(self, t, depth=0):
        r = self.r
        if r.random() < 0.3 and self.has_default(t):
            v = self.of_std(t)
            return (f"{self.shown(t)}.default()" if isinstance(t, str) else f"default<{self.shown(t)}>()"), v[0], v[1]
        if isinstance(t, str):
            if t not in self.types:
                return self.number(t, depth > 3)
            known = self.types[t]
            if known["kind"] == "enum":
                v = r.choice(known["variants"])
                parts = [self.value(x, depth + 1) for x in v[1]]
                text = f"{t}.{v[0]}" + (f"({', '.join(p[0] for p in parts)})" if parts else "")
                return text, (v[2], [p[1] for p in parts]), None if all(p[2] is not False for p in parts) and v[2] == 0 else False if any(p[2] is False for p in parts) else None
            parts = [(f, self.value(x, depth + 1)) for f, x in known["fields"]]
            text = f"{t} {{ {', '.join(f'{f}: {p[0]}' for f, p in parts)} }}"
            return text, [p[1] for _, p in parts], together(p[2] for _, p in parts)
        if t[0] == "array":
            if r.random() < 0.7 or t[2] > 5:
                v = self.value(t[1], depth + 1)
                return f"[{v[0]}; {t[2]}]", [v[1]] * t[2], v[2]
            parts = [self.value(t[1], depth + 1) for _ in range(t[2])]
            return f"[{', '.join(p[0] for p in parts)}]", [p[1] for p in parts], together(p[2] for p in parts)
        if t[0] == "tuple":
            parts = [self.value(x, depth + 1) for x in t[1]]
            return f"({', '.join(p[0] for p in parts)})", [p[1] for p in parts], together(p[2] for p in parts)
        if r.random() < 0.5:
            return "None", None, None
        v = self.value(t[1], depth + 1)
        return f"Some({v[0]})", ("some", v[1]), None if v[2] is not False else False

    def has_default(self, t):
        if t == "char" or isinstance(t, str) and t in self.types and self.types[t]["std"] is None:
            return False
        return isinstance(t, str) or t[0] == "option" or all(self.has_default(x) for x in (t[1] if t[0] == "tuple" else [t[1]]))

    def enum(self, depth):
        name = self.name("E")
        variants = []
        for i in range(self.r.randint(1, 4)):
            parts = [] if i == 0 and self.r.random() < 0.6 else [self.any_type(depth - 1) for _ in range(self.r.randint(0, 2))]
            variants.append((f"V{i}", parts, i))
        self.items.append(f"enum {name} {{ {', '.join(v + (('(' + ', '.join(self.shown(p) for p in ps) + ')') if ps else '') for v, ps, _ in variants)} }}")
        self.types[name] = {"kind": "enum", "variants": variants, "std": None}
        self.show(name)
        self.give_default(name)
        return name

    def struct(self, depth):
        name = self.name("S")
        fields = [(f"f{i}", self.any_type(depth - 1)) for i in range(self.r.randint(1, 8))]
        self.types[name] = {"kind": "struct", "fields": fields, "std": None}
        if self.r.random() < 0.5:
            wants = [(f, t, None if self.has_default(t) and self.r.random() < 0.4 else self.value(t)) for f, t in fields]
            self.items.append(f"@derive(Default)\nstruct {name} {{ {', '.join(f'{f}: {self.shown(t)}' + ('' if v is None else f' = {v[0]}') for f, t, v in wants)} }}")
            made = [self.of_std(t) if v is None else (v[1], v[2]) for _, t, v in wants]
            self.types[name]["std"] = [m[0] for m in made], together(m[1] for m in made)
            self.show(name)
            return name
        self.items.append(f"struct {name} {{ {', '.join(f'{f}: {self.shown(t)}' for f, t in fields)} }}")
        self.show(name)
        self.give_default(name)
        return name

    def give_default(self, name):
        r = self.r
        text, value, zeros = self.value(name)
        way = r.randint(0, 4)
        if way == 0:
            self.items.append(f"const C{name}: {name} = {text}")
            text = f"C{name}"
        elif way == 1:
            self.items.append(f"fn make{name}() -> {name} {{ {text} }}")
            text = f"make{name}()"
        elif way == 2:
            text = f"{{\n        let made = {text}\n        made\n    }}"
        elif way == 3 and self.types[name]["kind"] == "struct":
            f, t = r.choice(self.types[name]["fields"])
            if isinstance(t, str) and t in NUMBERS:
                self.items.append(f"const B{name}: {name} = {text}")
                v = self.number(t, False)
                at = [x[0] for x in self.types[name]["fields"]].index(f)
                value = [v[1] if i == at else x for i, x in enumerate(value)]
                zeros = None if zeros is not False or v[2] else False
                self.items.append(f"fn with{name}(x: {t}) -> {name} {{ {name} {{ {f}: x, ..B{name} }} }}")
                text = f"with{name}({v[0]})"
        self.items.append(f"impl Default for {name} {{\n    fn default() -> {name} {text if text[0] == '{' else '{ ' + text + ' }'}\n}}")
        self.types[name]["std"] = value, zeros

    def show(self, name):
        known = self.types[name]
        if known["kind"] == "struct":
            body = "\n        ".join(["var h = h"] + [self.looked(f"self.{f}", t, i) for i, (f, t) in enumerate(known["fields"])] + ["h"])
        else:
            arms = []
            for v, parts, i in known["variants"]:
                names = [f"p{k}" for k in range(len(parts))]
                inner = "; ".join([f"h = mix(h, {i + 1})"] + [self.looked(n, t, k).replace("\n", " ") for k, (n, t) in enumerate(zip(names, parts))])
                arms.append(f"{name}.{v}{'(' + ', '.join(names) + ')' if parts else ''} => {{ {inner} }}")
            body = "var h = h\n        match self {\n            " + "\n            ".join(arms) + "\n        }\n        h"
        self.items.append(f"impl Seen for {name} {{\n    fn seen(self, h: u64) -> u64 {{\n        {body}\n    }}\n}}")

    def looked(self, at, t, n):
        if isinstance(t, str):
            if t in self.types:
                return f"h = {at}.seen(h)"
            as_bits = {"bool": f"if {at} {{ 1 }} else {{ 0 }}", "char": f"{at} as u32 as u64", "f32": f"{at}.to_bits() as u64", "f64": f"{at}.to_bits()", "u64": at}.get(t, f"{at} as u64")
            return f"h = mix(h, {as_bits})"
        x = f"x{len(at)}_{n}"
        if t[0] == "array":
            return f"for {x} in {at} {{ {self.looked(x, t[1], n)} }}"
        if t[0] == "tuple":
            return "; ".join(self.looked(f"{at}.{i}", p, n) for i, p in enumerate(t[1]))
        return f"if {at} is Some({x}) {{ h = mix(h, 5); {self.looked(x, t[1], n)} }} else {{ h = mix(h, 6) }}"

    def write(self):
        roots = [self.struct(self.r.randint(1, 3)) if self.r.random() < 0.85 else self.enum(2) for _ in range(5)]
        lines = []
        self.expected = []
        for name in roots:
            value, zeros = self.types[name]["std"]
            written = self.r.choice([(f"{name}.default()", value)] + [self.value(name)[:2]] * 2)
            n = self.r.choice([1, 2, 3, 7, 40, 600, 5000])
            keep = self.r.randint(0, n)
            to = self.r.choice([n, n + 1, 2 * n + 1, 5 * n, 9 * n + 70])
            alloc = self.r.choice(["Heap {}", "Arena.new(4096)", "Arena.new(1 << 20)"])
            self.expected += [f"{name} pushed", f"{name} many", f"{name} named", f"{name} written", f"{name} resized", f"{name} filled", f"{name} fixed"]
            sums = [self.sum(name, [(value, n)])] * 3 + [self.sum(name, [(written[1], n)]), self.sum(name, [(value, to)]), self.sum(name, [(written[1], keep), (value, n - keep)]), self.sum(name, [(written[1], 4)])]
            self.expected = self.expected[:-7] + [f"{a} {b}" for a, b in zip(self.expected[-7:], sums)]
            lines.append(f"""{{
        provide Alloc = {alloc}
        dirty(size_of_{name}() * {min(n, 700)})
        Out.println("{name} pushed {{sum(pushed<{name}>({n}))}}")
        Out.println("{name} many {{sum(many<{name}>({n}))}}")
        Out.println("{name} named {{sum(named<{name}>({n}))}}")
        var written: Vec<{name}> = [{written[0]}; {n}]
        Out.println("{name} written {{sum(written)}}")
        dirty(size_of_{name}() * 3)
        var grown = many<{name}>({n})
        longer(mut grown, {to})
        Out.println("{name} resized {{sum(grown)}}")
        over(mut written[{keep}..])
        Out.println("{name} filled {{sum(written)}}")
        let fixed: [{name}; 4] = [{written[0]}; 4]
        Out.println("{name} fixed {{sum(fixed)}}")
    }}""")
            self.items.append(f"fn size_of_{name}() -> usize {{ {self.r.choice([8, 24, 100])} }}")
        self.roots = [(name, self.types[name]["std"][1]) for name in roots]
        items = "\n".join(self.items)
        return f"{HEAD}fn default<T: Default>() -> T {{ T.default() }}\n{items}\n\nfn main()\n    needs Out\n{{\n    " + "\n    ".join(lines) + "\n}\n"

    def sum(self, t, runs):
        h = 7
        for value, n in runs:
            for _ in range(n):
                h = self.seen(t, value, h)
        return h

    def seen(self, t, v, h):
        if isinstance(t, str):
            if t not in self.types:
                return mix(h, v)
            known = self.types[t]
            if known["kind"] == "struct":
                for (_, x), y in zip(known["fields"], v):
                    h = self.seen(x, y, h)
                return h
            h = mix(h, v[0] + 1)
            for x, y in zip(known["variants"][v[0]][1], v[1]):
                h = self.seen(x, y, h)
            return h
        if t[0] == "array":
            for y in v:
                h = self.seen(t[1], y, h)
            return h
        if t[0] == "tuple":
            for x, y in zip(t[1], v):
                h = self.seen(x, y, h)
            return h
        return mix(h, 6) if v is None else self.seen(t[1], v[1], mix(h, 5))


def mix(h, x):
    return ((h ^ x) * 1099511628211 & MASK) ^ h >> 29


def together(all_):
    all_ = list(all_)
    return False if any(x is False for x in all_) else None if any(x is None for x in all_) else True


def one(job):
    dream, seed, folder, modes = job
    p = Program(seed)
    text = p.write()
    path = pathlib.Path(folder) / f"{seed}.dream"
    path.write_text(text)
    wants = "\n".join(p.expected) + "\n"
    wrong = []
    for mode in modes:
        if mode == "--interp":
            ran = subprocess.run([dream, "run", "--interp", "--no-cache", path], capture_output=True, text=True, stdin=subprocess.DEVNULL)
        else:
            program = pathlib.Path(folder) / f"{seed}{mode}"
            built = subprocess.run([dream, "build", mode, "--no-cache", "--emit=ir", "-o", program, path], capture_output=True, text=True, stdin=subprocess.DEVNULL)
            if built.returncode != 0:
                wrong.append(f"{mode}: no program: {(built.stderr or built.stdout)[:400]}")
                continue
            ran = subprocess.run([program], capture_output=True, text=True, stdin=subprocess.DEVNULL)
            program.unlink()
            if mode == "--debug":
                for name, zeros in p.roots:
                    made = re.search(rf'\nfunc @"[^"]*\.many<{name}>".*?\n}}', built.stdout, re.S)
                    if zeros is not None and (made is None or ("vec_zeroed" in made[0]) != zeros):
                        wrong.append(f"{name} is {'' if zeros else 'not '}all zeros and `many` was told something else")
        if ran.returncode != 0 or ran.stdout != wants:
            first = next((f"{a} instead of {b}" for a, b in zip(ran.stdout.splitlines(), wants.splitlines()) if a != b), ran.stderr[:300])
            wrong.append(f"{mode}: {ran.returncode} {first}")
    if not wrong:
        path.unlink()
    return seed, wrong, sum(z is True for _, z in p.roots), sum(z is False for _, z in p.roots)


def main():
    dream, seconds, seed = sys.argv[1], float(sys.argv[2]), int(sys.argv[3])
    programs = int(os.environ.get("DREAM_FUZZ") or 10**9)
    modes = (os.environ.get("MODES") or "-O,--debug,--small,--interp").split(",")
    folder = os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-lists-of-defaults-")
    pathlib.Path(folder).mkdir(parents=True, exist_ok=True)
    end = time.time() + seconds
    jobs = int(os.environ.get("JOBS") or 6)
    done = zeros = others = red = 0
    with cf.ThreadPoolExecutor(jobs) as pool:
        while time.time() < end and done < programs:
            step = min(programs - done, jobs * 4)
            for at, wrong, z, o in pool.map(one, [(dream, seed + done + i, folder, modes) for i in range(step)]):
                zeros, others = zeros + z, others + o
                if wrong:
                    red += 1
                    print(f"seed {at}:", *wrong, sep="\n  ", flush=True)
            done += step
    print(f"{done} programs from {seed}, {zeros} types that are all zeros, {others} that are not, {red} wrong")
    sys.exit(red > 0 or zeros == 0 or others == 0)


if __name__ == "__main__":
    main()
