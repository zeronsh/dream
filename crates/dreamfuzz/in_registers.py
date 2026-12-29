import concurrent.futures
import os
import pathlib
import random
import shutil
import subprocess
import sys
import tempfile
import time
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-in-registers-"))
SCALARS = {"f32": 4, "f64": 8, "u8": 1, "u16": 2, "u32": 4, "u64": 8, "bool": 1}
WAYS = [["--debug"], ["--small"], ["-O"], ["-O", "--cpu=x86-64-v2"], ["-O", "--cpu=x86-64-v3"], ["--interp"]]
WAYS += [[m, f"--target={a}-linux"] for a in ("aarch64", "riscv64") if shutil.which("qemu-" + a) for m in ("-O", "--debug")]
FULL = 2**64 - 1
HEAD = """@noinline
fn seen<T: Copy>(x: T) -> T { x }
@noinline
fn mix(h: u64, x: u64) -> u64 { ((h ^ x) *% 0x9e3779b97f4a7c15).rotate_left(23) }
struct Wrong { code: u64, at: [f32; 2] }
"""


def mix(h, x):
    h = (h ^ x) * 0x9E3779B97F4A7C15 & FULL
    return (h << 23 | h >> 41) & FULL


class Program:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.text, self.kinds, self.digests = [HEAD], {}, {}
        self.main, self.want = [], []
        for k in range(4):
            t = self.compound(3)
            while not 4 <= self.size(t) <= 80:
                t = self.compound(3)
            self.of_a_type(k, t)
        body = "".join(f"    {line}\n" for line in self.main)
        self.text.append("fn main()\n    needs Alloc, Out\n{\n    var h = 1u64\n" + body + "}\n")
        self.source, self.expected = "".join(self.text), "".join(f"{w}\n" for w in self.want)

    def size(self, t):
        if t in SCALARS:
            return SCALARS[t]
        kind, parts = self.kinds[t]
        if kind == "array":
            return self.size(parts[0]) * parts[1]
        if kind == "enum":
            return 1 + max(sum(map(self.size, p)) for p in parts)
        return sum(map(self.size, parts)) + (kind == "option")

    def some(self, d):
        r = self.r
        return r.choice(["f32"] * 5 + ["f64"] * 3 + ["u8", "u16", "u32", "u64", "bool"]) if d <= 0 or r.random() < 0.45 else self.compound(d)

    def compound(self, d):
        r = self.r
        kind = r.choice(["array", "array", "array", "struct", "struct", "tuple", "enum", "option"])
        if kind == "array":
            parts = (self.some(d - 1), r.choice([1, 2, 2, 3, 4, 4, 5, 6]))
            t = f"[{parts[0]}; {parts[1]}]"
        elif kind == "option":
            parts = (self.some(d - 1),)
            t = f"Option<{parts[0]}>"
        elif kind == "tuple":
            parts = tuple(self.some(d - 1) for _ in range(r.choice([2, 2, 3])))
            t = f"({', '.join(parts)})"
        elif kind == "struct":
            parts = tuple(self.some(d - 1) for _ in range(r.choice([1, 2, 3, 4])))
            t = f"S{len(self.kinds)}"
            self.text.append(f"struct {t} {{ {', '.join(f'x{k}: {p}' for k, p in enumerate(parts))} }}\n")
        else:
            parts = tuple(tuple(self.some(d - 1) for _ in range(r.choice([0, 1, 1, 2, 3]))) for _ in range(r.choice([2, 3, 4])))
            t = f"E{len(self.kinds)}"
            self.text.append(f"enum {t} {{ {', '.join(f'V{k}' + (f'({chr(44).join(p)})' if p else '') for k, p in enumerate(parts))} }}\n")
        self.kinds[t] = (kind, parts)
        return t

    def value(self, t):
        r = self.r
        if t in SCALARS:
            if t == "bool":
                return r.randrange(2)
            bits = 8 * SCALARS[t]
            if t in ("f32", "f64") and r.random() < 0.3:
                return r.choice([0, 1 << bits - 1, 0x7FA00001 << bits - 32, 0xFFC12345 << bits - 32, 0x7F800000 << bits - 32, 1])
            return r.getrandbits(bits)
        kind, parts = self.kinds[t]
        if kind == "array":
            return [self.value(parts[0]) for _ in range(parts[1])]
        if kind == "option":
            return [self.value(parts[0])] if r.random() < 0.7 else None
        if kind == "enum":
            k = r.randrange(len(parts))
            return (k, [self.value(p) for p in parts[k]])
        return [self.value(p) for p in parts]

    def written(self, t, v):
        if t in SCALARS:
            if t == "bool":
                return f"seen({'true' if v else 'false'})"
            return f"{t}.from_bits(seen({v}u{t[1:]}))" if t[0] == "f" else f"seen({v}{t})"
        kind, parts = self.kinds[t]
        if kind == "array":
            return "[" + ", ".join(self.written(parts[0], x) for x in v) + "]"
        if kind == "option":
            return f"Some({self.written(parts[0], v[0])})" if v is not None else "None"
        if kind == "enum":
            return f"{t}.V{v[0]}" + (f"({', '.join(self.written(p, x) for p, x in zip(parts[v[0]], v[1]))})" if v[1] else "")
        inner = [self.written(p, x) for p, x in zip(parts, v)]
        return f"({', '.join(inner)})" if kind == "tuple" else f"{t} {{ {', '.join(f'x{k}: {x}' for k, x in enumerate(inner))} }}"

    def digest(self, t):
        if t in self.digests:
            return self.digests[t]
        name = self.digests[t] = f"digest{len(self.digests)}"
        if t in SCALARS:
            shown = "v.to_bits() as u64" if t[0] == "f" else "v as u64"
            body = f"mix(h, {shown})"
        else:
            kind, parts = self.kinds[t]
            chain = lambda items: "{ var h = h; " + "; ".join(f"h = {self.digest(p)}(h, {x})" for p, x in items) + "; h }"
            if kind == "array":
                body = chain([(parts[0], f"v[{k}]") for k in range(parts[1])]) if self.r.random() < 0.7 else f"{{ var h = h; for x in v {{ h = {self.digest(parts[0])}(h, x) }}; h }}"
            elif kind == "option":
                body = f"match v {{ None => mix(h, 77), Some(x) => {self.digest(parts[0])}(h, x) }}"
            elif kind == "enum":
                body = "match v { " + ", ".join(f"V{k}" + (f"({', '.join(f'x{i}' for i in range(len(p)))})" if p else "") + " => " + (chain([(q, f"x{i}") for i, q in enumerate(p)]).replace("var h = h;", f"var h = mix(h, {k});") if p else f"mix(h, {k})") for k, p in enumerate(parts)) + " }"
            else:
                body = chain([(p, f"v.{k}" if kind == "tuple" else f"v.x{k}") for k, p in enumerate(parts)])
        self.text.append(f"{self.r.choice(['@noinline', '@inline', ''])}\nfn {name}(h: u64, v: {t}) -> u64 {{ {body} }}\n")
        return name

    def summed(self, h, t, v):
        if t in SCALARS:
            return mix(h, v)
        kind, parts = self.kinds[t]
        if kind == "option":
            return mix(h, 77) if v is None else self.summed(h, parts[0], v[0])
        if kind == "enum":
            h, items = mix(h, v[0]), zip(parts[v[0]], v[1])
        else:
            items = [(parts[0], x) for x in v] if kind == "array" else zip(parts, v)
        for p, x in items:
            h = self.summed(h, p, x)
        return h

    def place(self, t, v):
        path, at = "", v
        while t not in SCALARS:
            kind, parts = self.kinds[t]
            if kind in ("enum", "option"):
                break
            k = self.r.randrange(len(at))
            if t not in SCALARS and path and self.r.random() < 0.2:
                break
            path += f"[{k}]" if kind == "array" else f".{k}" if kind == "tuple" else f".x{k}"
            t, holder, key = parts[0] if kind == "array" else parts[k], at, k
            at = at[k]
        return (path, t, holder, key) if path else None

    def of_a_type(self, n, t):
        r, digest = self.r, self.digest(t)
        kept = lambda: r.choice(["@noinline\n", "@noinline\n", "@noinline\n", "@inline\n", ""])
        self.text.append(f"""{kept()}fn same{n}(v: {t}) -> {t} {{ v }}
{kept()}fn made{n}(k: u32, a: {t}, b: {t}) -> {t} {{ if k & 1 == 0 {{ a }} else {{ b }} }}
{kept()}fn some{n}(v: {t}, sure: bool) -> Option<{t}> {{ if sure {{ Some(v) }} else {{ None }} }}
{kept()}fn tried{n}(v: {t}, k: u64) -> {t} fails Wrong {{ if k & 1 == 1 {{ fail Wrong {{ code: k, at: [1.5, k as f32] }} }}; v }}
{kept()}fn with{n}(k: u8, v: {t}, x: f32) -> ({t}, f32, u8) {{ (v, x, k) }}
{kept()}fn walked{n}(k: u32, a: {t}, b: {t}) -> {t} {{ if k == 0 {{ return a }}; walked{n}(k - 1, b, a) }}
{kept()}fn applied{n}(f: fn({t}) -> {t}, v: {t}) -> {t} {{ f(f(v)) }}
trait Give{n} {{ fn give(self, other: {t}, k: u32) -> {t} }}
struct Holder{n} {{ held: {t} }}
struct Other{n} {{ k: u32 }}
impl Give{n} for Holder{n} {{ {kept()}fn give(self, other: {t}, k: u32) -> {t} {{ if k == 3 {{ other }} else {{ self.held }} }} }}
impl Give{n} for Other{n} {{ {kept()}fn give(self, other: {t}, k: u32) -> {t} {{ other }} }}
@noinline
fn asked{n}(g: any Give{n}, other: {t}, k: u32) -> {t} {{ g.give(other, k) }}
@noinline
fn pushed{n}(mut all: Vec<{t}>, v: {t}) needs Alloc {{ all.push(v) }}
""")
        a, b = self.value(t), self.value(t)
        self.main += [f"let a{n}: {t} = {self.written(t, a)}", f"let b{n}: {t} = {self.written(t, b)}", f"var c{n} = a{n}", f"var all{n}: Vec<{t}> = []"]
        c, all_of = a, []
        changes = 0
        h = 1
        for _ in range(14):
            k = r.randrange(8)
            name, held = r.choice([(f"a{n}", a), (f"b{n}", b), (f"c{n}", c)])
            way = r.randrange(11)
            if way == 0:
                e, c = f"same{n}({name})", held
            elif way == 1:
                e, c = f"made{n}(seen({k}u32), {name}, b{n})", b if k & 1 else held
            elif way == 2:
                e, c = f"(some{n}({name}, seen({'true' if k & 1 else 'false'})) else {{ b{n} }})", held if k & 1 else b
            elif way == 3:
                e = f"(tried{n}({name}, seen({k}u64)) catch {{ Wrong {{ code, at }} => {{ h = mix(h, code ^ at[1].to_bits() as u64); a{n} }} }})"
                c = a if k & 1 else held
                if k & 1:
                    self.main.append("h = 1")
                    import struct
                    h = mix(1, k ^ struct.unpack("<I", struct.pack("<f", k))[0])
            elif way == 4:
                e, c = f"{{ let w = with{n}({k}, {name}, 2.5); h = mix(h, w.2 as u64 +% w.1 as u64); w.0 }}", held
                self.main.append("h = 1")
                h = mix(1, k + 2)
            elif way == 5:
                e, c = f"walked{n}(seen({k}u32), {name}, b{n})", b if k & 1 else held
            elif way == 6:
                e, c = r.choice([(f"applied{n}(|v| v, {name})", held), (f"applied{n}(|v| b{n}, {name})", b), (f"applied{n}(same{n}, {name})", held)])
            elif way == 7:
                e, c = f"asked{n}(Holder{n} {{ held: a{n} }}, {name}, seen({k}u32))", held if k == 3 else a
            elif way == 8:
                e, c = f"asked{n}(Other{n} {{ k: 1 }}, {name}, seen({k}u32))", held
            elif way == 9:
                self.main.append(f"pushed{n}(mut all{n}, {name})")
                all_of.append(held)
                e, c = f"all{n}[seen({len(all_of) - 1}usize)]", held
            else:
                c = self.copy(held)
                found = self.place(t, c)
                e = name
                if found:
                    path, inner, holder, key = found
                    holder[key] = self.value(inner)
                    changes += 1
                    self.text.append(f"{kept()}fn change{n}_{changes}(mut v: {t}, x: {inner}, sure: bool) {{ if sure {{ v{path} = x }} }}\n")
                    self.main.append(f"c{n} = {name}")
                    self.main.append(f"change{n}_{changes}(mut c{n}, {self.written(inner, holder[key])}, seen(true))")
                    e = f"c{n}"
            self.main.append(f"c{n} = {e}")
            h = self.summed(h, t, c)
            self.main.append(f"h = {digest}(h, c{n})")
            self.main.append('Out.println("{h}")')
            self.want.append(h)
            self.main.append("h = 1")
            h = 1

    def copy(self, v):
        return [self.copy(x) for x in v] if isinstance(v, list) else (v[0], self.copy(v[1])) if isinstance(v, tuple) else v


def one(seed):
    try:
        p = Program(seed)
    except RecursionError:
        return seed, "", False
    source = KEEP / f"{seed}.dream"
    source.write_text(p.source)
    program, wrong, r = KEEP / f"{seed}.out", "", random.Random(seed)
    for way in [["-O"], ["--small"], *r.sample(WAYS, 3)]:
        target = next((w[9:-6] for w in way if w.startswith("--target")), "")
        here = "--interp" in way
        ran = subprocess.run([DREAM, "run" if here else "build", *way, "--no-cache", "-j1", source, *([] if here else ["-o", program])], capture_output=True, text=True, timeout=120)
        if ran.returncode or here:
            said = ran.stdout
            if ran.returncode:
                wrong = f"{' '.join(way)}: {ran.stderr[:600]}"
                break
        else:
            said = subprocess.run([f"qemu-{target}"] * bool(target) + [program], capture_output=True, text=True, timeout=60).stdout
        if said != p.expected:
            wrong = f"{' '.join(way)}: another result"
            break
    program.unlink(missing_ok=True)
    if not wrong:
        source.unlink()
    return seed, wrong, "error E" in wrong


def main():
    seconds, start = float(sys.argv[1]) if len(sys.argv) > 1 else 60, int(sys.argv[2]) if len(sys.argv) > 2 else 1
    KEEP.mkdir(parents=True, exist_ok=True)
    end, done, failed = time.time() + seconds, 0, []
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("DREAM_FUZZ_JOBS") or os.cpu_count())) as pool:
        def many(k):
            found, count, seed = [], 0, start + k
            while time.time() < end and len(found) < 3:
                found += [x for x in [one(seed)] if x[1]]
                count, seed = count + 1, seed + pool._max_workers
            return count, found
        for count, found in pool.map(many, range(pool._max_workers)):
            done, failed = done + count, failed + found
    for seed, wrong, _ in sorted(failed)[:20]:
        print(f"seed {seed}: {wrong}")
    print(f"{done} programs, {len(failed)} wrong, kept in {KEEP}")
    sys.exit(bool(failed) or not done)


main()
