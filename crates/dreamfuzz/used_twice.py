import collections
import concurrent.futures
import os
import pathlib
import random
import re
import subprocess
import sys
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM", str(ROOT / "target/debug/dream"))
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP", ROOT / "target/used_twice"))
MODES = ["--debug", "--release", "--small", "--interp"]
FORMS = 6
PARTS = {
    "p": [("x", "beside", "P {{ x: mut {w}, .. }}"), ("q.y", "beside", "P {{ q: Q {{ y: mut {w}, .. }}, .. }}"), ("q.w", "beside_byte", "P {{ q: Q {{ w: mut {w}, .. }}, .. }}")],
    "t": [("0", "beside", "(mut {w}, _)")],
    "l": [("of", "beside_list", "L {{ of: mut {w}, .. }}"), ("n", "beside", "L {{ n: mut {w}, .. }}")],
}
CHANGED = {"beside": ("{w} += {c}", "{w}"), "beside_list": ("{w}.push({c}); {w}.push(1); {w}.push(2); {w}.push(3); {w}.push(4)", "({w}.len as i64)"), "beside_byte": ("{w} = {w} +% {c}", "({w} as i64)")}

HEAD = """use std.alloc.Heap
use std.thread.threads

struct Held<F> { f: F, k: usize }

struct Q { y: i64, w: u8 }
struct P { x: i64, q: Q }
@derive(Clone)
struct L { of: Vec<i64>, name: String, n: i64 }
struct Bad { at: i64 }

@noinline
fn deep(n: i64, mut f: fn() -> i64) -> i64 { if n == 0 { f() } else { (deep(n - 1, mut f) * 7 + f()) % 1000003 } }
fn twice(mut f: fn() -> i64) -> i64 { let a = f(); (a * 7 + f()) % 1000003 }
@noinline
fn reads(f: fn() -> i64) -> i64 { let a = f(); (a * 7 + f()) % 1000003 }
@noinline
fn pair(mut f: fn() -> i64, mut g: fn() -> i64) -> i64 { let a = f(); let b = g(); (a * 7 + b * 3 + f()) % 1000003 }
@noinline
fn given(x: i64, mut f: fn(i64) -> i64) -> i64 { let a = f(x); (a * 7 + f(a % 10)) % 1000003 }
@noinline
fn stops(n: i64, mut f: fn() -> i64) -> i64 fails Bad {
    let a = f()
    if n == 0 { fail Bad { at: a } }
    (a * 7 + stops(n - 1, mut f)?) % 1000003
}
@noinline
fn may_stop(mut f: fn() -> i64 fails Bad) -> i64 fails Bad { let a = f()?; (a * 7 + f()?) % 1000003 }
@noinline
fn once_only(f: once fn() -> i64) -> i64 { f() }
@noinline
fn beside(mut x: i64, mut f: fn() -> i64) -> i64 { x += 1; let a = f(); x += 1; (a * 7 + f() + x) % 1000003 }
@noinline
fn beside_list(mut x: Vec<i64>, mut f: fn() -> i64) -> i64 needs Alloc { for i in 0..9i64 { x.push(i) }; let a = f(); x.push(a); (a * 7 + f() + x[0]) % 1000003 }
@noinline
fn beside_byte(mut x: u8, mut f: fn() -> i64) -> i64 { x = x +% 1; let a = f(); x = x +% 1; (a * 7 + f() + (x as i64)) % 1000003 }
fn on_another(f: once fn()) { threads(|mut t| { t.start(|| f()) }) }
fn each_of(n: i64, mut f: fn() -> i64) -> Iter<i64> { for _ in 0..n { yield f() } }

"""
KINDS = {
    "n": ("i64", "{c}", ["{v} = ({v} * 3 + {c}) % 1009", "{v} += {c}"], ["{v}"]),
    "b": ("u8", "{c}", ["{v} = {v} +% {c}"], ["({v} as i64)"]),
    "f": ("f64", "{c}.5", ["{v} = {v} + {c}.0"], ["({v} as i64)"]),
    "p": ("P", "P {{ x: {c}, q: Q {{ y: 8, w: 9 }} }}", ["{v}.x += {c}", "{v}.q.y = {v}.q.y + {v}.x % 100", "{v}.q.w = {v}.q.w +% {c}", "{v} = P {{ x: {v}.q.y, q: Q {{ y: {c}, w: 1 }} }}"], ["{v}.x", "{v}.q.y", "({v}.q.w as i64)"]),
    "t": ("(i64, u32)", "({c}, 2)", ["{v}.0 += {c}", "{v}.1 = {v}.1 +% {c}"], ["{v}.0", "({v}.1 as i64)"]),
    "a": ("[i64; 3]", "[{c}, 2, 3]", ["{v}[1] = {v}[0] + {c}", "{v}[0] += {c}"], ["{v}[0]", "{v}[1]"]),
    "v": ("Vec<i64>", "[{c}]", ["{v}.push({c}); {v}.push({v}[0] + 1); {v}.push(5); {v}.push(6); {v}.push(7)", "{v}.push({c})", "{v}[0] += {c}", "{v} = [{c}, 4]"], ["{v}[0]", "({v}.len as i64)", "{v}[{v}.len - 1]"]),
    "s": ("String", '"{c}"', ['{v}.push_str("a longer text {c}")', '{v}.push_str("{c}")', '{v} = "new {c}"'], ["({v}.len as i64)", "({v}.bytes()[0] as i64)"]),
    "l": ("L", 'L {{ of: [{c}], name: "l", n: 3 }}', ['{v}.of.push({c}); {v}.of.push(1); {v}.of.push(2); {v}.of.push(3); {v}.of.push(4)', "{v}.n += {c}", '{v}.name.push_str("some more text {c}")'], ["{v}.of[0]", "({v}.of.len as i64)", "{v}.n", "({v}.name.len as i64)"]),
    "o": ("Option<i64>", "Some({c})", ["{v} = match {v} {{ Some(x) => Some((x + {c}) % 1009), None => Some(1) }}"], ["({v} else {{ 0 }})"]),
}


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.on_threads = self.r.random() < 0.25
        self.in_heap = not self.on_threads and self.r.random() < 0.6

    def c(self):
        return self.r.randint(1, 9)

    def write(self, v):
        return self.r.choice(KINDS[v[0]][2]).format(v=v, c=self.c())

    def digest(self, v):
        return self.r.choice(KINDS[v[0]][3]).format(v=v)

    def mixed(self, name, value):
        return f"{name} = ({name} * 31 + {value}) % 1000003"

    def body(self, used, called, writes, args=None):
        steps = []
        for _ in range(self.r.randint(2, 5)):
            k = self.r.random()
            v = self.r.choice(used)
            if called and k < 0.45:
                f = self.r.choice(called)
                steps.append(self.mixed("k", f"{f}") if self.r.random() < 0.6 else f"let _ = {f}")
            elif writes and k < 0.6:
                steps.append(self.write(self.r.choice(writes)))
            elif k < 0.7:
                steps.append(f"if {self.digest(v)} % 2 == 0 {{ {self.mixed('k', self.digest(v))} }}" + (f" else {{ let _ = {self.r.choice(called)} }}" if called else ""))
            else:
                steps.append(self.mixed("k", self.digest(v)))
        if called and not any(f in s for f in called for s in steps):
            steps.insert(self.r.randint(0, len(steps)), f"let _ = {self.r.choice(called)}")
        if not any(f"{v}" in s for v in used for s in steps):
            steps.insert(self.r.randint(0, len(steps)), self.mixed("k", self.digest(used[0])))
        steps.append(self.mixed("k", self.digest(self.r.choice(used))))
        return ["var k = 1", *steps]

    def closure(self, lines, params="", end="k", move=False):
        inside = "\n".join(f"            {x}" for x in [*lines, end])
        return f"{'move ' if move else ''}|{params}| {{\n{inside}\n        }}"

    def form(self, i):
        r = self.r
        self.bodies = {}
        used = [f"{k}{i}" for k in r.sample(sorted(KINDS), r.randint(1, 3))]
        as_params = r.random() < 0.3
        lines = [] if as_params else [f"var {v}: {KINDS[v[0]][0]} = {KINDS[v[0]][1].format(c=self.c())}" for v in used]
        inner, free = "", list(used)
        for j in range(r.randint(1, min(3, len(used) + 1))):
            own = [v for v in free if r.random() < 0.5] or free[:1]
            free = [v for v in free if v not in own]
            words = [self.write(v) for v in own]
            r.shuffle(words)
            if inner:
                words.insert(r.randint(0, len(words)), f"let _ = {inner}")
            body = f"{{ {'; '.join(words)}; {self.digest(r.choice(own or used))} }}"
            lines.append(f"@{r.choice(['let', 'var'])} g{j} = || {body}")
            inner = f"g{j}"
            if r.random() < 0.3:
                shape, name = r.choice([("[move {}]", "(q{}[0])"), ("(move {}, 1)", "(q{}.0)"), ("[|| {}()]", "(q{}[0])"), ("(1, || {}())", "(q{}.1)"), ("Held {{ f: move {}, k: 1 }}", "(q{}.f)"), ("Held {{ f: || {}(), k: 1 }}", "(q{}.f)")])
                shape = shape.replace("{}()", f"<{j}|{{}}>")
                lines.append(f"@{r.choice(['let', 'var'])} q{j} = {shape.format(inner)}")
                inner = name.format(j)
            self.bodies[j] = body
            inner = f"<{j}|{inner}>"
        lines.append("var out = 1")
        for _ in range(r.randint(1, 3)):
            how = r.choice(["deep", "deep", "twice", "reads", "pair", "given", "stops", "may_stop", "once", "map", "each", "each_of", "next", "named", "named_kept", "loop", "taken", "part", "part", "bound", "bound", *["thread"] * 12 * self.on_threads])
            body = self.body(used, [inner], free)
            f = self.closure(body)
            match how:
                case "deep":
                    lines.append(self.mixed("out", f"deep({r.randint(0, 3)}, mut {f})"))
                case "twice":
                    lines.append(self.mixed("out", f"twice(mut {f})"))
                case "reads":
                    lines.append(self.mixed("out", f"reads({f})"))
                case "pair":
                    lines.append(self.mixed("out", f"pair(mut {f}, mut || 5)"))
                case "given":
                    lines.append(self.mixed("out", f"given({self.digest(used[0])}, mut {self.closure([*body, self.mixed('k', 'x')], 'x')})"))
                case "stops":
                    lines.append(f"let e = stops({r.randint(0, 2)}, mut {f}) catch {{ e => e.at }}")
                    lines.append(self.mixed("out", "e"))
                case "may_stop":
                    at = r.randint(1, len(body))
                    part = [*body[:at], f"if k % {r.randint(2, 4)} == 0 {{ fail Bad {{ at: k }} }}", *body[at:]]
                    lines.append(f"let e = may_stop(mut {self.closure(part)}) catch {{ e => e.at + 1 }}")
                    lines.append(self.mixed("out", "e"))
                case "once":
                    lines.append(self.mixed("out", f"once_only({f})"))
                case "map":
                    lines.append(self.mixed("out", f"[1, 2, 3].iter().map({self.closure([*body, self.mixed('k', 'x')], 'x')}).sum()"))
                case "each":
                    lines.append(f"[1, 2].iter().each({self.closure([*body, self.mixed('out', 'k + x')], 'x', '()')})")
                case "each_of":
                    lines.append(f"for x in each_of({r.randint(1, 3)}, mut {f}) {{ {self.mixed('out', 'x')} }}")
                case "next":
                    lines.append("{")
                    lines.append(f"    var it = [1, 2, 3].iter().map({self.closure([*body, self.mixed('k', 'x')], 'x')})")
                    lines += [f"    {self.mixed('out', '(it.next() else { 3 })')}"] * r.randint(1, 4)
                    lines.append("}")
                case "named":
                    lines.append("{")
                    lines.append(f"    {r.choice(['let', 'var'])} h = {f}")
                    lines.append(f"    {self.mixed('out', r.choice(['deep(2, mut || h())', 'reads(h)', 'h()', 'twice(mut || (h() + h()) % 1000003)', 'reads(|| h())']))}")
                    lines.append("}")
                case "named_kept":
                    lines.append("{")
                    lines.append(f"    var h = {f}")
                    lines.append(f"    {self.mixed('out', 'deep(1, mut h)')}")
                    lines.append(f"    {self.mixed('out', 'h()')}")
                    lines.append("}")
                case "loop":
                    lines.append(f"for i in 0..{r.randint(1, 3)} {{ {self.mixed('out', f'deep(i, mut {f})')} }}")
                case "part" | "bound":
                    whole = r.choice([v for v in used if v[0] in PARTS] or [f"p{i}"])
                    if whole not in used:
                        continue
                    part, taker, pattern = r.choice(PARTS[whole[0]])
                    name = "w" if how == "bound" else f"{whole}.{part}"
                    others = [d.format(v=v) for v in used for d in KINDS[v[0]][3] if d.format(v=v) != f"{whole}.{part}"]
                    writes = [x.format(v=v, c=self.c()) for v in used for x in KINDS[v[0]][2] if not x.startswith("{v} =")]
                    steps = [self.mixed("k", r.choice(others)) if r.random() < 0.6 else r.choice(writes) for _ in range(r.randint(1, 3))]
                    steps = [x for x in steps if f"{whole}.{part}" not in x]
                    if r.random() < 0.4:
                        steps.insert(r.randint(0, len(steps)), f"let _ = {inner}")
                    if how == "bound":
                        lines.append(f"match {whole} {{ {pattern.format(w='w')} => {{")
                    if how == "bound" and r.random() < 0.7:
                        does, shows = (x.format(w="w", c=self.c()) for x in CHANGED[taker])
                        h = 9 + len(lines)
                        self.bodies[h] = f"{{ {does}; {shows} }}"
                        lines.append(f"@{r.choice(['let', 'var'])} h = || {self.bodies[h]}")
                        steps.insert(r.randint(0, len(steps)), r.choice([f"let _ = <{h}|h>", self.mixed("k", f"<{h}|h>")]))
                        if r.random() < 0.3:
                            steps.append(self.mixed("k", KINDS[whole[0]][3][0].format(v=whole)))
                        closure = self.closure(["var k = 1", *steps])
                        lines.append(self.mixed("out", r.choice([f"deep(1, mut {closure})", f"once_only({closure})", f"twice(mut {closure})"])))
                    else:
                        closure = self.closure(["var k = 1", *steps])
                        lines.append(self.mixed("out", f"{taker}(mut {name}, mut {closure})"))
                    if how == "bound":
                        lines.append("} }")
                case "thread":
                    whole = self.closure([*body, self.mixed("out", "k")], end="()")
                    lines.append(r.choice([f"on_another({whole})", f"threads(|mut t| {{ t.start({whole}) }})"]))
                case "taken":
                    whole = r.choice(used)
                    copied = self.closure(["var k = 1", self.mixed("k", self.digest(whole).replace(whole, "own"))], move=True)
                    copy = whole if KINDS[whole[0]][0] in ("i64", "u8", "f64") else f"copy({whole})"
                    lines.append("{")
                    lines.append(f"    let own = {copy}")
                    lines.append(f"    let h = {copied}")
                    lines.append(f"    {self.mixed('out', f'pair(mut {f}, mut || h())')}")
                    lines.append("}")
            v = r.choice(used)
            if r.random() < 0.6:
                lines.append(self.mixed("out", self.digest(v)))
            if r.random() < 0.3 and free:
                lines.append(self.write(r.choice(free)))
        end = [self.mixed("out", d.format(v=v)) for v in used for d in KINDS[v[0]][3]]
        at = f"form{i}"
        if as_params:
            params = ", ".join(f"mut {v}: {KINDS[v[0]][0]}" for v in used)
            here = [f"var {v}: {KINDS[v[0]][0]} = {KINDS[v[0]][1].format(c=self.c())}" for v in used]
            inline = "@noinline\n" if r.random() < 0.6 else ""
            helper = f"{inline}fn {at}_on({params}) -> i64 needs Alloc {{\n" + "".join(f"    {x}\n" for x in [*lines, "out"]) + "}\n"
            lines = [*here, f"var out = {at}_on({', '.join('mut ' + v for v in used)})"]
        else:
            helper = ""
        body = "".join(f"    {x}\n" for x in [*lines, *end])
        whole = f"{helper}@noinline\nfn {at}() -> i64 needs Alloc {{\n{body}    out\n}}\n"
        called = re.sub(r"(?m)^( *)@(let|var) ", r"\1\2 ", re.sub(r"<\d+\|([^>]*)>", r"\1()", whole))
        plain = re.sub(r"(?m)^ *@(let|var) .*\n", "", whole)
        while re.search(r"<\d+\|", plain):
            plain = re.sub(r"<(\d+)\|[^>]*>", lambda m: self.bodies[int(m.group(1))], plain)
        return called, plain

    def text(self, forms):
        copies = "fn copy<T: Clone>(x: T) -> T needs Alloc { x.clone() }\n\n"
        shown = "".join(f'    Out.println("{{form{i}()}}")\n' for i in forms)
        provide = "    provide Alloc = Heap {}\n" if self.in_heap else ""
        needs = "Out" if provide else "Out, Alloc"
        whole = f"{HEAD}{copies}" + "\n".join(forms.values()) + f"\nfn main() needs {needs} {{\n{provide}{shown}}}\n"
        return re.sub(r"(needs (?:Out, )?)Alloc", r"\1shared Alloc", whole) if self.on_threads else whole


def ran(*args):
    try:
        done = subprocess.run([DREAM, *args], capture_output=True, text=True, timeout=120)
    except subprocess.TimeoutExpired:
        return None, "", "takes too long"
    return done.returncode, done.stdout, done.stderr


def refused(text, said):
    lines = text.split("\n")
    out = set()
    for at in re.findall(r":(\d+):\d+: error", said) + [n for more in re.findall(r"also at ([\d:, ]+)", said) for n in re.findall(r"(\d+):\d+", more)]:
        of = [m.group(1) for line in lines[: int(at)] if (m := re.match(r"fn form(\d+)", line))]
        out |= {int(of[-1])} if of else set()
    return out


def judge(seed):
    gen = Gen(seed)
    both = {i: gen.form(i) for i in range(FORMS)}
    forms = {i: f[0] for i, f in both.items()}
    path, twin = KEEP / f"{seed}.dream", KEEP / f"{seed}.plain.dream"
    for at, which in [(path, 0), (twin, 1)]:
        while forms:
            at.write_text(gen.text({i: both[i][which] for i in forms}))
            code, out, err = ran("check", str(at))
            if code == 0:
                break
            away = refused(at.read_text(), out + err)
            if not away & set(forms):
                return seed, f"failed: {(out + err)[:400]}", 0
            forms = {i: f for i, f in forms.items() if i not in away}
    if not forms:
        path.unlink()
        twin.unlink(missing_ok=True)
        return seed, "refused", 0
    path.write_text(gen.text(forms))
    said = {}
    code, out, err = ran("run", "--debug", "--no-cache", str(twin))
    if code != 0:
        return seed, f"failed: the twin ends with {code}: {err[:400]}", len(forms)
    said["twin"] = (code, out)
    for mode in MODES[:3] if gen.on_threads else MODES:
        code, out, err = ran("run", mode, "--no-cache", str(path))
        said[mode] = (code, out)
        if code != 0:
            return seed, f"failed: {mode} ends with {code}: {err[-400:]}", len(forms)
    if len(set(said.values())) > 1:
        return seed, "failed: " + "; ".join(f"{m} {o.split()}" for m, (_, o) in said.items()), len(forms)
    path.unlink()
    twin.unlink()
    return seed, "agreed", len(forms)


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: used_twice.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    KEEP.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        results = list(pool.map(judge, range(first, first + count)))
    said = collections.Counter(x[1].split(":")[0] for x in results)
    print(", ".join(f"{n} {what}" for what, n in said.most_common()) + f"; {sum(x[2] for x in results)} forms ran")
    bad = [x for x in results if x[1].startswith("failed")]
    for seed, what, _ in bad[:10]:
        print(f"{KEEP / f'{seed}.dream'}: {what}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
