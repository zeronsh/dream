import concurrent.futures
import os
import random
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

DREAM = os.environ.get("DREAM", "target/fastrel/dream")
KEEP = os.environ.get("DREAM_FUZZ_KEEP")
TYPES = ["u8", "u16", "u32", "u64", "i8", "i64", "bool", "f64", "String", "(u8, u32)", "Option<u16>", "Inner", "[u8; 3]"]


def value(rng, kind):
    if kind == "bool":
        return rng.choice([("true", "true"), ("false", "false")])
    if kind == "f64":
        n = rng.randrange(1000)
        return f"{n}.5", f"{n}.5"
    if kind == "String":
        n = "x" * rng.randrange(1, 40)
        return f'"{n}".to_string()', f'"{n}"'
    if kind == "(u8, u32)":
        a, b = rng.randrange(256), rng.randrange(1 << 32)
        return f"({a}, {b})", f"({a}, {b})"
    if kind == "Option<u16>":
        n = rng.randrange(1 << 16)
        return rng.choice([("None", "None"), (f"Some({n})", f"Some({n})")])
    if kind == "Inner":
        n = rng.randrange(1 << 16)
        return rng.choice([("Inner.Empty", "Empty"), (f"Inner.Full({n})", f"Full({n})")])
    if kind == "[u8; 3]":
        a = [rng.randrange(256) for _ in range(3)]
        return str(a), str(a)
    bits = int(kind[1:])
    n = rng.randrange(1 << bits) - (1 << bits - 1 if kind[0] == "i" else 0)
    return str(n), str(n)


def layers(rng, enums, cases, known, turned):
    out, notes = [], []
    for g in range(rng.randrange(0, 4)):
        own = rng.sample(range(len(enums)), rng.randrange(1, 3))
        known |= set(own)
        looks = rng.random() < 0.6
        lines, raised = [], []
        for e in own + ([None] if turned in own else []):
            if rng.random() < 0.3:
                continue
            if e is None:
                k = rng.randrange(1 << 32)
                lines.append(f"        if n == {len(cases)} {{ fail Turned {{ k: {k} }} }}")
                cases.append((turned, f"Made{turned}({k})", g + 1))
                continue
            given, shown = made(rng, enums, e)
            raised.append(e)
            lines.append(f"        if n == {len(cases)} {{ fail {given} }}")
            cases.append((e, shown, g if looks else g + 1))
        turns = any("Turned" in line for line in lines)
        if not lines:
            looks = False
        arms = [f'        e @ E{e} => {{ Out.println("g{g} {{e:?}}"); fail e }}' for e in raised]
        if turns:
            arms.append("        t @ Turned { .. } => fail t")
        call = rng.choice(["    f()?", "    let got = try f()\n    match move got {\n        Ok(r) => move r\n        Err(e) => fail e\n    }"])
        if looks:
            call = "    f() catch {\n" + "\n".join(arms + ["        e => fail e"]) + "\n    }"
        elif turns:
            call = "    f()?"
        notes.append(set(raised) if looks else set())
        fails = [f"E{e}" for e in own] + ["E"]
        rng.shuffle(fails)
        inline = rng.choice(["", "@noinline\n"])
        inside = "\n".join(lines + ["        let r = body()?", "        move r"])
        out.append(f"{inline}fn g{g}<R, E>(n: u32, body: once fn() -> R fails E) -> R\n    needs Alloc, Out\n    fails {', '.join(fails)}\n{{\n    let f = || {{\n{inside}\n    }}\n{call}\n}}\n")
    return out, notes


def made(rng, enums, e):
    v = rng.randrange(len(enums[e]))
    fields = [value(rng, k) for k in enums[e][v]]
    shown = f"V{e}{v}" + (f"({', '.join(m[1] for m in fields)})" if fields else "")
    given = f"E{e}.V{e}{v}" + (f"({', '.join(m[0] for m in fields)})" if fields else "")
    return given, shown


def program(seed):
    rng = random.Random(seed)
    enums = []
    out = ["@derive(Debug)\nenum Inner {\n    Empty\n    Full(u16)\n}\n"]
    count = rng.randrange(3, 8)
    turned = rng.randrange(count)
    for e in range(count):
        variants = [[rng.choice(TYPES) for _ in range(rng.choice([0, 0, 1, 1, 2, 3, 5]))] for _ in range(rng.randrange(1, 5))]
        enums.append(variants)
        lines = [f"    V{e}{v}" + (f"({', '.join(fields)})" if fields else "") for v, fields in enumerate(variants)]
        if e == turned:
            lines.append(f"    Made{e}(u32)")
        out.append(f"@derive(Debug)\nenum E{e} {{\n" + "\n".join(lines) + "\n}\n")
    out.append(f"@derive(Debug)\nstruct Turned {{ k: u32 }}\nimpl From<Turned> for E{turned} {{\n    fn from(move t: Turned) -> E{turned} {{ E{turned}.Made{turned}(t.k) }}\n}}\n")
    expected, known, cases = [], [], []
    for f in range(rng.randrange(3, 7)):
        own = rng.sample(range(len(enums)), rng.randrange(1, 4))
        known = sorted(set(known) | set(own))
        body = []
        for e in own:
            given, shown = made(rng, enums, e)
            body.append(f"    if n == {len(cases)} {{ fail {given} }}")
            cases.append((e, shown, 0))
        body.append(f"    f{f - 1}(n)?" if f else "    n as u64")
        order = known[:]
        rng.shuffle(order)
        inline = rng.choice(["", "@noinline\n", "@noinline\n"])
        out.append(f"{inline}fn f{f}(n: u32) -> u64\n    needs Alloc\n    fails {', '.join(f'E{e}' for e in order)}\n{{\n" + "\n".join(body) + "\n}\n")
    last = f"f{f}(n)"
    all_known = set(known)
    generic, notes = layers(rng, enums, cases, all_known, turned)
    known = sorted(all_known)
    out += generic
    for g in range(len(generic)):
        last = f"g{g}(n, || {last}?)"
    pattern = lambda e: f"e @ E{e}" if len(known) > 1 else "e"
    arms = "\n".join(f'            {pattern(e)} => {{ Out.println("{e} {{e:?}}"); 0 }}' for e in known)
    count = len(cases) + 1
    out.append(f"fn main()\n    needs Alloc, Out\n{{\n    for n in 0..{count}u32 {{\n        let got = {last} catch {{\n{arms}\n        }}\n        Out.println(\"{{got}}\")\n    }}\n}}\n")
    for e, shown, first in cases:
        expected += [f"g{g} {shown}" for g in range(first, len(notes)) if e in notes[g]]
        expected += [f"{e} {shown}", "0"]
    return "\n".join(out), "\n".join(expected + [str(len(cases))]) + "\n"


def judge(seed):
    text, wanted = program(seed)
    with tempfile.TemporaryDirectory() as folder:
        source = os.path.join(folder, "main.dream")
        with open(source, "w") as file:
            file.write(text)
        for mode in (["--debug"], ["--release"]):
            ran = subprocess.run([DREAM, "run", "--no-cache", *mode, source], capture_output=True, text=True, timeout=60)
            if ran.returncode != 0 or ran.stdout != wanted:
                if KEEP:
                    os.makedirs(KEEP, exist_ok=True)
                    with open(os.path.join(KEEP, f"errors{seed}.dream"), "w") as file:
                        file.write(text)
                return f"seed {seed} {mode[0]}: exit {ran.returncode}\n{ran.stderr[-1500:]}\nwanted\n{wanted}\ngot\n{ran.stdout}"
    return None


def main():
    first, count = int(sys.argv[1]), int(sys.argv[2])
    jobs = int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        wrong = [w for w in pool.map(judge, range(first, first + count)) if w]
    for w in wrong[:3]:
        print(w)
    print(f"{count} programs, {len(wrong)} wrong")
    sys.exit(bool(wrong))


main()
