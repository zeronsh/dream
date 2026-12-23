import concurrent.futures
import os
import random
import subprocess
import sys
import tempfile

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


def program(seed):
    rng = random.Random(seed)
    enums = []
    out = ["@derive(Debug)\nenum Inner {\n    Empty\n    Full(u16)\n}\n"]
    for e in range(rng.randrange(3, 8)):
        variants = [[rng.choice(TYPES) for _ in range(rng.choice([0, 0, 1, 1, 2, 3, 5]))] for _ in range(rng.randrange(1, 5))]
        enums.append(variants)
        lines = [f"    V{e}{v}" + (f"({', '.join(fields)})" if fields else "") for v, fields in enumerate(variants)]
        out.append(f"@derive(Debug)\nenum E{e} {{\n" + "\n".join(lines) + "\n}\n")
    expected, known, cases = [], [], []
    for f in range(rng.randrange(3, 7)):
        own = rng.sample(range(len(enums)), rng.randrange(1, 4))
        known = sorted(set(known) | set(own))
        body = []
        for e in own:
            v = rng.randrange(len(enums[e]))
            made = [value(rng, k) for k in enums[e][v]]
            shown = f"V{e}{v}" + (f"({', '.join(m[1] for m in made)})" if made else "")
            given = f"E{e}.V{e}{v}" + (f"({', '.join(m[0] for m in made)})" if made else "")
            body.append(f"    if n == {len(cases)} {{ fail {given} }}")
            cases.append((e, shown))
        body.append(f"    f{f - 1}(n)?" if f else "    n as u64")
        order = known[:]
        rng.shuffle(order)
        inline = rng.choice(["", "@noinline\n", "@noinline\n"])
        out.append(f"{inline}fn f{f}(n: u32) -> u64\n    needs Alloc\n    fails {', '.join(f'E{e}' for e in order)}\n{{\n" + "\n".join(body) + "\n}\n")
    pattern = lambda e: f"e @ E{e}" if len(known) > 1 else "e"
    arms = "\n".join(f'            {pattern(e)} => {{ Out.println("{e} {{e:?}}"); 0 }}' for e in known)
    count = len(cases) + 1
    out.append(f"fn main()\n    needs Alloc, Out\n{{\n    for n in 0..{count}u32 {{\n        let got = f{f}(n) catch {{\n{arms}\n        }}\n        Out.println(\"{{got}}\")\n    }}\n}}\n")
    for e, shown in cases:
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
