import collections, concurrent.futures, os, random, re, subprocess, sys, tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

DREAM = os.environ.get("DREAM", "dream")
OLD = os.environ.get("OLD")
HEAD = '''use std.alloc.Heap
struct V { a: [u8; 4], s: [u8] }
struct M<T> { x: T }
trait Same { fn same(self) -> Self from self }
trait Has { type Out
    fn out(self) -> Self.Out from self }
trait Gives<U> { fn give(self) -> U from self }
'''
TYPES = {
    "V": ("V { a: self.a, s: self.a[..] }", "V { a: [7; 4], s: [] }", 'Out.println("{v.a[0]} {v.s.len}"); for x in v.s { Out.println("{x}") }'),
    "str": ("self", '"word"', 'Out.println("{v}")'),
    "u32": ("self", "5u32", 'Out.println("{v}")'),
}
for name, (body, _, shown) in TYPES.items():
    HEAD += f'''impl Same for {name} {{ fn same(self) -> {name} {{ {body} }} }}
impl Has for {name} {{ type Out = {name}
    fn out(self) -> {name} {{ {body} }} }}
impl Gives<{name}> for {name} {{ fn give(self) -> {name} {{ {body} }} }}
fn show_{name}(v: {name}) needs Out {{ {shown} }}
'''
BOUNDS = [
    ("T: Same", "T", "T", ".same()"),
    ("T: Has", "T", "T.Out", ".out()"),
    ("U, T: Has<Out = U>", "T", "U", ".out()"),
    ("T: Has<Out = T>", "T", "T", ".out()"),
    ("T, G: Gives<T>", "G", "T", ".give()"),
]
WAYS = ["push", "push", "field", "whole", "option", "result", "both", "two", "list", "each", "first"]
SHORT = {
    "V": ("let z = V { a: [9; 4], s: [] }", "V { a: [9; 4], s: [] }"),
    "str": ('let t = "gone {9u32}".to_string(); let z: str = t', '"gone 9"'),
    "u32": ("let z = 9u32", "9u32"),
}


def function(r, i, ty):
    bound, b, out, call = r.choice(BOUNDS)
    told = r.choice([" from b", " from b", ""])
    way = r.choice(WAYS)
    head = f"fn f{i}<{bound}>"
    if way == "push":
        return f"{head}(mut l: Vec<{out}>{told}, b: {b}) needs Alloc {{ l.push(b{call}) }}", f"f{i}(mut l, X)"
    if way == "each":
        return f"{head}(mut l: Vec<{out}>{told}, b: [{b}]) needs Alloc {{ for x in b {{ l.push(x{call}) }} }}", f"f{i}(mut l, many)"
    if way == "field":
        return f"{head}(mut m: M<{out}>{told}, b: {b}) {{ m.x = b{call} }}", f"f{i}(mut m, X)"
    if way == "whole":
        return f"{head}(mut o: {out}{told}, b: {b}) {{ o = b{call} }}", f"f{i}(mut o, X)"
    if way == "option":
        return f"{head}(mut p: Option<{out}>{told}, b: {b}) {{ p = Some(b{call}) }}", f"f{i}(mut p, X)"
    if way == "result":
        use = r.choice(["l.push({})", "o = {}", f"show_{ty}({{}})", "m.x = {}"])
        return f"{head}(b: {b}) -> {out}{told} {{ b{call} }}", use.format(f"f{i}(X)")
    if way == "both":
        return f"{head}(mut l: Vec<{out}>{told}, mut o: {out}{told}, b: {b}) needs Alloc {{ l.push(b{call}); o = b{call} }}", f"f{i}(mut l, mut o, X)"
    if way == "two":
        told = " from (b, c)" if told else ""
        return f"{head}(mut l: Vec<{out}>{told}, b: {b}, c: {b}) needs Alloc {{ l.push(b{call}); l.push(c{call}) }}", f"f{i}(mut l, X, X)"
    if way == "list":
        return f"{head}(b: {b}) -> Vec<{out}>{told} needs Alloc {{ [b{call}] }}", f"l = f{i}(X)"
    return f"{head}(b: [{b}]) -> Option<{out}>{told} {{ for x in b {{ return Some(x{call}) }}; None }}", f"p = f{i}(many)"


def program(seed, short):
    r = random.Random(seed)
    ty = r.choice(list(TYPES))
    value = TYPES[ty][1]
    first = "V { a: [1; 4], s: [] }" if ty == "V" else "w"
    lines = [f"var l: Vec<{ty}> = []", f"var l2: Vec<{ty}> = []", f"var m = M {{ x: {first} }}", f"var o = {first}", f"var p: Option<{ty}> = None"]
    lines.append("let many: Vec<V> = []" if ty == "V" else f"let many: Vec<{ty}> = [v, w]")
    functions, calls = [], []
    for i in range(r.randint(2, 5)):
        written, call = function(r, i, ty)
        functions.append(written)
        for _ in range(r.randint(1, 3)):
            calls.append(re.sub("X", lambda _: r.choice("vw"), call.replace("mut l,", r.choice(["mut l,", "mut l,", "mut l2,"]))))
    r.shuffle(calls)
    long = list(calls)
    if short:
        made, kept = SHORT[ty]
        lines.append("")
        for _ in range(r.randint(1, 2)):
            j = r.randrange(len(calls))
            if "let z" in calls[j]:
                continue
            call = calls[j].replace("many)", "[z])")
            if "[z]" not in call:
                call = re.sub(r"\b[vw]\)", "z)", call, count=1)
            opened = "{" if r.random() < 0.7 else "for _ in 0..2 {"
            calls[j] = f"{opened} {made}; {call} }}"
            long[j] = f"{opened} {call.replace('[z]', 'zs')} }}"
    twice = r.random() < 0.5

    def whole(calls, lines):
        if twice:
            calls = [f"for _ in 0..2 {{ {'; '.join(calls[:2])} }}"] + calls[2:]
        end = [f"for x in l {{ show_{ty}(x) }}", f"for x in l2 {{ show_{ty}(x) }}", f"show_{ty}(m.x)", f"show_{ty}(o)", f"if p is Some(x) {{ show_{ty}(x) }}"]
        body = "\n    ".join(lines + calls + ['Out.println("--")'] + end)
        return HEAD + "\n".join(functions) + f"\nfn go(v: {ty}, w: {ty}) needs Alloc, Out {{\n    {body}\n}}\nfn main() needs Out {{\n    provide Alloc = Heap {{}}\n    go({value}, {value})\n}}\n"

    if not short:
        return ty, whole(calls, lines), None
    return ty, whole(calls, lines[:-1]), whole(long, [f"let z = {SHORT[ty][1]}", "let zs = [z]"] + lines[:-1])


def run(tool, path):
    done = subprocess.run([tool, "run", "--interp", "--no-cache", path], capture_output=True, text=True, errors="replace", timeout=120)
    said = done.stdout + done.stderr
    return ("refused" if ": error E" in said else "ran" if done.returncode == 0 else "stopped"), said, done.stdout


def one(job):
    seed, short, folder = job
    ty, text, long = program(seed, short)
    path = f"{folder}/{'short' if short else 'right'}_{seed}.dream"
    with open(path, "w") as f:
        f.write(text)
    got = run(DREAM, path)
    before = run(OLD, path) if OLD else None
    if not short:
        kind = "right"
    else:
        with open(path + ".long.dream", "w") as f:
            f.write(long)
        whole = run(DREAM, path + ".long.dream")
        if whole[0] != "ran":
            return seed, "unknown", got, before, path
        left = whole[2].split("--\n")[-1]
        kind = "wrong" if ty != "u32" and re.search(r"\b9\b", left) else "harmless"
    return seed, kind, got, before, path


def main():
    first, count = int(sys.argv[1]), int(sys.argv[2])
    folder = tempfile.mkdtemp(prefix="dream-shown-again-")
    jobs = [(s, short, folder) for s in range(first, first + count) for short in (False, True)]
    seen, faults, lost = collections.Counter(), [], []
    with concurrent.futures.ThreadPoolExecutor(int(sys.argv[3]) if len(sys.argv) > 3 else 6) as pool:
        for seed, kind, got, before, path in pool.map(one, jobs):
            seen[kind, got[0]] += 1
            if got[0] == "stopped" or kind == "wrong" and got[0] != "refused":
                faults.append(path)
            if before:
                seen["before", kind, before[0]] += 1
                if kind != "wrong" and before[0] == "ran" and got[0] != "ran":
                    lost.append(path)
    for key, n in sorted(seen.items(), key=str):
        print(n, *key)
    print(len(faults), "faults", *faults[:10])
    print(len(lost), "ran before and are refused", *lost[:10])
    sys.exit(bool(faults))


main()
