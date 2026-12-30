import collections, concurrent.futures, itertools, os, pathlib, random, re, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-large-structs-"))
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug -O --interp").split()

TYPES = [5, 200, 250, 256, 257, 300, 1000]
METHODS = [5, 63, 64, 70, 300]

LAST = {
    "nothing": "n: u32 = 0",
    "a text": "n: Option<String> = None",
    "a function that keeps a text": "f: move fn() -> usize = move || 7",
    "a function in an option": "f: Option<move fn() -> usize> = None",
    "functions in a list": "f: Vec<move fn() -> usize> = []",
    "a function that a task takes": "f: move fn() = move || {}",
}

SHAPES = {
    "side by side": lambda n: ([f"struct T{i} {{ x: u32 = 0 }}" for i in range(n)], [f"t{i}: T{i} = T{i} {{}}" for i in range(n)]),
    "one within another": lambda n: ([f"struct T{i} {{ x: u32 = 0{f', t: Vec<T{i + 1}> = []' if i + 1 < n else ', l: Vec<Last> = []'} }}" for i in range(n)], ["t0: T0 = T0 {}"]),
    "in lists": lambda n: ([f"struct T{i} {{ x: u32 = 0 }}" for i in range(n)], [f"t{i}: Vec<T{i}> = []" for i in range(n)]),
    "of a generic one": lambda n: ([f"struct T{i} {{ x: u32 = 0 }}" for i in range(n)] + ["struct Of<T> { t: Option<T> = None }"], [f"t{i}: Of<T{i}> = Of {{}}" for i in range(n)]),
    "in a circle": lambda n: ([f"struct T{i} {{ x: u32 = 0, t: Vec<T{(i + 1) % n}> = []{', l: Vec<Last> = []' if i + 1 == n else ''} }}" for i in range(n)], ["t0: T0 = T0 {}"]),
    "one of many": lambda n: ([f"struct T{i} {{ x: u32 = 0 }}" for i in range(n)] + ["enum Any { None, " + ", ".join(f"A{i}(T{i})" for i in range(n)) + " }"], ["t: Any = Any.None"]),
}

CALLS = {
    "one after another": lambda m: ([f"fn m{i}(mut self) {{ self.n = self.n ^ {i} }}" for i in range(m)], " ".join(f"self.m{i}();" for i in range(m))),
    "one calls the next": lambda m: ([f"fn m{i}(mut self) {{ self.n = self.n ^ {i}{f'; self.m{i + 1}()' if i + 1 < m else ''} }}" for i in range(m)], "self.m0();"),
    "in a circle": lambda m: ([f"fn m{i}(mut self, d: u32) {{ self.n = self.n ^ {i}; if d > 0 {{ self.m{(i + 1) % m}(d - 1) }} }}" for i in range(m)], f"self.m0({m});"),
    "through a trait": lambda m: (["fn by<S: Step>(mut self, s: S) { s.go(mut self) }"], " ".join(f"self.by(S{i} {{}});" for i in range(m))),
}

RUN = {"by itself": "BODY", "in a task": "let t = Io.spawn(move || 1usize); BODY; _ = Io.wait(move t)"}


def cases():
    yield from itertools.product(TYPES, METHODS, SHAPES, CALLS, LAST, RUN)


def program(case):
    n, m, shape, calls, last, run = case
    types, fields = SHAPES[shape](n)
    methods, body = CALLS[calls](m)
    field = LAST[last]
    text = ["use std.alloc.Heap", "use std.task.TaskIo" if run == "in a task" else "", ""] + types + [f"struct Last {{ {field} }}", "", "struct Book {", "    names: Vec<u32> = []", "    n: u32 = 0"]
    text += [f"    {f}" for f in fields] + ["    last: Last = Last {}", "}", "", "impl Book {"] + [f"    {x}" for x in methods]
    if calls == "through a trait":
        text = text[:3] + ["trait Step { fn go(self, mut b: Book) }"] + [f"struct S{i} {{}}\nimpl Step for S{i} {{ fn go(self, mut b: Book) {{ b.n = b.n ^ {i} }} }}" for i in range(m)] + text[3:]
    is_taken = last == "a function that a task takes"
    if is_taken:
        text[:3] = ["use std.alloc.Heap", "use std.task.{TaskIo, Tasks}", "use std.refs.Ref"]
        text += [f"    fn give(mut self, mut ts: Tasks<never> from self) needs Io, Alloc {{ {body} ts.spawn(self.last.f) }}"]
    text += [f"    fn read(mut self){' needs Io, Alloc' if run == 'in a task' else ''} {{ {RUN[run].replace('BODY', body.rstrip(';'))} }}", "}", "", "@noinline", "fn text(n: usize) -> String needs Alloc { \"{n} is a text that has a block of its own\" }", ""]
    fill = {
        "a text": "b.last.n = Some(text(1))",
        "a function that keeps a text": "let t = text(1); b.last.f = move || t.len",
        "a function in an option": "let t = text(1); b.last.f = Some(move || t.len)",
        "functions in a list": "let t = text(1); b.last.f.push(move || t.len)",
        "a function that a task takes": "let got = Ref.new(0usize); let t = text(1); let out = got.clone(); b.last.f = move || out.set(t.len)",
    }.get(last, "")
    seen = {
        "a function that keeps a text": "expect (b.last.f)() == 39",
        "a function in an option": "expect (if b.last.f is Some(f) { f() } else { 0 }) == 39",
        "functions in a list": "expect (b.last.f[0])() == 39",
        "a function that a task takes": "Io.scope(|mut ts: Tasks<never>| { b.give(mut ts); for i in 0..9 { expect text(i).len == 39 } }); expect got.get() == 39",
        "a text": "expect (if b.last.n is Some(x) { x.len } else { 0 }) == 39",
    }.get(last, "")
    lines = ["provide Alloc = Heap {}", "provide Io = TaskIo.new()" if run == "in a task" or is_taken else "", "var b = Book {}", "b.names.push(1)", fill, "b.read()", "let other = text(2)", seen, "expect b.names[0] == 1 && other.len == 39"]
    return "\n".join(text + ['test "a book" {'] + [f"    {x}" for x in lines if x] + ["}", ""])


def ask(*args):
    env = {"DREAM_CLOSES": "always", "DREAM_VERIFY": "1", **os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short"}
    try:
        r = subprocess.run([DREAM, *args], capture_output=True, text=True, env=env, timeout=300)
    except subprocess.TimeoutExpired:
        return "no answer after 300 seconds"
    return r.stdout + r.stderr


def look_at(numbered):
    i, case = numbered
    path = KEEP / f"large_{i}.dream"
    path.write_text(program(case))
    said = ask("check", "--leaks", "--no-cache", str(path))
    if re.search(r"error|no answer|panicked", said):
        return "REFUSED", case, f"{path} {said[:400]}"
    is_named, stays = "W0526" in said, []
    for mode in MODES:
        said = ask("test", mode, "--no-cache", str(path))
        if "1 passed, 0 failed" in said:
            continue
        if "never given back" not in said or re.search(r"expected|panic|twice", said):
            return "WRONG", case, f"{mode} {path} {said[-400:]}"
        stays.append(mode)
    kind = ("NAMED" if is_named else "SILENT") if stays else "FALSE" if is_named else "RIGHT"
    if kind == "RIGHT":
        path.unlink()
    return kind, case, f"{' '.join(stays)} {path}"


def main():
    KEEP.mkdir(parents=True, exist_ok=True)
    every = list(enumerate(cases()))
    random.Random(7).shuffle(every)
    if os.environ.get("CASES_WITH"):
        every = [c for c in every if re.search(os.environ["CASES_WITH"], " | ".join(map(str, c[1])))]
    if os.environ.get("PART"):
        part, parts = map(int, os.environ["PART"].split("/"))
        every = every[part::parts]
    counts, by_size = collections.Counter(), collections.defaultdict(set)
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS") or os.cpu_count())) as pool:
        for kind, case, why in pool.map(look_at, every):
            counts[kind] += 1
            by_size[case[2:]].add((kind, case[:2]))
            if kind != "RIGHT" and counts[kind] <= int(os.environ.get("MOST") or 6):
                print(kind, case, why.replace("\n", " / "), flush=True)
    changes = [(alike, sorted(ways, key=str)) for alike, ways in by_size.items() if len({w[0] for w in ways}) > 1]
    for alike, ways in changes[:6]:
        print("the size alone changes what is given back:", alike, ways)
    print(f"{sum(counts.values())} programs:", dict(counts), f"{len(changes)} change with their size")
    sys.exit(bool(changes or any(counts[k] for k in ("WRONG", "REFUSED", "SILENT"))))


if __name__ == "__main__":
    main()
