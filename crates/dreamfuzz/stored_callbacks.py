import collections, concurrent.futures, os, pathlib, random, shutil, subprocess, sys, tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

HERE = pathlib.Path(__file__).resolve().parent
MODES = [["--debug"], ["-O"], ["--small"], ["-O", "--cpu=native"]]
HEAD = """use counting.{Counting, Ledger, ledger}

struct Two { name: String, all: Vec<u64>, n: u64 }
struct Tiny { a: u32, b: u16 }
enum Kind { No, Text(String), Number(u64) }

trait Seen { fn seen(self) -> u64 }
impl Seen for Two { fn seen(self) -> u64 { self.name.len as u64 +% self.all.len as u64 +% self.n } }
impl Seen for String { fn seen(self) -> u64 { self.len as u64 } }

fn double(x: u64) -> u64 { x *% 2 }
fn same_as_double(x: u64) -> u64 { x *% 2 }
fn less(x: u64) -> u64 { x -% 3 }
@noinline
fn text(n: u64) -> String needs Alloc { "a text with the number {n} in it" }
@noinline
fn list(n: u64) -> Vec<u64> needs Alloc { (0..n % 9 + 2).map(|i| i *% n).collect() }
fn one_of(n: u64) -> Kind needs Alloc { match n % 3 { 0 => Kind.No, 1 => Kind.Text(text(n)), _ => Kind.Number(n) } }
"""
MADE = [
    ("", "x +% n"), ("", "x ^ n"), ("", "x *% (n | 1)"), ("", "x"), ("", "x +% 1"), ("", "double(x)"), ("", "same_as_double(x)"), ("", "less(x)"),
    ("let m = n *% 7", "x +% n *% m"), ("let (a, b, c) = (n, n ^ 5, n +% 9)", "x +% a *% b ^ c"),
    ("let t = Tiny { a: n as u32, b: 3 }", "x +% t.a as u64 +% t.b as u64"),
    ("let s = text(n)", "x +% s.len as u64"), ("let s = text(n)", "{ let _ = s.len; x }"), ("let v = list(n)", "{ let _ = v.len; x }"),
    ("let v = list(n)", "x +% v[(x % v.len as u64) as usize]"), ("let v = list(n)", "x +% v.len as u64"),
    ("let w = Two { name: text(n), all: list(n), n }", "x +% w.name.len as u64 *% w.n +% w.all[1]"),
    ("let s = text(n)\n    let v = list(n)", "x +% (s.len + v.len) as u64"),
    ("let o: String? = if n % 2 == 0 { None } else { Some(text(n)) }", "if o is Some(s) { x +% s.len as u64 } else { x ^ 1 }"),
    ("let k = one_of(n)", "match k { No => x, Text(s) => x +% s.len as u64, Number(m) => x ^ m }"),
    ("let a: any Seen = Two { name: text(n), all: list(n), n }", "x +% a.seen()"), ("let a: any Seen = text(n)", "x +% a.seen()"),
    ("let xs = [n; 6]", "x +% xs[(x % 6) as usize]"),
]
NESTED = [("let f = act{of}(KIND, n)", "f(x) +% 1"), ("let f = act{of}(KIND, n)\n    let g = act{of}(OTHER, n +% 1)", "g(f(x))"), ("let all: Vec<Act{of}> = (0..KIND).map(|i| act{of}(i, n)).collect()", "{ var y = x; for f in all { y = f(y) }; y }")]
USES = [
    "let f = act{of}(k % KINDS, x)\n        x = f(x)",
    "let f = act{of}(k % KINDS, x)\n        if x % 3 == 0 { x = f(x) }",
    "all{of}.push(act{of}(k % KINDS, x))",
    "if all{of}.pop() is Some(f) { x = f(x) }",
    "if all{of}.len > 3 { all{of}.remove(x as usize % all{of}.len) }",
    "if all{of}.len > 40 { all{of}.clear() }",
    "for f in all{of} { x = f(x) }",
    "if all{of}.len > 0 { let at = x as usize % all{of}.len\n        all{of}[at] = act{of}(k % KINDS, x) }",
    "one{of} = if x % 4 == 0 { None } else { Some(act{of}(k % KINDS, x)) }",
    "if one{of} is Some(f) { x = f(x) }",
    "held{of} = Held{of} { f: act{of}(k % KINDS, x), n: x }\n        x = (held{of}.f)(x) +% held{of}.n",
    "let moved = move held{of}\n        x = (moved.f)(x)\n        held{of} = Held{of} { f: act{of}((k + 1) % KINDS, x), n: 1 }",
    "named{of}.insert(\"name {x % 5}\", act{of}(k % KINDS, x))",
    "if named{of}.get(\"name {x % 5}\") is Some(f) { x = f(x) }",
    "x = through{of}(act{of}(k % KINDS, x), x)",
    "x = lent{of}(act{of}(k % KINDS, x), x)",
    "let some: Vec<Act{of}> = (0..k % 5).map(|i| act{of}(i % KINDS, x)).collect()\n        for f in some { x = f(x) }",
    "if k % 7 == 6 { let f = act{of}(k % KINDS, x)\n        return x +% f(x) }",
    "x = more{of}(act{of}(k % KINDS, x), 3)(x)",
]
CONSTS = ["const FIRST{of}: Act{of} = move |x| double(x)\n", "const FIRST{of}: Act{of} = move |x| x +% 77\n"]


def family(r, of):
    kinds = r.choice([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15])
    chosen = r.sample(MADE, min(kinds, len(MADE)))
    if r.random() < 0.3:
        chosen = [c for c in chosen if not c[0]] or chosen[:1]
    if len(chosen) > 1 and r.random() < 0.4:
        chosen[r.randrange(1, len(chosen))] = r.choice(NESTED)
    if r.random() < 0.3:
        chosen.append(r.choice(chosen))
    arms = []
    for i, (before, body) in enumerate(chosen):
        before = before.replace("KIND", str(r.randrange(max(i, 1)))).replace("OTHER", str(r.randrange(max(i, 1))))
        if i == 0 and "f(x)" in body or i == 0 and "for f" in body:
            before, body = MADE[0]
        arms.append(f"    if kind == {i} {{\n    {before}\n    return move |x| {body}\n    }}\n")
    out = f"type Act{of} = move fn(u64) -> u64\n"
    out += f"struct Held{of} {{ f: Act{of}, n: u64 }}\n"
    out += f"@noinline\nfn act{of}(kind: usize, n: u64) -> Act{of}\n    needs Alloc\n{{\n{''.join(arms)}    move |x| x\n}}\n"
    out += f"@noinline\nfn through{of}(move f: Act{of}, x: u64) -> u64 needs Alloc {{ if x % 5 == 1 {{ return x }}; f(x) }}\n@noinline\nfn lent{of}(f: Act{of}, x: u64) -> u64 {{ f(f(x)) }}\n"
    out += f"fn more{of}(move f: Act{of}, n: u64) -> Act{of} needs Alloc {{ move |x| f(x +% n) }}\n"
    start, uses = "", list(USES)
    if r.random() < 0.3:
        out += r.choice(CONSTS)
        uses += ["x = FIRST{of}(x)"] * 2
    uses = r.sample(uses, r.randrange(4, 12))
    start = f"    var all{of}: Vec<Act{of}> = []\n    var one{of}: Act{of}? = None\n    var held{of} = Held{of} {{ f: act{of}(0, x), n: 2 }}\n    var named{of}: Map<String, Act{of}> = Map.new()\n"
    arms = "".join(f"        if (x ^ k as u64) % {r.choice([1, 2, 3])} == 0 {{\n        {u}\n        }}\n" for u in uses).replace("KINDS", str(len(chosen) + 1))
    end = f"    x +%= all{of}.len as u64 +% named{of}.len as u64 +% held{of}.n\n    if one{of} is Some(f) {{ x = f(x) }}\n"
    return tuple(t.replace("{of}", of) for t in (out, start, arms, end))


def program(seed):
    r = random.Random(seed)
    families = [family(r, "A")] + ([family(r, "C")] if r.random() < 0.3 else [])
    body = "".join(f[1] for f in families) + f"    for k in 0..{r.choice([7, 30, 60])}usize {{\n" + "".join(f[2] for f in families) + "    }\n" + "".join(f[3] for f in families)
    return HEAD + "".join(f[0] for f in families) + f"fn work(turn: u64) -> u64\n    needs Alloc\n{{\n    var x = turn *% 977 +% 5\n{body}    x\n}}\nfn main() needs Out {{\n    let book = ledger()\n    provide Alloc = Counting.new(book)\n    for t in 0..12u64 {{ Out.println(\"{{work(t)}}\") }}\n    Out.println(\"left {{book.count()}}\")\n}}\n"


def judged(dream, seed, home):
    folder = home / str(seed)
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "main.dream").write_text(program(seed))
    shutil.copy(HERE / "counting.dream", folder)
    first = None
    for i, mode in enumerate(MODES):
        built = subprocess.run([dream, "build", "main.dream", *mode, "--accept-assume", "--no-cache", "-o", f"p{i}"], cwd=folder, capture_output=True, text=True)
        if built.returncode:
            return ("refused" if built.returncode == 1 and "panicked" not in built.stderr else "WRONG: crash"), seed, built.stderr[:600]
        ran = subprocess.run([folder / f"p{i}"], capture_output=True, text=True, timeout=60)
        got = (ran.returncode, ran.stdout, ran.stderr)
        if ran.returncode or not ran.stdout.endswith("left 0\n"):
            return f"WRONG: {mode}", seed, str(got)[-400:]
        if first is None:
            first = got
        elif got != first:
            return f"WRONG: {mode} differs", seed, ""
    shutil.rmtree(folder)
    return "right", seed, ""


def main():
    if len(sys.argv) < 4:
        sys.exit("usage: stored_callbacks.py COMPILER FIRST_SEED COUNT [JOBS], or stored_callbacks.py show SEED 0")
    if sys.argv[1] == "show":
        return print(program(int(sys.argv[2])))
    dream, first, count = str(pathlib.Path(sys.argv[1]).resolve()), int(sys.argv[2]), int(sys.argv[3])
    home = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-stored-callbacks-"))
    counts, wrong, shown = collections.Counter(), 0, 0
    with concurrent.futures.ThreadPoolExecutor(int(sys.argv[4]) if len(sys.argv) > 4 else os.cpu_count()) as pool:
        for what, seed, said in pool.map(lambda s: judged(dream, s, home), range(first, first + count)):
            counts[what] += 1
            wrong += what.startswith("WRONG")
            if what.startswith("WRONG") or what == "refused" and shown < 3:
                shown += 1
                print(f"{what} {home}/{seed}: {said}", flush=True)
    print(f"{home}: " + ", ".join(f"{n} {what}" for what, n in counts.most_common()))
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
