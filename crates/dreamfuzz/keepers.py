import collections, concurrent.futures as cf, os, pathlib, re, shutil, subprocess, sys, tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

if len(sys.argv) != 2:
    sys.exit("usage: keepers.py COMPILER, with KINDS=thread,scope,spawn,later CASES_WITH=FORMS REFUSED=1 JOBS=COUNT")
D = str(pathlib.Path(sys.argv[1]).resolve())
H = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-keepers-"))
C = pathlib.Path(__file__).resolve().parent / 'counting.dream'
HEAD = '''use counting.{Counting, ledger}
use std.thread.{Threads, threads}
use std.sync.Atomic
use std.task.{Cancelled, Task, Tasks, TaskIo}
fn look(s: str) -> usize { var h = 7usize; for b in s.bytes() { if b > 127 { panic("reads what was given back") }; h = (h * 31 + b as usize) % 1000003 }; h }
fn eats(move s: String) -> usize { look(s) }
fn text(i: usize) -> String needs Alloc { "{i} of a longer text" }
struct Keeps<F> { f: F, n: usize }
struct Late { f: move fn() }
enum Way<F> { No, Yes(F) }
fn hands(mut t: Threads<never> from f, f: once fn()) { t.start(f) }
fn tasked(mut t: Tasks<Cancelled> from f, f: once fn() fails Cancelled) needs Io { t.spawn(f) }
fn run_here<T>(f: once fn() -> T) -> T { f() }
fn same<F>(move f: F) -> F { move f }
fn first<F>(move f: F, n: usize) -> F { if n > 90 { return move f }; move f }
fn kept<F>(move k: Keeps<F>) -> Keeps<F> { Keeps { f: move k.f, n: k.n + 1 } }
'''
MAKES = '''fn makes(move x: String, seen: view Atomic<usize>) -> once fn() needs Alloc { move || { let _ = seen.add(look(x)) } }
'''
BODY = "move || { Y let _ = seen.add(L) }"
FORMS = {
 "in place": "START(F)",
 "named": "let f = F\nSTART(f)",
 "second name": "let f = F\nlet g = move f\nSTART(g)",
 "third name": "let f = F\nlet g = move f\nlet h = move g\nSTART(h)",
 "filled again": "var f = F\nlet g = move f\nSTART(g)",
 "in a struct": "let k = Keeps { f: F, n: 3 }\nSTART(k.f)",
 "named into a struct": "let f = F\nlet k = Keeps { f: move f, n: 3 }\nSTART(k.f)",
 "out of a struct": "let k = Keeps { f: F, n: 3 }\nlet g = move k.f\nSTART(g)",
 "taken apart": "let k = Keeps { f: F, n: 3 }\nlet Keeps { f, n } = move k\nSTART(f)",
 "struct by call": "let k = Keeps { f: F, n: 3 }\nSTART(move || (k.f)()Q)",
 "in a list": "let l = [F]\nSTART(l[0])",
 "list for": "let l = [F]\nfor f in l.into_iter() { START(f) }",
 "list looked": "let l = [F]\nfor f in l { START(f) }",
 "list popped": "var l: Vec<_> = Vec.new()\nl.push(F)\nif l.pop() is Some(f) { START(f) }",
 "list else": "var l: Vec<_> = Vec.new()\nl.push(F)\nlet f = l.pop() else { continue }\nSTART(f)",
 "in an option": "let o = Some(F)\nif o is Some(f) { START(f) }",
 "option else": "let o = Some(F)\nlet f = o else { continue }\nSTART(f)",
 "option match": "let o = Some(F)\nmatch o { Some(f) => { START(f) }, None => {} }",
 "option match moved": "let o = Some(F)\nmatch move o { Some(f) => { START(f) }, None => {} }",
 "in an enum": "let o = Way.Yes(F)\nmatch o { Way.Yes(f) => { START(f) }, Way.No => {} }",
 "in a pair": "let p = (F, 3)\nSTART(p.0)",
 "pair apart": "let (f, n) = (F, 3)\nSTART(f)",
 "out of same": "let f = same(F)\nSTART(f)",
 "same in place": "START(same(F))",
 "named same": "let f = F\nSTART(same(move f))",
 "out of first": "let f = first(F, i)\nSTART(f)",
 "made": "let f = makes(move x, seen)\nSTART(f)",
 "made in place": "START(makes(move x, seen))",
 "struct by a function": "let k = kept(Keeps { f: F, n: 3 })\nSTART(k.f)",
 "boxed": "let f = Box.new(F)\nlet g = f.unbox()\nSTART(g)", "boxed in place": "let f = Box.new(F)\nSTART(f.unbox())", "replaced": "var o = Some(F)\nlet g = o.take() else { continue }\nSTART(g)", "from a map": "let m = [F].into_iter().map(|f| Keeps { f: move f, n: 1 }).collect()\nfor k in m.into_iter() { START(k.f) }", "given back by run": "let f = run_here(|| F)\nSTART(f)", "two in one turn": "let f = F\nlet y = text(7)\nlet g = move || { let _ = look(y) }\nSTART(f)\nif i > 90 { g() }",
 "late": "let l = Late { f: F }\nSTART(l.f)",
 "late list": "var l: Vec<move fn()> = []\nl.push(F)\nfor f in l.into_iter() { START(f) }",
 "branch": "let f = if i < 90 { F } else { continue }\nSTART(f)",
 "block": "let f = { let g = F\nmove g }\nSTART(f)",
 "in a closure": "let f = F\nlet g = move || { f()Q }\nSTART(g)",
 "in two closures": "let f = F\nlet g = move || { f()Q }\nlet h = move || { g()Q }\nSTART(h)",
 "looked closure": "let f = F\nlet g = || { f()Q }\nSTART(g)",
 "through hands": "let f = F\nHANDS(f)",
 "through hands in place": "HANDS(F)",
 "through hands of a struct": "let k = Keeps { f: F, n: 3 }\nHANDS(k.f)",
 "through hands second": "let f = F\nlet g = move f\nHANDS(g)",
}
def program(kind, form, eats, own):
    x = "eats(move x)" if eats else "look(x)"
    f = BODY.replace("L", x).replace("Y ", "" if kind in ("thread", "later") else "Io.yield()?; ")
    start = {"thread": "t.start", "scope": "t.spawn", "spawn": "all_of.push(Io.spawn", "later": "later.push"}[kind]
    text = FORMS[form].replace("START(makes", "START (makes")
    q = "" if kind in ("thread", "later") else "?"
    text = text.replace("START (", "START(")
    out, k = "", 0
    hand = {"thread": "hands(mut t, ", "scope": "tasked(mut t, ", "spawn": None, "later": None}[kind]
    if "HANDS(" in text:
        if not hand: return None
        text = text.replace("HANDS(", hand)
    text = text.replace("Q", q)
    if kind == "spawn":
        while "START(" in text:
            a = text.index("START("); d = 0; b = a + 5
            while True:
                d += {"(": 1, ")": -1}.get(text[b], 0); b += 1
                if d == 0: break
            text = text[:a] + start + text[a + 5:b] + ")" + text[b:]
    text = text.replace("START(", start + "(").replace("F", "\0").replace("\0", "F")
    text = re.sub(r"(?<![A-Za-z])F(?![A-Za-z])", lambda m: f, text)
    loop = f"for i in 0..3usize {{\nlet x = text(i)\n{text}\n}}"
    if kind == "thread": work = f"threads(|mut t| {{\n{loop}\n}})"
    if kind == "scope": work = f"provide Io = TaskIo.new()\nIo.scope(|mut t| {{\n{loop}\n}}) catch {{ _ => seen.add(1) }}"
    if kind == "spawn": work = f"provide Io = TaskIo.new()\nvar all_of: Vec<Task<(), Cancelled>> = []\n{loop}\nfor t in all_of.into_iter() {{ Io.wait(move t) catch {{ _ => {{}} }} }}"
    if kind == "later": work = f"var later: Vec<_> = Vec.new()\n{loop}\nfor g in later.into_iter() {{ g() }}"
    if kind == "later": work = re.sub(r"later\.push\((\w+(?:\.\w+)?)\)", r"later.push(move \1)", work)
    alloc = "shared Alloc" if own else "Alloc"
    return HEAD + (MAKES if "makes" in FORMS[form] else "") + f"fn go(seen: view Atomic<usize>) needs {alloc} {{\n{work}\n}}\nfn main() needs Out {{\nprovide Alloc = Counting.new(ledger())\nfor turn in 0..20 {{\nlet seen = Atomic.new(0usize)\ngo(seen)\nif seen.load() != look(\"0 of a longer text\") + look(\"1 of a longer text\") + look(\"2 of a longer text\") {{ panic(\"a wrong sum\") }}\n}}\nOut.println(\"right\")\n}}\n"
def run(job):
    kind, form, eats, own = job
    p = program(*job)
    if p is None: return job, "-"
    n = f"{kind}-{form}-{'eats' if eats else 'looks'}-{'shared' if own else 'plain'}".replace(" ", "_")
    d = H / n; d.mkdir(parents=True, exist_ok=True); (d / "main.dream").write_text(p); shutil.copy(C, d / "counting.dream")
    env = {**os.environ, "DREAM_WAITS_FOR_STD": "1", "DREAM_DIAGNOSTICS": "text"}
    said = []
    for m in ["--debug", "-O", "--small"]:
        b = subprocess.run([D, "build", "--no-cache", "-j1", "--accept-assume", m, "-o", "p", "main.dream"], cwd=d, env=env, capture_output=True, text=True)
        if b.returncode: return job, "refused " + next((l for l in b.stderr.split("\n") if l.startswith("error")), b.stderr[-200:])[:150]
        for _ in range(2):
            r = subprocess.run(["./p"], cwd=d, capture_output=True, text=True, timeout=60)
            if r.stdout != "right\n": said.append(f"{m} {r.returncode} {r.stderr.split(chr(10))[0][:60]}")
    return job, "WRONG " + "; ".join(sorted(set(said))) if said else "right"
ONLY = os.environ.get("CASES_WITH")
jobs = [(k, f, e, o) for k in (os.environ.get("KINDS") or "thread,scope,spawn,later").split(",") for f in FORMS if not ONLY or f in ONLY.split(",") for e in [False, True] for o in ([True] if k == "thread" else [True, False])]
c = collections.Counter(); wrong = []; ref = collections.defaultdict(set)
with cf.ThreadPoolExecutor(int(os.environ.get("JOBS", "4"))) as pool:
    for job, r in pool.map(run, jobs):
        c[r.split()[0]] += 1
        if r.startswith("WRONG"): wrong.append((job, r))
        if r.startswith("refused"): ref[job[1]].add((job[0], r[:130]))
print(dict(c))
for j, r in wrong: print(j[0], "|", j[1], "|", "eats" if j[2] else "looks", "|", "shared" if j[3] else "plain", "|", r[:110])
if os.environ.get("REFUSED"):
    for f, s in ref.items():
        for k, r in sorted(s): print("  ", f, k, r)
if wrong: sys.exit(f"programs kept in {H}")
