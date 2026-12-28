import concurrent.futures as cf, os, pathlib, re, shutil, subprocess, sys, tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

if len(sys.argv) != 3:
    sys.exit("usage: losses.py OLDER_COMPILER COMPILER")
OLD, NEW = (str(pathlib.Path(x).resolve()) for x in sys.argv[1:3]); H = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-losses-"))
C = pathlib.Path(__file__).resolve().parent / 'counting.dream'
HEAD = '''use counting.{Counting, ledger}
use std.lock.{Lock, Once}
use std.thread.{Threads, threads}
use std.sync.Atomic
use std.task.{Cancelled, Channel, TaskIo}
enum Bad { Short }
struct Item { name: String, n: usize }
struct Keeps<F> { f: F }
struct Hook { f: move fn(usize) -> usize }
trait Runs { fn runs(self, f: fn(usize) -> usize) -> usize; fn runs_once(self, f: once fn() -> usize) -> usize { f() } }
struct A {}
struct B { n: usize }
impl Runs for A { fn runs(self, f: fn(usize) -> usize) -> usize { f(1) } }
impl Runs for B { fn runs(self, f: fn(usize) -> usize) -> usize { f(self.n) + f(2) } }
fn look(s: str) -> usize { var h = 7usize; for b in s.bytes() { h = (h * 31 + b as usize) % 1000003 }; h }
fn text(i: usize) -> String needs Alloc { "{i} of a longer text" }
fn hidden(n: usize) -> any Runs needs Alloc { B { n } }
fn walk(n: usize, f: fn(usize) -> usize) -> usize { if n == 0 { f(0) } else { walk(n - 1, f) + f(n) } }
fn even(n: usize, f: fn(usize) -> usize) -> usize { if n == 0 { f(0) } else { odd(n - 1, f) } }
fn odd(n: usize, f: fn(usize) -> usize) -> usize { if n == 0 { f(1) } else { even(n - 1, f) } }
fn calls(f: once fn() -> usize) -> usize { f() }
fn twice(f: fn(usize) -> usize) -> usize { f(1) + f(2) }
fn wrapped(f: fn(usize) -> usize) -> usize { twice(|x| f(x) + 1) }
fn taken(move f: move fn(usize) -> usize) -> usize { f(3) }
fn owned<F>(move f: F) -> F { move f }
fn with_runs<R: Runs>(r: R, f: fn(usize) -> usize) -> usize { r.runs(f) }
fn tries(f: once fn() -> usize fails Bad) -> usize { f() catch { _ => 3 } }
fn maybe_on_thread(on: bool, f: once fn()) { if on { threads(|mut t| t.start(|| f())) } else { f() } }
fn each(all: [usize], f: fn(usize)) { for a in all { f(a) } }
fn folds(all: [usize], start: usize, f: fn(usize, usize) -> usize) -> usize { var s = start; for a in all { s = f(s, a) }; s }
fn makes(n: usize) -> Hook needs Alloc { let s = text(n); Hook { f: move |x| look(s) + x } }
fn gives(all: [usize], f: fn(usize) -> usize) -> Iter<usize> from (all, f) { for a in all { yield f(a) } }
fn memo(mut m: Map<usize, usize>, k: usize, f: once fn() -> usize) -> usize needs Alloc { if m.get(k) is Some(v) { return v }; let v = f(); m.insert(k, v); v }
'''
CL = "move |x: usize| look(s) + x"
FORMS = {
 "walk": "n += walk(3, F)", "walk named": "let f = F\nn += walk(3, f)", "two in turn": "n += even(3, F)", "two in turn named": "let f = F\nn += even(3, f)",
 "trait": "n += A {}.runs(F)", "trait named": "let f = F\nn += B { n: 2 }.runs(f)", "bound": "n += with_runs(A {}, F)", "any": "let a = hidden(3)\nn += a.runs(F)", "any named": "let a = hidden(3)\nlet f = F\nn += a.runs(f)", "trait default": "n += A {}.runs_once(move || look(s))", "any default": "let a = hidden(2)\nn += a.runs_once(move || look(s))",
 "once": "n += calls(move || look(s))", "once named": "let f = move || look(s)\nn += calls(f)", "wrapped": "n += wrapped(F)", "wrapped named": "let f = F\nn += wrapped(f)", "taken": "n += taken(F)", "taken named": "let f = F\nn += taken(move f)",
 "called": "let f = F\nn += f(1) + f(2)", "second name": "let f = F\nlet g = move f\nn += g(1)", "struct": "let k = Keeps { f: F }\nn += (k.f)(1)", "hook": "let k = Hook { f: F }\nn += (k.f)(1)", "hooks": "var l: Vec<Hook> = []\nl.push(Hook { f: F })\nfor k in l { n += (k.f)(1) }", "list of fn": "var l: Vec<move fn(usize) -> usize> = []\nl.push(F)\nfor f in l { n += f(1) }", "made": "let f = makes(3)\nn += (f.f)(1)", "made in turn": "n += (makes(3).f)(1)", "generic": "let f = owned(F)\nn += f(1)",
 "map sum": "n += [1usize, 2].iter().map(F).sum()", "map named": "let f = F\nn += [1usize, 2].iter().map(f).sum()", "filter": "n += [1usize, 2].iter().filter(move |x| x + s.len > 2).count()", "fold": "n += [1usize, 2].iter().fold(0usize, move |a, x| a + x + s.len)", "sort": "var l = [3usize, 1, 2]\nl.sort_by_key(move |x| (x * 7 + s.len) % 5)\nn += l[0]", "sort named": "var l = [3usize, 1, 2]\nlet f = move |x: usize| (x * 7 + s.len) % 5\nl.sort_by_key(f)\nn += l[0]", "option map": "n += Some(3usize).map(F) else { 0 }", "collect": "let l: Vec<usize> = [1usize, 2].iter().map(F).collect()\nn += l[0]", "any all": "if [1usize, 2].iter().any(move |x| x == s.len) { n += 1 }", "position": "n += [1usize].iter().position(move |x| x == s.len) else { 4 }",
 "own gen": "for x in gives([1, 2], F) { n += x }", "own gen named": "let f = F\nfor x in gives([1, 2], f) { n += x }", "own gen left": "for x in gives([1, 2], F) { n += x; break }", "folds": "n += folds([1, 2], 0, move |a, x| a + x + s.len)", "each": "each([1, 2], move |x| { let _ = look(s) + x })",
 "lock": "let l = Lock.new(3usize)\nl.change(move |mut v| v += s.len)\nn += l.end()", "lock named": "let l = Lock.new(3usize)\nlet f = move |mut v: usize| { v += s.len }\nl.change(f)\nn += l.end()", "once cell": "let o: Once<usize> = Once.new()\nn += o.get(move || look(s))", "tries": "n += tries(move || { if s.len == 2 { fail Bad.Short }; look(s) })", "tries named": "let f = move || { if s.len == 2 { fail Bad.Short }; look(s) }\nn += tries(f)", "memo": "var m: Map<usize, usize> = Map.new()\nn += memo(mut m, i, move || look(s))",
 "map update": "var m: Map<usize, usize> = Map.new()\nm.update(3, 0, move |mut v| v += s.len)\nn += m.len", "closure in closure": "let f = F\nlet g = move |x: usize| f(x) + 1\nn += twice(g)", "closure in closure once": "let f = F\nn += calls(move || f(1))",
 "par each": "let a = Atomic.new(0usize)\n[1usize, 2].par_each(|x| { let _ = a.add(look(s) + x) })", "par each move": "let l: Vec<usize> = [1usize, 2].par_map(F)\nn += l[0]", "maybe thread": "maybe_on_thread(false, move || { let _ = look(s) })", "threads whole": "let a = Atomic.new(0usize)\nthreads(|mut t| { t.start(|| { let _ = a.add(look(s)) }) })", "threads two": "let a = Atomic.new(0usize)\nlet r = text(8)\nthreads(|mut t| { t.start(|| { let _ = a.add(look(s)) })\nlet q = text(9)\nn += look(q) })\nn += look(r)", "threads beside": "let a = Atomic.new(0usize)\nlet f = F\nn += twice(f)\nthreads(|mut t| { t.start(|| { let _ = a.add(1) }) })",
 "io both": "provide Io = TaskIo.new()\nlet (a, b) = Io.both(|| look(s), || 3) \nn += a + b", "io map": "provide Io = TaskIo.new()\nlet l = Io.map([1usize, 2], 2, |x| look(s) + x)\nn += l[0]", "io scope": "provide Io = TaskIo.new()\nIo.scope(|mut t| { t.spawn(|| { let _ = look(s) }) })", "io scope beside": "provide Io = TaskIo.new()\nlet f = F\nn += twice(f)\nIo.scope(|mut t| { t.spawn(|| { let r = text(3); let _ = look(r) }) })", "io spawn": "provide Io = TaskIo.new()\nlet t = Io.spawn(|| look(s))\nn += Io.wait(move t)", "io spawn own": "provide Io = TaskIo.new()\nlet t = Io.spawn(|| { let r = text(3); look(r) })\nn += Io.wait(move t) + look(s)", "io within": "provide Io = TaskIo.new()\nlet t = Io.within(std.time.Duration { nanos: 100000000 }, || look(s))\nif t is Some(q) { n += q }",
 "run then thread": "let a = Atomic.new(0usize)\nlet r = text(5)\nlet f = move || look(r)\nn += f()\nthreads(|mut t| { t.start(|| { let _ = a.add(look(s)) }) })", "string join": "let l: Vec<String> = [1usize, 2].iter().map(move |x| \"{s}{x}\").collect()\nn += l[1].len", "nested map": "let l: Vec<String> = [1usize, 2].iter().map(|x| [1usize].iter().map(move |y| text(x + y)).collect().join(\"-\")).collect()\nn += l[1].len",
 "defer": "defer noise(s.len)\nn += 1", "replace": "var f = makes(1)\nlet g = replace(mut f, makes(2))\nn += (f.f)(1) + (g.f)(1)", "box fn": "let f = Box.new(F)\nn += (f.unbox())(2)", "map of hooks": "var m: Map<usize, Hook> = Map.new()\nm.insert(i, Hook { f: F })\nif m.get(i) is Some(h) { n += (h.f)(2) }",
}
def run(name):
    out = {}
    for nm, D in (("old", OLD), ("new", NEW)):
        d = H / (name.replace(" ", "_") + "_" + nm); d.mkdir(parents=True, exist_ok=True); shutil.copy(C, d / "counting.dream")
        t = re.sub(r"(?<![A-Za-z])F(?![A-Za-z])", lambda m: CL, FORMS[name])
        for al in ("Alloc", "shared Alloc"):
            (d / "main.dream").write_text(HEAD + f"fn noise(n: usize) {{}}\nfn go(i: usize) -> usize needs {al} {{\nvar n = 0usize\nlet s = text(i)\n{t}\nn\n}}\nfn main() needs Out {{\nlet book = ledger()\nprovide Alloc = Counting.new(book)\nvar n = 0usize\nfor i in 0..10usize {{ n += go(i) }}\nOut.println(\"{{n % 100000}} live {{book.count()}}\")\n}}\n")
            b = subprocess.run([D, "build", "--no-cache", "-j1", "--accept-assume", "--debug", "-o", "p", "main.dream"], cwd=d, env={**os.environ, "DREAM_WAITS_FOR_STD": "1", "DREAM_DIAGNOSTICS": "text"}, capture_output=True, text=True)
            if b.returncode == 0: break
        if b.returncode: out[nm] = next((l for l in b.stderr.split("\n") if l.startswith("error")), b.stderr[-200:])[:110]; continue
        r = subprocess.run(["./p"], cwd=d, capture_output=True, text=True, timeout=30)
        out[nm] = r.stdout.strip() if r.returncode == 0 else f"{r.returncode} {r.stderr[:80]}"
    return name, out
same = 0
with cf.ThreadPoolExecutor(3) as pool:
    for name, o in pool.map(run, FORMS):
        if o["old"] == o["new"]:
            same += 1
            if "live 0" not in o["old"]: print(f"  same     {name}: {o['old']}")
        else: print(f"  CHANGED  {name}: {o['old']}  ->  {o['new']}")
print(same, "the same of", len(FORMS))
