import collections
import concurrent.futures
import os
import pathlib
import re
import subprocess
import sys
import tempfile

os.environ.setdefault("DREAM_VERIFY", "1")
ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-jobs-"))
JOBS = int(os.environ.get("JOBS") or os.cpu_count())
MODES = ("--debug", "-O", "--interp")
AT_ONCE = 30
TEXT = 13
MADE = {
    "named": "let t = text(k); let f: move fn() -> usize = move || t.len",
    "of a function": "let f = job(k)",
    "holds nothing": "let f = plain(k)",
    "var": "var f = job(k); f = job(k + 1)",
    "of an if": "let f = if k % 2 == 0 { job(k) } else { plain(k) }",
    "of a list": "var l: Vec<move fn() -> usize> = [job(k), plain(k)]; let f = l.remove(0)",
    "of an option": "var o: Option<move fn() -> usize> = Some(job(k)); let f = if o.take() is Some(x) { move x } else { plain(k) }",
    "out of a pattern": "let o: Option<move fn() -> usize> = Some(job(k)); if o is None { continue }; let f = o.unwrap()",
    "holds another": "let g = job(k); let f: move fn() -> usize = move || g() + 1",
    "of a struct": "let s = Named { f: job(k), name: text(k) }; let f = move s.f",
}
GIVES = {"holds nothing": "k + 1", "of an if": "T if k % 2 == 0 else k + 1", "holds another": "T + 1"}
ABOVE = {
    "": "",
    "an inner Heap": "provide Alloc = Heap {}",
    "an inner Arena": "provide Alloc = Arena {}",
}
START = {
    "waited at once": ("n += Io.wait(Io.spawn(f))", "f"),
    "waited later": ("let a = Io.spawn(f); WAY; n += Io.wait(move a)", "f"),
    "stopped": ("let a = Io.spawn(f); Io.cancel(a); n += Io.wait(move a)", "f"),
    "twice": ("n += Io.wait(Io.spawn(f)); n += Io.wait(Io.spawn(f))", "2*f"),
    "two at once": ("let a = Io.spawn(f); let b = Io.spawn(f); n += Io.wait(move a) + Io.wait(move b)", "2*f"),
    "called after": ("n += Io.wait(Io.spawn(f)); n += f()", "2*f"),
    "called beside": ("let a = Io.spawn(f); n += f(); n += Io.wait(move a)", "2*f"),
    "one way": ("if k % 2 == 0 { n += Io.wait(Io.spawn(f)) }", "f if k%2==0 else 0"),
    "one way, else called": ("if k % 2 == 0 { n += Io.wait(Io.spawn(f)) } else { n += f() }", "f"),
    "two of a kind": ("let g = job(k + 5); let a = Io.spawn(f); let b = Io.spawn(g); n += Io.wait(move a) + Io.wait(move b)", "f+T"),
    "one kept": ("let g = job(k + 5); n += Io.wait(Io.spawn(f)) + g()", "f+T"),
    "filled again": ("var h = move f; n += Io.wait(Io.spawn(h)); h = job(k + 2); n += Io.wait(Io.spawn(h))", "f+T"),
    "handed on": ("n += started(move f)", "f"),
    "handed on, generic": ("n += started_any(move f)", "f"),
    "lent on": ("n += lent(f)", "f"),
    "in a scope": ("Io.scope(|mut s| { s.spawn(move || { let _ = f() }) }); n += 1", "1"),
    "in a scope, called after": ("Io.scope(|mut s| { s.spawn(|| { let _ = f() }) }); n += f()", "f"),
    "a job of a scope": ("let q = quiet(k); Io.scope(|mut s| { s.spawn(q) }); n += f()", "f"),
    "jobs of a scope": ("let all = [quiet(k), quiet(k + 1)]; Io.scope(|mut s| { for q in move all { s.spawn(q) } }); n += f()", "f"),
    "a job taken out in a scope": ("var all: Vec<move fn()> = [quiet(k), quiet(k + 1)]; Io.scope(|mut s| { let q = all.remove(0); s.spawn(q) }); n += f()", "f"),
    "a job popped in a scope": ("var all: Vec<move fn()> = [quiet(k), quiet(k + 1)]; Io.scope(|mut s| { if all.pop() is Some(q) { s.spawn(q) } }); n += f()", "f"),
    "jobs popped in a scope": ("var all: Vec<move fn()> = [quiet(k), quiet(k + 1)]; Io.scope(|mut s| { while all.pop() is Some(q) { s.spawn(q) } }); n += f()", "f"),
    "jobs popped around a scope": ("var all: Vec<move fn()> = [quiet(k), quiet(k + 1)]; while all.pop() is Some(q) { Io.scope(|mut s| { s.spawn(q) }) }; n += f()", "f"),
    "failing jobs of a scope": ("let q = late(k); let r2 = late(k); let r = try Io.scope(|mut s| { s.spawn(q); s.spawn(r2) }); if r is Err(e) { let other = same_size(k); n += told(e.why) + other.len * 0 }; n += f()", "f+T"),
    "failing jobs written before a scope": ("let t1 = text(k); let t2 = text(k); let late1 = move || { if t1.len > 0 { fail Late { why: \"{t1}\" } } }; let late2 = move || { if t2.len > 0 { fail Late { why: \"{t2}\" } } }; let r = try Io.scope(|mut s| { s.spawn(late1); s.spawn(late2) }); if r is Err(e) { let other = same_size(k); n += told(e.why) + other.len * 0 }; n += f()", "f+T"),
    "one failing job of a scope": ("let q = late(k); let r = try Io.scope(|mut s| { s.spawn(q) }); if r is Err(e) { let other = same_size(k); n += told(e.why) + other.len * 0 }; n += f()", "f+T"),
    "failing jobs of a list": ("let all = [late(k), late(k), late(k)]; let r = try Io.scope(|mut s| { for q in move all { s.spawn(q) } }); if r is Err(e) { let other = same_size(k); n += told(e.why) + other.len * 0 }; n += f()", "f+T"),
    "failing jobs popped": ("var all: Vec<move fn() fails Late> = [late(k), late(k), late(k)]; let r = try Io.scope(|mut s| { while all.pop() is Some(q) { s.spawn(q) } }); if r is Err(e) { let other = same_size(k); n += told(e.why) + other.len * 0 }; n += f()", "f+T"),
    "a failing job beside one written there": ("let q = late(k); let t = text(k); let r = try Io.scope(|mut s| { s.spawn(q); s.spawn(|| { if t.len > 0 { fail Late { why: \"{t}\" } } }) }); if r is Err(e) { let other = same_size(k); n += told(e.why) + other.len * 0 }; n += f()", "f+T"),
    "failing jobs made in an inner Heap": ("let r3 = { provide Alloc = Heap {}; let q = late(k); let r2 = late(k); let r = try Io.scope(|mut s| { s.spawn(q); s.spawn(r2) }); if r is Err(e) { told(e.why) } else { 0 } }; n += r3 + f()", "f+T"),
    "failing jobs of outside in an inner Heap": ("let q = late(k); let r2 = late(k); let r3 = { provide Alloc = Heap {}; let r = try Io.scope(|mut s| { s.spawn(q); s.spawn(r2) }); if r is Err(e) { told(e.why) } else { 0 } }; n += r3 + f()", "f+T"),
    "failing jobs of two Allocs": ("let q = late(k); let r3 = { provide Alloc = Heap {}; let all = [late(k), move q, late(k)]; let r = try Io.scope(|mut s| { for q in move all { s.spawn(q) } }); if r is Err(e) { told(e.why) } else { 0 } }; n += r3 + f()", "f+T"),
    "a failing job started twice": ("let q = late(k); let r = try Io.scope(|mut s| { s.spawn(q); s.spawn(q) }); if r is Err(e) { let other = same_size(k); n += told(e.why) + other.len * 0 }; n += f()", "f+T"),
    "failing jobs whose text was made before": ("let q = given(k); let r2 = given(k); let r = try Io.scope(|mut s| { s.spawn(q); s.spawn(r2) }); if r is Err(e) { let other = same_size(k); n += told(e.why) + other.len * 0 }; n += f()", "f+T"),
    "a job popped in a scope in a scope": ("var all: Vec<move fn()> = [quiet(k), quiet(k + 1)]; Io.scope(|mut s| { Io.scope(|mut r| { if all.pop() is Some(q) { r.spawn(q) } }); s.spawn(|| {}) }); n += f()", "f"),
    "a job of an option in a scope": ("var o: Option<move fn()> = Some(quiet(k)); Io.scope(|mut s| { if o.take() is Some(q) { s.spawn(q) } }); n += f()", "f"),
    "a job of a queue in a struct": ("var w = Waiting { all: [quiet(k), quiet(k + 1)], n: 0 }; Io.scope(|mut s| { while w.all.pop() is Some(q) { s.spawn(q); w.n += 1 } }); n += f()", "f"),
    "a job popped below a Heap": ("var all: Vec<move fn()> = [quiet(k), quiet(k + 1)]; { provide Alloc = Heap {}; let t = text(k); Io.scope(|mut s| { if all.pop() is Some(q) { s.spawn(q) } }); n += t.len * 0 }; n += f()", "f"),
    "a job of a scope, called there too": ("let q = quiet(k); Io.scope(|mut s| { s.spawn(q); q() }); n += f()", "f"),
    "a job of a scope in a scope": ("let q = quiet(k); Io.scope(|mut s| { Io.scope(|mut r| { r.spawn(q) }); s.spawn(|| {}) }); n += f()", "f"),
    "a job made in a scope": ("Io.scope(|mut s| { for i in 0..2usize { let q = quiet(i); s.spawn(q) } }); n += f()", "f"),
    "a job of a scope, twice": ("let q = quiet(k); Io.scope(|mut s| { s.spawn(q); s.spawn(q) }); n += f()", "f"),
    "a job of two scopes": ("let q = quiet(k); Io.scope(|mut s| { s.spawn(q) }); Io.scope(|mut s| { s.spawn(q) }); n += f()", "f"),
    "a job of a scope, handed": ("let q = quiet(k); Io.scope(|mut s| { start_it(mut s, move q) }); n += f()", "f"),
    "a job of a scope, one way": ("let q = quiet(k); Io.scope(|mut s| { if k == 1 { s.spawn(q) } }); n += f()", "f"),
    "a job of a scope that ends early": ("let q = quiet(k); Io.scope(|mut s| { s.spawn(q); if k == 1 { return }; s.spawn(|| {}) }); n += f()", "f"),
    "a job of a thread": ("let q = still(k); threads(|mut t| { t.start(q) }); n += f()", "f"),
    "in a closure": ("let g = || Io.wait(Io.spawn(f)); n += g()", "f"),
    "in a closure, one way": ("let g = || Io.wait(Io.spawn(f)); if k == 1 { n += g() }", "f if k==1 else 0"),
    "in a closure, called twice": ("let g = || Io.wait(Io.spawn(f)); n += g(); n += g()", "2*f"),
    "in a closure, move": ("let g = move || Io.wait(Io.spawn(f)); n += g(); n += g()", "2*f"),
    "in a closure, handed": ("n += runs(|| Io.wait(Io.spawn(f)))", "f"),
    "in a closure, handed, perhaps": ("n += may(|| Io.wait(Io.spawn(f)), k)", "f if k==1 else 1"),
    "in a closure, handed, many": ("n += twice(|| Io.wait(Io.spawn(f)))", "2*f"),
    "in a closure, each": ("(0..2usize).each(|i| { n += Io.wait(Io.spawn(f)) })", "2*f"),
    "in a closure, and called after": ("n += runs(|| Io.wait(Io.spawn(f))); n += f()", "2*f"),
    "in a closure, perhaps within": ("n += runs(|| if k == 1 { Io.wait(Io.spawn(f)) } else { 0 })", "f if k==1 else 0"),
    "in a closure in a closure": ("n += runs(|| runs(|| Io.wait(Io.spawn(f))))", "f"),
    "in a loop": ("for i in 0..2usize { n += Io.wait(Io.spawn(f)) }", "2*f"),
    "in a loop with an end": ("loop { n += Io.wait(Io.spawn(f)); break }", "f"),
    "in a loop, a new one": ("for i in 0..2usize { let q = job(i); n += Io.wait(Io.spawn(q)) }", "2*T"),
    "below a Heap in a loop": ("for i in 0..2usize { provide Alloc = Heap {}; let q = job(i); n += Io.wait(Io.spawn(q)) }; n += f()", "2*T+f"),
    "over and over": ("var h = move f; for i in 0..2usize { n += Io.wait(Io.spawn(h)); h = job(i) }", "f+T"),
    "of a match": ("n += match k { 0 => Io.wait(Io.spawn(f)), 1 => f(), _ => 2 }", "f if k<2 else 2"),
    "with a view kept": ("let see = || f(); n += Io.wait(Io.spawn(f)); n += see()", "2*f"),
    "deferred": ("{ defer n += 1; n += Io.wait(Io.spawn(f)) }", "f+1"),
    "after a way out": ("if k == 1 { continue }; n += Io.wait(Io.spawn(f))", "f if k!=1 else 0"),
    "a job of a scope, may fail before": ("let q = quiet(k); (Io.scope(|mut s| { checked(k)?; s.spawn(q) }) else {}); n += f()", "f"),
    "a job of a scope, may fail after": ("let q = quiet(k); (Io.scope(|mut s| { s.spawn(q); checked(k)? }) else {}); n += f()", "f"),
    "a named one of a scope": ("let t = text(k); let q = move || { let _ = t.len }; Io.scope(|mut s| { s.spawn(q) }); n += f()", "f"),
    "a named one of a scope, one way": ("let t = text(k); let q = move || { let _ = t.len }; Io.scope(|mut s| { if k == 1 { s.spawn(q) } }); n += f()", "f"),
    "a named one": ("let t = text(k); let q = move || t.len; n += Io.wait(Io.spawn(q)); n += f()", "f+T"),
    "a named one, one way": ("let t = text(k); let q = move || t.len; if k == 1 { n += Io.wait(Io.spawn(q)) }; n += f()", "f+(T if k==1 else 0)"),
    "a named one in a closure, one way": ("let t = text(k); let q = move || t.len; n += runs(|| if k == 1 { Io.wait(Io.spawn(q)) } else { 13 }); n += f()", "f+T"),
    "gives a view": ("let t = text(k); let q: move fn() -> str = move || t[..]; let r = Io.wait(Io.spawn(q)); let other = same_size(k); n += told(r) + other.len * 0; n += f()", "f+T"),
    "gives a view later": ("let t = text(k); let q: move fn() -> str = move || t[..]; let a = Io.spawn(q); let b = Io.spawn(|| 1usize); let r = Io.wait(move a); _ = Io.wait(move b); let other = same_size(k); n += told(r) + other.len * 0; n += f()", "f+T"),
    "gives a struct with a view": ("let t = text(k); let q: move fn() -> Shown = move || Shown { part: t[..] }; let r = Io.wait(Io.spawn(q)); let other = same_size(k); n += told(r.part) + other.len * 0; n += f()", "f+T"),
    "gives an option with a view": ("let t = text(k); let q: move fn() -> Option<str> = move || Some(t[..]); let r = Io.wait(Io.spawn(q)); let other = same_size(k); n += told((r else { \"\" })) + other.len * 0; n += f()", "f+T"),
    "gives a view, generic": ("let t = text(k); let q: move fn() -> str = move || t[..]; let r = started_any(move q); let other = same_size(k); n += told(r) + other.len * 0; n += f()", "f+T"),
    "fails with a view": ("let t = text(k); let q: move fn() -> usize fails Seen = move || seen(t)?; let r = Io.wait(Io.spawn(q)) catch { e => { let other = same_size(k); told(e.part) + other.len * 0 } }; let other = same_size(k); n += r + other.len * 0; n += f()", "f+T"),
    "a named one gives a view": ("let t = text(k); let q = move || t[..]; let r = Io.wait(Io.spawn(q)); let other = same_size(k); n += told(r) + other.len * 0; n += f()", "f+T"),
    "one written there gives a view": ("let t = text(k); let r = Io.wait(Io.spawn(move || t[..])); let other = same_size(k); n += told(r) + other.len * 0; n += f()", "f+T"),
    "one written there fails with a view": ("let t = text(k); let r = Io.wait(Io.spawn(move || seen(t)?)) catch { e => { let other = same_size(k); told(e.part) + other.len * 0 } }; let other = same_size(k); n += r + other.len * 0; n += f()", "f+T"),
    "both": ("let (p, q) = Io.both(f, || k); n += p + q", "f+k"),
    "a list of tasks": ("var all: Vec<Task<usize, never>> = []; all.push(Io.spawn(f)); for t in move all { n += Io.wait(move t) }", "f"),
    "in a task": ("n += Io.wait(Io.spawn(move || f() + 1))", "f+1"),
    "kept in a struct first": ("let s = Named { f: move f, name: text(k) }; n += Io.wait(Io.spawn(s.f)) + s.name.len", "f+T"),
}
WAY = {
    "": "",
    "leaves": "if k == 1 { n += Io.wait(move a); break }",
    "fails": "if k == 1 { n += Io.wait(move a); continue }",
}
HEAD = """use std.alloc.{Arena, Heap}
use std.task.{Io, Task, TaskIo, Tasks}
struct Waiting { all: Vec<move fn()>, n: usize }
use std.thread.threads
struct Named { f: move fn() -> usize, name: String }
fn text(n: usize) -> String needs Alloc { "text number {n}".to_string() }
fn job(n: usize) -> move fn() -> usize
    needs Alloc
{ let t = text(n); move || t.len }
@noinline fn runs(f: once fn() -> usize) -> usize { f() }
@noinline fn may(f: once fn() -> usize, k: usize) -> usize { if k == 1 { f() } else { 1 } }
@noinline fn twice(f: fn() -> usize) -> usize { f() + f() }
struct Bad
fn checked(k: usize) fails Bad { if k == 1 { fail Bad } }
fn quiet(n: usize) -> move fn()
    needs Alloc
{ let t = text(n); move || { let _ = t.len } }
fn still(n: usize) -> move fn()
    needs Alloc
{ let t = text(n); move || { let _ = t.len } }
struct Late { why: String }
fn late(n: usize) -> move fn() fails Late
    needs Alloc
{ let t = text(n); move || { if t.len > 0 { fail Late { why: "{t}" } } } }
fn given(n: usize) -> move fn() fails Late
    needs Alloc
{ let t = text(n); move || { let own = t.to_string(); if own.len > 0 { fail Late { why: move own } } } }
fn start_it(mut s: Tasks<never> from f, move f: move fn()) needs Alloc { s.spawn(f) }
fn plain(n: usize) -> move fn() -> usize
    needs Alloc
{ move || n + 1 }
struct Shown { part: str }
struct Seen { part: str }
fn seen(t: str) -> usize fails Seen { if t.len > 0 { fail Seen { part: t } }; 0 }
fn told(t: str) -> usize { if t.starts_with("text") { t.len } else { 0 } }
fn same_size(n: usize) -> String needs Alloc { "zzzz zzzzzz {n}".to_string() }
fn started(move f: move fn() -> usize) -> usize needs Alloc, Io { Io.wait(Io.spawn(f)) }
fn started_any<T>(move f: move fn() -> T) -> T needs Alloc, Io { Io.wait(Io.spawn(f)) }
fn lent(f: move fn() -> usize) -> usize needs Alloc, Io { Io.wait(Io.spawn(f)) }
"""


def cases():
    for made in MADE:
        for above in ABOVE:
            for start in START:
                for way in WAY if "WAY" in START[start][0] else [""]:
                    if re.search(os.environ.get("CASES_WITH") or "", " | ".join((made, above, start, way))):
                        yield made, above, start, way


def body(case):
    made, above, start, way = case
    start = START[start][0].replace("WAY", WAY[way])
    turn = re.sub(r"(; )+", "; ", f"{MADE[made]}; {ABOVE[above]}; {start}")
    return f"var n = 0usize; for k in 0..3usize {{ {turn} }}; n"


def expected(case):
    made, _, start, way = case
    n = 0
    for k in range(3):
        f = eval(GIVES.get(made, "T"), {"k": k, "T": TEXT})
        n += eval(START[start][1], {"k": k, "f": f, "T": TEXT})
        if way == "leaves" and k == 1:
            break
    return n


def ask(*args):
    env = {**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short"}
    r = subprocess.run([DREAM, *args], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace", env=env)
    return r.stdout


def look(first, left):
    path, found, above = KEEP / f"jobs_{first}.dream", [], HEAD.count("\n") + 1
    while True:
        bodies = [f"fn m{i}() -> usize needs Alloc, Io {{ {body(c)} }}" for i, c in enumerate(left)]
        tests = [f'test "m{i}" {{ provide Alloc = Heap {{}}; provide Io = TaskIo {{}}; expect m{i}() == {expected(c)} }}' for i, c in enumerate(left)]
        path.write_text(HEAD + "\n".join(bodies + tests) + "\n")
        said = ask("check", "--leaks", "--no-cache", str(path))
        wrong = {int(m[1]) - above: m[2] for m in re.finditer(r"(?m)^\S+?:(\d+):\d+: error (.*)", said)}
        if not wrong:
            break
        if min(wrong) < 0 or max(wrong) >= len(left):
            return found + [("BROKEN", left[0], said[:600])]
        found += [("REFUSED" if "E05" in why else "BROKEN", left[i], why) for i, why in wrong.items()]
        left = [c for i, c in enumerate(left) if i not in wrong]
        if not left:
            return found
    named = set()
    for part in re.split(r"\n(?=\S+?:\d+:\d+: )", "\n" + said):
        if "W0526" in part:
            named |= {int(line) - above for line in re.findall(r"(\d+):\d+", part)}
    told = {}
    for mode in MODES:
        said = ask("test", mode, "--no-cache", str(path))
        only_leaks = all("never given back" in x or re.match(r"FAILED m\d+$|\d+ passed|$", x) for x in said.split("\n"))
        if not re.search(r"\d+ passed", said) or mode == "--interp" and not only_leaks:
            if len(left) == 1:
                return found + [("WRONG", left[0], f"{mode} {path} {said[-600:]}")]
            half = len(left) // 2
            return found + look(f"{first}a", left[:half]) + look(f"{first}b", left[half:])
        for part in re.split(r"(?m)^(?=FAILED )", said)[1:]:
            i = int(re.match(r"FAILED m(\d+)", part)[1])
            is_leak = only_leaks or "never given back" in part and not re.search("given back before|panic|expect|block of|no longer", part)
            is_named = i in named or min(named, default=0) < 0 and re.search("start_it|started", body(left[i]))
            if told.get(i, ("",))[0] != "WRONG":
                told[i] = ("WRONG" if not is_leak else "NAMED" if is_named else "SILENT", f"{mode} {path} {part[:600]}")
    return found + [(told.get(i, ("FALSE" if i in named else "RIGHT", ""))[0], c, told.get(i, ("", ""))[1]) for i, c in enumerate(left)]


def main():
    KEEP.mkdir(parents=True, exist_ok=True)
    every = list(cases())
    if os.environ.get("PART"):
        part, parts = map(int, os.environ["PART"].split("/"))
        every = every[part::parts]
    counts, about = collections.Counter(), collections.defaultdict(collections.Counter)
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for found in pool.map(lambda i: look(i, every[i:i + AT_ONCE]), range(0, len(every), AT_ONCE)):
            for kind, case, why in found:
                counts[kind] += 1
                about[kind].update(x for x in case if x)
                if kind in ("WRONG", "BROKEN") or os.environ.get("SHOW") == kind:
                    print(kind, case, why, flush=True)
    print(f"{sum(counts.values())} programs:", dict(counts))
    for kind in ("SILENT", "FALSE", "REFUSED", "NAMED"):
        print(kind, about[kind].most_common(30))
    sys.exit(bool(counts["WRONG"] or counts["BROKEN"]))


if __name__ == "__main__":
    main()
