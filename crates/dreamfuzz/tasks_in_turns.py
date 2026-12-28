import collections
import concurrent.futures as cf
import itertools
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-tasks-in-turns-"))
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug --release --small").split()
SIZE = 40
HEAD = """use std.alloc.Heap
use std.cores.Cores
use std.sync.Atomic
use std.task.{Task, TaskIo, Tasks}
use std.thread.{Threads, threads}
use std.time.millis
struct Pair { a: Vec<usize>, b: Vec<usize> }
@noinline
fn list(n: usize, k: usize) -> Vec<usize> needs Alloc { [k; n] }
@noinline
fn text(n: usize) -> String needs Alloc { "{list(n, 1):?}" }
fn whole(n: usize) -> Pair needs Alloc { Pair { a: list(n, 1), b: list(n, 1) } }
fn sum(l: [usize]) -> usize { var s = 0usize; for x in l { s +%= x }; s }
fn lost(move l: Vec<usize>) -> usize { sum(l) }
@noinline
fn eats(move l: Vec<usize>) -> usize { sum(l) / l.len }
@noinline
fn eats_text(move l: String) -> usize { if ones(l) == l.len { 0 } else { 1 } }
@noinline
fn same<F>(move f: F) -> F { f }
@noinline
fn run<F: move fn() -> usize>(move f: F) -> usize { f() }
struct Holds<F> { it: F }
@noinline
fn may(move f: move fn() -> usize, k: usize) -> usize { if k > 4 { f() } else { 1 } }
@noinline
fn may_once(f: once fn() -> usize, k: usize) -> usize { if k > 4 { f() } else { 1 } }
trait Listed {
    fn made(n: usize, k: usize) -> Self needs Alloc
    fn total(self) -> usize
    fn count(self) -> usize
}
impl Listed for Vec<usize> {
    fn made(n: usize, k: usize) -> Vec<usize> needs Alloc { list(n, k) }
    fn total(self) -> usize { sum(self) }
    fn count(self) -> usize { self.len }
}
struct Two<L> { a: L, b: L }
fn whole_of<L: Listed>(n: usize) -> Two<L> needs Alloc { Two { a: L.made(n, 1), b: L.made(n, 1) } }
fn total<L: Listed>(l: L) -> usize { l.total() }
fn lost_any<L: Listed>(move l: L) -> usize { l.total() }
@noinline
fn eats_any<L: Listed>(move l: L) -> usize { l.total() / l.count() }
fn ones(s: str) -> usize { var k = 0usize; for b in s.bytes() { if b == b'1' { k += 1 } }; k }
@noinline
fn elsewhere() -> usize {
    provide Alloc = Heap {}
    var many: Vec<Vec<usize>> = []
    for i in 0..60usize { many.push(list(3 + i % 13, 7)) }
    var s = 0usize
    for m in many { s += sum(m) }
    s % 7
}
@noinline
fn beside(n: usize) -> usize
    needs Alloc
{
    var s = 0usize
    for i in 0..30usize { s += sum(list(n + i % 13, 7)) }
    s % 7
}
"""

VALUES = {
    "a list": ("let x = list(n, 1)", "sum(x)", 1),
    "used up": ("let x = list(n, 1)", "lost(move x)", 1),
    "a text": ("let x = text(n)", "ones(x)", 1),
    "a part": ("let x = whole(n)", "sum(x.a)", 1),
    "a part used up": ("let x = whole(n)", "lost(move x.a)", 1),
    "a var": ("var x = list(n, 2); x = list(n, 1)", "sum(x)", 1),
    "a closure": ("let w = list(n, 1); let x = move || sum(w)", "x()", 1),
}
PLACES = {
    "outside": ("V", ""),
    "in the turn": ("", "V"),
    "both": ("V", "let y = list(n, 1)"),
}
ENDS = {
    "no loop": "LET t = S; BETWEEN; r = WAIT",
    "break": "LET t = loop { TURN; break S }; BETWEEN; r = WAIT",
    "break of a name": "LET t = loop { TURN; let u = S; break move u }; BETWEEN; r = WAIT",
    "break at a turn": "var i = 0usize; LET t = loop { i += 1; if i > 2 { TURN; break S } }; BETWEEN; r = WAIT",
    "break beside a list": "LET t = loop { let o = list(n, 6); TURN; if sum(o) > 0 { break S } }; BETWEEN; r = WAIT",
    "two loops": "LET t = 'l: loop { loop { TURN; break 'l S } }; BETWEEN; r = WAIT",
    "wait in the turn": "loop { TURN; let t = S; BETWEEN; r = WAIT; break }",
    "wait at the break": "r = loop { TURN; let t = S; BETWEEN; break WAIT }",
    "once in a for": "for i in 0..3usize { if i == 1 { TURN; let t = S; BETWEEN; r = WAIT; break } }",
    "in each turn": "for _ in 0..3usize { TURN; let t = S; BETWEEN; r = WAIT }",
    "in a list": "var l: Vec<_> = []; for _ in 0..3usize { TURN; l.push(S) }; BETWEEN; for t in move l { r = WAIT }",
    "in a while": "var i = 0usize; while i < 3 { i += 1; TURN; let t = S; BETWEEN; r = WAIT }",
}
STARTS = {
    "Io.spawn": ("Io.spawn(CLOSURE)", "Io.wait(move t)", ""),
    "a named closure": ("Io.spawn(c)", "Io.wait(move t)", "let c = CLOSURE"),
    "Io.both": ("Io.both(CLOSURE, || 0usize)", "(t.0 + t.1)", ""),
    "Io.race": ("Io.race(CLOSURE, || { Io.sleep(millis(5000)) catch { _ => {} }; 0usize })", "t", ""),
}
SCOPES = {
    "Io.scope": ("Io.scope(|mut ts: Tasks<never>| {", "ts.spawn(", ")", "})"),
    "threads": ("threads(|mut ts: Threads<never>| {", "ts.start(", ")", "})"),
}
IN_A_SCOPE = {
    "once": "TURN; S; BETWEEN",
    "loop": "loop { TURN; S; break }; BETWEEN",
    "loop beside a list": "loop { let o = list(n, 6); TURN; S; if sum(o) > 0 { break } }; BETWEEN",
    "for": "for _ in 0..3usize { TURN; S }; BETWEEN",
    "once in a for": "for i in 0..3usize { if i == 1 { TURN; S; break } }; BETWEEN",
}
BETWEEN = {"nothing": "", "another Heap": "k += elsewhere()", "the same Heap": "k += beside(n)", "a wait": "Io.sleep(millis(1)) catch { _ => {} }; k += elsewhere()"}

HELD = {
    "a list": ("let v = list(n, 1)", "eats(move v)"),
    "a text": ("let v = text(n)", "eats_text(move v)"),
    "a part": ("let v = whole(n)", "eats(move v.a)"),
    "a var": ("var v = list(n, 2); v = list(n, 1)", "eats(move v)"),
    "another name": ("let v = list(n, 1)", "{ let w = move v; eats(move w) }"),
    "one way": ("let v = list(n, 1)", "if n > 4 { eats(move v) } else { 1 }"),
    "two": ("let v = list(n, 1); let u = text(n)", "{ let q = eats(move v); q * eats_text(move u) }"),
    "a closure": ("let u = list(n, 1); let v = move || eats(move u)", "v()"),
    "only looks": ("let v = list(n, 1)", "v[0]"),
}
NAMES = {
    "let": "let g = C",
    "loop": "let g = loop { break C }",
    "block": "let g = { let k = 3; C }",
    "if": "let g = if n > 100 { panic(\"no\") } else { C }",
    "a pair": "let (g, _) = (C, 1)",
    "another name": "let h = C; let g = move h",
    "a type": "let g: move fn() -> usize = C",
    "a type and a loop": "let g: move fn() -> usize = loop { break C }",
    "an option": "let o = Some(C); let g = o.unwrap()",
    "a Heap that is gone": "let g = { provide Alloc = Heap {}; C }",
    "a Heap that is gone and was used": "let g = { provide Alloc = Heap {}; let k = list(9, 1); if sum(k) == 9 { C } else { panic(\"no\") } }",
    "a loop with a Heap": "let g = loop { provide Alloc = Heap {}; break C }",
    "a function": "let g = same(C)",
    "a struct": "let g = { let h = Holds { it: C }; let Holds { it } = move h; move it }",
}
USES = {
    "a call": "g()",
    "one way": "if n > 4 { g() } else { 1 }",
    "never": "1",
    "after another Heap": "{ let k = elsewhere(); g() + k - elsewhere() }",
    "a closure": "{ let f = || g(); f() }",
    "a move closure": "{ let f = move || g(); f() }",
    "a closure out of a loop": "{ let f = loop { break move || g() }; if n > 3 { f() } else { 1 } }",
    "handed on": "may(move g, n)",
    "handed on once": "may_once(g, n)",
    "a task": "Io.wait(Io.spawn(g))",
    "a task one way": "if n > 3 { Io.wait(Io.spawn(g)) } else { 1 }",
    "a thread": "{ threads(|mut ts: Threads<never>| { ts.start(move || { got.add(g()) }) }); got.load() }",
    "a scope": "{ Io.scope(|mut ts: Tasks<never>| { ts.spawn(move || { got.add(g()) }) }); got.load() }",
    "a function of any": "run(move g)",
    "in another Heap": "{ provide Alloc = Heap {}; let k = list(4, 1); g() * k[0] }",
}
CLOSURES = {"move": "move || ", "lent": "|| "}
CALLERS = ("plain", "generic")
ANY = ((r"\blist\(", "L.made("), (r"\bsum\(", "total("), (r"\bwhole\(", "whole_of<L>("), (r"\beats\(", "eats_any("), (r"\blost\(", "lost_any("), (r"\b([kv])\[0\]", r"(\1.total() / \1.count())"))


def cases():
    for caller in CALLERS:
        yield from (("closure", *c, "", caller) for c in itertools.product(HELD, NAMES, USES, CLOSURES))
        yield from (("task", *c, caller) for c in itertools.product(VALUES, PLACES, ENDS, STARTS, BETWEEN))
        yield from (("scope", *c, caller) for c in itertools.product(VALUES, PLACES, IN_A_SCOPE, SCOPES, BETWEEN))


def program(i, case):
    code, test = plain(i, case[:-1])
    if case[-1] == "generic":
        for what, by in ANY:
            code = re.sub(what, by, code)
        code, test = code.replace(f"case{i}(", f"case{i}<L: Listed>(", 1), test.replace(f"case{i}(", f"case{i}<Vec<usize>>(")
    return code, test


def plain(i, case):
    how, value, place, end, start, between = case
    if how == "closure":
        setup, gives = HELD[value]
        code = f"@noinline fn case{i}(n: usize, got: view Atomic<usize>) -> usize needs Alloc, Io {{ {setup}; {NAMES[place].replace('C', CLOSURES[start] + gives)}; {USES[end]} }}"
        return code, f'test "{i}" {{ let got = Atomic.new(0usize); provide Alloc = Heap {{}}; for n in 3..7usize {{ got.store(0); expect case{i}(n, got) == 1 }} }}'
    setup, gives, _ = VALUES[value]
    before, turn = (x.replace("V", setup) for x in PLACES[place])
    gives += " + sum(y)" if place == "both" else ""
    right = "2 * n" if place == "both" else "n"
    if how == "task":
        begins, waits, first = STARTS[start]
        closure = f"move || {{ {gives} }}"
        begins, first = begins.replace("CLOSURE", closure), first.replace("CLOSURE", closure)
        if place == "outside":
            before = "; ".join(x for x in (before, first) if x)
        else:
            turn = "; ".join(x for x in (turn, first) if x)
        if end == "no loop":
            before, turn = "; ".join(x for x in (before, turn) if x), ""
        body = ENDS[end].replace("LET", "let").replace("WAIT", waits).replace("BETWEEN", BETWEEN[between]).replace("TURN", turn)
        body = re.sub(r"\bS\b", lambda _: begins, body)
        times = "1"
    else:
        opens, begins, ends, closes = SCOPES[start]
        inner = IN_A_SCOPE[end].replace("BETWEEN", BETWEEN[between]).replace("TURN", turn)
        inner = re.sub(r"\bS\b", lambda _: f"{begins}move || {{ got.add({gives}) }}{ends}", inner)
        body = f"{opens} {inner} {closes}; r = got.load()"
        times = "3" if end == "for" else "1"
    parts = [x for x in ("var r = 0usize", "var k = 0usize", before, body, "r + k") if x]
    code = re.sub(r"(; )+", "; ", "; ".join(parts)).replace("{ ; ", "{ ").replace("; }", " }")
    code = f"@noinline fn case{i}(n: usize) -> usize needs Alloc, Io {{ {code} }}".replace("(n: usize)", "(n: usize, got: view Atomic<usize>)")
    test = f'test "{i}" {{ let got = Atomic.new(0usize); provide Alloc = Heap {{}}; for n in 3..6usize {{ got.store(0); expect case{i}(n, got) == {right} * {times} }} }}'
    return code, test


def ran(*args):
    try:
        done = subprocess.run([DREAM, *args], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace", timeout=120, env={**os.environ, "NO_COLOR": "1"})
    except subprocess.TimeoutExpired:
        return 99, "no end within 120 s"
    return done.returncode, done.stdout


def write(path, made):
    lines, at = HEAD.rstrip("\n").split("\n"), {}
    for i, (code, test) in made.items():
        lines += [code, test]
        at[len(lines) - 1] = at[len(lines)] = i
    path.write_text("\n".join(lines) + "\n")
    return at


def kind(said):
    if "signal" in said:
        return "CRASH"
    if "given back before" in said:
        return "TWICE"
    if "expected" in said or "panic" in said:
        return "WRONG"
    return "LEFT" if "never given back" in said else "OTHER"


def judge(job):
    name, batch = job
    path = KEEP / f"{name}.dream"
    made, refused = {i: program(i, c) for i, c in batch}, {}
    while made:
        at = write(path, made)
        status, said = ran("check", "--no-cache", str(path))
        found = {}
        for line, code, what in re.findall(r"\.dream:(\d+):\d+: error (E\d+): ([^\n]*)", said):
            found.setdefault(at.get(int(line)), f"{code} {what}")
        found.pop(None, None)
        if not found:
            break
        refused.update(found)
        made = {i: p for i, p in made.items() if i not in found}
    if not made:
        path.unlink()
        return refused, []
    if status:
        return refused, [("check", -1, "OTHER", said[-300:])]
    told = {at.get(int(line)) for part in re.findall(r"\.dream:(\d+):\d+: warning W0526[^\n]*((?:\n  also at [^\n]*)?)", said) for line in [part[0], *re.findall(r"(\d+):\d+", part[1])]}
    faults = []
    for mode in MODES:
        status, said = ran("test", *([] if mode == "--debug" else [mode]), "--no-cache", str(path))
        if not status:
            continue
        for i in made:
            alone = KEEP / f"{name}-{i}{mode}.dream"
            write(alone, {i: made[i]})
            status, said = ran("test", *([] if mode == "--debug" else [mode]), "--no-cache", str(alone))
            if status:
                how = kind(said)
                faults.append((mode, i, "TOLD" if how == "LEFT" and i in told else how, "; ".join(x.strip() for x in said.splitlines() if re.search(r"signal|given back|expected|left:|panic", x))[:200]))
            else:
                alone.unlink()
    path.unlink()
    return refused, faults


def main():
    every = list(enumerate(cases()))
    if len(sys.argv) > 2 and sys.argv[1] == "show":
        print(HEAD + "\n".join(program(*every[int(sys.argv[2])])))
        return
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    about = os.environ.get("ABOUT") or ""
    mixed = random.Random(1).sample(every, len(every))
    chosen = [x for x in mixed[part::of] if about in ", ".join(x[1])]
    KEEP.mkdir(parents=True, exist_ok=True)
    jobs = [(f"b{k}", chosen[k:k + SIZE]) for k in range(0, len(chosen), SIZE)]
    refused, faults = {}, []
    with cf.ThreadPoolExecutor(int(os.environ.get("JOBS") or 6)) as pool:
        for r, f in pool.map(judge, jobs):
            refused.update(r)
            faults += f
    kinds = collections.Counter(f[2] for f in faults)
    print({"combinations": len(chosen), "refused": len(refused)}, dict(kinds))
    of_case = dict(every)
    for name in kinds:
        those = [f for f in faults if f[2] == name]
        print(name, len(those))
        for k, title in enumerate(("how", "value", "place", "end", "start", "between", "caller")):
            print("   ", title, dict(collections.Counter(of_case[f[1]][k] for f in those if f[1] >= 0)))
        for mode, i, _, what in those[:int(os.environ.get("SHOW") or 6)]:
            print("   ", mode, i, of_case.get(i), what)
    for (why, n) in collections.Counter(re.sub(r"`[^`]*`", "..", w)[:90] for w in refused.values()).most_common(int(os.environ.get("REFUSED") or 6)):
        print(n, "refused", why)
    sys.exit(any(k != "TOLD" for k in kinds))


if __name__ == "__main__":
    main()
