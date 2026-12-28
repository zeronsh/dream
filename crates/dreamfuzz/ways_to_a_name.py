import collections
import concurrent.futures
import itertools
import os
import pathlib
import re
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-ways-to-a-name-"))
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug --release --small --interp").split()
CASES = 60

HEAD = """use std.alloc.Heap
use std.task.TaskIo

struct Inner { x: Vec<usize>, y: String }
struct Whole { a: Vec<usize>, b: Vec<usize>, c: Inner }
struct Held<T> { z: T, n: u32 }
struct Place { c: usize, d: usize }
enum Way { This, That, Other }

@noinline fn list(n: usize, k: usize) -> Vec<usize> needs Alloc { [k; n] }
@noinline fn text(n: usize) -> String needs Alloc { "a text that needs a block of its own {n}" }
@noinline fn whole(n: usize) -> Whole needs Alloc { Whole { a: list(n, 1), b: list(n + 1, 2), c: Inner { x: list(n + 2, 3), y: text(n) } } }
fn sum(l: [usize]) -> usize { var s = 0usize; for x in l { s += x }; s }
fn lost(move l: Vec<usize>) -> usize { sum(l) }
fn eat(move s: String) -> usize { s.len }
fn all_of(move v: Whole) -> usize { sum(v.a) + sum(v.b) + sum(v.c.x) }
fn gen(mut x: usize) -> Iter<usize> { loop { yield { x += 5; x } } }
fn yes() -> bool { true }
fn way() -> Way { That }
fn same<T>(move x: T) -> T { x }
@noinline fn same_far<T>(move x: T) -> T { x }
fn once_in(f: once fn() -> usize) -> usize { f() }
@noinline fn once_far(f: once fn() -> usize) -> usize { f() }
fn moved_in(move f: once fn() -> usize) -> usize { f() }
@noinline fn moved_far(move f: once fn() -> usize) -> usize { f() }
@noinline fn nothing(_f: once fn() -> usize) -> usize { 1000 }
@noinline fn stir(n: usize) -> bool needs Alloc { let p = list(n, 91); let q = list(n + 1, 92); let r = list(n + 2, 93); sum(p) == n * 91 && sum(q) == (n + 1) * 92 && sum(r) == (n + 2) * 93 }
"""

TAKES = {
    "a part": ("let v = whole(n)", "|| lost(move v.a)", lambda n: n, "sum(v.b)", lambda n: 2 * n + 2),
    "a part of a part": ("let v = whole(n)", "|| eat(move v.c.y)", lambda n: 38, "sum(v.c.x)", lambda n: 3 * n + 6),
    "two parts": ("let v = whole(n)", "|| lost(move v.a) + lost(move v.c.x)", lambda n: 4 * n + 6, "sum(v.b)", lambda n: 2 * n + 2),
    "all": ("let v = whole(n)", "|| all_of(move v)", lambda n: 6 * n + 8, "0", lambda n: 0),
    "a list": ("let l = list(n, 4)", "|| lost(move l)", lambda n: 4 * n, "0", lambda n: 0),
    "a text": ("let s = text(n)", "|| eat(move s)", lambda n: 38, "0", lambda n: 0),
    "a changed list": ("var l = list(n, 4); l[0] = 5", "|| lost(move l)", lambda n: 4 * n + 1, "0", lambda n: 0),
    "a list by move": ("let l = list(n, 4)", "move || sum(l)", lambda n: 4 * n, "0", lambda n: 0),
    "a part by move": ("let v = whole(n)", "move || sum(v.a)", lambda n: n, "0", lambda n: 0),
    "a list used up by move": ("let l = list(n, 4)", "move || lost(move l)", lambda n: 4 * n, "0", lambda n: 0),
    "a text used up by move": ("let s = text(n)", "move || eat(move s)", lambda n: 38, "0", lambda n: 0),
    "a part used up by move": ("let v = whole(n)", "move || lost(move v.a)", lambda n: n, "0", lambda n: 0),
    "all used up by move": ("let v = whole(n)", "move || all_of(move v)", lambda n: 6 * n + 8, "0", lambda n: 0),
    "a list and a part": ("let v = whole(n); let l = list(n, 4)", "|| lost(move v.a) + lost(move l)", lambda n: 5 * n, "sum(v.b)", lambda n: 2 * n + 2),
    "a part beside a list": ("let v = whole(n); let l = list(n, 4)", "|| lost(move v.a) + sum(l)", lambda n: 5 * n, "sum(v.b) + sum(l)", lambda n: 6 * n + 2),
    "a look": ("let l = list(n, 4)", "|| sum(l)", lambda n: 4 * n, "sum(l)", lambda n: 4 * n),
    "a number": ("let c = n + 1", "|| c * 100", lambda n: 100 * n + 100, "c", lambda n: n + 1),
    "a changed number": ("var c = 1usize", "|| { c += n; c * 100 }", lambda n: 100 * n + 100, "0", lambda n: 0),
    "what an iterator changes": ("var c = n; var h = gen(mut c)", "|| { let a = h.next() else { 0 }; a * 100 + c }", lambda n: 101 * (n + 5), "0", lambda n: 0),
    "a part that an iterator changes": ("var p = Place { c: n, d: 7 }; var h = gen(mut p.c)", "|| { let a = h.next() else { 0 }; a * 100 + p.c + p.d }", lambda n: 101 * (n + 5) + 7, "0", lambda n: 0),
    "a view": ("let l = list(n, 4); let w = l[1..]", "|| sum(w)", lambda n: 4 * n - 4, "sum(l)", lambda n: 4 * n),
    "a view of a part": ("let v = whole(n); let w = v.a[1..]", "|| sum(w)", lambda n: n - 1, "sum(v.a)", lambda n: n),
    "a closure": ("let v = whole(n); let g = || lost(move v.a)", "|| g()", lambda n: n, "sum(v.b)", lambda n: 2 * n + 2),
}

WAYS = {
    "no name": "",
    "itself": "let f = X",
    "parens": "let f = (X)",
    "block": "let f = { X }",
    "block with a name": "let f = { let g = X; g }",
    "block after a list": "let f = { let o = list(n, 6); let _ = sum(o); X }",
    "second name": "let g = X; let f = move g",
    "later": "let f; f = X",
    "var": "var f = X",
    "loop": "let f = loop { break X }",
    "loop with a name": "let f = loop { let g = X; break move g }",
    "loop at a turn": "var i = 0u32; let f = loop { i += 1; if i > 2 { break X } }",
    "loop beside a list": "let f = loop { let o = list(n, 6); if sum(o) > 0 { break X } }",
    "two loops": "let f = 'l: loop { loop { break 'l X } }",
    "loop in a block": "let f = { loop { break { X } } }",
    "loop of a pair": "let (f, _k) = loop { break (X, 1u32) }",
    "if": 'let f = if yes() { X } else { panic("") }',
    "else": 'let f = if !yes() { panic("") } else { X }',
    "match": 'let f = match way() { This | Other => panic(""), That => X }',
    "pair": "let (f, _k) = (X, 1u32)",
    "field": "let Held { z: f, .. } = Held { z: X, n: 1 }",
    "part of a struct": "let h_ = Held { z: X, n: 1 }; let f = move h_.z",
    "option": 'let Some(f) = Some(X) else { panic("") }',
    "option later": 'let o_ = Some(X); let f = o_ else { panic("") }',
    "function": "let f = same(X)",
    "far function": "let f = same_far(X)",
    "function of a name": "let g = X; let f = same(move g)",
    "function of a loop": "let f = same(loop { break X })",
    "closure that gives it": "let g = || X; let f = g()",
    "typed": "let f: move fn() -> usize = X",
    "typed loop": "let f: move fn() -> usize = loop { break X }",
    "typed if": 'let f: move fn() -> usize = if yes() { X } else { panic("") }',
}

USES = {
    "called": ("f()", 1),
    "not called": ("if n > 90 { f() } else { 0 }", 0),
    "on one way": ("if n > 3 { f() } else { 0 }", None),
    "handed": ("once_in(f)", 1),
    "handed far": ("once_far(f)", 1),
    "moved": ("moved_in(move f)", 1),
    "moved far": ("moved_far(move f)", 1),
    "handed and left": ("nothing(f)", "left"),
    "in a closure": ("{ let g = || f(); g() }", 1),
    "in a closure that is left": ("{ let g = || f(); if n > 90 { g() } else { 0 } }", 0),
    "left early": ("{ if n > 3 { return 5 + R }; f() }", "early"),
    "in a loop": ("loop { break f() }", 1),
    "in a task": ("Io.wait(Io.spawn(f))", 1),
}
TASKS = {
    "waited for": ("Io.wait(move f)", 1),
    "waited for in a closure": ("{ let g = || Io.wait(move f); g() }", 1),
}


def cases():
    for take, way, use in itertools.product(TAKES, WAYS, USES):
        yield take, way, use, False
    for take, way, use in itertools.product((t for t in TAKES if "move" in TAKES[t][1] or t == "a number"), (w for w in WAYS if "typed" not in w), TASKS):
        yield take, way, use, True


def program(i, case):
    take, way, use, is_task = case
    setup, closure, gives, rest, left = TAKES[take]
    what, runs = (TASKS if is_task else USES)[use]
    if is_task:
        closure = f"Io.spawn({closure if closure.startswith('move') else 'move ' + closure})"
        rest, left = "0", lambda n: 0
    what = what.replace("R", rest)
    if way == "no name":
        what = re.sub(r"(?<![\w.])f(?!\w)", lambda _: f"({closure})" if "f()" in what or "in(" not in what and "far(" not in what else closure, what).replace("move (", "(").replace("move ||", "||" if not closure.startswith("move") else "move ||")
    code = f"@noinline fn case{i}(n: usize) -> usize needs Alloc, Io {{ {'; '.join(x for x in (setup, WAYS[way].replace('X', closure)) if x)}; let r_ = {what}; expect_(stir(n)); r_ + {rest} }}"
    values = []
    for n in (3, 4):
        r = {1: gives(n), 0: 0, None: gives(n) if n > 3 else 0, "left": 1000, "early": 5 if n > 3 else gives(n)}[runs]
        values.append(r + left(n))
    title = f"{i} {take}, {way}, {use}{' (task)' if is_task else ''}"
    test = f'test "{title}" {{ provide Alloc = Heap {{}}; provide Io = TaskIo.with_fake_time(); let a = case{i}(3); let b = case{i}(4); expect (a, b) == ({values[0]}, {values[1]}) }}'
    return code, test, title


def ran(args):
    try:
        done = subprocess.run([DREAM, *args], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace", timeout=300, env={**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "text"})
    except subprocess.TimeoutExpired:
        return 99, "no end within 300 s"
    return done.returncode, done.stdout


def batch(job):
    name, cases_here = job
    head = HEAD + "fn expect_(b: bool) { if !b { panic(\"a block is used twice\") } }\n"
    made = {i: program(i, c) for i, c in cases_here}
    path, refused, told, faults = KEEP / f"{name}.dream", {}, set(), []
    while True:
        lines, at = head.rstrip("\n").split("\n"), {}
        for i, (code, test, _) in made.items():
            if i not in refused:
                lines += [code, test]
                at[len(lines) - 1] = at[len(lines)] = i
        path.write_text("\n".join(lines) + "\nfn main() {}\n")
        status, said = ran(["check", "--no-cache", str(path)])
        found = {}
        for b in re.split(r"(?m)^(?=error|warning)", said):
            g = re.match(r"(error|warning)(?:\[(\w+)\])?: (.*)\n +--> \S+\.dream:(\d+):", b)
            if g and int(g[4]) in at:
                if g[1] == "error":
                    found.setdefault(at[int(g[4])], f"{g[2]} {g[3]}")
                elif g[2] == "W0526":
                    told.add(at[int(g[4])])
        if status == 0:
            break
        if not found:
            return refused, told, [("check", -1, f"{path} cannot be checked: {said[-1500:]}")]
        refused.update(found)
    for mode in MODES:
        status, said = ran(["test", "--no-cache", *([] if mode == "--debug" else [mode]), str(path)])
        failed = re.findall(r"(?m)^FAILED (\d+)[^\n]*((?:\nfatal.*|\n  .*)*)", said)
        if mode == "--interp":
            known = {i: what for m, i, what in faults}
            of = dict(cases_here)
            those = [int(i) for i, _ in failed]
            faults += [(mode, i, known[i]) if i in known else alone(name, mode, i, of[i]) or (mode, i, "only beside others") for i in those]
        else:
            faults += [(mode, int(i), re.sub(r"/\S*/", "", what).strip()) for i, what in failed]
        if status and not failed:
            left = [(i, c) for i, c in cases_here if i not in refused]
            if len(left) > 1:
                for i, c in left:
                    r = alone(name, mode, i, c)
                    faults += [r] if r else []
            else:
                faults.append((mode, left[0][0], f"ends with {status}: {said[-300:]}"))
    if not faults:
        path.unlink()
    return refused, told, faults


def alone(name, mode, i, case):
    head = HEAD + "fn expect_(b: bool) { if !b { panic(\"a block is used twice\") } }\n"
    code, test, _ = program(i, case)
    path = KEEP / f"{name}-{i}{mode}.dream"
    path.write_text(head + code + "\n" + test + "\nfn main() {}\n")
    status, said = ran(["test", "--no-cache", *([] if mode == "--debug" else [mode]), str(path)])
    if not status:
        path.unlink()
        return None
    why = [x for x in said.splitlines() if x.startswith(("  /", "fatal", "undefined", "    left", "    right"))]
    return mode, i, f"alone ends with {status}: " + re.sub(r"/\S*/", "", "\n".join(why) or said[-400:])


def kind(what):
    if "signal" in what or "ends with 102" in what:
        return "CRASH"
    if "given back before" in what:
        return "TWICE"
    if "never given back" in what and "expect" not in what:
        return "LEFT"
    return "WRONG"


def main():
    every = list(enumerate(cases()))
    if len(sys.argv) > 2 and sys.argv[1] == "show":
        i, c = every[int(sys.argv[2])]
        print(HEAD + "fn expect_(b: bool) { if !b { panic(\"a block is used twice\") } }\n" + "\n".join(program(i, c)[:2]))
        return
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    about = os.environ.get("ABOUT") or ""
    here = [(i, c) for i, c in every if i % of == part and about in program(i, c)[2]]
    KEEP.mkdir(parents=True, exist_ok=True)
    jobs = [(f"{part}-{k}", here[k:k + CASES]) for k in range(0, len(here), CASES)]
    refused, told, faults = {}, set(), []
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS") or 6)) as pool:
        for r, t, f in pool.map(batch, jobs):
            refused.update(r)
            told |= t
            faults += f
    case = dict(every)
    seen = collections.defaultdict(set)
    for mode, i, what in faults:
        k = kind(what)
        seen["TOLD" if k == "LEFT" and i in told else k].add(i)
    print({"combinations": len(here), "refused": len(refused), "told that memory stays": len(told)}, {k: len(v) for k, v in seen.items()})
    show = int(os.environ.get("SHOW") or 8)
    for k in ("CRASH", "TWICE", "WRONG", "LEFT", "TOLD"):
        those = sorted(seen[k])
        if not those:
            continue
        print(k, len(those))
        for n, what in enumerate(("takes", "way", "use")):
            print("   ", what, collections.Counter(case[i][n] + (" (task)" if case[i][3] else "") for i in those if i >= 0).most_common(20))
        print("    mode", collections.Counter(m for m, j, w in faults if j in seen[k] and kind(w) == (k if k != "TOLD" else "LEFT")).most_common())
        for i in those[:show]:
            print("   ", *[f"{m} {i} {case[i][:3] if i >= 0 else ''} {w[:300]}" for m, j, w in faults if j == i and kind(w) == (k if k != "TOLD" else "LEFT")][:1])
    why = collections.Counter(re.sub(r"`[^`]*`", "..", w)[:120] for w in refused.values())
    for w, n in why.most_common(show):
        those = [case[i][:3] for i, x in refused.items() if re.sub(r"`[^`]*`", "..", x)[:120] == w]
        print(n, "refused", w, those[:2])
    sys.exit(bool(seen["CRASH"] or seen["TWICE"] or seen["WRONG"] or seen["LEFT"]))


if __name__ == "__main__":
    main()
