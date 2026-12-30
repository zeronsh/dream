import collections
import concurrent.futures
import itertools
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-made-above-"))
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug --interp --release").split()
JOBS = int(os.environ.get("JOBS") or 6)
AT_ONCE = 40

PRELUDE = """use std.alloc.{Heap, SharedHeap, Arena}
use std.task.{TaskIo, Tasks}
struct Two { a: Vec<usize>, l: Vec<usize> }
struct Bad
@noinline
fn list(n: usize) -> Vec<usize> needs Alloc { [n + 1; n + 3] }
fn two(n: usize) -> Two needs Alloc { Two { a: list(n), l: list(n + 1) } }
@noinline
fn sum(v: [usize]) -> usize { var s = 0usize; for b in v { s +%= b }; s }
@noinline
fn eats(move v: Vec<usize>) -> usize { sum(v) }
@noinline
fn eats_two(move v: Two) -> usize { sum(v.l) + v.a.len }
fn hands(move v: Vec<usize>) -> Vec<usize> { move v }
@noinline
fn runs(f: fn() -> usize) -> usize { f() }
fn here(f: fn() -> usize) -> usize { f() }
@noinline
fn once_over(f: once fn() -> usize) -> usize { f() }
@noinline
fn may(f: once fn() -> usize, k: usize) -> usize { if k % 2 == 0 { f() } else { k } }
@noinline
fn gets<T>(f: fn() -> T) -> T { f() }
fn hard(f: fn() -> Vec<usize>, n: usize) -> Vec<usize>
    fails Bad
{
    if n % 7 == 6 { fail Bad }
    f()
}
"""
ABOVE = PRELUDE.count("\n") + 1

MAKERS = ["|| list(n)", "move || list(n)", "|| { let t = list(n + 1); if n % 2 == 0 { t } else { list(n) } }", "|| hands(list(n))"]
USES = {
    "dies": "let l = G(); l.len",
    "dies and is read": "let l = G(); sum(l)",
    "a temporary": "G().len + sum(G())",
    "used up": "let l = G(); eats(move l)",
    "used up on one way": "let l = G(); if n % 2 == 0 { eats(move l) } else { sum(l) }",
    "replaced by its like": "var l = G(); let a = sum(l); l = G(); a + sum(l)",
    "replaced by ours": "var l = G(); let a = sum(l); l = list(n + 2); a + sum(l)",
    "replaces ours": "var l = list(n + 2); let a = sum(l); l = G(); a + sum(l)",
    "replaced on one way": "var l = G(); if n % 2 == 0 { l = list(n) }; sum(l)",
    "replaced in a loop": "var l = G(); var s = 0usize; for k in 0..3usize { s += sum(l); l = if k % 2 == 0 { G() } else { list(k) } }; s + sum(l)",
    "used up and made again": "var l = G(); let a = eats(move l); l = G(); a + sum(l)",
    "in a loop": "var s = 0usize; for k in 0..3usize { let l = G(); s += sum(l) + k }; s",
    "a loop over it": "var s = 0usize; for x in G() { s += x }; s",
    "a loop over its name": "let l = G(); var s = 0usize; for x in l { s += x }; s",
    "a loop that uses it up": "var s = 0usize; for x in move G() { s += x }; s",
    "a loop left early": "for k in 0..5usize { let l = G(); if k == n % 3 { return sum(l) + k } }; 0",
    "one of an if": "let l = if n % 2 == 0 { G() } else { list(n) }; sum(l)",
    "both of an if": "let l = if n % 2 == 0 { G() } else { G() }; sum(l)",
    "of a match": "let l = match n % 3 { 0 => G(), 1 => list(n), _ => G() }; sum(l)",
    "of a loop": "let l = loop { break G() }; sum(l)",
    "of a block": "let l = { let m = G(); m }; sum(l)",
    "an option": "let l = Some(G()); if l is Some(m) { sum(m) } else { 0 }",
    "an option taken apart": "let l = Some(G()); if move l is Some(m) { eats(move m) } else { 0 }",
    "an option of one way": "var l: Option<Vec<usize>> = None; if n % 2 == 0 { l = Some(G()) }; if l is Some(m) { sum(m) } else { n }",
    "a pair": "let (a, b) = (G(), list(n + 1)); sum(a) + sum(b)",
    "a pair with a name": "let p = (G(), list(n + 1)); sum(p.0) + sum(p.1)",
    "a pair whose part goes": "let p = (G(), list(n + 1)); eats(move p.0) + sum(p.1)",
    "a struct": "let t = Two { a: G(), l: list(n) }; sum(t.a) + sum(t.l)",
    "a struct of both": "let t = Two { a: G(), l: G() }; eats_two(move t)",
    "a struct whose part goes": "let t = Two { a: G(), l: G() }; eats(move t.l) + t.a.len",
    "a struct whose part is replaced": "var t = Two { a: G(), l: G() }; t.l = list(n); sum(t.a) + sum(t.l)",
    "a struct whose part comes from there": "var t = two(n); t.l = G(); sum(t.a) + sum(t.l)",
    "in a list": "let v: Vec<Vec<usize>> = [G(), list(n)]; sum(v[0]) + sum(v[1])",
    "pushed": "var v: Vec<Vec<usize>> = []; v.push(G()); v.push(list(n)); sum(v[0]) + sum(v[1])",
    "pushed and popped": "var v: Vec<Vec<usize>> = []; v.push(G()); v.push(G()); let l = v.pop() else { return 1 }; sum(l) + v.len",
    "grown": "var l = G(); l.push(5); sum(l)",
    "grown much": "var l = G(); for k in 0..40usize { l.push(k) }; sum(l)",
    "handed on": "let l = hands(G()); sum(l)",
    "behind a callback": "let l = gets(|| G()); sum(l)",
    "behind a name of its own": "let h = || G(); let l = h(); sum(l)",
    "taken by a closure": "let l = G(); let h = move || sum(l); h() + h()",
    "taken by a closure of both": "let (l, m) = (G(), list(n)); let h = move || sum(l) + sum(m); h()",
    "taken by a closure that is not run": "let (l, m) = (G(), list(n)); let h = move || sum(l) + sum(m); if n % 2 == 0 { h() } else { n }",
    "taken by a closure of a closure": "let (l, m) = (G(), list(n)); let h = move || sum(l) + sum(m); let i = move || h(); runs(|| i())",
    "used up by a closure": "let l = G(); may(|| eats(move l), n)",
    "used up by a closure with ours": "let (l, m) = (G(), list(n)); may(|| eats(move l) + eats(move m), n)",
    "used up by a move closure": "let l = G(); may(move || eats(move l), n)",
    "used up by a closure within": "let l = G(); may(|| once_over(move || eats(move l)), n)",
    "a kept closure": "let l = G(); let h: move fn() -> usize = move || sum(l); h()",
    "a list of closures": "let l = G(); var v: Vec<move fn() -> usize> = []; v.push(move || sum(l)); v[0]()",
    "with a failure": "let l = hard(|| G(), n) else { return 3 }; sum(l)",
    "ignored": "_ = G(); let _ = G(); n",
    "deferred": "let l = G(); defer { _ = sum(l) }; l.len",
    "into a task": "let l = G(); Io.wait(Io.spawn(move || sum(l)))",
    "used up in a task": "let l = G(); Io.wait(Io.spawn(|| eats(move l)))",
    "made in a task": "Io.wait(Io.spawn(|| { let l = G(); sum(l) }))",
    "into a scope": "var s = 0usize; Io.scope(|mut ts| { let l = G(); ts.spawn(move || { _ = sum(l) }) }); s += n; s",
}
PLACES = {
    "runs": "runs(|| { BODY })",
    "runs, move": "runs(move || { BODY })",
    "in place": "here(|| { BODY })",
    "once": "once_over(|| { BODY })",
    "once, move": "once_over(move || { BODY })",
    "may": "may(|| { BODY }, n)",
    "a name": "let r = || { BODY }; r() + r()",
    "a moved name": "let r = move || { BODY }; r() + r()",
    "two deep": "runs(|| runs(|| { BODY }))",
    "two deep, the inner has a name": "runs(|| { let r = || { BODY }; r() })",
    "kept": "let r: move fn() -> usize = move || { BODY }; r()",
    "a task": "Io.wait(Io.spawn(|| { BODY }))",
    "nothing around": "BODY",
}
LAYERS = [
    ("MAKE A", "BODY"),
    ("MAKE A; provide Alloc = Heap {}", "BODY"),
    ("MAKE A; provide Alloc = SharedHeap {}", "BODY"),
    ("MAKE A; provide Alloc = Arena {}", "BODY"),
    ("MAKE A; provide Alloc = Heap {}; let own = list(n)", "BODY + sum(own)"),
    ("provide Alloc = Heap {}; MAKE A; provide Alloc = Heap {}", "BODY"),
    ("provide Alloc = Heap {}; MAKE A; provide Alloc = Arena {}; provide Alloc = Heap {}", "BODY"),
    ("MAKE A; provide Alloc = Heap {}; MAKE B; provide Alloc = Heap {}", "BODY"),
    ("MAKE A; provide Alloc = SharedHeap {}; MAKE B; provide Alloc = Heap {}", "BODY"),
    ("MAKE B; provide Alloc = Arena {}; MAKE A; provide Alloc = Heap {}", "BODY"),
    ("MAKE A; let up = || g(); provide Alloc = Heap {}", "UP"),
    ("MAKE A; let up = move || g(); provide Alloc = Heap {}; provide Alloc = Heap {}", "UP"),
]
INSIDE = ["", "provide Alloc = Heap {}; "]


def cases():
    for (name, use), (place, around), layer, inside, maker in itertools.product(USES.items(), PLACES.items(), LAYERS, INSIDE, MAKERS):
        above, body = layer
        has_two = "MAKE B" in above
        for how in ("one", "both") if has_two and use.count("G()") > 1 else ("one", "other") if has_two else ("one",):
            text, k = use, 0
            while "G()" in text:
                which = {"one": "g()", "other": "h2()", "both": ("g()", "h2()")[k % 2]}[how]
                text, k = text.replace("G()", "up()" if body == "UP" else which, 1), k + 1
            inner = around.replace("BODY", inside + text)
            head = above.replace("MAKE A", f"let g = {maker}").replace("MAKE B", f"let h2 = {maker}")
            last = "BODY" if body == "UP" else body
            whole = f"{head}; let total = {{ {inner} }}; " + last.replace("BODY", "total")
            yield (name, place, above, inside, maker, how), whole


def of_one_heap(body):
    return re.sub(r"provide Alloc = \w+ \{\}(; )?", "", body)


def dream(mode, *args):
    env = {**os.environ, "DREAM_VERIFY": "1", "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "text", "DREAM_CLOSES": "never" if "--interp" in args else "always"}
    try:
        r = subprocess.run([DREAM, mode, *args], capture_output=True, text=True, errors="replace", env=env, timeout=300)
    except subprocess.TimeoutExpired:
        return -1, "it does not end"
    return r.returncode, r.stdout + r.stderr


def named_in(text, what, count):
    found = set()
    for part in re.split(r"\n\n+", text):
        if re.match(what, part.strip()):
            found |= {int(x) for x in re.findall(r"(?:-->\s*\S+?:|also at |, )(\d+):\d+", part)}
            found |= {int(x) for more in re.findall(r"also at ([^\n]*)", part) for x in re.findall(r"(\d+):\d+", more)}
    return {l - ABOVE for l in found if 0 <= l - ABOVE < count}


def look_at(name, chosen):
    path = KEEP / f"{name}.dream"
    refused = []
    while chosen:
        n = len(chosen)
        text = [f"fn m{i}(n: usize) -> usize needs Alloc, Io {{ {b} }}\n" for i, (_, b) in enumerate(chosen)]
        text += [f"fn o{i}(n: usize) -> usize needs Alloc, Io {{ {of_one_heap(b)} }}\n" for i, (_, b) in enumerate(chosen)]
        text += [f'test "m{i}" {{ provide Alloc = Heap {{}}; for n in [4usize, 5, 6, 2000, 9001] {{ var kept = list(n); let was = sum(kept); expect m{i}(n) == o{i}(n); let more = list(n); expect sum(more) == was; kept.push(1); expect sum(kept) == was + 1; expect m{i}(n) == o{i}(n) }} }}\n' for i in range(n)]
        path.write_text(PRELUDE + "".join(text) + "fn main() {}\n")
        code, said = dream("check", "--leaks", "--no-cache", str(path))
        if code == 0:
            break
        wrong = named_in(said, r"error", 2 * n)
        if not wrong:
            return [("BROKEN", f"{path} {said[-600:]}")]
        refused += [("REFUSED", chosen[i][0], said) for i in range(n) if i in wrong or i + n in wrong]
        chosen = [c for i, c in enumerate(chosen) if i not in wrong and i + n not in wrong]
    if not chosen:
        return refused
    named, found = named_in(said, r"warning\[W0526\]", 2 * len(chosen)), []
    bad = {}
    for mode in MODES:
        code, said = dream("test", mode, "--no-cache", str(path))
        failed = {int(m[1]): part for part in re.split(r"(?m)^(?=FAILED )", said) if (m := re.match(r"FAILED m(\d+)", part))}
        if not re.search(r"\d+ passed", said) or code not in (0, 1):
            if len(chosen) > 1:
                half = len(chosen) // 2
                return refused + look_at(name + "a", chosen[:half]) + look_at(name + "b", chosen[half:])
            bad[0] = ("WRONG", chosen[0][0], f"{mode} {path} {said[-500:]}")
            continue
        for i, part in failed.items():
            is_leak = "never given back" in said and "given back before" not in said and all("never given back" in l or not l.strip() or re.match(r"\d+ passed", l) for l in part.split("\n")[1:])
            kind = ("NAMED" if i in named else "SILENT") if is_leak else "WRONG"
            if bad.get(i, ("",))[0] != "WRONG":
                bad[i] = (kind, chosen[i][0], f"{mode} {path} {part[:300]}")
    found = [bad.get(i) or ("RIGHT" if i not in named else "FALSE", c[0], "") for i, c in enumerate(chosen)]
    if not any(x[0] == "WRONG" for x in found):
        path.unlink()
    return refused + found


def main():
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    every = list(cases())
    random.Random(int(os.environ.get("SEED") or 1)).shuffle(every)
    only, without = os.environ.get("CASES_WITH") or "", (os.environ.get("CASES_WITHOUT") or "").split(",")
    every = [c for i, c in enumerate(every) if i % of == part and only in " | ".join(c[0]) and c[0][0] not in without]
    KEEP.mkdir(parents=True, exist_ok=True)
    count, about, texts = collections.Counter(), collections.defaultdict(collections.Counter), {}
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        work = [pool.submit(look_at, f"{part}_{i}", every[i:i + AT_ONCE]) for i in range(0, len(every), AT_ONCE)]
        for w in work:
            for x in w.result():
                count[x[0]] += 1
                if x[0] in ("WRONG", "BROKEN"):
                    print(*x, flush=True)
                if len(x) == 3 and os.environ.get("ALL"):
                    print("CASE", x[0], *x[1], sep=" | ")
                if len(x) == 3:
                    for k in (0, 1, 2):
                        about[x[0]][x[1][k]] += 1
                    texts.setdefault((x[0], x[1][0]), x)
    print(len(every), "programs:", dict(count))
    for kind in ("SILENT", "REFUSED", "NAMED", "FALSE"):
        print(kind, about[kind].most_common(12))
    if os.environ.get("SHOW"):
        for (kind, _), x in texts.items():
            if kind == os.environ["SHOW"]:
                print(x[1], x[2][-900:] if kind == "REFUSED" else x[2])
    sys.exit(bool(count["WRONG"] or count["BROKEN"]))


main()
