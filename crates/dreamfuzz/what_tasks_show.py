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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-what-tasks-show-"))
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug -O --interp").split()
WAS = [w for w in (os.environ.get("WAS") or "").split(":") if w]
AT_ONCE = 40
IN = os.environ.get("IN") or "a test"
SAYS = "a text of its own: 7"

HEAD = """use std.alloc.{Arena, Heap, SharedHeap}
use std.cores.Cores
use std.task.{Io, TaskIo}
use std.time.millis

struct Of { t: str, n: usize }
struct Two { own: String, t: str }
enum Way { Here(str), Nowhere }
enum Seen { Here(str), Both(String, str), Within(Of), Never }
struct Flat { n: usize, all: [u64; 2] }
struct Shows { all: [u64] }
struct Whole { name: String, more: Vec<usize> }

@noinline fn text(n: usize) -> String needs Alloc { "a text of its own: {n}" }
@noinline fn noise()
    needs Alloc
{
    var all: Vec<String> = []
    for i in 0..12usize { all.push("################ {i}") }
    for i in 0..6usize { all.push("############################ {i}") }
    assert all.len == 18
}
fn all_of(s: String) -> str { s[..] }
@noinline fn far(s: String) -> str { s[..] }
fn once_in<T, E>(f: once fn() -> T fails E) -> T fails E { f()? }
@noinline fn once_far<T, E>(f: once fn() -> T fails E) -> T fails E { f()? }
struct Job<T, E> { f: move fn() -> T fails E }
struct Sure<T> { f: move fn() -> T }
fn sure<T>(move f: move fn() -> T) -> Sure<T> { Sure { f: move f } }
fn owned<T, E>(move f: move fn() -> T fails E) -> T fails E { f()? }
@noinline fn owned_far<T, E>(move f: move fn() -> T fails E) -> T fails E { f()? }
fn taken<T, E>(move f: fn() -> T fails E) -> T fails E { f()? }
fn by_job<T, E>(move j: Job<T, E>) -> T fails E { j.f()? }
fn job<T, E>(move f: move fn() -> T fails E) -> Job<T, E> { Job { f: move f } }
fn popped<T, E>(move l: Vec<move fn() -> T fails E>) -> T fails E { var l = move l; if l.pop() is Some(f) { return f()? }; panic("empty") }
fn each_of<T, E>(move l: Vec<move fn() -> T fails E>) -> T fails E { for f in move l { return f()? }; panic("empty") }
fn started<T, E>(f: once fn() -> T fails E) -> T
    needs Io
    fails E
{ Io.wait(Io.spawn(f))? }
@noinline fn part_of(p: Flat) -> [u64] { p.all[..] }
@noinline fn whole_of(p: Flat) -> view Flat { p }
@noinline fn same_whole(p: Whole) -> view Whole { p }
@noinline fn same_number(p: u64) -> view u64 { p }
fn is_seven(p: view u64) -> bool { p == 7 }
@noinline fn used(n: u64) -> u64 {
    var a = [n; 1024]
    for i in 0..1024usize { a[i] = a[i] *% 7 +% i as u64 }
    a.iter().fold(0u64, |s, x| s *% 31 +% x)
}
fn same<T>(move x: T) -> T { x }
"""

TOOK = {
    "a text": ("let t = text(7)", "t"),
    "a part of a whole": ("let w = Whole { name: text(7), more: [1, 2] }", "w.name"),
    "an element": ("let l = [text(7), text(8)]", "l[0]"),
    "a closure's text": ("let q = text(7); let g = move || q[..]", None),
    "a var": ("var t = text(8); t = text(7)", "t"),
}
HOLDS = {
    "itself": ("same(move T)", "R"),
    "a view": ("T[..]", "R"),
    "a view by a function": ("all_of(T)", "R"),
    "a view by a function far away": ("far(T)", "R"),
    "a view with a name": ("{ let v = T[..]; v }", "R"),
    "a view in a struct": ("Of { t: T[..], n: 1 }", "R.t"),
    "a view and an owner": ("Two { own: text(9), t: T[..] }", "R.t"),
    "a view in an option": ("if T.len > 3 { Some(T[..]) } else { None }", "(R else { \"none\" })"),
    "a view in a variant": ("if T.len > 3 { Way.Here(T[..]) } else { Way.Nowhere }", "(match R { Here(x) => x, Nowhere => \"none\" })"),
    "a view in a pair": ("(3usize, T[..])", "R.1"),
    "a view in a list": ("[T[..], T[..]]", "R[1]"),
    "a view in a list that grows": ("{ var all: Vec<str> = []; all.push(T[..]); all }", "R[0]"),
    "parts": ("{ let all: Vec<str> = T.split(' ').collect(); all }", "PARTS"),
    "an iterator": ("T.split(' ')", "ITER"),
    "a callback": ("|| T[..]", "R()"),
    "an own callback": ("{ let f: move fn() -> usize = move || T.len; f }", "LEN"),
    "a copy": ("T.to_string()", "R"),
    "a length": ("T.len", "NUMBER"),
    "a text of the program": ("{ let _ = T.len; \"a text of its own: 7\" }", "R"),
}
FAILS = {
    "a view": "Seen.Here(T[..])",
    "a view by a function": "Seen.Here(far(T))",
    "a view and an owner": "Seen.Both(text(9), T[..])",
    "a view in a struct": "Seen.Within(Of { t: T[..], n: 1 })",
}
RUNS = {
    "waited at once": "Io.wait(Io.spawn(F))",
    "waited later": ("let a = Io.spawn(F); noise()", "Io.wait(move a)"),
    "by its name": ("let f = F; let h = move f", "Io.wait(Io.spawn(h))"),
    "by a name of outside": ("let f = F", "Io.wait(Io.spawn(f))"),
    "by a function that starts it": "started(F)",
    "in a task": "Io.wait(Io.spawn(move || Io.wait(Io.spawn(F))TRY))",
    "within": "SOME(Io.within(millis(100000), F))",
    "both": "Io.both(F, || 1usize).0",
    "both, last": "Io.both(|| 1usize, F).1",
    "race": "RACE(Io.race(F, || { SLEEP; NEVER }))",
    "race, last": "RACE(Io.race(|| { SLEEP; NEVER }, F))",
    "a scope gives it": "Io.scope(|mut s| { s.spawn(|| {}); (F)()TRY })",
    "a scope, all of it": "Io.scope(move |mut s| { s.spawn(|| {}); BODY })",
    "called at once": "(F)()",
    "called by its name": ("let f = F", "same(move f)()"),
    "called by a name of outside": ("let f = F", "f()"),
    "called by a generic": "once_in(F)",
    "called far away": "once_far(F)",
    "taken by a function": "owned(F)",
    "taken by a function far away": "owned_far(F)",
    "taken as any callback": "taken(F)",
    "by its name, taken": ("let f = F", "owned(move f)"),
    "a closure around it": ("let f = F", "owned(move || f()TRY)"),
    "in a struct": "by_job(Job { f: F })",
    "in a struct of a block": "{ let j = JOB { f: F }; j.f()TRY }",
    "in a struct that stays": ("let j = JOB { f: F }", "j.f()"),
    "in a struct by a function": "{ let j = MADE(F); j.f()TRY }",
    "in a list, popped": "popped([F])",
    "in a list, one by one": "each_of([F])",
    "in an option": "{ if Some(MADE(F)) is Some(j) { j.f()TRY } else { panic(\"none\") } }",
    "map": "LIST(Io.map([1usize], 1, FX))",
    "race each": "RACE(Io.race_each([1usize], FX))",
    "map of an iterator": ("var l: Vec<_> = [1usize].iter().map(FX).collect()", "l.remove(0)"),
    "map of an option": "(Some(1usize).map(FX) OPT)",
}
ONLY_FAILS = {
    "a task of a scope": "Io.scope(|mut s| { s.spawn(U) })",
    "a named task of a scope": ("let f = U", "Io.scope(|mut s| { s.spawn(f) })"),
    "a task of a scope, one way": "Io.scope(|mut s| { if one() == 1 { s.spawn(U) } })",
    "each": "Io.each([1usize].iter(), 1, UX)",
}
PLACES = {
    "a word": ("let p = [7u64]", "p[..]", "r[0] == 7"),
    "two words": ("let p = [6u64, 7]", "p[..]", "r[1] == 7"),
    "a few bytes": ("let p = [5u8, 6, 7]", "p[1..]", "r[1] == 7"),
    "64 bytes": ("let p = [7u64; 8]", "p[..]", "r[7] == 7"),
    "4 KB": ("let p = [7u64; 512]", "p[2..]", "r[509] == 7"),
    "a field": ("let p = Flat { n: 3, all: [6, 7] }", "p.all[..]", "r[1] == 7"),
    "a field by a function": ("let p = Flat { n: 3, all: [6, 7] }", "part_of(p)", "r[1] == 7"),
    "a part of a pair": ("let p = (3u8, [6u64, 7])", "p.1[..]", "r[1] == 7"),
    "a list in place": ("let p = [text(8), text(7)]", "p[..]", 'r[1] == "a text of its own: 7"'),
    "a struct by view": ("let p = Flat { n: 3, all: [6, 7] }", "whole_of(p)", "r.all[1] == 7"),
    "a struct with a text by view": ("let p = Whole { name: text(7), more: [1, 2] }", "same_whole(p)", 'r.name == "a text of its own: 7"'),
    "a number by view": ("let p = 7u64", "same_number(p)", "is_seven(r)"),
    "in an option": ("let p = [6u64, 7]", "Some(p[..])", "(r else { [0u64, 0][..] })[1] == 7"),
    "in a struct": ("let p = [6u64, 7]", "Shows { all: p[..] }", "r.all[1] == 7"),
    "a callback": ("let p = [6u64, 7]", "|| p[1]", "r() == 7"),
    "a callback over a view": ("let p = [6u64, 7]; let v = p[..]", "|| v[1]", "r() == 7"),
    "a view made before": ("let p = [6u64, 7]; let v = p[..]", "v", "r[1] == 7"),
    "a part of a view": ("let p = [6u64, 7]; let v = p[..]", "v[1..]", "r[0] == 7"),
    "itself": ("let p = [6u64, 7]", "p", "r[1] == 7"),
    "a copy": ("let p = [6u64, 7]", "p[..].to_vec()", "r[1] == 7"),
}
PLACED = {k: v for k, v in RUNS.items() if "FX" not in str(v) and "BODY" not in v}
OWNED = [k for k in RUNS if k.startswith(("taken", "in a struct", "in a list", "in an option")) or k in ("by its name, taken", "a closure around it")]
WHERE = {
    "here": "TOOK; BEFORE; let r = RUN; noise(); let ok = LOOK",
    "out of a block": "let r = { TOOK; BEFORE; let x = RUN; x }; noise(); let ok = LOOK",
    "in a loop": "var ok = true; for i in 0..2usize { TOOK; BEFORE; let r = RUN; noise(); if !(LOOK) { ok = false } }",
    "out of a turn": "TOOK; let r = loop { BEFORE; break RUN }; noise(); let ok = LOOK",
    "out of an arena": "TOOK; let r = { provide Alloc = Arena {}; BEFORE; RUN }; noise(); let ok = LOOK",
}
UNDER = {"TaskIo": "provide Alloc = Heap {}; provide Io = TaskIo {}", "Cores": "provide Alloc = SharedHeap {}; provide Io = Cores.new(2)"}


def look(show):
    special = {
        "PARTS": f"r.len == 6 && r[5] == \"7\" && r[0] == \"a\"",
        "ITER": f"{{ var all: Vec<String> = []; for p in r {{ all.push(p.to_string()) }}; all.len == 6 && all[5] == \"7\" }}",
        "LEN": f"r() == {len(SAYS)}",
        "NUMBER": f"r == {len(SAYS)}",
    }
    return special.get(show) or f"{show.replace('R', 'r', 1)} == \"{SAYS}\""


def cases():
    only = os.environ.get("CASES_WITH") or ""
    for took, where, under in itertools.product(TOOK, WHERE, UNDER):
        for run, holds in itertools.product(RUNS, HOLDS):
            yield_it = ("gives", took, holds, run, where, under)
            if re.search(only, " | ".join(yield_it)):
                yield yield_it
        if took == "a text":
            for run, place, moves in itertools.product(PLACED, PLACES, ["move ", ""]):
                if run in OWNED and not moves:
                    continue
                yield_it = ("place", moves, place, run, where, under)
                if re.search(only, " | ".join(yield_it)):
                    yield yield_it
        for run, fails in itertools.product({k: v for k, v in {**RUNS, **ONLY_FAILS}.items() if k != "map of an iterator"}, FAILS):
            yield_it = ("fails", took, fails, run, where, under)
            if re.search(only, " | ".join(yield_it)):
                yield yield_it


def body(case):
    kind, took, holds, run, where, _ = case
    if kind == "place":
        make, inner, seen = PLACES[holds]
        name = "p"
    else:
        make, name = TOOK[took]
    name = name or "g()"
    way = RUNS.get(run) or ONLY_FAILS[run]
    before, way = way if isinstance(way, tuple) else ("", way)
    before, way = [w.replace("JOB", "Job" if kind == "fails" else "Sure").replace("MADE", "job" if kind == "fails" else "sure") for w in (before, way)]
    if kind != "fails":
        if kind == "gives":
            held, show = HOLDS[holds]
            inner, seen = held, look(show)
        never = 'panic("never")'
        way = way.replace("TRY", "").replace("OPT", 'else { panic("nothing") }').replace("SLEEP", "Io.sleep(millis(900000))?")
        for mark, got, value in (("RACE", "x", "x"), ("SOME", "Some(x)", "x"), ("LIST", "l", "{ var l = move l; l.remove(0) }")):
            way = re.sub(rf"^{mark}\((.*)\)$", lambda m: f'match try {m[1]} {{ Ok({got}) => {value}, _ => panic("lost") }}', way)
    else:
        inner = f"{{ if one() == 1 {{ fail {FAILS[holds]} }}; 3usize }}"
        seen, never = f'r == "{SAYS}"', "4usize"
        way = way.replace("TRY }", " }").replace("TRY", "?").replace("OPT", "").replace("SLEEP", "try Io.sleep(millis(900000))").replace(").0", ")").replace(").1", ")"); way = re.sub("^(RACE|SOME|LIST)", "", way)
    if name == "g()":
        inner = inner.replace("T[..]", "g()").replace("move T", "T").replace("(T)", "(g().to_string())" if "far" in inner or "all_of" in inner else "(g())")
    inner = re.sub(r"\bT(?=[.\[])", name, inner).replace("move T", "move " + name).replace("(T)", f"({name})")
    unit = inner.replace("; 3usize }", " }")
    way, before = [w.replace("UX", f"move |_| {unit}") for w in (way, before)]
    way, before = [re.sub(r"\bU\b", lambda _: f"move || {unit}", w) for w in (way, before)]
    way, before = [w.replace("FX", f"move |_| {inner}").replace("BODY", inner).replace("NEVER", never) for w in (way, before)]
    way, before = [re.sub(r"\bF\b", lambda _: f"move || {inner}", w) for w in (way, before)]
    if kind == "fails":
        way = f'match try {way} {{ Err(Seen.Here(t)) => t, Err(Seen.Both(_, t)) => t, Err(Seen.Within(o)) => o.t, _ => "none" }}'
    if kind == "place":
        way, before = [w.replace("move || " + inner, took + "|| " + inner) for w in (way, before)]
        seen = "used(3) != 0 && " + seen
    text = WHERE[where].replace("TOOK", make).replace("BEFORE; ", before + "; " if before else "").replace("RUN", way).replace("LOOK", seen)
    return text


def line(i, case):
    if IN == "a test":
        return f'test "m{i}" {{ {UNDER[case[-1]]}; {body(case)}; expect ok }}'
    return f'fn p{i}() -> bool needs Io, Alloc {{ {body(case)}; ok }} test "m{i}" {{ {UNDER[case[-1]]}; expect p{i}() }}'


def ask(dream, *args):
    env = {"DREAM_CLOSES": "always", **os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short"}
    run = subprocess.Popen([dream, *args], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace", env=env, start_new_session=True)
    try:
        return run.communicate(timeout=300 if dream == DREAM else 40)[0]
    except subprocess.TimeoutExpired:
        os.killpg(run.pid, 9) if hasattr(os, "killpg") else run.kill()
        run.communicate()
        return "it does not come to an end"


NO_PROGRAM = "^$"
ACCEPTS = {}
FAULTS = ("WRONG", "LOST", "BROKEN", "SILENT", "STAYS", "WORSE", "right, not expected")


def is_expected(case):
    return True


def is_fine(c):
    return c[0] == "place" and "move" not in c[1] and c[3] != "in a task" and c[4] not in ("out of a block", "out of an arena")


def judged(first, left, dream=DREAM):
    path, found = KEEP / f"shows_{first}.dream", []
    if not left:
        return found
    head = HEAD + ("" if "fn one()" in HEAD else "@noinline fn one() -> usize { 1 }\n")
    above, more = head.count("\n") + 1, ACCEPTS.get(left[0][-1], [])
    while left:
        lines = [line(i, c) for i, c in enumerate(left)]
        path.write_text(head + "\n".join(lines) + "\n")
        said = ask(dream, "check", "--no-cache", "--leaks", *more, str(path))
        errors = re.findall(r"(?m)^(\S+?):(\d+):\d+: error (.*)", said)
        if not errors:
            break
        wrong = {int(line) - above: why for of, line, why in errors if of.endswith(path.name)}
        if not wrong and len(left) > 1:
            half = len(left) // 2
            return found + judged(f"{first}a", left[:half], dream) + judged(f"{first}b", left[half:], dream)
        wrong = wrong or {0: errors[0][2]}
        if min(wrong) < 0 or max(wrong) >= len(left):
            return found + [("BROKEN", left[0], said[:900])]
        found += [("LOST" if is_fine(left[i]) and not re.match(NO_PROGRAM, why) else "refused" if re.search("E05", why) else "no program", left[i], why) for i, why in wrong.items()]
        left = [c for i, c in enumerate(left) if i not in wrong]
    if not left:
        path.unlink(missing_ok=True)
        return found
    named = set()
    for part in re.split(r"\n(?=\S+?:\d+:\d+: )", "\n" + said):
        if "W0526" in part:
            named |= {int(line) - above for line in re.findall(r"(\d+):\d+", part)}
    ends = {}
    for mode in [m for m in MODES if m != "--interp" or left[0][-1] != "Cores"]:
        said = ask(dream, "test", mode, "--no-cache", *more, str(path))
        if not re.search(r"\d+ passed", said):
            if len(left) == 1:
                return found + [("WRONG", left[0], f"{mode} {path} {said[-500:]}")]
            half = len(left) // 2
            return found + judged(f"{first}a", left[:half], dream) + judged(f"{first}b", left[half:], dream)
        for part in re.split(r"(?m)^(?=undefined behaviour)", said)[1:]:
            at = re.search(r"(?m)^in m(\d+) at", part)
            ends[int(at[1]) if at else 0] = ("WRONG", f"{mode} {path} {part[:400]}")
        for part in re.split(r"(?m)^(?=FAILED )", said)[1:]:
            i = int(re.match(r"FAILED m(\d+)", part)[1])
            if re.search(r": expected |panic|given back before|no longer|fatal|internal", part):
                ends[i] = ("WRONG", f"{mode} {path} {part[:400]}")
            else:
                ends.setdefault(i, ("stays, named" if i in named else "stays, silent", f"{mode} {part[:300]}"))
    if not any(e[0] == "WRONG" for e in ends.values()):
        path.unlink()
    right = lambda i, c: ("right, named" if i in named else "right" if is_expected(c) else "right, not expected", "")
    return found + [(ends.get(i, right(i, c))[0], c, ends.get(i, ("", ""))[1]) for i, c in enumerate(left)]


SILENT = NAMED = None


def compared(first, batch):
    found = judged(first, batch)
    for i, was in enumerate(WAS):
        leaves = {c for kind, c, _ in found if kind.startswith("stays")}
        before = {c: kind for kind, c, _ in judged(f"{first}w{i}_", [c for c in batch if c in leaves], was) if leaves}
        found = [("WORSE", c, f"{kind}, and {before[c]} with {was}: {why}") if before.get(c, "").startswith("right") else (kind, c, why) for kind, c, why in found]
    return found


def main():
    KEEP.mkdir(parents=True, exist_ok=True)
    every = list(cases())
    if os.environ.get("PART"):
        part, parts = map(int, os.environ["PART"].split("/"))
        every = every[part::parts]
    counts, about = collections.Counter(), collections.defaultdict(collections.Counter)
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS") or os.cpu_count())) as pool:
        alike = [[c for c in every if c[-1] == under] for under in UNDER]
        batches = [of[i:i + AT_ONCE] for of in alike for i in range(0, len(of), AT_ONCE)]
        for found in pool.map(compared, range(len(batches)), batches):
            for kind, case, why in found:
                if SILENT is not None and kind == "stays, silent" and " | ".join(case) not in SILENT:
                    kind = "SILENT"
                if NAMED is not None and kind == "stays, named" and " | ".join(case) not in NAMED:
                    kind = "STAYS"
                counts[kind] += 1
                about[kind].update(case[:4])
                if kind in FAULTS or re.search(os.environ.get("SHOW") or "^$", kind):
                    print(kind, case, body(case) if os.environ.get("TEXT") else "", why.replace("\n", " / "), flush=True)
    print(f"{sum(counts.values())} programs, {counts['right'] + counts['right, named']} right:", dict(counts))
    if os.environ.get("ABOUT"):
        for kind in counts:
            print(kind, about[kind].most_common(40))
    sys.exit(any(counts[kind] for kind in FAULTS))


if __name__ == "__main__":
    main()
