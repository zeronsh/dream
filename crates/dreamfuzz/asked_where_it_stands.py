import collections
import concurrent.futures
import itertools
import os
import pathlib
import random
import re
import subprocess
import sys
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or "/tmp/asked_where_it_stands")
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug,--release,--interp").split(",")
JOBS = int(os.environ.get("JOBS") or 6)
SHOW = int(os.environ.get("SHOW") or 3)
COUNT = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 1
ONLY = sys.argv[3] if len(sys.argv) > 3 else ""
IN_ONE = 25

TAGGED = """@trusted

use std.alloc.SharedHeap
use std.sync.Atomic

pub struct Tagged { pub inner: SharedHeap = SharedHeap {}, pub id: usize, pub last: view Atomic<usize> }

impl Alloc for Tagged {
    fn alloc(self, size: usize, align: usize) -> ptr<u8> {
        self.last.store(self.id)
        self.inner.alloc(size, align)
    }
    fn alloc_zeroed(self, size: usize, align: usize) -> ptr<u8> {
        self.last.store(self.id)
        self.inner.alloc_zeroed(size, align)
    }
    fn grow(self, p: ptr<u8>, old: usize, new: usize, align: usize) -> ptr<u8> {
        self.last.store(self.id)
        self.inner.grow(p, old, new, align)
    }
    fn free(self, p: ptr<u8>, size: usize, align: usize) { self.inner.free(p, size, align) }
}
"""
PRELUDE = """use std.alloc.{Arena, Heap}
use std.collections.Deque
use std.mem.replace
use std.room.Room
use std.sync.Atomic
use tagged.Tagged

service Place { fn id() -> usize }
struct Fixed { n: usize }
impl Place for Fixed { fn id(self) -> usize { self.n } }

enum Bad { No }
struct Log { last: Atomic<usize>, calls: Atomic<usize> }

@noinline
fn text(n: usize) -> String needs Alloc { "a text that is long enough for a block {n}" }

fn saw(log: Log, site: usize, what: str, got: usize, want: usize) needs Out {
    if got != want { Out.println("WRONG site {site}: {what} {got}, wanted {want}") }
}

@noinline
fn both(log: Log, site: usize, n: usize, place: usize, alloc: usize) -> usize needs Place, Alloc, Out {
    log.last.store(0)
    let t = text(n)
    saw(log, site, "alloc", log.last.load(), alloc)
    saw(log, site, "place", Place.id(), place)
    _ = log.calls.add(1)
    n + t.len - t.len
}
@noinline
fn asks(log: Log, site: usize, n: usize, place: usize, alloc: usize) -> usize needs Place, Out {
    saw(log, site, "place", Place.id(), place)
    _ = log.calls.add(1)
    n + alloc - alloc
}
@noinline
fn makes(log: Log, site: usize, n: usize, place: usize, alloc: usize) -> usize needs Alloc, Out {
    log.last.store(0)
    let t = text(n)
    saw(log, site, "alloc", log.last.load(), alloc)
    _ = log.calls.add(1)
    n + t.len - t.len + place - place
}
fn bare(log: Log, site: usize, n: usize, place: usize, alloc: usize) -> usize { n }

struct One { name: String, other: String }
struct Row {
    list: Vec<E>
    deque: Deque<E>
    room: Room<E, 4>
    map: Map<usize, E>
    maybe: Option<E>
    one: E
    boxed: Box<E>
}
impl Row {
    fn me(mut self) -> mut Row { self }
    fn list_mut(mut self) -> mut Vec<E> { self.list }
}
fn el(n: usize) -> E needs Alloc { ELEMENT }
fn row() -> Row needs Alloc {
    var deque: Deque<E> = Deque.new()
    var room: Room<E, 4> = Room.new()
    var map: Map<usize, E> = Map.new()
    for i in 0..3 {
        deque.push_back(el(i))
        room.push(el(i))
        _ = map.insert(i, el(i))
    }
    Row { list: [el(0), el(1), el(2)], move deque, move room, move map, maybe: Some(el(0)), one: el(0), boxed: Box.new(el(0)) }
}
fn nth(mut rows: Vec<Row>, n: usize) -> mut Row { rows[n] }
fn beside(mut row: Row, n: usize) -> mut Row { row }
fn tried(mut row: Row, n: usize) -> mut Row fails Bad {
    if n > 9 { fail Bad.No }
    row
}
fn asking(move all: Vec<E>, log: Log, site: usize, n: usize, place: usize, alloc: usize) -> Iter<E> needs Place, Alloc, Out {
    defer { _ = both(log, site, n, place, alloc) }
    for x in move all {
        _ = both(log, site, n, place, alloc)
        yield move x
    }
}
fn wipe(mut l: Vec<E>, n: usize) { if n > 0 { l.clear() } }
fn wipe_all<T>(mut l: Vec<T>, n: usize) { l.truncate(n) }
fn eat<T>(move x: T, n: usize) -> usize { n }
fn look<T>(x: T, n: usize) -> usize { n }
fn pass<T>(move x: T, n: usize) -> T { x }
fn call<R>(f: fn() -> R) -> R { f() }
fn with<T, R>(move x: T, f: fn(T) -> R) -> R { f(x) }
fn give<T, R>(move x: T, f: fn(move T) -> R) -> R { f(move x) }
fn turns(move all: Vec<E>) -> Iter<E> {
    for x in move all { yield move x }
}
"""
ELEMENTS = {
    "text": ("String", "text(n)"),
    "list": ("Vec<String>", "[text(n), text(n + 1)]"),
    "struct": ("One", "One { name: text(n), other: text(n + 1) }"),
    "maybe": ("Option<String>", "if n > 90 { None } else { Some(text(n)) }"),
}
RECEIVERS = [
    "rows[AT(1)]", "nth(mut rows, AT(1))", "beside(mut rows[1], AT(1))", "rows[AT(0) + AT(1)]", "rows[AT(1)].me()", "tried(mut rows[1], AT(1))?",
    "rows[1]", "rows[call(|| AT(1))]", "rows[{ let i = AT(1)\n i }]", "rows[if AT(1) == 1 { AT(1) } else { 0 }]", "rows[look(text(3), AT(1))]", "nth(mut rows, eat(text(3), AT(1)))",
]
OPERATIONS = [
    "R.LIST.clear()", "R.LIST.truncate(AT(1))", "R.LIST.drain_front(AT(1))", "R.LIST.retain(|_| AT(1) == 1)", "R.LIST.retain(|_| AT(1) == 0)", "R.LIST.dedup_by_key(|_| AT(1))",
    "_ = R.LIST.pop()", "_ = R.LIST.remove(AT(0))", "_ = R.LIST.swap_remove(AT(0))", "_ = eat(R.LIST.pop(), AT(1))", "_ = look(R.LIST.pop(), AT(1))", "_ = pass(R.LIST.pop(), AT(1))",
    "for x in R.LIST.drain(AT(0), AT(2)) { _ = look(x, AT(1)) }", "for x in R.LIST.drain(AT(0), AT(2)) { _ = AT(1)\n break }", "for n in R.LIST.drain(0, 2).into_iter().map(|x| look(x, AT(1))) { _ = AT(n) }",
    "for x in R.LIST.drain(0, 3).into_iter().filter(|_| AT(1) == 1) { _ = look(x, AT(1))\n break }", "_ = R.LIST.drain(AT(0), AT(2)).len",
    "if R.LIST.pop() is Some(x) { _ = look(x, AT(1)) }", "if R.LIST.pop() is Some(x) && AT(1) == 1 { _ = AT(1) }", "if R.LIST.pop() is Some(x) && AT(1) == 0 { _ = look(x, 1) } else { _ = AT(1) }",
    "match R.LIST.pop() { Some(x) if AT(1) == 0 => { _ = look(x, 1) }\n _ => { _ = AT(1) } }", "match R.LIST.pop() { Some(x) => { _ = AT(1)\n _ = eat(move x, AT(1)) }\n None => {} }",
    "let x = R.LIST.pop() else { return }\n _ = AT(1)\n _ = look(x, AT(1))", "let x = R.LIST.pop() else { _ = AT(1)\n return }\n if AT(1) == 1 { return }\n _ = look(x, AT(1))",
    "while R.LIST.pop() is Some(x) { _ = look(x, AT(1)) }", "let f = |n: usize| n + AT(1)\n R.LIST.truncate(f(1))", "defer { _ = AT(1) }\n _ = R.LIST.pop()", "defer R.LIST.clear()\n _ = AT(1)",
    "_ = with(R.LIST.pop(), |x| look(x, AT(1)))", "_ = give(R.LIST.pop(), |move x| eat(move x, AT(1)))", "_ = call(|| look(R.LIST.pop(), AT(1)))",
    "let taken = replace(mut R.LIST, [])\n for x in move taken { _ = look(x, AT(1)) }", "let taken = replace(mut R.LIST, [])\n for x in move taken { _ = look(x, AT(1))\n break }\n _ = AT(1)",
    "let taken = replace(mut R.LIST, [])\n for x in turns(move taken) { _ = look(x, AT(1))\n break }\n _ = AT(1)", "let taken = replace(mut R.LIST, [])\n _ = move taken.into_iter().map(|x| look(x, AT(1))).sum()",
    "let taken = replace(mut R.LIST, [])\n let f = || taken.len + AT(1)\n _ = f() + AT(1)", "let taken = replace(mut R.LIST, [])\n { defer { _ = AT(1) }\n _ = eat(move taken, AT(1)) }",
    "R.deque.clear()", "_ = R.deque.pop_front()", "_ = look(R.deque.pop_back(), AT(1))", "R.room.clear()", "R.room.truncate(AT(1))", "_ = eat(R.room.pop(), AT(1))",
    "R.map.clear()", "_ = R.map.remove(AT(1))", "R.map.retain(|_, _| AT(1) == 1)", "R.map.retain(|_, _| AT(1) == 0)", "_ = look(R.map.remove(AT(1)), AT(1))",
    "_ = R.maybe.take()", "_ = look(R.maybe.take(), AT(1))", "R.maybe = None", "if R.maybe.take() is Some(x) { _ = look(x, AT(1)) }", "let x = R.maybe.take() else { el(AT(1)) }\n _ = look(x, AT(1))",
    "_ = move R.LIST.pop().map(|move x| eat(move x, AT(1)))", "_ = (R.LIST.pop(), AT(1))", "let (x, n) = (R.LIST.pop(), AT(1))\n _ = look(x, AT(n))", "_ = [R.LIST.pop(), R.LIST.pop()].len + AT(1)",
    "wipe(mut R.LIST, AT(1))", "wipe_all(mut R.LIST, AT(1))", "wipe_all(mut R.LIST, AT(1))\n R.LIST.clear()", "_ = replace(mut R.maybe, None)", "_ = eat(replace(mut R.LIST, []), AT(1))", "_ = look(replace(mut R.LIST, []), AT(1))",
    "for x in asking(replace(mut R.LIST, []), GEN) { _ = look(x, AT(1))\n break }\n _ = AT(1)", "for x in asking(replace(mut R.LIST, []), GEN) { _ = look(x, AT(1)) }", "let all = asking(replace(mut R.LIST, []), GEN)\n _ = AT(1)\n for x in move all { _ = look(x, 1)\n break }",
    "_ = asking(replace(mut R.LIST, []), GEN).filter(|_| AT(1) == 1).count()", "for (i, x) in asking(replace(mut R.LIST, []), GEN).enumerate() { if i == AT(1) { break }\n _ = look(x, AT(1)) }",
    "let l = replace(mut R.LIST, [])\n let g = || l.len + AT(1)\n _ = AT(g())",
    "R.LIST.clear()\n R.LIST.truncate(AT(1))\n R.deque.clear()",
]
SURROUNDINGS = {
    "plain": "BODY",
    "closure": "call(|| { BODY })",
    "loop": "for _ in 0..1 { BODY }",
    "branch": "if AT(1) == 1 { BODY } else { _ = AT(1) }",
    "deferred": "defer { BODY }\n _ = AT(1)",
    "deeper": "{ provide Place = Fixed { n: 7 }\n DEEP }",
}
OUTER_ALLOCS = {"tagged": ("Tagged { id: 1, last: log.last }", 1), "heap": ("Heap {}", 0), "arena": ("Arena {}", 0)}
INNER_ALLOCS = {"tagged": ("Tagged { id: 3, last: log.last }", 3), "heap": ("Heap {}", 0), "arena": ("Arena {}", 0), "none": (None, None)}


class Sites:
    def __init__(self):
        self.n = 0

    def fill(self, text, asker, place, alloc):
        def one(_):
            self.n += 1
            return f"{asker}(log, {self.n}, "
        self.n += 1
        text = re.sub(r"\bAT\(", one, text).replace("GEN", f"log, {self.n}, 1, {place}, {alloc}")
        out, i = "", 0
        head = f"{asker}(log, "
        while (at := text.find(head, i)) >= 0:
            depth, j = 1, at + len(head)
            while depth:
                depth += {"(": 1, ")": -1}.get(text[j], 0)
                j += 1
            out += text[i:j - 1] + f", {place}, {alloc})"
            i = j
        return out + text[i:]


def case(i, r):
    outer_name, inner_name = r.choice(list(OUTER_ALLOCS)), r.choice(list(INNER_ALLOCS))
    (outer, outer_id), (inner, inner_id) = OUTER_ALLOCS[outer_name], INNER_ALLOCS[inner_name]
    alloc = outer_id if inner is None else inner_id
    outer_place, inner_place, order = r.random() < 0.6, r.random() < 0.85, r.random() < 0.5
    place = 2 if inner_place else 1
    asker = r.choice(["both", "both", "asks", "makes", "bare"])
    if not outer_place and not inner_place:
        inner_place = inner_place or r.random() < 0.8
        place = 2 if inner_place else 1
    if not outer_place and not inner_place:
        asker = r.choice(["makes", "bare"])
    receiver, operation = r.choice(RECEIVERS), r.choice(OPERATIONS)
    if inner is None and r.random() < 0.7:
        return case(i, r)
    if "GEN" in operation and not (outer_place or inner_place):
        return case(i, r)
    around = r.choice(list(SURROUNDINGS))
    sites = Sites()
    listed = r.choice(["list", "list", "list_mut()"])
    body = operation.replace("R.", receiver + ".").replace("LIST", listed)
    if "return" in body and around in ("closure", "deferred") or "?" in receiver and around in ("closure", "deferred"):
        around = "plain"
    text = SURROUNDINGS[around]
    if around == "deeper":
        text = text.replace("DEEP", sites.fill(body, asker, 7, alloc))
    else:
        text = sites.fill(text.replace("BODY", body), asker, place, alloc)
    provides = ([f"provide Place = Fixed {{ n: 2 }}"] if inner_place else []) + ([f"provide Alloc = {inner}"] if inner else [])
    if order:
        provides.reverse()
    name = f"case_{i}"
    head = "    provide Place = Fixed { n: 1 }\n" if outer_place else ""
    lines = "\n".join("        " + p for p in provides)
    code = f"fn {name}(log: Log) fails Bad needs Out {{\n{head}    provide Alloc = {outer}\n    var rows: Vec<Row> = [row(), row()]\n    {{\n{lines}\n        {text}\n    }}\n}}\n"
    return name, code, f"{asker} {outer_name}/{inner_name} {around} | {receiver} | {operation}"


def run(at, kind, cases):
    ty, made = ELEMENTS[kind]
    path = KEEP / f"{at}.dream"
    calls = "".join(f'    Out.println("{n}")\n    {n}(log) catch {{ _ => {{}} }}\n' for n, _, _ in cases)
    body = PRELUDE.replace("ELEMENT", made)
    body = re.sub(r"\bE\b", ty, body)
    path.write_text(body + "".join(c for _, c, _ in cases) + f"fn main() needs Out, Alloc {{\n    let log = Log {{ last: Atomic.new(0usize), calls: Atomic.new(0usize) }}\n{calls}    Out.println(\"end {{log.calls.load()}}\")\n}}\n")
    out, ends = [], set()
    for mode in MODES:
        r = subprocess.run([DREAM, "run", "--no-cache", mode, str(path)], capture_output=True, text=True, timeout=600)
        said = r.stdout + r.stderr
        end = re.search(r"^end (\d+)$", r.stdout, re.M)
        if not end or r.returncode:
            if len(cases) > 1:
                half = len(cases) // 2
                return run(f"{at}a", kind, cases[:half]) + run(f"{at}b", kind, cases[half:])
            code = re.search(r"error (E\d+)[^\n]*", said)
            broken = "internal compiler error" in said or not code
            return [("BROKEN" if broken else f"REFUSED {code[1]}", mode, kind, cases[0][2], str(path), said[:300] if broken else code[0])]
        ends.add(end[1])
        wrong, name = collections.defaultdict(list), ""
        for l in r.stdout.splitlines():
            if l.startswith("case_"):
                name = l
            elif l.startswith("WRONG"):
                wrong[name].append(l)
        out += [("WRONG", mode, kind, d, str(path), "; ".join(wrong[n][:3])) if n in wrong else ("RIGHT", mode, kind, d, "", "") for n, _, d in cases]
    if len(ends) > 1:
        if len(cases) == 1:
            return out + [("WRONG", "all", kind, cases[0][2], str(path), f"calls {sorted(ends)}")]
        half = len(cases) // 2
        return out + [x for x in run(f"{at}a", kind, cases[:half]) + run(f"{at}b", kind, cases[half:]) if x[1] == "all"]
    return out


def main():
    KEEP.mkdir(parents=True, exist_ok=True)
    (KEEP / "tagged.dream").write_text(TAGGED)
    r = random.Random(SEED)
    cases = [x for x in (case(i, r) for i in range(COUNT)) if re.search(ONLY, x[2])]
    kinds = list(ELEMENTS)
    jobs = [(f"{SEED}_{i}", kinds[i // IN_ONE % len(kinds)], cases[i:i + IN_ONE]) for i in range(0, len(cases), IN_ONE)]
    for kind in kinds:
        first = run(f"{SEED}_prelude_{kind}", kind, [("case_x", "fn case_x(log: Log) fails Bad needs Out {}\n", "empty")])
        if first[0][0] != "RIGHT":
            sys.exit(f"{kind}: {first[0]}")
    count, shown = collections.Counter(), collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for found in pool.map(lambda j: run(*j), jobs):
            for what, mode, kind, about, path, why in found:
                count[what] += 1
                group = (what, about.split("|")[2] if what in ("WRONG", "BROKEN") else "")
                shown[group] += 1
                if what != "RIGHT" and shown[group] <= SHOW and (what in ("WRONG", "BROKEN") or os.environ.get("REFUSED")):
                    print(f"{what} {mode} {kind} {about!r}\n    {path}: {why.strip()}", flush=True)
    print(f"{len(cases)} cases: {dict(count)}")
    sys.exit(bool(count["WRONG"] or count["BROKEN"]))


if __name__ == "__main__":
    main()
