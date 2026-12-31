import collections
import concurrent.futures
import os
import pathlib
import random
import re
import shutil
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
os.environ.setdefault("DREAM_VERIFY", "1")
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or "/tmp/dream-views-behind-pointers")
JOBS = int(os.environ.get("JOBS") or 6)
SEEDS_OF_A_PART = 400
HEAD = """@trusted
use std.alloc.{Arena, Heap}
use std.intrinsics.{addr_of, addr_of_mut, slice_ptr}
use std.memory.{alone, inside, ready}
struct Both { list: Vec<i64>, other: Vec<i64>, count: i64 }
struct Shown { of: [i64], n: i64 }
fn first(of: Vec<i64>) -> ptr<i64>
    ensures inside(result, 1)
{ slice_ptr(of[..]) }
fn first_too(of: Vec<i64>) -> ptr<i64>
    ensures inside(result, 1)
{
    let all = of[..]
    let p = first(of)
    if all.len > 100 { slice_ptr(all) } else { p }
}
fn first_of(of: Both) -> ptr<i64>
    ensures inside(result, 1)
{ first(of.list) }
fn same<T>(p: ptr<T>) -> ptr<T> { p }
fn put(p: ptr<Vec<i64>>, move all: Vec<i64>)
    requires inside(p, 1)
{ p.store(move all) }
fn put_on(p: ptr<Vec<i64>>, move all: Vec<i64>)
    requires inside(p, 1)
{ put(p, move all) }
fn look(p: ptr<Vec<i64>>) -> usize
    requires ready(p, 1)
{ p.peek().len }
"""


class Program:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.lines = []
        self.printed = []
        self.names = 0

    def name(self, of):
        self.names += 1
        return f"{of}{self.names}"

    def one(self, *ways):
        return self.r.choice(ways)


def pointer(p, place):
    name = p.name("p")
    p.lines += p.one(
        [f"let {name} = addr_of_mut(mut {place})"],
        [f"let {name} = same(addr_of_mut(mut {place}))"],
        [f"let {name} = addr_of_mut(mut {place}).cast<u8>().cast<Vec<i64>>()"],
        [f"let {name}_all = (addr_of_mut(mut {place}), 1)", f"let {name} = {name}_all.0"],
        [f"let {name} = if {p.one('true', 'k > 0', 'k == 0')} {{ addr_of_mut(mut {place}) }} else {{ addr_of_mut(mut {place}) }}"],
        [f"var {name} = addr_of_mut(mut {p.one(place, 'third')})", f"{name} = addr_of_mut(mut {place})"],
    )
    return name


def view(p, place, by, first):
    where = p.one(place, f"{by}.peek()")
    name = p.name("s")
    way = p.r.randrange(6)
    if way == 0:
        p.lines.append(f"let {name} = {where}[..]")
        return f"{name}[0]"
    if way == 1:
        p.lines.append(f"let {name} = Shown {{ of: {where}[..], n: 1 }}")
        return f"{name}.of[0]"
    if way == 2:
        p.lines += [f"var {name}: Vec<[i64]> = []", f"{name}.push({where}[..])"]
        return f"{name}[0][0]"
    if way == 3:
        p.lines += [f"var {name}: Vec<[i64]> = []", f"let {name}_at = addr_of_mut(mut {name})", f"{name}_at.place().push({where}[..])"]
        return f"{name}[0][0]"
    if way == 4:
        p.lines += [f"var {name}: Vec<[i64]> = []", f"let {name}_at = addr_of_mut(mut {name})", f"{name}_at.store([{where}[..]])"]
        return f"{name}[0][0]"
    p.lines.append(f"let {name} = ({where}[..], 2)")
    return f"{name}.0[0]"


def change_elements(p, place):
    n = p.r.randrange(10, 99)
    at = p.name("e")
    ways = [f"slice_ptr({place}[..])", f"first({place})", f"first_too({place})"]
    if place.startswith("w.") and place.endswith("list"):
        ways.append("first_of(w)")
    p.lines += [f"let {at} = {p.one(*ways)}", p.one(f"{at}.store({n})", f"{at}.add(0).store({n})", f"same({at}).store({n})", f"if k == 0 {{ {at}.store({n}) }}")]
    return n


def change(p, place, by):
    if p.r.random() < 0.2:
        return change_elements(p, place)
    way = p.r.randrange(10)
    first = p.r.randrange(10, 99)
    all = f"[{first}, {first + 1}, {first + 2}]"
    lines, keeps = {
        0: ([f"{by}.place().reserve(1000)"], True),
        1: ([f"{by}.store({all})"], False),
        2: ([f"put({by}, {all})"], False),
        3: ([f"put_on({by}, {all})"], False),
        4: ([f"{by}.place().push(7)"], True),
        5: ([f"let {by}_f = || {by}.store({all})", f"{by}_f()"], False),
        6: ([f"for _ in 0..2 {{ {by}.place().push(7) }}"], True),
        7: ([f"{place}.reserve(1000)"], True),
        8: ([f"if k == 0 {{ {by}.store({all}) }}"], False),
        9: ([f"let {by}_q = {by}", f"{by}_q.place().clear()", f"{by}_q.place().push({first})"], False),
    }[way]
    p.lines += lines
    return None if keeps else first


def program(seed):
    p = Program(seed)
    in_a_struct = p.r.random() < 0.4
    first = p.r.randrange(1, 9)
    p.lines += [f"var third: Vec<i64> = [0]", "let k = third.len as i64 - 1"]
    if in_a_struct:
        p.lines.append(f"var w = Both {{ list: [{first}, 2, 3], other: [4, 5], count: 6 }}")
        place, other = "w.list", "w.other"
    else:
        p.lines += [f"var v: Vec<i64> = [{first}, 2, 3]", "var u: Vec<i64> = [4, 5]"]
        place, other = "v", "u"
    kind = p.one("late", "late", "late", "early", "new", "other", "copied", "looked", "ended")
    before = p.r.random() < 0.5
    if kind == "ended":
        filled = p.name("all")
        p.lines += [f"var {filled}: Vec<[i64]> = []", f"let {filled}_at = addr_of_mut(mut {filled})"]
        way = p.one(f"{filled}_at.place().push(inner[..])", f"{filled}_at.store([inner[..]])", f"{filled}.push(inner[..])")
        p.lines += ["{", f"    var inner: Vec<i64> = [{first}, 1]", f"    {way}", "}", f"Out.println(\"{{{filled}[0][0]}}\")"]
        return finish(p), True, None
    by = pointer(p, place)
    if kind == "new":
        now = change(p, place, by)
        use = view(p, place, by, first)
        p.lines.append(f'Out.println("{{{use}}}")')
        return finish(p), False, [now or first]
    use = view(p, place, by, first)
    if kind == "early":
        p.lines.append(f'Out.println("{{{use}}}")')
        now = change(p, place, by)
        p.lines.append(f'Out.println("{{{place}[0]}}")')
        return finish(p), False, [first, now or first]
    if kind == "other":
        beside = pointer(p, other)
        now = change(p, other, beside)
        p.lines.append(f'Out.println("{{{use}}} {{{other}[0]}}")')
        return finish(p), False, [f"{first} {now or 4}"]
    if kind == "copied":
        p.lines.append(f"let kept = {use}")
        now = change(p, place, by)
        p.lines.append(f'Out.println("{{kept}} {{{place}[0]}}")')
        return finish(p), False, [f"{first} {now or first}"]
    if kind == "looked":
        p.lines.append(p.one(f"let n = {by}.peek().len", f"let n = look({by})", f"let n = {by}.peek()[..].len"))
        p.lines.append(f'Out.println("{{{use}}} {{n}}")')
        return finish(p), False, [f"{first} 3"]
    if before:
        p.lines.append(f'Out.println("{{{use}}}")')
    change(p, place, by)
    p.lines.append(f'Out.println("{{{use}}}")')
    return finish(p), True, None


def finish(p):
    alloc = p.one("Heap {}", "Heap {}", "Arena {}")
    body = "".join(f"    {line}\n" for line in p.lines)
    return f"{HEAD}fn main() needs Out {{\n    provide Alloc = {alloc}\n{body}}}\n"


def run(file, *how):
    return subprocess.run([DREAM, *how, str(file)], capture_output=True, text=True, env=os.environ | {"NO_COLOR": "1"}, timeout=300, cwd=file.parent)


def look_at(seed):
    text, is_wrong, printed = program(seed)
    folder = KEEP / f"m{seed}"
    folder.mkdir(exist_ok=True)
    file = folder / "main.dream"
    file.write_text(text)
    done = run(file, "check", "--no-cache", "--diagnostics=text")
    said = done.stdout + done.stderr
    errors = set(re.findall(r"^error\[(E\d+)\]", said, re.M)) - {"E0714"}
    note = " ".join(sorted(errors))
    if done.returncode not in (0, 1) or errors - {"E0502", "E0505", "E0503", "E0504"}:
        kind = "BROKEN"
    elif is_wrong:
        kind = "refused" if errors else "WRONG"
    elif errors:
        kind = "LOST"
    else:
        kind = "right"
        for how in ("-O", "--interp"):
            ran = run(file, "run", "--accept-assume", how)
            if ran.stdout.split("\n")[:-1] != [str(x) for x in printed]:
                kind, note = "DIFFERENT", f"{how} {ran.stdout.split()} instead of {printed}"
    if kind.islower():
        shutil.rmtree(folder)
    return kind, seed, note


def main():
    if os.environ.get("PART"):
        first, count = SEEDS_OF_A_PART * int(os.environ["PART"].split("/")[0]), SEEDS_OF_A_PART
    else:
        first, count = int(sys.argv[1]), int(sys.argv[2])
    KEEP.mkdir(parents=True, exist_ok=True)
    counts = collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for kind, seed, said in pool.map(look_at, range(first, first + count)):
            counts[kind] += 1
            if not kind.islower():
                print(kind, seed, said, KEEP / f"m{seed}/main.dream", sep=" | ", flush=True)
    print(f"{sum(counts.values())} programs: {dict(counts)}")
    sys.exit(any(not kind.islower() for kind in counts))


if __name__ == "__main__":
    main()
