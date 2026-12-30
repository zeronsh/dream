import collections
import concurrent.futures
import itertools
import os
import pathlib
import random
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = sys.argv[1] if len(sys.argv) > 1 else os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
COUNT = int(sys.argv[2]) if len(sys.argv) > 2 else 0
SEED = int(sys.argv[3]) if len(sys.argv) > 3 else 1
PART, OF = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-taken-over-"))
JOBS = int(os.environ.get("JOBS") or 6)
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "run --release,run --small,run --debug,run --interp,test --debug,test --interp").split(",")
AT_ONCE = 16

PRELUDE = """@trusted

use std.alloc.{Arena, Heap, SharedArena, SharedHeap}
use std.intrinsics.{int_to_ptr, slice_ptr}
use std.mem.swap
use std.thread.threads

struct Exact { from: usize, at: usize, to: usize }

impl Alloc for Exact {
    fn alloc(mut self, size: usize, align: usize) -> ptr<u8> {
        let from = (self.at + align - 1) & ~(align - 1)
        if from + size > self.to { panic("the room is full") }
        self.at = from + size
        int_to_ptr<u8>(from)
    }

    fn grow(mut self, p: ptr<u8>, old: usize, new: usize, align: usize) -> ptr<u8> {
        self.knows(p.address(), old)
        let q = self.alloc(new, align)
        q.copy_from(p, old)
        self.free(p, old, align)
        q
    }

    fn free(mut self, p: ptr<u8>, size: usize, align: usize) {
        self.knows(p.address(), size)
        let words = if p.address() % 8 == 0 { size / 8 } else { 0 }
        for i in 0..words { p.cast<u64>().add(i).store(0xeeeeeeeeeeeeeeee) }
        for i in words * 8..size { p.add(i).store(0xee) }
    }

    fn alloc_zeroed(mut self, size: usize, align: usize) -> ptr<u8> {
        let p = self.alloc(size, align)
        for i in 0..size { p.add(i).store(0) }
        p
    }
}

impl Exact {
    fn knows(self, at: usize, size: usize) {
        if at < self.from || at + size > self.at { panic("a block of somebody else") }
    }
}

fn within(room: ptr<u8>) -> Exact {
    Exact { from: room.address(), at: room.address(), to: room.address() + ROOM }
}

const ROOM: usize = 1 << 25

struct Three { a: u8, b: u8, c: u8 }
impl Copy for Three {}

fn number(text: str) -> usize {
    var n = 0usize
    for b in text.bytes() { n = n * 10 + (b - 48) as usize }
    n
}

fn through<T>(move a: Vec<T>) -> Vec<T>
    needs Alloc
{
    a.into_iter().collect()
}

@noinline
fn far_through<T>(move a: Vec<T>) -> Vec<T>
    needs Alloc
{
    let it = a.into_iter()
    it.collect()
}

fn one_or_other<T>(move a: Vec<T>, n: usize) -> Vec<T>
    needs Alloc
{
    var o: Vec<T> = []
    if n < 1000000 { o = move a }
    o.into_iter().collect()
}

fn first_of<T>(move a: Vec<T>) -> usize {
    var n = 0usize
    for _ in a.into_iter() {
        n += 1
        if n == 1 { return n }
    }
    n
}

@noinline
fn gathered<T>(move it: Iter<T>) -> Vec<T>
    needs Alloc
{
    it.collect()
}

struct Kept<T> { a: Vec<T>, n: usize }

impl<T> Kept<T> {
    fn out(move self) -> Vec<T>
        needs Alloc
    {
        self.a.into_iter().collect()
    }
}
"""

ALLOCS = {
    "an exact one": "within(ROOM_HERE)",
    "a Heap": "Heap {}",
    "a SharedHeap": "SharedHeap {}",
    "an Arena": "Arena {}",
    "a SharedArena": "SharedArena.new()",
}
TYPES = {
    "u8": ("u8", "(({k}) % 200) as u8", "({v} as usize)"),
    "u16": ("u16", "(({k}) % 200) as u16", "({v} as usize)"),
    "three": ("Three", "Three {{ a: (({k}) % 200) as u8, b: 1, c: 1 }}", "({v}.a as usize)"),
    "u32": ("u32", "(({k}) % 200) as u32", "({v} as usize)"),
    "u64": ("u64", "(({k}) % 200) as u64", "({v} as usize)"),
    "texts": ("String", "\"{{({k}) % 200}}\".to_string()", "number({v})"),
}
WAYS = {
    "in one go": ("", "a.into_iter().collect()"),
    "with a name": ("let it = a.into_iter()", "it.collect()"),
    "mapped": ("", "a.into_iter().map(|v| v).collect()"),
    "mapped, a name": ("let it = a.into_iter().map(|v| v)", "it.collect()"),
    "filtered": ("let it = a.into_iter().filter(|v| VALUE < 999)", "it.collect()"),
    "all but none": ("let it = a.into_iter()", "it.take(COUNT).collect()"),
    "in a function": ("", "through(move a)"),
    "copied": ("", "a.to_vec()"),
    "cloned": ("", "a.clone()"),
    "moved": ("", "move a"),
    "in a far function": ("", "far_through(move a)"),
    "one or the other": ("", "one_or_other(move a, COUNT)"),
    "an iterator handed on": ("let it = a.into_iter()", "gathered(it)"),
    "an iterator made there": ("", "gathered(a.into_iter())"),
    "from a field": ("let kept = Kept { a: move a, n: 1 }", "kept.a.into_iter().collect()"),
    "by a method": ("let kept = Kept { a: move a, n: 1 }", "kept.out()"),
    "from an option": ("var kept = Some(move a)", "{ let Some(o) = kept.take() else { panic(\"none\") }; o.into_iter().collect() }"),
    "matched": ("let kept = Some(move a)", "match move kept { Some(o) => o.into_iter().collect(), None => [] }"),
    "from a list": ("var kept: Vec<Vec<TYPE>> = [move a]", "{ let o = kept.pop() else { panic(\"none\") }; o.into_iter().collect() }"),
    "filled elsewhere": ("var o: Vec<TYPE> = []\n    { o = move a }", "o.into_iter().collect()"),
    "in a turn": ("var kept: Vec<Vec<TYPE>> = [move a]", "{ var y: Vec<TYPE> = []; while kept.pop() is Some(o) { y = o.into_iter().collect() }; move y }"),
    "in a closure": ("", "{ let f = move || a.into_iter().collect(); f() }"),
    "by a closure": ("", "{ let f = |move o: Vec<TYPE>| o.into_iter().collect(); f(move a) }"),
    "by a closure above": ("let f = |move o: Vec<TYPE>| -> Vec<TYPE> { o.into_iter().collect() }", "f(move a)"),
    "of two": ("var o: Vec<TYPE> = Vec.with_capacity(COUNT)\n    for k in 0..COUNT { o.push(MADE(k)) }", "{ let s = if o.len > 1000000 { move o } else { move a }; s.into_iter().collect() }"),
    "a thread between": ("let it = a.into_iter()\n    threads(|mut t| { for i in 0..2usize { t.start(|| { for e in 0..9usize { var z: Vec<TYPE> = Vec.with_capacity(COUNT); for k in 0..COUNT { z.push(MADE(k + e)) } } }) } })", "it.collect()"),
    "in a box": ("let kept = Box.new(move a)", "kept.iter().map(|v| ITEM).collect()"),
    "swapped": ("var o: Vec<TYPE> = []\n    swap(mut o, mut a)", "o.into_iter().collect()"),
    "one by one": ("", "{ var o: Vec<TYPE> = []; for v in a.into_iter() { o.push(move v) }; move o }"),
    "summed": ("", "{ var n = 0usize; for v in a.into_iter() { n += VALUE }; wrong += (n > 200 * COUNT) as usize; FRESH }"),
    "left in the middle": ("", "{ for (k, v) in a.into_iter().enumerate() { if k * 2 >= COUNT { break }; wrong += (VALUE != k % 200) as usize }; FRESH }"),
    "beside lists as long": ("", "{ var n = 0usize; for v in a.into_iter() { if n % 97 == 0 { let y = { FRESH }; wrong += (y.len != COUNT) as usize }; wrong += (VALUE != n % 200) as usize; n += 1 }; FRESH }"),
    "to numbers and back": ("", "{ let n: Vec<usize> = a.into_iter().map(|v| VALUE).collect(); let y = { FRESH }; wrong += (y.len != n.len) as usize; n.into_iter().map(|k| MADE(k)).collect() }"),
    "to pairs and back": ("", "{ let n: Vec<(TYPE, usize)> = a.into_iter().map(|v| (move v, 7usize)).collect(); let y = { FRESH }; wrong += (y.len != n.len) as usize; n.into_iter().map(|move p| p.0).collect() }"),
    "one of them returns": ("", "{ let n = first_of(move a); wrong += (n != 1) as usize; FRESH }"),
    "some by hand": ("var it = a.into_iter()", "{ var n = 0usize; if it.next() is Some(v) { n = VALUE + 1 }; for v in it { wrong += (VALUE != n % 200) as usize; n += 1 }; FRESH }"),
    "zipped": ("", "{ let y = { FRESH }; a.into_iter().zip(y.into_iter()).map(|move p| p.0).collect() }"),
}
FRESH = "var o: Vec<TYPE> = Vec.with_capacity(COUNT); for k in 0..COUNT { o.push(MADE(k)) }; move o"
USES = {
    "only read": "",
    "one more": "x.push(MADE(0))",
    "many more": "for k in 0..COUNT * 2 + 9 { x.push(MADE(k)) }",
    "small ones": "x.push(MADE(0))\n        for _ in 0..12usize { var y: Vec<u8> = Vec.with_capacity(3); for _ in 0..3usize { y.push(9) }; wrong += (y.len != 3) as usize }",
    "a like one": "x.push(MADE(0))\n        for e in 0..9usize { let n = COUNT + COUNT * e / 64; var y: Vec<TYPE> = Vec.with_capacity(n); for k in 0..n { y.push(MADE(k + 7)) }; for (k, v) in y.iter().enumerate() { wrong += (VALUE != (k + 7) % 200) as usize } }",
    "in turns": "for t in 0..3usize { var y: Vec<TYPE> = x.iter().map(|v| ITEM).collect(); y.push(MADE(t)); wrong += (y.len != x.len + 1) as usize }",
}
SIZES = (1, 3, 5, 17, 100, 701, 5000, 9000)


def cases():
    return (c for c in itertools.product(ALLOCS, [*ALLOCS, "the same"], TYPES, WAYS, USES, SIZES) if c[2] != "texts" or c[5] < 1000)


def body(i, case):
    outer, inner, kind, way, use, size = case
    ty, made, value = TYPES[kind]
    before, take = WAYS[way]

    def said(text):
        text = text.replace("FRESH", FRESH)
        text = re.sub(r"MADE\(((?:[^()]|\([^()]*\))*)\)", lambda m: made.format(k=m[1]), text)
        return text.replace("ITEM", "v.to_string()" if kind == "texts" else "v").replace("VALUE", value.format(v="v")).replace("TYPE", ty).replace("COUNT", f"{size}usize")

    more = said(USES[use])
    provided = f"provide Alloc = {ALLOCS[inner].replace('ROOM_HERE', 'second')}" if inner in ALLOCS else ""
    same = "wrong += (slice_ptr(x[..]).address() == was) as usize" if inner in ALLOCS and way not in ("moved", "by a closure above") else "_ = was"
    return f"""
fn c{i}(second: ptr<u8>) -> usize
    needs {"shared " if "thread" in way else ""}Alloc
{{
    var a: Vec<{ty}> = Vec.with_capacity({size})
    var b: Vec<{ty}> = Vec.with_capacity({size})
    for k in 0..{size}usize {{ a.push({made.format(k="k")}) }}
    for k in 0..{size}usize {{ b.push({made.format(k="k + 3")}) }}
    let was = slice_ptr(a[..]).address()
    {said(before)}
    var wrong = 0usize
    {{
        {provided}
        var x: Vec<{ty}> = {said(take)}
        {more}
        wrong += (x.len < {size}) as usize
        {same}
        for (k, v) in x.iter().enumerate() {{ if k < {size} {{ wrong += ({value.format(v="v")} != k % 200) as usize }} }}
    }}
    for (k, v) in b.iter().enumerate() {{ wrong += ({value.format(v="v")} != (k + 3) % 200) as usize }}
    wrong
}}

fn m{i}() -> usize {{
    provide Alloc = Heap {{}}
    let (first, second) = (Alloc.alloc(ROOM, 16), Alloc.alloc(ROOM, 16))
    var wrong = 0usize
    {{
        provide Alloc = {ALLOCS[outer].replace('ROOM_HERE', 'first')}
        wrong = c{i}(second) + c{i}(second)
    }}
    Alloc.free(first, ROOM, 16)
    Alloc.free(second, ROOM, 16)
    wrong
}}
test "m{i}" {{ expect m{i}() == 0 }}
"""


def dream(*args):
    env = {**os.environ, "DREAM_VERIFY": "1", "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "text"}
    try:
        done = subprocess.run([DREAM, *args], capture_output=True, text=True, errors="replace", env=env, timeout=300)
    except subprocess.TimeoutExpired:
        return 124, "never ended"
    return done.returncode, done.stdout + done.stderr


def write(name, chosen):
    text, above = PRELUDE, []
    for i, case in enumerate(chosen):
        above.append(text.count("\n") + 1)
        text += body(i, case)
    text += "\nfn main()\n    needs Out\n{\n" + "".join(f'    Out.println("m{i} {{m{i}()}}")\n' for i in range(len(chosen))) + "}\n"
    path = KEEP / name / "main.dream"
    path.parent.mkdir(exist_ok=True)
    path.write_text(text)
    return path, above


def look_at(name, chosen):
    path, above = write(name, chosen)
    code, said = dream("check", "--accept-assume", str(path))
    found = []
    if code != 0:
        lines = [int(x) for x in re.findall(r"(?m)^(?:error\[E\d+\].*\n)\s*--> \S+?:(\d+):", said)]
        wrong = {max((i for i, a in enumerate(above) if a <= line), default=-1) for line in lines}
        if not wrong or -1 in wrong:
            return [("BROKEN", chosen[0], f"{path} {said[:900]}")]
        found = [("REFUSED", chosen[i], said) for i in sorted(wrong)]
        chosen = [c for i, c in enumerate(chosen) if i not in wrong]
        return found + (look_at(name, chosen) if chosen else [])
    bad, kept = {}, set()
    runs_threads = any("thread" in case[3] for case in chosen)
    for mode in MODES:
        if runs_threads and "--interp" in mode:
            continue
        command, engine = mode.split()
        code, said = dream(command, engine, "--accept-assume", str(path))
        if command == "run":
            done = dict(re.findall(r"(?m)^m(\d+) (\d+)$", said))
            is_whole = code == 0 and len(done) == len(chosen)
            wrong = [int(i) for i, n in done.items() if n != "0"]
        else:
            is_whole = re.search(r"\d+ passed", said) and "signal" not in said and code in (0, 1)
            before, behind = r"(?sm)(?P<said>.*?)^FAILED m(?P<n>\d+)$", r"(?sm)^FAILED m(?P<n>\d+)$(?P<said>.*?)(?=^FAILED m|^\d+ passed|\Z)"
            failed = {int(m["n"]): m["said"] for m in re.finditer(before if engine == "--interp" else behind, said)}
            told = [l for l in said.splitlines() if not re.match(r"FAILED m\d+$|\d+ passed, \d+ failed$|\s*$", l)]
            only_kept = engine == "--interp" and told and all(re.search(r": \d+ blocks? made here and never given back, \d+ bytes$", l) for l in told)
            kept.update(i for i, part in failed.items() if only_kept or "never given back" in part and "expect" not in part)
            wrong = [i for i in failed if i not in kept]
            is_whole = is_whole and (code == 0) == (not failed)
        if not is_whole and len(chosen) > 1:
            half = len(chosen) // 2
            return found + look_at(name + "a", chosen[:half]) + look_at(name + "b", chosen[half:])
        if not is_whole:
            wrong = [0]
        for i in wrong:
            bad.setdefault(i, []).append(f"{mode}: {said[-300:] if not is_whole or command == 'run' else failed[i][-700:]}")
    found += [("WRONG", c, f"{path} {bad[i]}") if i in bad else ("KEPT" if i in kept else "RIGHT", c, "") for i, c in enumerate(chosen)]
    if not bad:
        shutil.rmtree(path.parent)
    return found


def main():
    every = list(cases())
    random.Random(SEED).shuffle(every)
    only = os.environ.get("CASES_WITH") or ""
    every = [c for c in every if all(x in " | ".join(map(str, c)) for x in only.split(";"))]
    chosen = [c for i, c in enumerate(every[:COUNT] if COUNT else every) if i % OF == PART]
    KEEP.mkdir(parents=True, exist_ok=True)
    apart = [[c for c in chosen if ("thread" in c[3]) == is_apart] for is_apart in (False, True)]
    groups = [part[i:i + AT_ONCE] for part in apart for i in range(0, len(part), AT_ONCE)]
    count, about, texts = collections.Counter(), collections.Counter(), {}
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for w in [pool.submit(look_at, f"{PART}_{i}", g) for i, g in enumerate(groups)]:
            for kind, case, said in w.result():
                count[kind] += 1
                if kind in ("WRONG", "BROKEN"):
                    print(kind, " | ".join(map(str, case)), said if count[kind] < 20 else "", flush=True)
                about[case[3], "the same" if case[1] == "the same" else "another", kind] += 1
                texts.setdefault((case[3], case[1] == "the same"), said)
    print(len(every), "programs,", len(chosen), "looked at:", dict(count))
    if os.environ.get("SHOW"):
        for (way, of, kind), n in sorted(about.items()):
            print(f"{way:24} {of:9} {kind:8} {n}")
        for key, said in texts.items():
            print(key, said[:600])
    sys.exit(bool(count["WRONG"] or count["BROKEN"] or not count["RIGHT"]))


if __name__ == "__main__":
    main()
