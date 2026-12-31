import collections
import concurrent.futures as cf
import os
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-addresses-as-numbers-"))
HEAD = """@trusted

use std.c.{Foreign, Function, Outside}
use std.intrinsics.{addr_of, addr_of_mut, fn_addr, foreign_entry, foreign_pointer, int_to_ptr, loose_cast, on_arm, on_riscv, ptr_to_int, slice_ptr, switch_stack, thread_ptr}

foreign "c" {
    fn abs(x: i32) -> i32
}

foreign fn doubled(x: i64) -> i64 {
    x * 2
}

struct Side { away: usize, into: usize }

foreign fn landing(mut side: Side) {
    side.into += 1
    var left = 0usize
    switch_stack(addr_of_mut(mut left), side.away, 0)
}

struct Pair { first: u64, second: u64 }
struct Kept { at: usize }

@noinline
fn put(p: ptr<u64>, n: u64) { p.store(n) }
fn given(a: usize) -> usize { a }
@noinline
fn asked(a: usize) -> usize { a }
fn through(a: usize) -> usize {
    var word = 0u64
    put(addr_of_mut(mut word), a as u64)
    word as usize
}
fn at_once(a: usize) -> usize {
    var word = 0u64
    addr_of_mut(mut word).store(a as u64)
    word as usize
}
fn listed(a: usize, seed: usize) -> usize {
    var words = [0usize; 4]
    words[seed + 2] = a
    words[2]
}
fn looped(a: usize, seed: usize) -> usize {
    var n = 0usize
    for i in 0..3usize { if i == seed { n = a } }
    n
}
fn turned<T>(p: ptr<T>) -> ptr<u8> { p.cast<u8>() }
"""
SOURCES = {
    "a function for C": ("", "foreign_entry(doubled)", "code"),
    "a function for C as a value": ("let kept: foreign fn(i64) -> i64 = doubled", "int_to_ptr<u8>(kept.address())", "code"),
    "a function of C as a value": ("let kept: foreign fn(i32) -> i32 = abs", "int_to_ptr<u8>(kept.address())", "code of C"),
    "a function of ours": ("", "int_to_ptr<u8>(fn_addr(asked))", "place"),
    "a variable": ("var x = 5u64", "addr_of_mut(mut x)", "place"),
    "a variable that is only read": ("let x = 5u64 + seed as u64", "addr_of(x)", "place"),
    "a field": ("var pair = Pair { first: 1, second: 5 }; let of = addr_of_mut(mut pair)", "addr_of(of.place().second)", "place"),
    "an item of a list": ("let list = [5u32, 6, 7]", "slice_ptr(list)", "place"),
    "an item further on": ("let list = [5u32, 6, 7]", "slice_ptr(list).add(seed + 1)", "place"),
    "the thread": ("", "thread_ptr()", "place"),
    "a text": ("let text = \"a text\"", "slice_ptr(text.bytes())", "place"),
    "seen as another": ("let list = [5u32, 6, 7]", "loose_cast<u32, u8>(slice_ptr(list))", "place"),
}
NUMBERS = {
    "address()": "AT.address()",
    "ptr_to_int": "ptr_to_int(AT)",
    "of a cast": "AT.cast<u16>().address()",
    "by a generic function": "ptr_to_int(turned(AT))",
    "there and back": "int_to_ptr<u8>(AT.address()).address()",
}
WAYS = {
    "as it is": "N",
    "as u64": "(N as u64) as usize",
    "as i64": "(N as i64) as usize",
    "more and less": "(N +% 4096) -% 4096",
    "folded with others": "((N -% 16384) & ~15usize) +% 16384 +% (N & 15)",
    "in two halves": "(N >> 32 << 32) | (N & 0xffffffff)",
    "a number between": "N ^ 77 ^ 77",
    "handed on": "given(N)",
    "handed on out of line": "asked(N)",
    "in a struct": "{ let k = Kept { at: N }; k.at }",
    "through memory": "through(N)",
    "through memory at once": "at_once(N)",
    "through a list": "listed(N, seed)",
    "in one of two ways": "if seed == 0 { N } else { 0 }",
    "in a loop": "looped(N, seed)",
}
USES = {
    "compared": "Out.println(\"|{number == asked(AT.address())}|\")",
    "compared as pointers": "Out.println(\"|{int_to_ptr<u8>(number) == AT.cast<u8>()}|\")",
    "taken away": "Out.println(\"|{number -% AT.address() == 0}|\")",
    "read": "Out.println(\"|{int_to_ptr<u8>(number).load() == AT.cast<u8>().load()}|\")",
    "called": "let f: Function<(i64,), i64> = Function.at(int_to_ptr<u8>(number)); provide Foreign = Outside {}; Out.println(\"|{f.call((21i64,)) == 42}|\")",
    "called by its address": "Out.println(\"|{foreign_pointer<(i64,), i64>(int_to_ptr<u8>(number), (21i64,)) == 42}|\")",
    "called where it is taken": "Out.println(\"|{foreign_pointer<(i64,), i64>(AT, (21i64,)) == 42 && number != 0}|\")",
    "called in C": "let f: Function<(i32,), i32> = Function.at(int_to_ptr<u8>(number)); provide Foreign = Outside {}; Out.println(\"|{f.call((-42i32,)) == 42}|\")",
}
STACK = """var side = Side { away: 0, into: 0 }
    let own = addr_of_mut(mut side)
    let frame = (own.address() -% 65536) & ~15usize
    let slot: ptr<u64> = int_to_ptr(frame + if on_arm() || on_riscv() { 8 } else { 0 })
    let number = WAY
    slot.store(number as u64)
    switch_stack(addr_of_mut(mut side.away), frame, own.address())
    Out.println("|{own.peek().into == 1}|")"""
MODES = ("--debug", "-O", "--small")


def program(case):
    source, number, way, use = case
    if use == "a stack begins there":
        at, before = "foreign_entry(landing)", ""
        body = STACK.replace("WAY", WAYS[way].replace("N", NUMBERS[number].replace("AT", at)))
    else:
        before, at, _ = SOURCES[source]
        taken = NUMBERS[number].replace("u16", "i8") if source == "a text" else NUMBERS[number]
        n = re.sub(r"\bN\b", lambda _: taken, WAYS[way])
        body = f"let number = {n}; {USES[use]}".replace("AT", at).replace("; ", "\n    ")
    return f"{HEAD}\n@noinline\nfn run(seed: usize) needs Out {{\n    {before.replace('; ', chr(10) + '    ')}\n    {body}\n}}\n\nfn main(args: [str]) needs Out {{\n    run(args.len - args.len)\n}}\n"


def every():
    fits = lambda source, use: {"called": SOURCES[source][2] == "code", "called by its address": SOURCES[source][2] == "code", "called where it is taken": SOURCES[source][2] == "code", "called in C": SOURCES[source][2] == "code of C", "read": SOURCES[source][2] == "place"}.get(use, True)
    all_ = [(s, n, w, u) for s in SOURCES for n in NUMBERS for w in WAYS for u in USES if fits(s, u)]
    return all_ + [("a function for C", n, w, "a stack begins there") for n in NUMBERS for w in WAYS]


def one(job):
    i, case = job
    folder = KEEP / f"{i}"
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "main.dream").write_text(program(case))
    env = {**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short", "DREAM_VERIFY": "1"}
    seen = []
    for mode in MODES:
        made = subprocess.run([DREAM, "build", "--accept-assume", mode, "--no-cache", "main.dream", "-o", "made"], cwd=folder, capture_output=True, env=env)
        said = (made.stdout + made.stderr).decode(errors="replace")
        if re.search(r"\.dream:\d+:\d+: error E", said):
            return i, case, "no program", " ".join(said.split())[:200]
        if made.returncode or "mistake" in said or "internal" in said:
            seen.append(f"{mode} {" ".join(said.split())[:160]}")
            continue
        ran = subprocess.run([folder / "made"], capture_output=True, stdin=subprocess.DEVNULL, timeout=60)
        if ran.stdout != b"|true|\n" or ran.returncode:
            seen.append(f"{mode} {ran.returncode} {(ran.stdout + ran.stderr).decode(errors='replace').strip()[-120:]}")
    return i, case, "WRONG" if seen else "right", "; ".join(seen)


def main():
    all_ = list(enumerate(every()))
    if len(sys.argv) > 2 and sys.argv[1] == "show":
        print(program(dict(all_)[int(sys.argv[2])]))
        return
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    about = os.environ.get("ABOUT") or ""
    KEEP.mkdir(parents=True, exist_ok=True)
    with cf.ThreadPoolExecutor(int(os.environ.get("JOBS") or 6)) as pool:
        found = list(pool.map(one, [x for x in all_ if about in ", ".join(x[1])][part::of]))
    print(dict(collections.Counter(x[2] for x in found)))
    for kind in ("WRONG", "no program"):
        for (source, use), n in collections.Counter((c[0], c[3]) for _, c, got, _ in found if got == kind).most_common(int(os.environ.get("SHOW") or 20)):
            first = next(x for x in found if x[2] == kind and (x[1][0], x[1][3]) == (source, use))
            print("  ", kind, n, source, "|", use, "|", first[0], first[3])
    sys.exit(not found or any(x[2] != "right" for x in found))


if __name__ == "__main__":
    main()
