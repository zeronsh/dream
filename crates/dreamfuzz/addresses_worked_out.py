import concurrent.futures as cf
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-addresses-worked-out-"))
HEAD = """@trusted

use std.intrinsics.{addr_of, addr_of_mut, int_to_ptr, loose_cast, ptr_to_int, slice_ptr, type_table}

const LIST: [u32; 6] = [11, 22, 33, 44, 55, 66]
const WORDS: [u64; 3] = [7, 8, 9]
const TEXT: str = "a text that is known"

struct Pair { first: usize, second: usize }
struct Mixed { small: u8, at: ptr<u8>, number: usize }
enum Found {
    At(usize)
    Text(str)
    Nothing
}

@noinline
fn put(p: ptr<usize>, n: usize) { p.store(n) }
fn both(n: usize) -> Pair { Pair { first: n, second: n / 2 } }
fn folded(n: usize, times: usize) -> usize {
    var all = 0usize
    for i in 0..times { all = all *% 31 +% (n >> (i * 8) & 0xff) }
    all
}
fn found(n: usize) -> Found { if n % 4 == 0 { At(n) } else if n % 4 == 1 { Text("one") } else { Nothing } }
"""
PLACES = [
    'slice_ptr("a text".bytes())',
    'slice_ptr("another text".bytes()).add(3)',
    "slice_ptr(TEXT.bytes()).add(1)",
    "slice_ptr(LIST).cast<u8>()",
    "slice_ptr(LIST).add(2).cast<u8>()",
    "slice_ptr(WORDS).cast<u8>()",
    "type_table<Pair>()",
]
NUMBERS = ["P.address()", "ptr_to_int(P)", "P.cast<i8>().address()", "int_to_ptr<i8>(P.address()).address()", "P.add(4).address() -% 4", "(P.address() +% 64) -% 64"]
FORMS = {
    "the number": "N as u64",
    "even": "(N % 2 == 0) as u64",
    "of a page": "N as u64 % 4096",
    "shifted": "N as u64 >> 3",
    "mixed": "N as u64 ^ 0x5555",
    "rounded": "(N & ~15usize) as u64",
    "a byte": "(N as u8) as u64",
    "half": "(N as u32) as u64",
    "times": "N as u64 *% 0x9e3779b97f4a7c15",
    "a real number": "(N as f64).to_bits()",
    "compared with a number": "(N > 0x1_0000_0000) as u64",
    "compared with another": "(N < Q.address()) as u64",
    "the same as another": "(N == Q.address()) as u64",
    "how far to another": "N as u64 -% Q.address() as u64",
    "how far to itself": "(N +% 24) as u64 -% P.address() as u64",
    "none": "(N == 0) as u64 +% (P == int_to_ptr<u8>(0)) as u64",
    "of a struct": "{ let k = both(N); (k.first +% k.second) as u64 }",
    "of a mixed struct": "{ let k = Mixed { small: 3, at: P, number: N }; k.number as u64 +% k.small as u64 +% k.at.address() as u64 }",
    "of a list": "{ var all = [0usize;4]; all[K] = N; all[1] = N / 3; (all[0] +% all[1] +% all[2]) as u64 }",
    "through memory": "{ var word = 0usize; put(addr_of_mut(mut word), N); word as u64 }",
    "a pointer read as a number": "{ let p = P; loose_cast<ptr<u8>, u64>(addr_of(p)).load() }",
    "a part of a stored pointer": "{ let p = P; loose_cast<ptr<u8>, u8>(addr_of(p)).add(1).load() as u64 }",
    "half of a stored pointer": "{ let p = P; loose_cast<ptr<u8>, u32>(addr_of(p)).load() as u64 }",
    "a part of a stored number": "{ let n = N; loose_cast<usize, u16>(addr_of(n)).load() as u64 }",
    "a torn number": "{ var n = N; loose_cast<usize, u8>(addr_of_mut(mut n)).store(7); n as u64 }",
    "in a loop": "folded(N, 8) as u64",
    "steps to a border": "{ var n = N; var steps = 0u64; while n % 64 != 0 { n += 1; steps += 1 }; steps }",
    "one of many": "match N % 4 { 0 => 10u64, 1 => 21, 2 => 32, _ => 43 }",
    "in an enum": "match found(N) { At(n) => n as u64, Text(t) => t.len as u64, Nothing => 77 }",
    "bits": "N.count_ones() as u64 +% N.trailing_zeros() as u64 *% 100",
    "divided": "(N / 7) as u64 +% (N % 7) as u64",
    "the larger": "(if N > Q.address() { N } else { Q.address() }) as u64",
    "what lies there": "P.load() as u64 +% int_to_ptr<u8>(N).load() as u64",
}
KINDS = {"u64": "{}", "u32": "({}) as u32", "u8": "({}) as u8", "bool": "({}) % 3 == 1", "Pair": "{{ let x = {}; Pair {{ first: x as usize, second: (x >> 5) as usize }} }}", "f64": "(({}) >> 12) as f64"}
SHOWN = {"Pair": "{A}.first == {B}.first && {A}.second == {B}.second"}
MODES = [("--debug",), ("-O",), ("--small",), ("-O", "--fast")]


def body(form, place, number, other, k):
    n = re.sub(r"\bP\b", lambda _: place, number)
    text = re.sub(r"\bN\b", lambda _: f"({n})", FORMS[form])
    text = re.sub(r"\bP\b", lambda _: place, text)
    return re.sub(r"\bQ\b", lambda _: other, text).replace("K", k)


def program(seed):
    r = random.Random(seed)
    forms = list(FORMS)
    made, asked, names = [], [], []
    for i in range(len(forms)):
        form, kind = forms[(i + seed) % len(forms)], r.choice(list(KINDS))
        place, other, number = r.choice(PLACES), r.choice(PLACES), r.choice(NUMBERS)
        given = r.random() < 0.3
        text = lambda k: KINDS[kind].format(body(form, place, number, other, k)).replace("; ", "\n    ")
        params, arg = ("(k: usize)", "(2)") if given else ("()", "()")
        made.append(f"@noinline\nfn known{i}{params} -> {kind} {{\n    {text('k' if given else '2')}\n}}\n@noinline\nfn asked{i}(k: usize) -> {kind} {{\n    if k == 5 {{ return known{i}{arg} }}\n    {text('k')}\n}}")
        a, b = f"known{i}{arg}", f"asked{i}(two)"
        same = SHOWN.get(kind, "{A} == {B}").replace("{A}", a).replace("{B}", b)
        asked.append(f"    let same{i} = {same}\n    if !same{i} {{ Out.println(\"{form} as {kind}\") }}")
    return HEAD + "\n" + "\n".join(made) + "\n\nfn main(args: [str]) needs Out {\n    let two = if args.len > 50 { 3usize } else { 2 }\n" + "\n".join(asked) + "\n    Out.println(\"done\")\n}\n"


def one(seed):
    folder = KEEP / f"{seed}"
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "main.dream").write_text(program(seed))
    env = {**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short", "DREAM_VERIFY": "1"}
    wrong = []
    for mode in MODES:
        made = subprocess.run([DREAM, "build", "--accept-assume", *mode, "--no-cache", "main.dream", "-o", "made"], cwd=folder, capture_output=True, env=env)
        said = (made.stdout + made.stderr).decode(errors="replace")
        if made.returncode or "mistake" in said:
            wrong.append(f"{' '.join(mode)}: {' '.join(said.split())[:300]}")
            continue
        ran = subprocess.run([folder / "made"], capture_output=True, stdin=subprocess.DEVNULL, timeout=60)
        if ran.stdout != b"done\n" or ran.returncode:
            wrong.append(f"{' '.join(mode)}: {ran.returncode} {' '.join((ran.stdout + ran.stderr).decode(errors='replace').split(chr(10)))[:300]}")
    return seed, wrong


def main():
    if len(sys.argv) > 2 and sys.argv[1] == "show":
        print(program(int(sys.argv[2])))
        return
    first, count = int(os.environ.get("SEED") or 0), int(os.environ.get("COUNT") or 600)
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    seeds = range(first, first + count)[part::of]
    KEEP.mkdir(parents=True, exist_ok=True)
    with cf.ThreadPoolExecutor(int(os.environ.get("JOBS") or 4)) as pool:
        found = [x for x in pool.map(one, seeds) if x[1]]
    print(f"{len(seeds) - len(found)} of {len(seeds)} programs are right")
    for seed, wrong in found[: int(os.environ.get("SHOW") or 10)]:
        print("WRONG", seed, "; ".join(wrong))
    sys.exit(bool(found) or not seeds)


if __name__ == "__main__":
    main()
