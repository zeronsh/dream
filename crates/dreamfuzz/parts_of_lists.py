import collections
import concurrent.futures
import os
import pathlib
import random
import shutil
import subprocess
import sys
import tempfile

os.environ.setdefault("DREAM_VERIFY", "1")

DREAM = os.environ.get("DREAM") or str(pathlib.Path(__file__).resolve().parents[2] / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or pathlib.Path(tempfile.gettempdir()) / "dreamfuzz-parts-of-lists")
FUNCTIONS = 30
CALLS = 6
LEFT_OUT = 5
WAYS = [["-O", "--cpu=native"], ["-O"], ["-O", "--cpu=native", "ANY"], ["--small"]]
COUNTS = ["usize", "usize", "u32", "u32", "i64", "i32", "u64", "u16"]
ITEMS = {
    "Row": (["i.x", "i.y", "i.w", "i.z"], "Row { x: k as i32 *% 37 % 50 - 20, y: k as i32 *% 11 % 9, w: k as i32 *% 71 % 64, z: k as i32 % 4 }"),
    "Pair": (["i.x", "i.y"], "Pair { x: k as i32 *% 37 % 50 - 20, y: k as i32 *% 11 % 5 }"),
    "Wide": (["(i.x as i32)", "i.y"], "Wide { x: k as i64 *% 37 % 50 - 20, y: k as i32 *% 11 % 9, z: 7 }"),
    "i32": (["i"], "k as i32 *% 37 % 50 - 20"),
    "u8": (["(i as i32)"], "(k *% 37 % 50) as u8"),
    "i64": (["(i as i32)"], "k as i64 *% 37 % 50 - 20"),
}
HEAD = """@trusted

use std.intrinsics.{int_to_ptr, size_of, slice_from_raw}
use std.sys

const ROOM: usize = 8192

struct Row { x: i32, y: i32, w: i32, z: i32 }
struct Pair { x: i32, y: i32 }
struct Wide { x: i64, y: i32, z: i32 }
struct Part<N> { first: N, count: N }

@inline
fn is_odd(x: i32) -> bool { x & 1 != 0 }

fn between_closed_pages() -> usize {
    let at = sys.map_private(ROOM + 8192) as usize
    sys.forbid(at, 4096)
    sys.forbid(at + 4096 + ROOM, 4096)
    at + 4096
}

fn list_at<T>(at: usize, length: usize, item: fn(usize) -> T) -> [T] {
    let all = int_to_ptr<T>(at)
    for k in 0..length { all.add(k).store(item(k)) }
    slice_from_raw(all, length)
}

"""


def whole(name, of):
    return name if of == "usize" else f"({name}) as usize"


def bound(r, of, names):
    a = r.choice(names)
    if r.random() < 0.45:
        return whole(a, of)
    b = r.choice(names)
    plus, minus = r.choice([("+", "-"), ("+%", "-%"), ("+|", "-|")])
    made = [f"{a} {plus} {b}", f"{a} {minus} {b}", f"{a} {plus} 1", f"{a} {minus} 1", f"{a} * 2 {plus} {b}", f"{a} {plus} {b} * 3", f"min({a}, {b})", f"max({a}, {b})"]
    if r.random() < 0.3:
        return f"{whole(a, of)} {plus} {whole(b, of)}"
    return whole(r.choice(made), of)


def part(r, of, names, depth=0):
    kind = r.randrange(9)
    a = bound(r, of, names)
    b = bound(r, of, names)
    if kind < 3:
        n = whole(r.choice(names), of)
        text = r.choice([f"[{a}..{b}]", f"[{a}..{a} + {n}]", f"[{a}..{b}]"])
    else:
        text = [f"[{a}..]", f"[..{b}]", f"[{a}..={b}]", f"[..={b}]", f"[rows.len - {whole(r.choice(names), of)}..]", f"[{a}..{b}]"][kind - 3]
    return text + (part(r, of, names, depth + 1) if depth < 2 and r.random() < 0.25 else "")


def body(r, fields, counted):
    read = lambda: r.choice(fields)
    limit = lambda: r.choice(["0", "3", "5", "40", "-7", "lo", "extra"])
    question = lambda: r.choice([f"{read()} == {limit()}", f"{read()} < {limit()}", f"{read()} > {read()}", f"is_odd({read()})", f"{read()} == 0 || {read()} > 30", f"{read()} != 0 && {read()} < 20"])
    value = lambda: r.choice([read(), read(), f"({read()} +| {read()})", f"({read()} *% 3)", f"({read()} ^ extra)", *([f"(k as i32)"] if counted else [])])
    step = lambda: r.choice([f"lo = min(lo, {value()})", f"hi = max(hi, {value()})", f"lo +%= {value()}", f"hi ^= {value()}", "count += 1", f"last = {value()}"])
    steps = [step() for _ in range(r.randint(1, 3))]
    for _ in range(r.choice([0, 1, 1, 1, 2])):
        inside = r.choice(["continue", "continue", "continue", step(), step(), f"{step()}\n}} else {{\n{step()}", "break"])
        steps.insert(r.choice([0, 0, r.randint(0, len(steps))]), f"if {question()} {{\n{inside}\n}}")
    return "\n".join(steps)


def function(r, k):
    item = r.choice(["Row", "Row", *ITEMS])
    fields, _ = ITEMS[item]
    of = r.choice(COUNTS)
    names = ["a", "b", "n"]
    if r.random() < 0.2:
        names = ["p.first", "p.count", "n"]
    way = r.randrange(20)
    cut = part(r, of, names)
    counted = False
    end = "}"
    if way < 6:
        head = f"for i in rows{cut} {{"
    elif way < 8:
        head = f"for i in rows{cut}.rev() {{"
    elif way == 8:
        head, counted = f"for (k, i) in rows{cut}.iter().enumerate() {{", True
    elif way == 9:
        head, fields = f"for (i, j) in rows{cut}.iter().zip(others{part(r, of, names) if r.random() < 0.6 else cut}.iter()) {{", [*fields, "j"]
    elif way == 10:
        size = r.choice([f"max({whole('n', of)}, 1)", "7"])
        head, end = f"for part in rows{cut}.{r.choice(['chunks', 'windows'])}({size}) {{\nfor i in part {{", "}\n}"
    elif way == 11:
        head = f"for i in rows{cut}.iter().skip({bound(r, of, names)}).take({bound(r, of, names)}) {{"
    elif way < 14:
        a, b = bound(r, of, names), bound(r, of, names)
        first, last, at = r.choice([("0", b, f"{a} + k"), ("0", b, f"{a} +% k"), (a, b, "k"), (a, b, "k - 1"), ("0", b, f"rows.len - 1 - k"), ("0", b, f"{b} - 1 - k"), (a, "rows.len", "k"), ("0", f"{b} - {a}", f"{a} + k")])
        head, counted = f"for k in {first}..{last} {{\nlet i = rows{r.choice(['', '', cut])}[{at}]", True
    elif way == 14:
        head, end = f"for t in 0usize..3 {{\nfor i in rows[t * {whole(r.choice(names), of)}..{r.choice([bound(r, of, names), f't * {whole(names[2], of)} + {whole(names[0], of)}'])}] {{", "}\n}"
    elif way < 18:
        head, fields = f"for (i, j) in rows{cut}.iter().zip(others{r.choice(['', part(r, of, names), part(r, of, names)])}.iter()) {{", [*fields, "j"]
    elif way == 18:
        more = [r.choice(["", part(r, of, names), part(r, of, names)]) for _ in range(2)]
        head, fields = f"for ((i, j), h) in rows{cut}.iter().zip(others{more[0]}.iter()).zip(others{more[1]}.iter()) {{", [*fields, "j", "h"]
    elif way == 19:
        a, b = bound(r, of, names), bound(r, of, names)
        head = f"for k in 0..{a} {{\nif k >= {b} {{ break }}\nlet i = rows[k]"
    else:
        other = r.choice(COUNTS)
        names = [f"({x} as {other})" for x in ("a", "b", "n")]
        head = f"for i in rows{part(r, other, names)} {{"
    text = f"""@noinline
fn f{k}(rows: [{item}], others: [i32], a: {of}, b: {of}, n: {of}, p: Part<{of}>, extra: i32) -> i64 {{
var (lo, hi, last, count) = ({r.choice(["i32.MAX", "0", "9"])}, {r.choice(["i32.MIN", "0"])}, 0i32, 0i64)
{head}
{body(r, fields, counted)}
{end}
count * 7 ^ (lo as i64) ^ (hi as i64 << 20) ^ (last as i64 << 40)
}}
"""
    top = {"usize": 2**64 - 1, "u64": 2**64 - 1, "u32": 2**32 - 1, "i64": 2**63 - 1, "i32": 2**31 - 1, "u16": 65535}[of]

    def number(length):
        x = r.choice([0, 0, 1, 2, r.randint(0, length), r.randint(0, length), r.randint(0, length), length, length - 1, r.randint(0, length // 2 + 1), r.randint(0, length // 2 + 1)])
        if r.random() < 0.06:
            x = r.choice([length + 1, top, top - 1, top // 2, top // 2 + 1])
        if of in ("i64", "i32") and r.random() < 0.05:
            x = -r.randint(1, 5)
        return x if x <= top else top

    calls = []
    for _ in range(CALLS):
        length = r.choice([1, 3, 9, 16, 33, 40, 70, 130])
        near_end = r.random() < 0.7
        a, b, n = (number(length) for _ in range(3))
        if r.random() < 0.7 and a > b:
            a, b = b, a
        place = f"ROOM - {length} * size_of<{item}>()" if near_end else "0"
        calls.append(f"""let rows = list_at<{item}>(first + {place}, {length}, |k| {ITEMS[item][1]})
let others = list_at<i32>(second + {f"ROOM - {length} * 4" if near_end else "0"}, {length}, |k| k as i32 *% 13 % 30)
Out.println("{{f{k}(rows, others, {a}, {b}, {n}, Part {{ first: {a}, count: {b} }}, {r.randint(-9, 60)})}}")
""")
    return text, calls


def program(seed):
    r = random.Random(seed)
    made = [function(r, k) for k in range(FUNCTIONS)]
    calls = [call for _, calls in made for call in calls]
    cases = "".join(f"@noinline\nfn call{n}(first: usize, second: usize)\n    needs Out\n{{\n{call}}}\n" for n, call in enumerate(calls))
    chosen = "".join(f"if from <= {n} && left_out[{n}] != b'1' {{\nOut.print(\"{n} \")\ncall{n}(first, second)\n}}\n" for n in range(len(calls)))
    return HEAD + "".join(text for text, _ in made) + cases + f"fn main(args: [str])\n    needs Alloc, Out\n{{\nlet from = args[1].to_usize().or(0)\nlet left_out = args[2].bytes\nlet (first, second) = (between_closed_pages(), between_closed_pages())\n{chosen}}}\n", len(calls)


def said_by(binary, left_out):
    said, start = {}, 0
    while "0" in left_out[start:]:
        ran = subprocess.run([binary, str(start), left_out], capture_output=True, text=True, errors="replace", timeout=60)
        lines = ran.stdout.splitlines()
        for line in lines:
            n, _, what = line.partition(" ")
            said[int(n)] = what
        if ran.returncode == 0:
            break
        last = int(lines[-1].split()[0]) if lines else start
        why = [line for line in ran.stderr.splitlines() if line.strip()]
        said[last] = f"ends with {ran.returncode}: {why[0].replace(f"{binary.parent}/", "") if why else ''}"
        start = last + 1
    return said


def judged(seed):
    folder = KEEP / f"parts_{seed}"
    folder.mkdir()
    file = folder / "main.dream"
    text, calls = program(seed)
    file.write_text(text)
    plain, right, left_out = None, 0, "0" * calls
    for way in [["--debug"], *WAYS]:
        binary = folder / "main.out"
        env = dict(os.environ, **({"DREAM_VEC_ANY": "1"} if "ANY" in way else {}))
        built = subprocess.run([DREAM, "build", "--no-cache", "--accept-assume", *[w for w in way if w != "ANY"], file, "-o", binary], capture_output=True, text=True, errors="replace", timeout=300, env=env)
        if built.returncode != 0:
            return seed, "refused" if plain is None else "differs", f"{way}: {built.stderr[:400]}", 0
        said = said_by(binary, left_out)
        binary.unlink()
        if plain is None:
            ends = [said[n].startswith("ends") for n in range(calls)]
            left_out = "".join("01"[ends[n] and n % LEFT_OUT != 0] for n in range(calls))
            right = calls - sum(ends)
            if any("ends with -11" in s for s in said.values()):
                return seed, "differs", "reads outside of its list with --debug", 0
            plain = {n: said[n] for n in range(calls) if left_out[n] == "0"}
        elif said != plain:
            wrong = [n for n in range(calls) if said.get(n) != plain.get(n)]
            return seed, "differs", f"{way}: " + ", ".join(f"f{n // CALLS} call{n}: {plain.get(n)} / {said.get(n)}" for n in wrong[:2]), 0
    shutil.rmtree(folder)
    return seed, "right", "", right / calls


def main():
    first, count = (int(a) for a in sys.argv[1:3])
    shutil.rmtree(KEEP, ignore_errors=True)
    KEEP.mkdir(parents=True)
    ends, told, share = collections.Counter(), [], []
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("DREAM_FUZZ_JOBS") or os.cpu_count())) as pool:
        for seed, end, why, right in pool.map(judged, range(first, first + count)):
            ends[end] += 1
            share.append(right)
            if end != "right":
                told.append(f"{KEEP}/parts_{seed}/main.dream {end}: {why}")
    print(dict(ends))
    print(f"{sum(share) / max(ends['right'], 1):.0%} of the calls came to an end")
    print("\n".join(told[:8]))
    sys.exit(bool(ends["differs"] or ends["refused"]))


main()
