import collections
import concurrent.futures as cf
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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-arrays-lent-as-lists-"))
TAKES = ("Vec<u8>", "[u8]", "[u8; 3]")
GIVES = {
    "the first": ("p[..]", "p"),
    "the second": ("q[..]", "q"),
    "one of both": ("if p.len > 2 && p[0] == 1 { p[..] } else { q[..] }", "pq"),
    "a part of the first": ("p[1..]", "p"),
    "the first by another": ("whole(p[..])", "p"),
    "the first by a name": ("{ let x = p[..]; x }", "p"),
    "neither": ("NOTHING[..]", ""),
}
MADE = {
    "an array": ("let {0} = [{1}u8, 2, 3]", "{0}"),
    "a list": ("let {0}: Vec<u8> = [{1}u8, 2, 3]", "{0}"),
    "a field": ("let {0} = Held {{ all: [{1}u8, 2, 3] }}", "{0}.all"),
    "an item": ("let {0} = [[{1}u8, 2, 3], [7u8, 8, 9]]", "{0}[0]"),
}
KEPT = {
    "a name": ("var r: [u8] = NOTHING[..]", "r = CALL", "r"),
    "a struct": ("var s = Shown { of: NOTHING[..] }", "s = Shown { of: CALL }", "s.of"),
    "an option": ("var k: Option<[u8]> = None", "k = Some(CALL)", "(if k is Some(x) { x } else { NOTHING[..] })"),
}


def every():
    places = [(a, b) for a in MADE for b in MADE]
    return [c for c in itertools.product(TAKES, TAKES, GIVES, places, ("pq", "p", "q"), KEPT) if all(t != "[u8; 3]" or m != "a list" for t, m in zip(c[:2], c[3]))]


def program(case):
    p, q, gives, (a, b), outside, kept = case
    body, _ = GIVES[gives]
    makes = {"p": MADE[a][0].format("a", 1), "q": MADE[b][0].format("b", 4)}
    call = f"given({MADE[a][1].format('a')}, {MADE[b][1].format('b')})"
    first, keep, read = (x.replace("CALL", call) for x in KEPT[kept])
    around = "\n    ".join(v for k, v in makes.items() if k in outside)
    below = "\n        ".join(v for k, v in makes.items() if k not in outside)
    return f"""const NOTHING: [u8; 3] = [0, 0, 0]
struct Held {{ all: [u8; 3] }}
struct Shown {{ of: [u8] }}
@noinline
fn whole(x: [u8]) -> [u8] {{ x }}
@noinline
fn given(p: {p}, q: {q}) -> [u8] {{ {body} }}
@noinline
fn over(n: u8) -> u8 {{ let x = [n, n, n, n, n, n, n, n]; x[n as usize % 8] }}

fn main() needs Out, Alloc {{
    {around}
    {first}
    {{
        {below}
        {keep}
    }}
    let o = over(9)
    Out.println("|{{{read}:?}}|{{o}}|")
}}
"""


def expected(case):
    gives, outside = case[2], case[4]
    shown = GIVES[gives][1]
    ours = {"the first": [1, 2, 3], "the second": [4, 2, 3], "one of both": [1, 2, 3], "a part of the first": [2, 3], "the first by another": [1, 2, 3], "the first by a name": [1, 2, 3], "neither": [0, 0, 0]}[gives]
    return str(ours) if all(x in outside for x in shown) else None


def one(job):
    i, case = job
    path = KEEP / f"{i}" / "main.dream"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(program(case))
    want = expected(case)
    for mode in ("--debug", "--release", "--interp"):
        got = subprocess.run([DREAM, "run", mode, "--no-cache", str(path)], capture_output=True, stdin=subprocess.DEVNULL, env={**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short"})
        said = (got.stdout + got.stderr).decode(errors="replace")
        codes = re.findall(r"\.dream:\d+:\d+: error (E\d+): (.*)", said)
        if codes:
            if any(not c[0].startswith("E05") for c in codes):
                return i, case, "no program", " ".join(codes[0])
            return i, case, "refused as it should be" if want is None else "REFUSED", " ".join(codes[0])
        if want is None:
            return i, case, "ACCEPTED", said[-120:]
        if got.returncode or f"|{want}|9|" not in said:
            return i, case, "WRONG", mode + " " + said[-160:]
    return i, case, "right", ""


def main():
    all_ = list(enumerate(every()))
    if len(sys.argv) > 2 and sys.argv[1] == "show":
        print(program(dict(all_)[int(sys.argv[2])]))
        return
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    with cf.ThreadPoolExecutor(int(os.environ.get("JOBS") or 6)) as pool:
        found = list(pool.map(one, all_[part::of]))
    print(dict(collections.Counter(x[2] for x in found)))
    for kind in ("ACCEPTED", "WRONG", "no program", "REFUSED"):
        for (p, q, gives), n in collections.Counter(c[:3] for _, c, got, _ in found if got == kind).most_common(int(os.environ.get("SHOW") or 12)):
            first = next(x for x in found if x[2] == kind and x[1][:3] == (p, q, gives))
            print("  ", kind, n, p, q, gives, "|", first[0], first[1][3:], first[3][:160])
    sys.exit(any(x[2] in ("ACCEPTED", "WRONG", "no program", "REFUSED") for x in found))


if __name__ == "__main__":
    main()
