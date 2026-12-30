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
os.environ.setdefault("DREAM_VERIFY", "1")
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-measures-with-an-if-"))
KEEP.mkdir(parents=True, exist_ok=True)
JOBS = int(os.environ.get("JOBS") or 6)

MEASURES = {
    "added": ("(word.len - i) * 2 + if parted { 0 } else { 1 }", "(word.len - i) * 2 + if parted { 1 } else { 0 }"),
    "around": ("if parted { (word.len - i) * 2 } else { (word.len - i) * 2 + 1 }", "if parted { (word.len - i) * 2 + 1 } else { (word.len - i) * 2 }"),
    "three": ("(word.len - i) * 3 + if parted { 1 } else { 2 }", "(word.len - i) * 3 + if parted { 2 } else { 1 }"),
    "scaled": ("(word.len - i + 1) * 5 - if parted { 3 } else { 0 }", "(word.len - i + 1) * 5 - if parted { 0 } else { 3 }"),
}
STEPS = {
    "given": ("i += first.len", "let first = read(word, i)"),
    "one": ("i += 1", ""),
    "kept": ("i = max(i + 1, next)", "let next = i + first_of(word, i)"),
}
INNER = {
    "none": "",
    "plain": "while i < word.len\n            decreases word.len - i\n        {\n            let more = read(word, i)\n            if more.code == 7 { break }\n            last = more.code\n            i += more.len\n        }",
    "break": "while i < word.len\n            decreases word.len - i\n        {\n            let more = read(word, i)\n            if last == 9 || more.code == 7 { break }\n            (before, last) = (last, more.code)\n            i += more.len\n        }",
    "for": "for k in i..word.len {\n            if word[k] == 7 { break }\n            last += 1\n            i = k + 1\n        }",
    "two": "while i < word.len\n            decreases word.len - i\n        {\n            if last == 9 || word[i] == 7 { break }\n            if word[i] == 3 { last = 9 } else { before = last }\n            i += 1\n        }",
}
HEAD = """struct Scalar { code: u32, len: usize }

struct Row { len: usize = 0, marks: u32 = 0 }

@inline
fn read(text: [u8], at: usize) -> Scalar
    requires at < text.len
    ensures 1 <= result.len && result.len <= text.len - at
{
    let a = text[at] as u32
    if a < 0x80 { return Scalar { code: a, len: 1 } }
    let rest = text.len - at
    if a < 0xe0 && a >= 0xc2 && rest >= 2 { return Scalar { code: a, len: 2 } }
    Scalar { code: 0xfffd, len: 1 }
}

fn first_of(text: [u8], at: usize) -> usize
    requires at < text.len
    ensures result <= text.len - at
{
    if text[at] == 1 { 0 } else { 1 }
}
"""


def ways(count, r):
    one = [
        "if n == {k} {{ row.marks += {k} }}",
        "if last == {k} {{ before = {k} }} else {{ row.marks = last }}",
        "if row.len < {k} {{ row.len += 1 }}",
        "row.len = if before == {k} {{ 0 }} else {{ {k} }}",
        "if n < {k} && last != {k} {{ last = {k} }}",
    ]
    return "\n        ".join(r.choice(one).format(k=k + 1) for k in range(count))


def program(case, seed, watched=False):
    measure, step, inner, before, behind, is_wrong = case
    right, wrong = MEASURES[measure]
    asked = MEASURES[measure][is_wrong]
    r = random.Random(seed)
    grows, reads = STEPS[step]
    lines = [ways(before, r), reads, "parted = !parted && n != 0 && word[i] == 7", f"if parted {{ last = 0x25cc }} else {{ {grows} }}", INNER[inner], ways(behind, r), "row.len = 0"]
    if watched:
        lines = [f"let was = {asked}"] + lines + [f"if {asked} >= was {{ stays += 1 }}"]
    body = "\n        ".join(l for l in lines if l)
    loop = f"""
fn words(mut row: Row, word: [u8], n: usize) -> usize {{
    var (i, turns, stays) = (0usize, 0usize, 0usize)
    var (before, last, parted) = (0u32, 0u32, false)
    while i < word.len
        decreases {right if watched else asked}
    {{
        {body}
        turns += 1
    }}
    if turns == 0 {{ 0 }} else {{ stays }}
}}

fn main()
    needs Out
{{
    var row = Row {{}}
    var stays = 0usize
    for n in 0..4 {{ stays += words(mut row, [1, 7, 3, 0xc3, 0xa4, 9, 7, 7, 200, 5, 1, 1], n) }}
    Out.println("{{stays > 0}}")
}}
"""
    return HEAD + loop


def told(path, *how):
    env = {**os.environ, "DREAM_DIAGNOSTICS": "short", "NO_COLOR": "1"}
    return subprocess.run([DREAM, *how, "--no-cache", str(path)], capture_output=True, encoding="utf-8", errors="replace", timeout=100, env=env)


def look_at(job):
    at, case = job
    path = KEEP / f"measure_{at}.dream"
    path.write_text(program(case, at), encoding="utf-8")
    said = told(path, "check")
    errors = re.findall(r"error (E\d+): (.*)", said.stdout + said.stderr)
    if [e for e in errors if e[0] != "E0705"]:
        return "BROKEN", case, path, errors[0]
    seen = KEEP / f"watched_{at}.dream"
    seen.write_text(program(case, at, True), encoding="utf-8")
    ran = told(seen, "run")
    if ran.returncode:
        return "NOT WATCHED", case, seen, (ran.stdout + ran.stderr)[:300]
    stays = ran.stdout == "true\n"
    proven = not said.returncode
    if proven and stays:
        return "PROVEN WRONGLY", case, path, ""
    if case[5]:
        verdict = "refused rightly" if stays else "wrong one that falls all the same"
    elif stays:
        return "RIGHT ONE STAYS", case, seen, ""
    elif not proven:
        return "NOT PROVEN", case, path, ""
    else:
        verdict = "proven"
    path.unlink()
    seen.unlink()
    return verdict, case, None, ""


def main():
    many = (0, 1, 2, 3, 4, 6, 8, 12)
    cases = list(itertools.product(MEASURES, STEPS, INNER, many, many, (False, False, True)))
    random.Random(7).shuffle(cases)
    part, parts = map(int, (os.environ.get("PART") or "0/1").split("/"))
    counts, by = collections.Counter(), collections.defaultdict(collections.Counter)
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for verdict, case, path, why in pool.map(look_at, list(enumerate(cases))[part::parts]):
            counts[verdict] += 1
            if not case[5]:
                for i, what in enumerate(("measure", "step", "inner", "before", "behind")):
                    by[what, case[i]][verdict] += 1
            if verdict.isupper() and not os.environ.get("SHOW"):
                print(verdict, case, path, why)
    if os.environ.get("SHOW"):
        for what, n in sorted(by.items(), key=str):
            print(*what, dict(n))
    print(f"{sum(counts.values())} programs: {dict(counts)}")
    sys.exit(any(v.isupper() for v in counts))


main()
