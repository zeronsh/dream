import collections
import concurrent.futures
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-fields-far-apart-"))
JOBS = int(os.environ.get("JOBS") or 6)
PROGRAMS = int(os.environ.get("PROGRAMS") or 60)
MADE = 6
FIRST = [0, 100, 186, 189, 190, 250, 380, 4000]

PRELUDE = """use std.alloc.Heap
struct T { a: String, b: String }
fn eat(move t: String) -> usize { t.len }
fn both(mut a: String, mut b: String) -> usize { a.len + b.len }
fn look(a: str, b: String) -> usize { a.len + b.len }
fn change(mut a: App) -> usize { 1 }
"""


def program(seed, is_far):
    r = random.Random(seed)
    places = list(range(MADE))
    if is_far:
        first = r.choice(FIRST)
        places = [first + i for i in places] if r.random() < 0.6 else sorted(r.sample(range(first + 400), MADE))
    r = random.Random(seed + 1)
    many = max(places) + 3 if is_far else MADE
    fields, values = ["u32"] * many, ["0"] * many
    for i, p in enumerate(places):
        fields[p] = "T" if i % 3 == 2 else "String"
        values[p] = f'T {{ a: "a {{{i}}}".to_string(), b: "b {{{i}}}".to_string() }}' if i % 3 == 2 else f'"s {{{i}}}".to_string()'
    lines, views = [], []

    def place():
        i = r.randrange(MADE)
        return f"a.f{places[i]}" + (r.choice([".a", ".b"]) if i % 3 == 2 else "")

    for i in range(r.randrange(2, 9)):
        what = r.choice(["eat", "both", "look", "view", "use", "put", "change", "eat", "both"])
        if what == "eat":
            lines.append(f"n += eat(move {place()})")
        elif what == "both":
            lines.append(f"n += both(mut {place()}, mut {place()})")
        elif what == "look":
            lines.append(f"n += look({place()}[..], {place()})")
        elif what == "view":
            lines.append(f"let v{i} = {place()}[..]")
            views.append(f"v{i}")
        elif what == "use" and views:
            lines.append(f"n += {r.choice(views)}.len")
        elif what == "put":
            lines.append(f'{place()} = "new {{{i}}}".to_string()')
        elif what == "change" and r.random() < 0.3:
            lines.append("n += change(mut a)")
    app = "struct App { " + ", ".join(f"f{i}: {t}" for i, t in enumerate(fields)) + " }\n"
    make = "fn make() -> App needs Alloc { App { " + ", ".join(f"f{i}: {v}" for i, v in enumerate(values)) + " } }\n"
    start = ["provide Alloc = Heap {}", "var a = make()", "var n = 0usize"]
    main = "fn main() needs Out, Alloc {\n" + "".join(f"    {l}\n" for l in [*start, *lines, 'Out.println("{n}")']) + "}\n"
    return PRELUDE + app + make + main


def said_of(path, text):
    path.write_text(text, encoding="utf-8")
    env = {**os.environ, "DREAM_VERIFY": "1", "DREAM_DIAGNOSTICS": "short", "NO_COLOR": "1"}
    ran = subprocess.run([DREAM, "run", "--debug", "--no-cache", str(path)], capture_output=True, encoding="utf-8", errors="replace", timeout=100, env=env)
    errors = sorted((int(line), code) for line, code in re.findall(r"\.dream:(\d+):\d+: error (E\d+)", ran.stderr))
    return ran.returncode, errors, ran.stdout, ran.stderr[-400:]


def look_at(seed):
    near, far = KEEP / f"near_{seed}.dream", KEEP / f"far_{seed}.dream"
    a, b = said_of(near, program(seed, False)), said_of(far, program(seed, True))
    if a[:3] != b[:3]:
        return "DIFFERENT", seed, a, b
    if a[0] != 0 and not a[1]:
        return "BROKEN", seed, a, b
    near.unlink()
    far.unlink()
    return "REFUSED" if a[1] else "RIGHT", seed


def main():
    part = int((os.environ.get("PART") or "0/1").split("/")[0])
    KEEP.mkdir(parents=True, exist_ok=True)
    count = collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for kind, *x in pool.map(look_at, range(part * PROGRAMS, (part + 1) * PROGRAMS)):
            count[kind] += 1
            if kind in ("DIFFERENT", "BROKEN"):
                print(kind, *x, flush=True)
    print(PROGRAMS, "programs, each with few fields and with many:", dict(count))
    sys.exit(bool(count["DIFFERENT"] or count["BROKEN"] or not count["RIGHT"] or not count["REFUSED"]))


main()
