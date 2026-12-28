import collections
import concurrent.futures
import itertools
import os
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-every-layer-"))
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug").split()
JOBS = int(os.environ.get("DREAM_FUZZ_JOBS") or 2)
FUNCTIONS = 100
CHECK = (os.environ.get("DREAM_FUZZ_CHECK") or "").split()
HEAPS = bool(os.environ.get("DREAM_FUZZ_HEAPS"))

PRELUDE = """use std.alloc.Heap
struct Two { a: String, l: Vec<u8> }
fn list(n: usize) -> Vec<u8> needs Alloc { var v: Vec<u8> = []; for i in 0..n + 9 { v.push(i as u8 % 7 + 1) }; v }
fn two(n: usize) -> Two needs Alloc { Two { a: "a text of {n} letters", l: list(n) } }
@noinline
fn sum(v: [u8]) -> usize { var s = 0usize; for b in v { s += b as usize }; s }
@noinline
fn eats(move v: Vec<u8>) -> usize { sum(v) }
@noinline
fn eats_two(move v: Two) -> usize { sum(v.l) }
@noinline
fn runs(f: once fn() -> usize) -> usize { f() }
fn here(f: once fn() -> usize) -> usize { f() }
@noinline
fn may(f: once fn() -> usize, k: usize) -> usize { if k % 2 == 0 { f() } else { k } }
@noinline
fn always(f: once fn() -> usize, k: usize) -> usize { f() + k }
"""
ABOVE = PRELUDE.count("\n") + 1
USES = ["sum(x.l)", "eats(move x.l)", "eats_two(move x)", "if n % 3 == 0 { eats(move x.l) } else { sum(x.l) }"]
LAYERS = list(itertools.product(("||", "move ||"), ("runs", "here", "may", "named")))
LOOK = "runs(move || { sum(x.l) })"
BEFORE = [
    "HERE",
    f"let y = {LOOK}; let z = HERE; y + z",
    f"let y = {{ let h = || {{ {LOOK} }}; h() }}; let z = HERE; y + z",
    "if n % 2 == 0 { return HERE }; sum(x.l)",
]


def with_a_heap(body, i):
    return f"{{ provide Alloc = Heap {{}}; let o{i} = list(n + {i}); let r{i} = {{ {body} }}; r{i} + eats(move o{i}) }}"


def around(body, layers, heaps):
    for i, (head, way) in enumerate(layers):
        if heaps[i]:
            body = with_a_heap(body, i)
        inner = f"{head} {{ {body} }}"
        body = {"may": f"may({inner}, n)", "named": f"{{ let g{i} = {inner}; g{i}() }}"}.get(way, f"{way}({inner})")
    return with_a_heap(body, len(layers)) if heaps[len(layers)] else body


def functions(depth):
    where = [h for h in itertools.product((False, True), repeat=depth + 1) if any(h) == HEAPS]
    for before, use, layers, heaps in itertools.product(BEFORE, USES, itertools.product(LAYERS, repeat=depth), where):
        yield "let x = two(n); " + before.replace("HERE", around(use, layers, heaps))
        head, way = layers[-1]
        if way in ("runs", "may"):
            within = around(use, layers[:-1], heaps[:-1])
            call = f"{'always' if way == 'runs' else 'may'}({head} {{ {within} }}, {{ x = two(n + 2); n }})"
            call = with_a_heap(call, depth) if heaps[-1] else call
            yield "var x = two(n); " + before.replace("HERE", call)


def dream(*args):
    r = subprocess.run([DREAM, *args], capture_output=True, text=True, errors="replace", env=dict(os.environ, DREAM_VERIFY="1"))
    return r.returncode, r.stdout + r.stderr


def named_in(text, what, count):
    lines = []
    for part in re.split(r"(?m)^(?=\S+\.dream:\d+:\d+: )", text):
        if m := re.match(r"\S+\.dream:(\d+):\d+: " + what, part):
            lines += [m[1], *(l for more in re.findall(r"also at (.*)", part) for l in re.findall(r"(\d+):\d+", more))]
    return {int(l) - ABOVE for l in lines if 0 <= int(l) - ABOVE < count}


def look_at(name, bodies):
    path = KEEP / f"{name}.dream"
    everyone = len(bodies)
    while True:
        text = [f"fn m{i}(n: usize) -> usize needs Alloc {{ {b} }}\n" for i, b in enumerate(bodies)]
        text += [f'test "m{i}" {{ provide Alloc = Heap {{}}; var s = 0usize; for n in 0..6usize {{ s += m{i}(n) }}; expect s > 0 }}\n' for i in range(len(bodies))]
        path.write_text(PRELUDE + "".join(text))
        code, said = dream("check", *CHECK, "--no-cache", str(path))
        refused = named_in(said, "error E", len(bodies))
        if not refused:
            break
        bodies = [b for i, b in enumerate(bodies) if i not in refused]
    if code != 0:
        return [("WRONG", f"{path} {said[-400:]}")], 0, everyone
    named, found = named_in(said, "warning W0526", len(bodies)), []
    for mode in MODES:
        code, said = dream("test", "--no-cache", mode, str(path))
        leaks = set()
        if code not in (0, 1) or not re.search(r"\d+ passed", said):
            found.append(("WRONG", f"{path} {mode} {said[-400:]}"))
        for part in re.split(r"(?m)^(?=FAILED )", said):
            if m := re.match(r"FAILED m(\d+)", part):
                i = int(m[1])
                is_leak = "never given back" in part and "given back before" not in part
                leaks.add(i)
                found.append((("NAMED" if i in named else "SILENT") if is_leak else "WRONG", f"{mode} {bodies[i]}"))
        if mode == "--debug":
            found += [("FALSE", bodies[i]) for i in named - leaks]
    return found, len(bodies), everyone


def main():
    depth, part, of = [int(a) for a in sys.argv[1:4]] + [2, 0, 1][len(sys.argv[1:4]):]
    every = [b for i, b in enumerate(functions(depth)) if i // FUNCTIONS % of == part]
    KEEP.mkdir(parents=True, exist_ok=True)
    count, ran = collections.Counter(), 0
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        work = [pool.submit(look_at, f"{depth}_{part}_{i}", every[i:i + FUNCTIONS]) for i in range(0, len(every), FUNCTIONS)]
        for w in work:
            found, took, _ = w.result()
            ran += took
            count.update(kind for kind, _ in found)
            for kind, what in found:
                if kind == "WRONG" or os.environ.get("DREAM_FUZZ_ALL"):
                    print(kind, what, flush=True)
    print(f"{ran} of {len(every)} functions with {depth} closures around: {dict(count)}")
    sys.exit(count["WRONG"] > 0 or ran == 0)


main()
