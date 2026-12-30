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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-circles-of-ghosts-"))
JOBS = int(os.environ.get("JOBS") or 6)
PROGRAMS = int(os.environ.get("PROGRAMS") or 60)
MOST = int(os.environ.get("MOST") or 1000)
SIZES = [1, 2, 3, 4, 6, 10, 25, 60, 150, 199, 205, 400, 1000]
HELPERS = [0, 0, 3, 40, 198, 230, 1000]
KINDS = ["ghost", "folded", "impl", "default", "generic"]
COMPARED = ["(P { x: n }, 1) == (P { x: n }, 1)", "[P { x: n }] == [P { x: 3 }]", "Some(P { x: n }) == None"]
BY_VALUE = ("closure", "callback", "any")


def turns_without_end(n, edges):
    to = [[] for _ in range(n)]
    for by, of, is_less in edges:
        if not is_less:
            to[by].append(of)
    state = [0] * n
    for first in range(n):
        if state[first]:
            continue
        path = [(first, iter(to[first]))]
        state[first] = 1
        while path:
            at, left = path[-1]
            for x in left:
                if state[x] == 1:
                    return True
                if state[x] == 0:
                    state[x] = 1
                    path.append((x, iter(to[x])))
                    break
            else:
                state[at] = 2
                path.pop()
    return False


def edges_of(r, n):
    shape = r.choice(["ring", "chain", "random", "ring and chords", "two rings"])
    pairs = []
    if shape in ("ring", "ring and chords"):
        pairs = [(i, (i + 1) % n) for i in range(n)]
    if shape == "chain":
        pairs = [(i, i + 1) for i in range(n - 1)]
    if shape == "two rings":
        m = max(1, n // 2)
        pairs = [(i, (i + 1) % m) for i in range(m)] + [(i, m + (i - m + 1) % (n - m)) for i in range(m, n)]
        if n > m:
            pairs.append((r.randrange(m), r.randrange(m, n)))
    if shape in ("random", "ring and chords"):
        pairs += [(r.randrange(n), r.randrange(n)) for _ in range(max(1, n // (1 if shape == "random" else 5)))]
    less = r.choice([1.0, 0.97, 0.8, 0.5, 0.2, 0, 0])
    edges = [(by, of, r.random() < less) for by, of in dict.fromkeys(pairs)]
    if turns_without_end(n, edges) and r.random() < 0.35:
        edges = [(by, of, is_less or of <= by) for by, of, is_less in edges]
    return shape, edges


def program(seed):
    r = random.Random(seed)
    is_dense = r.random() < 0.3
    n = r.randrange(1, 6) if is_dense else min(MOST, r.choice(SIZES))
    by_value = not is_dense and r.random() < 0.35
    helpers = min(MOST, r.choice(HELPERS) if n < 60 else r.choice([0, 3]))
    kinds = [r.choice(KINDS) if r.random() < 0.6 else "ghost" for _ in range(n)]
    shape, edges = edges_of(r, n)
    is_wrong = turns_without_end(n, edges)
    is_hidden = is_dense or r.random() < 0.6
    asked = []
    if is_wrong and is_dense:
        asked = list(range(n))
    elif is_wrong and is_hidden and r.random() < 0.7:
        asked = [r.randrange(n) for _ in range(r.randrange(1, 4))]
    ways = collections.Counter()

    def call(of, argument):
        kind = kinds[of]
        is_method = kind in ("impl", "default")
        way = r.choice(["plain", "plain", "plain", "through", *BY_VALUE] if by_value else ["plain", "plain", "through"])
        if is_method:
            plain = f"(S{of} {{ k: 1 }}).h{of}({argument})"
        else:
            plain = f"g{of}({argument}, {argument})" if kind == "generic" else f"g{of}({argument})"
        if way == "through":
            ways["a method of any type" if is_method else "a helper"] += 1
            return f"via{of}(S{of} {{ k: 1 }}, {argument})" if is_method else f"by{of}({argument})"
        if way == "closure":
            ways[way] += 1
            return f"{{ let c = |m: u32| {plain.replace(argument, 'm')}; c({argument}) }}"
        if way == "callback" and kind in ("ghost", "folded"):
            ways[way] += 1
            return f"applied(g{of}, {argument})"
        if way == "any" and is_method:
            ways[way] += 1
            return f"told{of}(S{of} {{ k: 1 }}, {argument})"
        ways["plain"] += 1
        return plain

    calls = collections.defaultdict(list)
    for by, of, is_less in edges:
        calls[by].append((of, is_less))
    out = ["struct P { x: u32 }", "ghost fn applied(f: fn(u32) -> u32, n: u32) -> u32 { f(n) }"]
    for i in range(n):
        same = [call(of, "n") for of, is_less in calls[i] if not is_less]
        less = [call(of, "n - 1") for of, is_less in calls[i] if is_less]
        more = ["f0(n)"] if helpers and r.random() < max(0.1, 2 / n) else []
        compares = is_hidden and (is_dense or r.random() < (0.9 if n < 30 else 0.1))
        before = f"let same = {r.choice(COMPARED)}; " if compares else ""
        body = f"{before}if n == 0 {{ {' ^ '.join([*same, str(i)])} }} else {{ {' ^ '.join([*same, *less, *more, str(i)])} }}"
        kind = kinds[i]
        if kind in ("ghost", "folded"):
            out.append(f"{'@folded ' if kind == 'folded' else ''}ghost fn g{i}(n: u32) -> u32 {{ {body} }}")
            out.append(f"ghost fn by{i}(n: u32) -> u32 {{ g{i}(n) }}")
        elif kind == "generic":
            out.append(f"ghost fn g{i}<T>(x: T, n: u32) -> u32 {{ {body} }}")
            out.append(f"ghost fn by{i}(n: u32) -> u32 {{ g{i}(1, n) }}")
        else:
            head = f"ghost fn h{i}(self, n: u32) -> u32"
            out.append(f"struct S{i} {{ k: u32 }}")
            if kind == "impl":
                out.append(f"trait H{i} {{ {head} }}\nimpl H{i} for S{i} {{ {head} {{ {body} }} }}")
            else:
                out.append(f"trait H{i} {{ {head} {{ {body} }} }}\nimpl H{i} for S{i} {{}}")
            out.append(f"ghost fn via{i}<X: H{i}>(x: X, n: u32) -> u32 {{ x.h{i}(n) }}")
    text = "\n".join(out)
    out += [f"ghost fn told{i}(x: any H{i}, n: u32) -> u32 {{ x.h{i}(n) }}" for i in range(n) if f"told{i}(" in text]

    def as_asked(i):
        if kinds[i] in ("ghost", "folded"):
            return f"g{i}(self.x) == 1"
        return f"g{i}(1, self.x) == 1" if kinds[i] == "generic" else f"(S{i} {{ k: 1 }}).h{i}(self.x) == 1"

    asks = "assert " + " || ".join([*map(as_asked, asked), "self.x >= 0"]) + "; " if asked else ""
    out.append(f"impl Eq for P {{ fn eq(self, o: P) -> bool {{ {asks}self.x == o.x }} }}")
    for i in range(helpers):
        after = f"f{i + 1}(x) ^ {i}" if i + 1 < helpers else "x"
        out.append(f"fn f{i}(x: u32) -> u32 {{ {after} }}")
    out.append("fn main() {}\n")
    about = [shape, f"{n} ghosts", f"{helpers} helpers", *(["asked by an eq"] if asked else []), *(w for w in ways if w != "plain")]
    return "\n".join(out), is_wrong, any(ways[w] for w in BY_VALUE), about


def look_at(seed):
    text, is_wrong, by_value, about = program(seed)
    path = KEEP / f"circles_{seed}.dream"
    path.write_text(text, encoding="utf-8")
    env = {**os.environ, "DREAM_VERIFY": "1", "DREAM_DIAGNOSTICS": "short", "NO_COLOR": "1"}
    flags = ["--check-proofs"] if seed % 2 else []
    try:
        ran = subprocess.run([DREAM, "check", "--no-cache", "-j1", *flags, str(path)], capture_output=True, encoding="utf-8", errors="replace", timeout=100, env=env)
        code, said = ran.returncode, ran.stderr
    except subprocess.TimeoutExpired:
        code, said = -1, "no answer after 100 s"
    of_an_end = "E0705" in said
    if code == 0:
        kind = "WRONG" if is_wrong else "RIGHT"
    elif code != 1 or not of_an_end:
        kind = "BROKEN"
    elif is_wrong:
        kind = "REFUSED"
    else:
        kind = "BY VALUE" if by_value else "RIGHT REFUSED"
    if kind in ("RIGHT", "REFUSED", "BY VALUE"):
        path.unlink()
    return kind, seed, about, said[-600:]


def main():
    part = int((os.environ.get("PART") or "0/1").split("/")[0])
    KEEP.mkdir(parents=True, exist_ok=True)
    count = collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for kind, *x in pool.map(look_at, range(part * PROGRAMS, (part + 1) * PROGRAMS)):
            count[kind] += 1
            if kind in ("WRONG", "BROKEN", "RIGHT REFUSED"):
                print(kind, *x, flush=True)
    print(PROGRAMS, "programs:", dict(count))
    is_seen = count["RIGHT"] and count["REFUSED"] or PROGRAMS < 60
    sys.exit(bool(count["WRONG"] or count["BROKEN"] or count["RIGHT REFUSED"] or not is_seen))


main()
