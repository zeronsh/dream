import concurrent.futures
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile

os.environ.setdefault("DREAM_VERIFY", "1")

DREAM = os.environ["DREAM"]
OLD = os.environ.get("OLD")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-arms-"))
KEEP.mkdir(parents=True, exist_ok=True)
FUNCTIONS = 8
HEAD = """struct Low {
    n: u32 = 0
    m: u32 = 0
    invariant n < 9
    invariant m <= 50
}
struct Tree {
    xs: [u32; 3] = [0, 0, 0]
    ys: [u32; 3] = [0, 0, 0]
    invariant forall i in 0..3usize: xs[i] < 9
    invariant forall i in 0..3usize: ys[i] < 50
}
struct Page {
    tree: Tree = Tree {}
    low: Low = Low {}
    k: u32 = 0
    invariant k < 100
}
fn see_low(l: Low) -> bool { l.n < 9 }
fn see_tree(t: Tree) -> bool { true }
fn see(p: Page) -> bool { p.k < 100 }
fn turn_low(mut l: Low) { if l.n > 0 { l.n -= 1 } }
fn turn_tree(mut t: Tree) { if t.xs[0] > 0 { t.xs[0] -= 1 } }
fn turn(mut p: Page) { if p.k > 0 { p.k -= 1 } }

"""


def low_ok(p):
    return p["n"] < 9 and p["m"] <= 50


def tree_ok(p):
    return all(x < 9 for x in p["xs"]) and all(y < 50 for y in p["ys"])


def ok(p):
    return low_ok(p) and tree_ok(p) and p["k"] < 100


class Bad(Exception):
    pass


class Ret(Exception):
    pass


class Brk(Exception):
    pass


class G:
    def __init__(s, r):
        s.r = r

    def block(s, d, loop, n=None):
        return [s.stmt(d, loop) for _ in range(n or s.r.choice([1, 1, 2, 3]))]

    def cond(s):
        return s.r.choice([("c", s.r.randrange(5)), ("c", s.r.randrange(5)), ("d", s.r.choice([3, 9, 50, 100])), ("b", 0), ("b", 0)])

    def val(s):
        return s.r.choice([("k", s.r.choice([0, 1, 5, 8, 8, 8, 9, 49, 50, 51, 99])), ("k", s.r.choice([0, 1, 5, 8])), ("k", s.r.choice([0, 1, 5, 8])), ("d", 0)])

    def stmt(s, d, loop):
        r = s.r.random()
        if d > 0:
            if r < 0.22:
                return ("if", s.cond(), s.block(d - 1, loop), s.block(d - 1, loop) if s.r.random() < 0.5 else [])
            if r < 0.36:
                ks = []
                k = 0
                for _ in range(s.r.randint(2, 7)):
                    w = s.r.choice([1, 1, 2])
                    ks.append(list(range(k, k + w)))
                    k += w
                return ("match", [(x, s.block(d - 1, loop)) for x in ks], s.block(d - 1, loop) if s.r.random() < 0.6 else [])
            if r < 0.48:
                return ("for", s.r.choice([1, 2, 3]), s.block(d - 1, True))
        r = s.r.random()
        if r < 0.45:
            return ("call", s.r.choice(["turn_low", "turn_tree", "turn", "turn_low", "turn_tree"]))
        if r < 0.55:
            return ("see", s.r.choice(["see_low", "see_tree", "see"]))
        if r < 0.88:
            f = s.r.choice(["k", "n", "m", "xs", "ys"])
            return ("set", f, s.r.randrange(3), s.val()) if s.r.random() < 0.6 else ("guarded", f, s.r.randrange(3))
        if r < 0.92:
            return ("ret",)
        if r < 0.96 and loop:
            return ("break",)
        return ("call", "turn")


PL = {"k": "p.k", "n": "p.low.n", "m": "p.low.m"}
LIM = {"k": 100, "n": 9, "m": 51, "xs": 9, "ys": 50}


def place(f, i):
    return PL.get(f) or f"p.tree.{f}[{i}]"


ARG = {"turn_low": "p.low", "turn_tree": "p.tree", "turn": "p", "see_low": "p.low", "see_tree": "p.tree", "see": "p"}
OK = {"turn_low": low_ok, "turn_tree": tree_ok, "turn": ok, "see_low": low_ok, "see_tree": tree_ok, "see": ok}


def text(b, ind, ctr):
    o = []
    t = "    " * ind
    for x in b:
        if x[0] == "if":
            c = {"c": f"c == {x[1][1]}", "d": f"d < {x[1][1]}", "b": "e"}[x[1][0]]
            o.append(f"{t}if {c} {{")
            o += text(x[2], ind + 1, ctr)
            if x[3]:
                o.append(f"{t}}} else {{")
                o += text(x[3], ind + 1, ctr)
            o.append(t + "}")
        elif x[0] == "match":
            o.append(f"{t}match c {{")
            for ks, y in x[1]:
                o.append(f"{t}    {' | '.join(map(str,ks))} => {{")
                o += text(y, ind + 2, ctr)
                o.append(f"{t}    }}")
            o.append(f"{t}    _ => {{")
            o += text(x[2], ind + 2, ctr)
            o.append(f"{t}    }}")
            o.append(t + "}")
        elif x[0] == "for":
            ctr[0] += 1
            o.append(f"{t}for i{ctr[0]} in 0..{x[1]}u32 {{")
            o += text(x[2], ind + 1, ctr)
            o.append(t + "}")
        elif x[0] == "call":
            o.append(f"{t}{x[1]}(mut {ARG[x[1]]})")
        elif x[0] == "see":
            ctr[0] += 1
            o.append(f"{t}let s{ctr[0]} = {x[1]}({ARG[x[1]]})")
        elif x[0] == "set":
            o.append(f"{t}{place(x[1],x[2])} = {x[3][1] if x[3][0]=='k' else 'd'}")
        elif x[0] == "guarded":
            o.append(f"{t}if d < {LIM[x[1]]} {{ {place(x[1],x[2])} = d }}")
        elif x[0] == "ret":
            o.append(t + "if e { return }")
        elif x[0] == "break":
            o.append(t + "if e { break }")
    return o


def put(p, f, i, v):
    if f in ("xs", "ys"):
        p[f][i] = v
    else:
        p[f] = v


def run(b, p, c, d, e):
    for x in b:
        if x[0] == "if":
            v = {"c": c == x[1][1], "d": d < x[1][1], "b": e}[x[1][0]]
            run(x[2] if v else x[3], p, c, d, e)
        elif x[0] == "match":
            run(next((y for ks, y in x[1] if c in ks), x[2]), p, c, d, e)
        elif x[0] == "for":
            try:
                for _ in range(x[1]):
                    run(x[2], p, c, d, e)
            except Brk:
                pass
        elif x[0] in ("call", "see"):
            if not OK[x[1]](p):
                raise Bad
            if x[1] == "turn_low":
                p["n"] = max(p["n"] - 1, 0)
            if x[1] == "turn_tree":
                p["xs"][0] = max(p["xs"][0] - 1, 0)
            if x[1] == "turn":
                p["k"] = max(p["k"] - 1, 0)
        elif x[0] == "set":
            put(p, x[1], x[2], x[3][1] if x[3][0] == "k" else d)
        elif x[0] == "guarded":
            if d < LIM[x[1]]:
                put(p, x[1], x[2], d)
        elif x[0] == "ret":
            if e:
                raise Ret
        elif x[0] == "break":
            if e:
                raise Brk


def false(b):
    for c in range(0, 14):
        for d in (0, 5, 8, 9, 30, 49, 50, 51, 99, 100, 4000):
            for e in (False, True):
                for s in ((0, 0, 0, 0, 0), (8, 50, 99, 8, 49)):
                    p = dict(n=s[0], m=s[1], k=s[2], xs=[s[3]] * 3, ys=[s[4]] * 3)
                    try:
                        try:
                            run(b, p, c, d, e)
                        except Ret:
                            pass
                        if not ok(p):
                            return (c, d, e, s)
                    except Bad:
                        return (c, d, e, s)
    return None


def check(dream, file, at):
    r = subprocess.run([dream, "check", "--no-cache", "-j1"] + (["--check-proofs"] if os.environ.get("PROOFS") else []) + [str(file)], capture_output=True, text=True, timeout=300)
    said = r.stdout + r.stderr
    lines = set()
    if "panicked" in said or r.returncode not in (0, 1):
        return None, said
    blocks = re.split(r"\n(?=\S*:\d+:\d+: )", said)
    other = []
    for b in blocks:
        m = re.match(r"\S*?:(\d+):\d+: error (E\d+)", b)
        if not m:
            continue
        if m[2] not in ("E0710", "E0706"):
            other.append(b[:200])
        lines.add(int(m[1]))
        for a in re.findall(r"also at (.*)", b):
            lines |= {int(x) for x in re.findall(r"(\d+):\d+", a)}
    fs = {max(i for i, l in enumerate(at) if l <= x) for x in lines}
    return fs, other


def batch(seed):
    r = random.Random(seed)
    g = G(r)
    src = HEAD
    at = []
    bodies = []
    for i in range(FUNCTIONS):
        b = g.block(r.choice([1, 2, 3]), False, r.choice([2, 3, 5, 8]))
        bodies.append(b)
        at.append(src.count("\n") + 1)
        src += f"fn f{i}(mut p: Page, c: u32, d: u32, e: bool) {{\n" + "\n".join(text(b, 1, [0])) + "\n}\n"
    src += "fn main() {}\n"
    f = KEEP / f"arms_{seed}.dream"
    f.write_text(src)
    refused, other = check(DREAM, f, at)
    told = []
    if refused is None:
        return seed, 0, 0, 0, 0, [f"CRASH {f} {other[-300:]}"]
    if other:
        told.append(f"OTHER {f} {other[:1]}")
    old = check(OLD, f, at)[0] if OLD else set()
    wrong = lost = won = 0

    def alone(i, dream):
        o = KEEP / f"arms_{seed}_f{i}.dream"
        a = src.index(f"fn f{i}(")
        e = src.index("\n}\n", a) + 3
        o.write_text(HEAD + src[a:e] + "fn main() {}\n")
        v = check(dream, o, [HEAD.count("\n") + 1])[0]
        return o, v is None or bool(v)

    for i, b in enumerate(bodies):
        bad = false(b)
        now = i in refused
        was = i in old
        if bad and not now:
            o, now = alone(i, DREAM)
            if not now:
                told.append(f"FALSE {o} {bad}")
                wrong += 1
        if OLD and now != was:
            o, now = alone(i, DREAM)
            o, was = alone(i, OLD)
            if now and not was:
                lost += 1
                told.append(f"LOST {o} false={bool(bad)}")
            if was and not now:
                won += 1
                told.append(f"WON {o}")
    [o.unlink() for o in KEEP.glob(f"arms_{seed}*") if not any(str(o) + " " in x + " " for x in told)]
    return seed, len(refused), FUNCTIONS - len(refused), lost, won, told


if __name__ == "__main__":
    count, first, jobs = (int(x) for x in sys.argv[1:4])
    t = [0] * 4
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        for s, *n, told in pool.map(batch, range(first, first + count)):
            t = [a + b for a, b in zip(t, n)]
            [print(x) for x in told]
    print("refused %d, accepted %d, lost %d, won %d" % tuple(t))
