import collections
import concurrent.futures
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
OLD = os.environ.get("OLD")
TESTS = pathlib.Path(os.environ.get("DREAM_FUZZ_TESTS") or ROOT / "tests")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-otherwise-"))
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug").split()
HELP = "\nfn yes_() -> bool { true }\nfn same_<T>(move x: T) -> T { x }\nstruct Of_<T> { z: T, n: u32 }\nenum Way_ { This, That, Other }\nfn way_() -> Way_ { That }\n"

LET = re.compile(r"^(\s*(?:.*[{;] )?)(let|var) ([a-z]\w*)(: [^=]+)? = (.+?)( \}*)?$")
SET = re.compile(r"^(\s*)([a-z][\w.]*(?:\[\w+\])?) = (.+)$")
BACK = re.compile(r"^(\s*(?:.*[{;] )?)return (.+?)( \}*)?$")
BODY = re.compile(r"^(\s*(?:pub )?fn .*[^=]) \{ ([^{};]+) \}$")
SAID = re.compile(r"^(\s*)Out\.println\((.+)\)$")
FOR = re.compile(r"^(\s*)for (\w+) in ((?!mut |move )[^{]+) \{$")
WHILE = re.compile(r"^(\s*)while ((?!let )[^{]+) \{$")
IF = re.compile(r"^(\s*)if ([^{}]+) \{ ([^{}]+) \} else \{ ([^{}]+) \}$")
PARAM = re.compile(r"^(\s*(?:pub )?fn \w+(?:<[^>]*>)?\()([a-z]\w*)(: [^,()]+)([,)].*\{)( .*|)$")


def whole(e):
    depth, text, i = [], False, 0
    while i < len(e):
        c = e[i]
        if text:
            if c == "\\":
                i += 1
            elif c == '"':
                text = False
        elif c == '"':
            text = True
        elif c in "([{":
            depth.append(c)
        elif c in ")]}":
            if not depth or "([{".index(depth.pop()) != ")]}".index(c):
                return False
        elif c == ";" and not depth:
            return False
        i += 1
    return not depth and not text and " else " not in e and not re.match(r"(mut|move|comptime|ghost) ", e) and not e.endswith(",")


def with_let(f, only=None):
    def g(line):
        m = LET.match(line)
        if not m or only and m[2] != only or not whole(m[5]):
            return None
        put = f(m[2], m[3], m[4] or "", m[5])
        return put and m[1] + put + (m[6] or "")
    return g


def with_value(v):
    def g(line):
        for r, put in ((LET, lambda m: m[1] + f"{m[2]} {m[3]}{m[4] or ''} = " + v(m[5]) + (m[6] or "") if whole(m[5]) else None),
                       (BACK, lambda m: m[1] + "return " + v(m[2]) + (m[3] or "") if whole(m[2]) else None),
                       (SET, lambda m: f"{m[1]}{m[2]} = " + v(m[3]) if whole(m[3]) else None),
                       (SAID, lambda m: f"{m[1]}Out.println({v(m[2])})" if whole(m[2]) else None),
                       (BODY, lambda m: f"{m[1]} {{ {v(m[2])} }}" if whole(m[2]) else None)):
            m = r.match(line)
            if m:
                return put(m)
        return None
    return g


def of(r, f):
    def g(line):
        m = r.match(line)
        return f(m) if m else None
    return g


WAYS = {
    "late": with_let(lambda k, n, t, e: f"{k} {n}{t}; {n} = {e}"),
    "late in branches": with_let(lambda k, n, t, e: f"{k} {n}{t}; if yes_() {{ {n} = {e} }} else {{ {n} = {e} }}"),
    "late in arms": with_let(lambda k, n, t, e: f"{k} {n}{t}; match way_() {{ This | That => {n} = {e}, Other => {n} = {e} }}"),
    "a name between": with_let(lambda k, n, t, e: f"let {n}_ = {e}; {k} {n}{t} = {n}_"),
    "moved between": with_let(lambda k, n, t, e: f"let {n}_ = {e}; {k} {n}{t} = move {n}_"),
    "two names": with_let(lambda k, n, t, e: f"let ({n}, n_) = ({e}, 1u32)" if not t else None, "let"),
    "a field": with_let(lambda k, n, t, e: f"let Of_ {{ z: {n}, .. }} = Of_ {{ z: {e}, n: 1 }}" if not t else None, "let"),
    "let else": with_let(lambda k, n, t, e: f"let Some({n}) = Some({e}) else {{ panic(\"\") }}" if not t else None, "let"),
    "block": with_value(lambda e: f"{{ {e} }}"),
    "block with a name": with_value(lambda e: f"{{ let b_ = {e}; b_ }}"),
    "brackets": with_value(lambda e: f"({e})"),
    "if": with_value(lambda e: f"(if yes_() {{ {e} }} else {{ {e} }})"),
    "match": with_value(lambda e: f"match way_() {{ Other => {e}, This | That => {e} }}"),
    "loop": with_value(lambda e: f"loop {{ break {e} }}"),
    "named loop": with_value(lambda e: f"'l_: loop {{ loop {{ break 'l_ {e} }} }}"),
    "same": with_value(lambda e: f"same_({e})"),
    "part": with_value(lambda e: f"({e}, 1u32).0"),
    "field": with_value(lambda e: f"Of_ {{ z: {e}, n: 1 }}.z"),
    "else": with_value(lambda e: f"(Some({e}) else {{ panic(\"\") }})"),
    "returned": of(BODY, lambda m: f"{m[1]} {{ return {m[2]} }}" if whole(m[2]) else None),
    "returned from branches": of(BODY, lambda m: f"{m[1]} {{ if yes_() {{ return {m[2]} }}; {m[2]} }}" if whole(m[2]) else None),
    "for in a block": of(FOR, lambda m: f"{m[1]}for {m[2]} in ({m[3]}) {{" if whole(m[3]) else None),
    "for a name": of(FOR, lambda m: f"{m[1]}let i_ = {m[3]}; for {m[2]} in i_ {{" if whole(m[3]) else None),
    "while": of(WHILE, lambda m: f"{m[1]}loop {{ if !({m[2]}) {{ break }};" if whole(m[2]) and " is " not in m[2] else None),
    "match for if": of(IF, lambda m: f"{m[1]}match {m[2]} {{ true => {{ {m[3]} }}, false => {{ {m[4]} }} }}" if whole(m[2]) and " is " not in m[2] else None),
    "a local for a parameter": of(PARAM, lambda m: f"{m[1]}{m[2]}_{m[3]}{m[4]} let {m[2]} = {m[2]}_;{m[5]}" if m[2] != "self" else None),
}


def call(dream, args, where, limit=30):
    try:
        done = subprocess.run([dream, *args], capture_output=True, text=True, errors="replace", cwd=where, timeout=limit, stdin=subprocess.DEVNULL, env={**os.environ, "NO_COLOR": "1"})
    except subprocess.TimeoutExpired:
        return None, "", "too long"
    return done.returncode, done.stdout, done.stderr


def ran(path, kind, mode, limit=None):
    limit = limit or (8 if mode == "--interp" else 30)
    with tempfile.TemporaryDirectory(prefix="dream-otherwise-") as where:
        first = ["test" if kind == "heaps" else "run", "--no-cache"] + ([] if mode == "--debug" else [mode])
        code, out, err = call(DREAM, [*first, str(path)], where, limit)
        if kind == "heaps":
            out = re.sub(r"\.dream:\d+", "", "\n".join(sorted(set(re.findall(r"(?m)^FAILED .*|^\d+ passed.*", out + err)))))
        return code, out, err


KNOWN = {}


def usual(f, kind, mode):
    if (f, mode) not in KNOWN:
        a = ran(f, kind, mode)
        b = ran(f, kind, mode) if a[0] in (0, 1, 101) else a
        KNOWN[f, mode] = a[:2] if a[:2] == b[:2] and a[0] in (0, 1, 101) and "error E" not in a[2] else None
    return KNOWN[f, mode]


def bad_lines(said):
    found = {}
    for b in re.split(r"(?m)^(?=error\[|error:|warning|\S+\.dream:\d+:\d+: )", said):
        g = re.match(r"\S*?([^/\s]+\.dream):(\d+):\d+: error (E\d+): (.*)", b) or None
        if g:
            for n in [int(g[2])] + [int(x) for l in re.findall(r"also at (.*)", b) for x in re.findall(r"(\d+):\d+", l)]:
                found.setdefault(n, f"{g[3]} {g[4]}")
            for n in re.findall(r"(?m)^  line (\d+):", b):
                found.setdefault(int(n), f"{g[3]} {g[4]}")
    return found


def rewritten(text, way, ask, seed=0, name="", older=None):
    lines = text.split("\n")
    r = random.Random(f"{seed} {name}")
    new = {}
    for i, line in enumerate(lines):
        if "test \"" in line or re.match(r"\s*(//|@|pub let|let [A-Z])", line) or i == 0 and line.startswith("#"):
            continue
        ways = list(WAYS) if way == "mixed" else [way]
        r.shuffle(ways)
        for w in ways:
            t = WAYS[w](line)
            if t is not None:
                new[i] = (t, w)
                break
    refused, lost = [], []
    for step in range(9):
        if not new:
            return None, refused, lost, ""
        out = "\n".join(new[i][0] if i in new else l for i, l in enumerate(lines)) + HELP
        found, said = ask(out)
        if found is None:
            return out, refused, lost, said
        if older and step == 0:
            before, _ = older(out)
            lost = [(i + 1, new[i], found[i + 1]) for i in new if i + 1 in found and i + 1 not in (before or {}) and (before is None or before)]
        at = [i for i in new if i + 1 in found]
        refused += [(new[i][1], found[i + 1]) for i in at]
        for i in at or (list(new)[::2] if step < 8 else list(new)):
            del new[i]
    return None, refused, lost, ""


def asks(dream, path):
    def ask(text):
        path.write_text(text)
        code, out, err = call(dream, ["check", "--no-cache", str(path)], str(path.parent), 120)
        said = out + err
        return (None if code == 0 or "internal compiler error" in said else bad_lines(said)), said
    return ask


def one(job):
    f, way, seed = job
    kind = f.parent.name
    name = f"{f.stem}__{way.replace(' ', '_')}{seed or ''}.dream"
    path = KEEP / name
    text, refused, lost, said = rewritten(f.read_text(), way, asks(DREAM, path), seed, f.name, OLD and asks(OLD, path))
    if text is None:
        path.unlink(missing_ok=True)
        return (f, way, "refused", refused, lost) if refused else None
    path.write_text(text)
    if "internal compiler error" in said:
        return f, way, "crash", re.findall(r"panicked at .*\n?.*", said)[:1], "check"
    if lost:
        (KEEP / f"lost__{name}").write_text(text)
    for mode in MODES:
        old = usual(f, kind, mode)
        if old is None:
            continue
        got = ran(path, kind, mode)
        if "internal compiler error" in got[2] + got[1]:
            return f, way, "crash", re.findall(r"panicked at .*\n?.*", got[1] + got[2])[:1], mode
        if got[0] is None:
            got = ran(path, kind, mode, 90)
        if got[:2] != old and got[0] is not None:
            return f, way, "differs", [mode, old, got[:2], got[2][:300]], str(path)
    path.unlink()
    return f, way, "same", refused, lost


def main():
    ways = sys.argv[1].split(",") if len(sys.argv) > 1 and sys.argv[1] != "all" else list(WAYS)
    seeds = range(int(sys.argv[2]), int(sys.argv[2]) + int(sys.argv[3])) if len(sys.argv) > 3 else [0]
    files = [f for k in (os.environ.get("KINDS") or "run heaps").split() for f in sorted((TESTS / k).glob("*.dream")) if f.is_file()]
    part = os.environ.get("PART")
    if part:
        k, n = map(int, part.split("/"))
        files = files[k::n]
    count, why = collections.Counter(), collections.Counter()
    crashes, differs, lost = collections.defaultdict(list), [], []
    jobs = [(f, w, s) for w in ways for s in seeds for f in files]
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS") or 5)) as pool:
        for k, x in enumerate(pool.map(one, jobs)):
            if k % 200 == 199:
                print(k + 1, "of", len(jobs), flush=True)
            if x is None:
                continue
            f, way, end, more, last = x
            count[way, end] += 1
            if end == "crash":
                crashes[re.sub(r"the len is.*", "", more[0] if more else "").replace("\n", " ")].append((way, f.name))
                print("CRASH", way, f.name, more[:1], flush=True)
            elif end == "differs":
                print("DIFFERS", way, f.name, str(more)[:500], flush=True)
                differs.append((way, f.name, more, last))
            else:
                for w, r in more:
                    why[w, re.sub(r"`[^`]*`", "..", r)[:100]] += 1
                lost += [(way, f.name, *y) for y in last]
    for w in ways:
        print(w, {e: count[w, e] for e in ("same", "refused", "crash", "differs")})
    for k, v in crashes.items():
        print("CRASH", k, len(v), v[:3])
    print(len(lost), "lines that only OLD takes")
    for d in lost[:25]:
        print("LOST", str(d)[:420])
    if os.environ.get("WHY"):
        for (w, r), n in why.most_common(int(os.environ["WHY"])):
            print(n, w, "|", r)
    sys.exit(bool(crashes or differs))


if __name__ == "__main__":
    main()
