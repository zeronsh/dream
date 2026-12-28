import collections
import concurrent.futures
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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-lent-by-methods-"))
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug").split()
SIZE = 40
HEAD = "use std.alloc.Heap\n"
LONG = "the text of the asked one which is long"

PIECES = {
    "text": ("Owned", "String", "C.clone()", "KEPT", "move "),
    "view": ("", "str", "C", "KEPT", ""),
    "open text": ("", "String", "C.clone()", "KEPT", "move "),
    "texts": ("Owned", "Vec<String>", "[C.clone()]", "KEPT[0]", "move "),
    "maybe a view": ("", "Option<str>", "Some(C)", '(KEPT else { "" })', ""),
}
CHANNELS = ("argument", "filled argument", "filled parameter", "result", "error")
SOURCES = {
    "itself": ("", "self.a"),
    "another": ("", "b[0]"),
    "made": ("", None),
    "an inner Heap": ("provide Alloc = Heap {}; ", None),
}
WAYS = ("here", "in a function", "by a closure")
CALLERS = ("the type", "generic", "an object", "generic, twice")
KEEPERS = ("not at all", "past an inner Heap", "past itself", "past the other")
RESULTS = ("nothing", "the piece", "a number")


def cases():
    for piece, channel, source, way, caller, keeper, result, owned in itertools.product(PIECES, CHANNELS, SOURCES, WAYS, CALLERS, KEEPERS, RESULTS, (True, False)):
        if channel in ("result", "error") and result != "nothing" or caller == "an object" and piece not in ("text", "view"):
            continue
        yield piece, channel, source, way, caller, keeper, result, owned


def program(k, case):
    piece, channel, source, way, caller, keeper, result, owned = case
    bound, real, made, read, move = PIECES[piece]
    opens, of = SOURCES[source]
    takes_call = channel in ("argument", "filled argument")
    m = move if channel == "argument" else "mut "
    also = {"nothing": "", "the piece": " -> Option<P>", "a number": " -> usize"}[result]
    ends = {"nothing": "", "the piece": "; None", "a number": "; 1"}[result]
    a_piece = made.replace("C", of or 't')
    makes = "" if of else ('let t: String = "{self.a}"; ' if move else 'let t: str = "{self.a}"; ')
    if channel == "error":
        signature = lambda p, s: f"fn run(self{s}) needs Alloc fails {p}"
        body = f"{opens}{makes}if self.a.len > 0 {{ fail {a_piece} }}"
    elif channel == "result":
        signature = lambda p, s: f"fn run(self{s}) -> {p} needs Alloc"
        body = f"{opens}{makes}{a_piece}"
    elif channel == "filled parameter":
        signature = lambda p, s: f"fn run(self{s}, mut out: Option<{p}>){also.replace('P', p)} needs Alloc"
        body = f"{opens}{makes}out = Some({a_piece}){ends}"
    else:
        signature = lambda p, s: f"fn run(self{s}, say: fn({m}{p}) -> bool){also.replace('P', p)} needs Alloc"
        call = f"_ = say({m if m == 'move ' else ''}{a_piece})" if channel == "argument" else f"var x: {real} = {a_piece}; _ = say(mut x)"
        body = f"{opens}{makes}{call}{ends}"
    said = ", b: [String]" if source == "another" else ""
    views = {"itself": "self", "another": "b"}.get(source, "") if not move else ""
    if views and channel in ("result", "error"):
        plain = signature
        signature = (lambda p, s: plain(p, s) + f" from {views}") if channel == "error" else (lambda p, s: plain(p, s).replace(" needs Alloc", f" from {views} needs Alloc"))
    B = ", b" if said else ""
    helper = ""
    if way != "here":
        inner = re.sub(r"\bself\.a\b", "a", body)
        helper = signature(real, said).replace("fn run(self", "fn ask(a: String").replace("from self", "from a") + f" {{ {inner} }}\n"
        given = {"argument": ", say", "filled argument": ", say", "filled parameter": ", mut out"}.get(channel, "")
        if way == "by a closure":
            if channel == "argument":
                given = f", |{move}p| say({move}p)"
            elif channel == "filled argument":
                given = ", |mut p| say(mut p)"
        body = f"ask(self.a{B}{given})" + ("?" if channel == "error" else "")
    text = f"trait S{': Owned' if owned else ''} {{ type Piece{': ' + bound if bound else ''}; {signature('Self.Piece', said)} }}\nstruct Q {{ a: String }}\n{helper}"
    text += f"impl S for Q {{ type Piece = {real}; {signature(real, said)} {{ {body} }} }}\n"
    p = "T.Piece" if caller.startswith("generic") else real
    q = {"the type": "Q", "generic": "T", "generic, twice": "T", "an object": f"any S<Piece = {real}>"}[caller]
    generics = "<T: S>" if caller.startswith("generic") else ""
    asks = f"q.run({B[2:]}"
    if caller == "generic, twice":
        text += signature("T.Piece", said).replace("fn run(self", "fn more<T: S>(q: T").replace("from self", "from q") + " { " + {"error": f"q.run({B[2:]})?", "result": f"q.run({B[2:]})", "filled parameter": f"q.run({B[2:]}, mut out)"}.get(channel, f"q.run({B[2:]}, say)") + " }\n"
        asks = f"more(q{B}"
    call = {
        "argument": f"_ = {asks}, |{move}p| {{ kept = Some({move}p); true }})",
        "filled argument": f"_ = {asks}, |mut p| {{ kept = Some(p{'.clone()' if move else ''}); true }})",
        "filled parameter": f"_ = {asks}, mut kept)",
        "result": f"kept = Some({asks}))",
        "error": f"if try {asks}) is Err(e) {{ kept = Some(move e) }}",
    }[channel]
    heap = "provide Alloc = Heap {}; " if keeper == "past an inner Heap" else ""
    needs = "" if heap else " needs Alloc"
    if heap:
        call = f"{{ {heap}{call} }}"
    origin = f" from (q{B}, Alloc)" if not move else ""
    text += f"fn keeps{generics}(q: {q}{said}) -> Option<{p}>{origin}{needs} {{ var kept: Option<{p}> = None; {call}; kept }}\n"
    shown = f"match kept {{ Some(k) => {{ let other: [String] = [\"{'x' * len(LONG)}\", \"{'y' * len(LONG)}\"]; expect other.len == 2; let seen: str = {read.replace('KEPT', 'k')}; expect seen == \"{LONG}\" }}, None => expect false }}"
    own = 'var q = Q { a: "' + LONG + '" }'
    other = f'var b: Vec<String> = ["{LONG}"]'
    var = f"var kept: Option<{real}> = None"
    call = f"kept = keeps(q{B})"
    if keeper == "past itself":
        lines = f"{other}; {var}; {{ {own}; {call} }}; {shown}"
    elif keeper == "past the other":
        lines = f"{own}; {var}; {{ {other}; {call} }}; {shown}"
    else:
        lines = f"{own}; {other}; {var}; {call}; {shown}"
    text += f"fn all() needs Alloc {{ {lines} }}\n"
    for name in ("S", "Q", "ask", "more", "keeps", "all"):
        text = re.sub(rf"(?<![\w.]){name}(?!\w)", f"{name}{k}", text)
    return text.replace("run(, ", "run("), f"all{k}"


def run(args, path):
    done = subprocess.run([DREAM, *args, str(path)], capture_output=True, text=True, errors="replace", timeout=170, env={**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "text"})
    return done.returncode, done.stdout + done.stderr


def written(path, left):
    text, at = HEAD, []
    for k, (code, call) in left.items():
        start = text.count("\n") + 1
        text += code + f'test "{k}" {{ provide Alloc = Heap {{}}; {call}() }}\n'
        at.append((start, text.count("\n"), k))
    path.write_text(text + "fn main() {}\n")
    return at


def judge(item):
    name, group = item
    path = KEEP / f"{name}.dream"
    left, of, refused, faults = {k: program(k, c) for k, c in group}, dict(group), {}, []
    while True:
        at = written(path, left)
        status, said = run(["check", "--no-cache"], path)
        found = {}
        for block in re.split(r"(?m)^(?=error\[)", said):
            if m := re.match(r"error\[(\w+)\]: (.*)\n\s*--> \S*?:(\d+):\d+", block):
                for a, b, k in at:
                    if a <= int(m[3]) <= b:
                        found.setdefault(k, f"{m[1]} {m[2]}")
        if status == 0:
            break
        if not found:
            return refused, [("WRONG", None, name, said[-400:])]
        refused.update(found)
        left = {k: v for k, v in left.items() if k not in found}
    for mode in MODES if left else []:
        status, said = run(["test", "--no-cache", mode], path)
        if status == 0:
            continue
        for k, v in left.items():
            one = KEEP / f"one-{k}{mode}.dream"
            written(one, {k: v})
            status, said = run(["test", "--no-cache", mode], one)
            if status == 0:
                one.unlink()
                continue
            leaks = "never given back" in said and not re.search(r"fatal|expected|expect ", said)
            faults.append(("LEAK" if leaks else "WRONG", of[k], str(one), said[-300:]))
    path.unlink()
    return refused, faults


def main():
    every = list(enumerate(cases()))
    if len(sys.argv) > 2 and sys.argv[1] == "show":
        k, case = every[int(sys.argv[2])]
        print(case)
        print(program(k, case)[0])
        return
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    here = every[part::of]
    KEEP.mkdir(parents=True, exist_ok=True)
    refused, faults = {}, []
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS") or 6)) as pool:
        for r, f in pool.map(judge, [(f"{part}-{i}", here[i:i + SIZE]) for i in range(0, len(here), SIZE)]):
            refused.update(r)
            faults += f
    wrong = [f for f in faults if f[0] == "WRONG"]
    print(f"{len(here)} programs: {len(refused)} refused, {len(wrong)} WRONG, {len(faults) - len(wrong)} leaks")
    for what, those in (("WRONG", wrong), ("LEAK", [f for f in faults if f[0] != "WRONG"])):
        for i in range(8 * bool(those)):
            print(what, collections.Counter(f[1][i] for f in those if f[1]).most_common(9))
        for f in those[:int(os.environ.get("SHOW") or 3)]:
            print("   ", *f)
    if os.environ.get("WHY"):
        right = [(k, c) for k, c in here if c[5] == "not at all" and c[2] in ("itself", "another", "made") and k in refused]
        print(f"kept no longer than it may be, and refused: {len(right)} of {sum(c[5] == 'not at all' and c[2] != 'an inner Heap' for _, c in here)}")
        for (c, w), n in collections.Counter(((c[:2] + (c[2],)), re.sub(r"`[^`]*`", "..", refused[k])[:120]) for k, c in right).most_common(30):
            print(n, c, w)
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
