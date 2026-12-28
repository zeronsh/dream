import collections
import concurrent.futures as cf
import itertools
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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-read-of-a-loop-"))
SIZE = 60
HEAD = """use std.alloc.Heap
struct Part { name: String, n: usize }
struct Outer { p: Part, l: Vec<usize> }
@noinline
fn part(k: usize) -> Part needs Alloc { Part { name: "{k} is the name of a part", n: k } }
@noinline
fn text(k: usize) -> String needs Alloc { "{k} is a text of its own" }
@noinline
fn list(k: usize) -> Vec<usize> needs Alloc { [k; 9] }
@noinline
fn maybe(k: usize) -> Option<Part> needs Alloc { if k > 90 { None } else { Some(part(k)) } }
@noinline
fn tried(k: usize) -> Part needs Alloc fails usize { if k > 90 { fail k }; part(k) }
fn lent_part(p: Part) -> Part needs Alloc { Part { name: p.name.clone(), n: p.n } }
fn of_part(p: Part) -> usize { p.n + p.name.len }
fn of_text(p: String) -> usize { var s = 0usize; for b in p.bytes() { s += b as usize }; s }
fn of_list(p: Vec<usize>) -> usize { var s = 0usize; for x in p { s += x }; s }
fn of_option(p: Option<Part>) -> usize { if p is Some(x) { of_part(x) } else { 5 } }
fn of_pair(p: (Part, Vec<usize>)) -> usize { of_part(p.0) + of_list(p.1) }
fn of_outer(p: Outer) -> usize { of_part(p.p) + of_list(p.l) }
fn same<T>(move x: T) -> T { x }
@noinline
fn beside(n: usize) -> usize needs Alloc { var s = 0usize; for i in 0..12usize { let t = text(n + i); s += of_text(t) }; s % 7 }
"""
KINDS = {
    "part": ("part(K)", "of_part", ["X.n + X.name.len", "of_part(X)", "{ let q = X.name.bytes(); q.len }", "if X.n > 2 { 3 } else { 4 }"]),
    "text": ("text(K)", "of_text", ["X.len", "of_text(X)", "X[2..].len", "\"{X}!\".len", "if X == \"3 is\" { 1 } else { 2 }"]),
    "list": ("list(K)", "of_list", ["X[1]", "of_list(X)", "X.len", "{ var s = 0usize; for q in X { s += q }; s }", "{ var s = 0usize; for q in X.iter().map(|w| w + 1) { s += q }; s }"]),
    "option": ("maybe(K)", "of_option", ["of_option(X)", "if X is Some(q) { q.n } else { 7 }", "(match X { Some(q) => q.name.len\n None => 3 })"]),
    "pair": ("(part(K), list(K + 1))", "of_pair", ["of_pair(X)", "X.0.n + X.1[2]", "X.1.len"]),
    "outer": ("Outer { p: part(K), l: list(K) }", "of_outer", ["of_outer(X)", "X.p.name.len", "X.l[3] + X.p.n"]),
}
TYPES = {"part": "Part", "text": "String", "list": "Vec<usize>", "option": "Option<Part>", "pair": "(Part, Vec<usize>)", "outer": "Outer"}
GIVES = {
    "made": "break MADE",
    "a name of the turn": "let v = MADE; break v",
    "moved name": "let v = MADE; break move v",
    "a name from outside": "break move held",
    "one of two": "if n > 3 { break MADE }; break move held",
    "at a later turn": "i += 1; if i > 2 { break MADE }",
    "later, a name beside": "i += 1; let o = list(i); if i > 2 { break MADE }; k += o[0]",
    "through a function": "break same(MADE)",
    "a branch": "break if n > 3 { MADE } else { held2 }",
    "a match": "break match n { 1 => MADE\n _ => OTHER }",
    "of a loop within": "break loop { let v = MADE; break move v }",
    "two loops": "loop { let o = list(2); if o[0] == 2 { break 'l MADE } }",
    "instead of another": "break replace(mut held, OTHER)",
    "last of a list": "var l: Vec<TYPE> = [OTHER, MADE]; break l.pop() else { break OTHER }",
    "one of a list": "let l = [OTHER, MADE]; if move l is [_, x] { break x }; break OTHER",
    "a block": "break { let o = list(4); k += o[1]; MADE }",
    "in a for": "for q in 0..3usize { if q == 1 { break 'l MADE } }",
    "caught": "_ = tried(n + 88) catch { _ => break MADE }; break OTHER",
}
PLACES = {
    "plain": "r += READ",
    "twice": "for _ in 0..2usize { r += READT }",
    "among": "r += of_list(list(3)) + READ + of_text(text(4))",
    "in a closure": "let f = || READT; r += f() + f()",
    "as a condition": "if (READ) > 1 { r += 5 }",
    "returned": "if n > 0 { return READ + k }",
}


def every():
    return [(k, read, g, p) for k, (_, _, reads) in KINDS.items() for read in reads for g in GIVES for p in PLACES]


def function(i, case, named):
    kind, read, gives, place = case
    make = KINDS[kind][0]
    made, other = make.replace("K", "n"), make.replace("K", "7")
    head = []
    body = GIVES[gives].replace("MADE", made).replace("OTHER", other).replace("TYPE", TYPES[kind])
    again = "READT" in PLACES[place]
    for name in ("held2", "held"):
        if re.search(rf"\b{name}\b", body):
            line = f"{'var' if 'mut held' in body else 'let'} {name} = {other}"
            body = f"{line}; {body}" if again and "i +=" not in body else body
            head += [] if again else [line]
    head.append("var k = 0usize")
    loop = f"'l: loop {{ {body} }}" if "'l" in body else f"loop {{ {body} }}"
    if "i +=" in body:
        loop = loop if not again else f"{{ var i = 0usize; {loop} }}"
        head += [] if again else ["var i = 0usize"]
    counts = "k +=" in body and place == "returned"
    may_run_twice = gives not in ("a name from outside", "one of two", "a branch", "instead of another") and "i +=" not in body and not counts
    got = f"{{ let whole = {loop}; {read.replace('X', 'whole')} }}" if named else read.replace("X", f"({loop})" if again and loop[0] == "{" else loop, 1)
    if not named and read.count("X") > 1:
        got = " + ".join(x.replace("X", loop, 1) for x in read.split(" + ")) if may_run_twice else read.split(" + ")[0].replace("X", loop)
        got = f"({got})"
    if named and read.count("X") > 1 and not may_run_twice:
        got = f"{{ let whole = {loop}; {read.replace('X', 'whole').split(' + ')[0]} }}"
    work = PLACES[place].replace("READT", got).replace("READ", got)
    return f"@noinline\nfn {'named' if named else 'direct'}{i}(n: usize) -> usize needs Alloc {{ var r = 0usize; {'; '.join(head)}; {work}; r + beside(n) * 0 + k * 0 }}\n"


def run(text, name, *how, **env):
    path = KEEP / name
    path.write_text(text)
    got = subprocess.run([DREAM, *how, "--no-cache", str(path)], capture_output=True, stdin=subprocess.DEVNULL, timeout=300, env={**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short", **env})
    return got.returncode, (got.stdout + got.stderr).decode(errors="replace")


def judge(job):
    k, cases = job
    refused, faults = {}, []
    while cases:
        text, lines = HEAD, []
        for i, case in cases:
            for named in (False, True):
                more = function(i, case, named)
                lines.append((text.count("\n") + 1, text.count("\n") + more.count("\n"), i))
                text += more
        calls = "".join(f'    provide Alloc = Heap {{}}\n' if n == 0 else "" for n in range(1))
        tests = "".join(f'test "{i}" {{\n    provide Alloc = Heap {{}}\n    for n in 1..6usize {{ expect direct{i}(n) == named{i}(n) }}\n}}\n' for i, _ in cases)
        main = "fn main() needs Out {\n" + calls + "".join(f'    for n in 1..6usize {{ if direct{i}(n) != named{i}(n) {{ Out.println("OTHER {i}") }} }}\n' for i, _ in cases) + '    Out.println("done")\n}\n'
        code, said = run(text + tests + main, f"{k}.dream", "check")
        bad = {i for line in re.findall(r"\.dream:(\d+):\d+: error", said) for a, b, i in lines if a <= int(line) <= b}
        if bad:
            for i in bad:
                at = next((a, b) for a, b, x in lines if x == i)
                refused[i] = next((m[1] for m in re.finditer(r"\.dream:(\d+):\d+: error (.*)", said) if any(a <= int(m[0].split(":")[1]) <= b for a, b, x in lines if x == i)), "?")
            cases = [c for c in cases if c[0] not in bad]
            continue
        if "error" in said:
            return refused, [("check", -1, "NO PROGRAM", said[:300])]
        for how, env in ((("test",), {}), (("test",), {"DREAM_CLOSES": "never"}), (("run", "--debug"), {"DREAM_CLOSES": "always"}), (("run", "--debug"), {}), (("run", "-O"), {}), (("run", "--small"), {}), (("run", "--interp"), {})):
            code, said = run(text + tests + main, f"{k}.dream", *how, **env)
            mode = " ".join(how) + str(env or "")
            if how[0] == "test":
                faults += [(mode, int(i), "FAILED", said[:200]) for i in re.findall(r"^FAILED (\d+)", said, re.M)]
                if code and "FAILED" not in said:
                    faults.append((mode, -1, "CRASH", said[-200:]))
            else:
                faults += [(mode, int(i), "OTHER", "") for i in set(re.findall(r"^OTHER (\d+)", said, re.M))]
                if code or "done" not in said:
                    faults.append((mode, -1, "CRASH", str(k) + said[-200:]))
        return refused, faults
    return refused, faults


def main():
    all_ = list(enumerate(every()))
    if len(sys.argv) > 2 and sys.argv[1] == "show":
        i, case = all_[int(sys.argv[2])]
        print(HEAD + function(i, case, False) + function(i, case, True) + f'fn main() needs Out {{ provide Alloc = Heap {{}}; for n in 1..6usize {{ Out.println("{{direct{i}(n)}} {{named{i}(n)}}") }} }}\ntest "it" {{ provide Alloc = Heap {{}}; for n in 1..6usize {{ expect direct{i}(n) == named{i}(n) }} }}')
        return
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    chosen = [x for x in random.Random(1).sample(all_, len(all_)) if (os.environ.get("ABOUT") or "") in ", ".join(x[1])][part::of]
    KEEP.mkdir(parents=True, exist_ok=True)
    refused, faults = {}, []
    with cf.ThreadPoolExecutor(int(os.environ.get("JOBS") or 6)) as pool:
        for r, f in pool.map(judge, [(k, chosen[k:k + SIZE]) for k in range(0, len(chosen), SIZE)]):
            refused.update(r)
            faults += f
    of_case = dict(all_)
    print({"combinations": len(chosen), "refused": len(refused)}, dict(collections.Counter((f[0], f[2]) for f in faults)))
    for k, title in enumerate(("kind", "read", "gives", "place")):
        print("   ", title, collections.Counter(of_case[f[1]][k] for f in faults if f[1] >= 0).most_common(8), "| refused", collections.Counter(of_case[i][k] for i in refused).most_common(6))
    for f in faults[:int(os.environ.get("SHOW") or 6)]:
        print("   ", f[0], f[1], of_case.get(f[1]), f[2], f[3])
    for why, n in collections.Counter(re.sub(r"`[^`]*`", "..", w)[:110] for w in refused.values()).most_common(8):
        print(n, "refused", why, [i for i, w in refused.items() if re.sub(r"`[^`]*`", "..", w)[:110] == why][:3])
    sys.exit(bool(faults))


if __name__ == "__main__":
    main()
