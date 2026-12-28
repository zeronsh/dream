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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-empty-names-"))
JOBS = int(os.environ.get("JOBS") or 4)
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug --release --small --interp").split()
CASES = int(os.environ.get("CASES") or 40)

HEAD = """use std.refs.Ref
use std.task.{Cancelled, Task, TaskIo}

enum Bad { No }
struct Two<T> { it: T, name: String }
enum Way { One(Vec<usize>), Two(String, Vec<usize>), Three }
trait Shape {
    fn area(self) -> usize
    fn grow(mut self)
}
struct Square { l: Vec<usize> }
impl Shape for Square { fn area(self) -> usize { sum(self.l) }  fn grow(mut self) { self.l[0] += 1 } }

fn sum(l: [usize]) -> usize { var s = 0usize; for x in l { s += x }; s }
@noinline fn list(n: usize) -> Vec<usize> needs Alloc { [n + 3; n % 5 + 3] }
@noinline fn text(n: usize) -> String needs Alloc { "a text that needs a block of its own {n}" }
@noinline fn dirty(n: usize) -> usize {
    var a = [0x4141_4141_4141usize; 90]
    var s = 0usize
    for i in 0..90 { a[i] = a[i] | n; s = s ^ a[i] }
    s & 1
}
fn noted(n: usize, open: Ref<usize>) -> Iter<usize> {
    open.set(open.get() + 1)
    defer open.set(open.get() - 1)
    yield n + 1
    yield n + 2
    yield n + 3
}
fn held(n: usize, open: Ref<usize>) -> Iter<usize> needs Alloc {
    open.set(open.get() + 1)
    defer open.set(open.get() - 1)
    let all = list(n)
    for x in all { yield x }
}
fn way(n: usize) -> Way needs Alloc { if n % 3 == 0 { Way.One(list(n)) } else if n % 3 == 1 { Way.Two(text(n), list(n)) } else { Way.Three } }
fn of_way(w: Way) -> usize { match w { Way.One(l) => sum(l), Way.Two(t, l) => t.len + sum(l), Way.Three => 5 } }
fn may<T>(move x: T, n: usize) -> T fails Bad { if n > 2 { fail Bad.No }; x }
@noinline fn through<T>(move x: T) -> T { x }
fn runs(f: once fn() -> usize) -> usize { f() }
@noinline fn may_run(f: once fn() -> usize, n: usize) -> usize { if n > 1 { f() } else { 4 } }
"""
KINDS = {
    "iterator": ("noted(N, open)", "(x.next() else { 0 })", "_ = x.next()"),
    "iterator with a list": ("held(N, open)", "(x.next() else { 0 })", "_ = x.next()"),
    "list": ("list(N)", "sum(x)", "x.push(4)"),
    "text": ("text(N)", "x.len", 'x.push_str("more of it, much more")'),
    "pair": ("(list(N), text(N))", "(sum(x.0) + x.1.len)", "x.0.push(2)"),
    "struct": ("Two { it: noted(N, open), name: text(N) }", "((x.it.next() else { 0 }) + x.name.len)", "_ = x.it.next()"),
    "array": ("[list(N), list(N + 1)]", "(sum(x[0]) + sum(x[1]))", "x[1].push(7)"),
    "option": ("(if N % 2 == 0 { Some(list(N)) } else { None })", "(if x is Some(l) { sum(l) } else { 1 })", "x = None"),
    "enum": ("way(N)", "of_way(x)", "x = Way.Three"),
    "object": ("shape(N)", "x.area()", "x.grow()"),
    "number": ("(N * 3 + 1)", "x", "x += 2"),
}
TYPES = {"iterator": None, "iterator with a list": None, "list": "Vec<usize>", "text": "String", "pair": "(Vec<usize>, String)", "struct": None, "array": "[Vec<usize>; 2]", "option": "Option<Vec<usize>>", "enum": "Way", "object": "Box<any Shape>", "number": "usize"}


def make(kind, n):
    return re.sub(r"\bN\b", lambda _: n, KINDS[kind][0])


FILLS = {
    "straight": "x = M(k)",
    "if": "if k % 2 == 0 { x = M(k) } else { x = M(k + 1) }",
    "way out": "if k == 1 { R(7) }\nx = M(k)",
    "one arm leaves": "if k == 1 { x = M(k) } else if k == 2 { R(8) } else { x = M(3) }",
    "match": "match k { 0 => x = M(1), 1 => { x = M(4) }, _ => x = M(k) }",
    "loop": "loop { x = M(k); if k < 9 { break } }",
    "loop that leaves": "loop { if k == 2 { R(6) }; x = M(k); break }",
    "value of an if": "x = if k > 1 { M(k) } else { M(2) }",
    "value of a loop": "x = loop { break M(k) }",
    "through a function": "x = through(M(k))",
    "block": "x = { let extra = list(k); let made = M(sum(extra)); made }",
    "failure caught": "x = may(M(k), k) catch { _ => M(1) }",
    "failure leaves": "x = may(M(k), k) else { R(9) }",
}
USES = {
    "seen": "s += S",
    "changed": "G\ns += S",
    "nothing": "s += 1",
    "replaced": "x = M(k + 2)\ns += S",
    "seen and replaced": "s += S\nx = M(k + 2)\ns += S",
    "replaced in a loop": "for t in 0..3usize { s += S; x = M(k + t) }\ns += S",
    "replaced on one way": "if k > 1 { x = M(k + 5) }\ns += S",
    "moved": "{ var y = move x; s += SY }",
    "moved on one way": "if k > 1 { var y = move x; s += SY }",
    "moved and filled": "{ var y = move x; s += SY }\nx = M(k + 1)\ns += S",
    "moved on one way and filled": "if k > 1 { var y = move x; s += SY }\nx = M(k + 1)\ns += S",
    "closure": "s += runs(|| { S })",
    "closure that takes": "s += runs(move || { var x = move x; S })",
    "closure that may": "s += may_run(move || { var x = move x; S }, k)",
    "closure and filled": "s += may_run(move || { var x = move x; S }, k)\nx = M(k + 1)\ns += S",
    "leaves": "if k > 0 { R(s + 2) }\ns += S",
    "swapped": "var y = M(k + 3)\nswap(mut x, mut y)\ns += S * 3 + SY",
}
BETWEEN = {"nothing": "", "dirt": "s += dirty(k)", "rest": "PAUSE"}
PLACES = {
    "function": ("needs Alloc", "return V", ""),
    "in a loop": ("needs Alloc", "return V", ""),
    "closure": ("needs Alloc", "return V", ""),
    "iterator": ("needs Alloc", "{ yield V; return }", "yield 3"),
    "task": ("needs Alloc, Io", "return V", "Io.yield() else { return 77 }"),
    "nested name": ("needs Alloc", "return V", ""),
}


def cases():
    for i, (kind, fill, use, between, place) in enumerate(itertools.product(KINDS, FILLS, USES, BETWEEN, PLACES)):
        if between == "rest" and not PLACES[place][2] or re.search("noted|held", KINDS[kind][0]) and "move ||" in USES[use]:
            continue
        yield i, kind, fill, use, between, place


def body(kind, fill, use, between, place, is_empty):
    lines = "\n".join([FILLS[fill], BETWEEN[between], USES[use]])
    lines = re.sub(r"M\(((?:[^()]|\([^()]*\))*)\)", lambda m: make(kind, m[1] if m[1] in ("k",) or m[1].isdigit() else f"({m[1]})"), lines)
    lines = lines.replace("SY", re.sub(r"\bx\b", "y", KINDS[kind][1])).replace("G\n", KINDS[kind][2] + "\n")
    lines = re.sub(r"\bS\b", lambda _: KINDS[kind][1], lines)
    leave = PLACES[place][1]
    lines = re.sub(r"R\(((?:[^()]|\([^()]*\))*)\)", lambda m: leave.replace("V", m[1]), lines)
    lines = lines.replace("PAUSE", PLACES[place][2])
    begin = "var x" if is_empty else f"var x = {make(kind, '9')}"
    return [begin, *(l for l in lines.split("\n") if l)]


def function(name, case, is_empty):
    _, kind, fill, use, between, place = case
    lines = body(kind, fill, use, between, place, is_empty)
    needs = PLACES[place][0]
    text = "\n        ".join(lines)
    if place == "iterator":
        return f"fn {name}_of(k: usize, open: Ref<usize>) -> Iter<usize> {needs} {{\n        var s = 0usize\n        {text}\n        yield s\n}}\nfn {name}(k: usize, open: Ref<usize>) -> usize {needs} {{ var all = 0usize; for v in {name}_of(k, open) {{ all = all * 7 + v }}; all }}\n"
    if place == "in a loop":
        inner = "\n        ".join(lines)
        return f"fn {name}(k: usize, open: Ref<usize>) -> usize {needs} {{\n    var s = 0usize\n    for again in 0..2usize {{\n        {inner}\n        s += again\n    }}\n    s\n}}\n"
    if place == "closure":
        return f"fn {name}(k: usize, open: Ref<usize>) -> usize {needs} {{\n    let g = || {{\n        var s = 0usize\n        {text}\n        s\n    }}\n    g() * 100 + g()\n}}\n"
    if place == "nested name":
        return f"fn {name}(k: usize, open: Ref<usize>) -> usize {needs} {{\n    var s = 0usize\n    if k < 9 {{\n        {text}\n    }}\n    s += dirty(k)\n    s\n}}\n"
    return f"fn {name}(k: usize, open: Ref<usize>) -> usize {needs} {{\n        var s = 0usize\n        {text}\n        s\n}}\n"


def test(case):
    i, *_, place = case
    begin = "provide Io = TaskIo.new()\n    " if "Io" in PLACES[place][0] else ""
    call = lambda f: f"Io.wait(Io.spawn(|| {f}(k, open)))" if place == "task" else f"{f}(k, open)"
    return f"""test "c{i}" {{
    let open = Ref.new(0usize)
    for k in 0..5usize {{
        provide Alloc = Heap {{}}
        {begin}let (a, b) = ({call(f'a{i}')}, {call(f'b{i}')})
        expect a == b
        expect open.get() == 0
    }}
}}
"""


def program(some):
    text = HEAD + "fn shape(n: usize) -> Box<any Shape> needs Alloc { Box(Square { l: list(n) }) }\n"
    for case in some:
        text += function(f"a{case[0]}", case, True) + function(f"b{case[0]}", case, False) + test(case)
    return text


def run(command, path):
    got = subprocess.run([DREAM, *command, str(path)], capture_output=True, stdin=subprocess.DEVNULL, env={**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short", "DREAM_CLOSES": "always"})
    return got.returncode, (got.stdout + got.stderr).decode(errors="replace")


def owner_of(text, line):
    for l in reversed(text.split("\n")[:line]):
        m = re.match(r'(?:fn|test) "?[abc](\d+)', l)
        if m:
            return int(m[1]), l
    return None, ""


def one(job):
    n, some = job
    path = KEEP / f"p{n}.dream"
    refused, wrong, told = {}, [], collections.Counter()
    while some:
        text = program(some)
        path.write_text(text)
        code, said = run(["check", "--no-cache"], path)
        found = re.findall(r":(\d+):\d+: error (E\d+): (.*)", said)
        if not found:
            if code:
                return n, refused, [("check", said[-600:], None)], told
            break
        places = []
        for l in said.split("\n"):
            head, more = re.search(r":(\d+):\d+: error (E\d+): (.*)", l), re.match(r"\s+also at (.*)", l)
            if re.search(r": warning W\d+", l):
                places.append(None)
            if head:
                places.append(head.groups())
            elif more and places[-1]:
                places += [(at.split(":")[0], *places[-1][1:]) for at in more[1].split(", ") if at[:1].isdigit()]
        for line, number, why in filter(None, places):
            i, where = owner_of(text, int(line))
            if i is None:
                return n, refused, [("check", said[:600], None)], told
            kept = refused.setdefault(i, (number, why, where))
            if where.startswith("fn b") and kept[2].startswith("fn a"):
                refused[i] = (number, why, where)
        some = [c for c in some if c[0] not in refused]
    for line, name in re.findall(r":(\d+):\d+: warning W0526: the memory of (`\w+`)", said) if some else []:
        told[name] += 1
    for mode in MODES if some else []:
        code, said = run(["test", "--no-cache", mode], path)
        if code or "FAILED" in said:
            wrong.append((mode, said[-1500:] if "FAILED" not in said else said[said.index("FAILED"):][:1500], [c for c in some if f"FAILED c{c[0]}\n" in said]))
    return n, refused, wrong, told


def main():
    KEEP.mkdir(parents=True, exist_ok=True)
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    about = os.environ.get("ABOUT") or ""
    all_of_them = [c for c in cases() if about in " | ".join(c[1:]) and c[0] % of == part]
    jobs = [(n, all_of_them[at:at + CASES]) for n, at in enumerate(range(0, len(all_of_them), CASES))]
    refused, wrong, told, by = {}, [], collections.Counter(), {c[0]: c for c in all_of_them}
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for n, r, w, t in pool.map(one, jobs):
            refused |= r
            wrong += [(n, *x) for x in w]
            told += t
    only = {i: r for i, r in refused.items() if r[2].startswith("fn a")}
    print(len(all_of_them), "cases,", len(all_of_them) - len(refused), "run,", len(refused), "refused, of these", len(only), "only without a first value,", len(wrong), "wrong", dict(told))
    why = collections.defaultdict(list)
    for i, r in refused.items():
        why[r[2][3:4], r[0], re.sub(r"`[^`]*`", "..", r[1])[:100]].append(by[i])
    for key, some in sorted(why.items(), key=lambda x: -len(x[1]))[:int(os.environ.get("SHOW") or 12)]:
        print("   ", len(some), *key, "|", *some[0][1:])
    for n, mode, said, which in wrong[:6]:
        print("WRONG", f"p{n}.dream", mode, which, "\n" + said)
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
