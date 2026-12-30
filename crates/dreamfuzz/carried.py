import collections
import concurrent.futures
import os
import pathlib
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
os.environ.setdefault("DREAM_VERIFY", "1")

HERE = pathlib.Path(__file__).resolve().parent
MODES = {"--debug": 1, "-O": 2}
FUNCTIONS = int(os.environ.get("FUNCTIONS") or 5)
WITHOUT = (os.environ.get("CASES_WITHOUT") or "").split(",")
LENT = """@trusted

use std.alloc.{Heap, InHeap, in_heap}
use std.intrinsics.int_to_ptr
use std.rt.map_plain

pub fn lent() -> InHeap {
    let at = map_plain(65536)
    int_to_ptr<Heap>(at).store(Heap {})
    in_heap(at)
}
"""
HEAD = """use counting.{Counting, Ledger, ledger}
use lent.lent
use std.alloc.{Arena, Heap, SharedArena, SharedHeap}
use std.btree.BTree
use std.task.{TaskIo, Tasks}
use std.thread.threads
use std.sync.Atomic
use std.time.millis

struct Two { name: String, all: Vec<String>, n: usize }
struct Has<F> { f: F, n: usize }
enum Way<F> { None, One(F), Both(F, String) }

trait Seen { fn seen(self) -> usize }
@noinline
fn sum(s: str) -> usize { var h = 7usize; for b in s.bytes() { if b > 127 { panic("reads what was given back") }; h = (h * 31 + b as usize) % 1000003 }; h }
impl Seen for String { fn seen(self) -> usize { sum(self) } }
impl Seen for Vec<usize> { fn seen(self) -> usize { var h = self.len; for x in self { if x > 1000000 { panic("reads what was given back") }; h = (h * 7 + x) % 1000003 }; h } }
impl Seen for Vec<String> { fn seen(self) -> usize { var h = self.len; for x in self { h += sum(x) }; h } }
impl Seen for Two { fn seen(self) -> usize { sum(self.name) + self.all.seen() + self.n } }
impl Seen for BTree<usize, String> { fn seen(self) -> usize { var h = 3usize; for (k, v) in self.iter() { h = (h * 3 + k + sum(v)) % 1000003 }; h } }
impl Seen for Map<String, usize> { fn seen(self) -> usize { var h = 0usize; for (k, v) in self.iter() { h += sum(k) + v }; h } }
impl Seen for String? { fn seen(self) -> usize { if self is Some(s) { sum(s) } else { 2 } } }

@noinline
fn text(n: usize) -> String needs Alloc { "a text with a number {n} in it" }
@noinline
fn list(n: usize) -> Vec<usize> needs Alloc { [n; n % 5 * 40 + 1] }
fn large(n: usize) -> Vec<usize> needs Alloc { [n; 20000 + n] }
fn texts(n: usize) -> Vec<String> needs Alloc { [text(n), text(n + 1)] }
fn two(n: usize) -> Two needs Alloc { Two { name: text(n), all: texts(n + 2), n } }
fn tree(n: usize) -> BTree<usize, String> needs Alloc { var t: BTree<usize, String> = BTree.new(); for i in 0..n + 9 { t.insert(i * 3, text(i)) }; t }
fn map(n: usize) -> Map<String, usize> needs Alloc { var m: Map<String, usize> = Map.new(); for i in 0..n + 3 { m.insert(text(i), i) }; m }
fn maybe(n: usize) -> String? needs Alloc { if n % 4 == 3 { None } else { Some(text(n)) } }
fn takes<T: Seen>(move x: T) -> usize { x.seen() }
fn takes_too<T: Seen>(move x: T) -> usize needs Alloc { x.seen() + text(3).len }
fn same<F>(move f: F) -> F { f }
fn same_too<F>(move f: F) -> F needs Alloc { let n = text(1).len; if n == 0 { panic("empty") }; f }
fn first<F, G>(move f: F, move g: G) -> F { f }
fn drops<F>(move f: F) -> usize { 3 }
fn drops_too<F>(move f: F) -> usize needs Alloc { text(4).len }
fn runs(f: fn() -> usize) -> usize { f() }
fn runs_once(f: once fn() -> usize) -> usize { f() }
fn runs_owned(move f: move fn() -> usize) -> usize { f() }
@noinline
fn runs_owned_too(move f: move fn() -> usize) -> usize needs Alloc { f() + text(5).len }
fn runs_owned_down(move f: move fn() -> usize) -> usize needs Alloc { let t = text(6); runs_owned_too(move f) + t.len }
fn drops_owned(move f: move fn() -> usize) -> usize needs Alloc { text(7).len }
fn gives_owned(move f: move fn() -> usize) -> (move fn() -> usize) needs Alloc { let n = text(8).len; if n == 0 { panic("empty") }; f }
struct Keeper { all: Vec<move fn() -> usize> }
impl Keeper { fn add(mut self, move f: move fn() -> usize) needs Alloc { self.all.push(move f) } }
struct Store<A> { alloc: A, n: usize }
fn boxes(move f: move fn() -> usize) -> Has<move fn() -> usize> { Has { f: move f, n: 2 } }
fn noise(n: usize) -> usize needs Alloc { var k = 0usize; for i in 0..n { k += text(i).len + list(i).len }; k }
"""
BESIDE = ["same", "same_too", "first", "drops", "drops_too", "runs", "runs_once", "runs_owned", "runs_owned_too", "runs_owned_down", "drops_owned", "gives_owned", "boxes", "noise"]


def beside(line):
    begin = re.match(r"fn (\w+)(?:<(.*?)>)?\((.*)$", line)
    if not begin or begin[1] not in BESIDE:
        return ""
    name, generics, rest = begin.groups()
    head, body = rest.split("{ ", 1) if name != "boxes" else rest.split(" { ", 1)
    ticks = "q.tick(text(2)); " if "needs Alloc" in head else "q.tick(\"k\"); "
    return f"fn {name}_beside<{generics + ', ' if generics else ''}Q: Ticks>(mut q: Q, {head.rstrip()} {{ {ticks}{body}\n"


HEAD += """trait Ticks { fn tick(mut self, s: str); fn again(mut self, s: str) { self.tick(s) } }
struct Tick { n: usize }
impl Ticks for Tick { fn tick(mut self, s: str) { self.n += sum(s) % 7 } }
""" + "".join(beside(l) for l in HEAD.splitlines())
KINDS = {"list": "list(N)", "large": "large(N)", "text": "text(N)", "texts": "texts(N)", "tree": "tree(N)", "map": "map(N)", "struct": "two(N)", "maybe": "maybe(N)", "closure": None, "owned": None}
ONCE = {
    "called": "got += CL()",
    "named": "let F = CL\nif YES { got += F() }",
    "var": "var F = CL\nif YES { got += F() }",
    "block": "{ let F = CL\nif YES { got += F() } }",
    "let go": "let _ = CL",
    "never": "let F = CL",
    "given": "got += runs_once(CL)",
    "given by name": "let F = CL\ngot += runs_once(F)",
    "moved": "let F = CL\nlet G = move F\nif YES { got += G() }",
    "on one way": "let F = CL\nlet G = if YES { Some(move F) } else { None }\nif move G is Some(h) { got += h() }",
    "loop": "for i in 0..2usize { let F = CL\nif YES { got += F() + i }\nbreak }",
    "struct": "let F = Has { f: CL, n: 1 }\nif YES { got += (F.f)() }",
    "struct apart": "let F = Has { f: CL, n: 1 }\nif YES { let Has { f, n } = move F\ngot += f() + n }",
    "tuple": "let (F, G) = (CL, 3)\nif YES { got += F() + G }",
    "tuple whole": "let F = (CL, text(k))\ngot += F.1.len",
    "tuple part": "let F = (CL, text(k))\nif YES { got += (F.0)() }",
    "option": "let F = Some(CL)\nif YES { if move F is Some(f) { got += f() } }",
    "option emptied": "var F = Some(CL)\nif YES { F = None }",
    "option taken": "var F = Some(CL)\nif YES { if F.take() is Some(f) { got += f() } }",
    "enum": "let F = Way.One(CL)\nif YES { match move F { One(f) => { got += f() }, Both(f, _) => { got += f() }, None => {} } }",
    "enum with a text": "let F = Way.Both(CL, text(k))\nif YES { match move F { One(f) => { got += f() }, Both(f, t) => { got += f() + t.len }, None => {} } }",
    "list": "var F: Vec<_> = []\nF.push(CL)\nif YES { if F.pop() is Some(f) { got += f() } }",
    "list walked": "var F: Vec<_> = []\nF.push(CL)\nif YES { for f in move F { got += f() } }",
    "array": "for f in [CL].into_iter() { if YES { got += f() } }",
    "returned": "let F = same(CL)\nif YES { got += F() }",
    "returned too": "let F = same_too(CL)\nif YES { got += F() }",
    "returned by name": "let F = CL\nlet G = same(move F)\nif YES { got += G() }",
    "returned in a struct": "let F = same(Has { f: CL, n: 1 })\nif YES { got += (F.f)() }",
    "first": "let F = first(CL, text(k))\nif YES { got += F() }",
    "second": "let F = first(text(k), CL)\ngot += F.len",
    "dropped": "got += drops(CL)",
    "dropped too": "got += drops_too(CL)",
    "dropped by name": "let F = CL\ngot += drops_too(move F)",
    "dropped in a struct": "got += drops_too(Has { f: CL, n: 1 })",
    "dropped in a tuple": "got += drops_too((CL, text(k)))",
    "inner": "let F = CL\nlet G = move || F()\nif YES { got += G() }",
    "inner returned": "let F = CL\nlet G = same(move || F())\nif YES { got += G() }",
    "deeper": "{\nprovide Alloc = DEEPER\nlet F = CL\nlet t = text(k)\nif YES { got += F() + t.len }\n}",
    "deeper returned": "{\nprovide Alloc = DEEPER\nlet F = same(CL)\nlet t = text(k)\nif YES { got += F() + t.len }\n}",
    "out of a block": "let F = { let q = text(k)\nlet G = CL\ngot += q.len\nmove G }\nif YES { got += F() }",
    "in a task": "provide Io = TaskIo.new()\nlet T = Io.spawn(CL)\ngot += Io.wait(move T)",
    "in a task by name": "provide Io = TaskIo.new()\nlet F = CL\nlet T = Io.spawn(F)\ngot += Io.wait(move T)",
    "in a cancelled task": "provide Io = TaskIo.new()\nlet T = Io.spawn(CL)\nIo.cancel(T)\ngot += Io.wait(move T)",
    "in a task of a struct": "provide Io = TaskIo.new()\nlet F = Has { f: CL, n: 1 }\nlet T = Io.spawn(F.f)\ngot += Io.wait(move T)",
    "in a scope": "provide Io = TaskIo.new()\nIo.scope(|mut t| { let F = CL\nt.spawn(move || { seen.add(F()) }) })",
    "in a thread": "threads(|mut t| { let F = CL\nt.start(move || { seen.add(F()) }) })",
    "in two threads": "threads(|mut t| { let F = CL\nt.start(move || { seen.add(F()) })\nt.start(|| { seen.add(2) }) })",
}
OFTEN = {
    "twice": "let F = CL\ngot += F() + F()",
    "lent": "let F = CL\ngot += runs(F) + runs(F)",
    "owned": "let F: move fn() -> usize = CL\nif YES { got += F() }",
    "owned given": "got += runs_owned(CL)",
    "owned given too": "got += runs_owned_too(CL)",
    "owned given down": "let F: move fn() -> usize = CL\ngot += runs_owned_down(move F)",
    "owned given away": "if YES { got += drops_owned(CL) }",
    "owned given back": "let F = gives_owned(CL)\nif YES { got += F() }",
    "owned given to a method": "var F = Keeper { all: [] }\nF.add(CL)\nif YES { got += F.all[0]() }",
    "returned and given": "let F = same(CL)\ngot += runs_owned_too(move F)",
    "owned given by a value": "let F = runs_owned_too\ngot += F(CL)",
    "owned given to a closure": "let F = |move f: move fn() -> usize| runs_owned_too(move f)\ngot += F(CL)",
    "returned and given inside": "let F = same(CL)\ngot += runs_owned_too(move || F())",
    "owned replaced": "var F: move fn() -> usize = CL\nF = move || 4\ngot += F()",
    "owned by name": "let F: move fn() -> usize = CL\ngot += runs_owned(move F)",
    "owned list": "var F: Vec<move fn() -> usize> = []\nF.push(CL)\nif YES { got += F[0]() }",
    "owned list too": "var F: Vec<move fn() -> usize> = []\nlet G: move fn() -> usize = CL\nF.push(move G)\nif YES { for f in F { got += f() } }",
    "owned returned": "let F: move fn() -> usize = CL\nlet G = same(move F)\nif YES { got += G() }",
    "owned dropped": "let F: move fn() -> usize = CL\ngot += drops_too(move F)",
    "owned struct": "let F: move fn() -> usize = CL\nlet G = Has { f: move F, n: 1 }\nif YES { got += (G.f)() }",
    "owned struct dropped": "let F: move fn() -> usize = CL\ngot += drops_too(Has { f: move F, n: 1 })",
    "owned kept": "let F = boxes(CL)\nif YES { got += (F.f)() }",
    "owned map": "var F: Map<usize, move fn() -> usize> = Map.new()\nF.insert(k, CL)\ngot += F.len",
    "owned option": "var F: (move fn() -> usize)? = Some(CL)\nif YES { F = None }",
    "adapter": "for q in [1usize, 2].iter().map(ONE) { got += q }",
    "adapter left": "for q in [1usize, 2, 3].iter().map(ONE) { got += q\nif YES { break } }",
    "adapter kept": "let F = [1usize, 2].iter().map(ONE)\nif YES { for q in F { got += q } }",
    "adapter returned": "let F = same([1usize, 2].iter().map(ONE))\nif YES { for q in F { got += q } }",
    "adapter dropped": "got += drops([1usize, 2].iter().map(ONE))",
    "adapter dropped too": "let F = [1usize, 2].iter().map(ONE)\ngot += drops_too(move F)",
    "adapters": "for q in [1usize, 2].iter().map(ONE).filter(|x| x > 3).take(1) { got += q }",
    "walked list": "for q in texts(k).into_iter().map(TEXT) { got += q }",
}
GIVEN = {"owned given too", "owned given down", "owned given away", "owned given back", "owned given to a method", "returned and given", "owned given by a value", "owned given to a closure", "returned and given inside"}
ON_THREADS = {"in a thread", "in two threads"}
INNER = {"counting": "Counting.new(b)", "heap": "Heap {}", "arena": "Arena {}", "shared heap": "SharedHeap {}", "shared arena": "SharedArena.new()", "lent": "lent()"}
SHARED = ["counting", "shared heap", "shared arena"]


class Carried:
    def __init__(self, r):
        self.r = r
        self.names = 0

    def name(self, of):
        self.names += 1
        return f"{of}{self.names}"

    def value(self):
        r = self.r
        kind = r.choice([k for k in KINDS if k not in WITHOUT])
        v, n = self.name("v"), f"k + {r.randrange(9)}"
        if KINDS[kind]:
            return v, kind, f"let {v} = {KINDS[kind].replace('N', n)}"
        w, (made, of) = self.name("w"), r.choice([(KINDS[k], k) for k in ["list", "text", "tree", "map", "struct"]])
        shown = ": move fn() -> usize" if kind == "owned" else ""
        return v, kind, f"let {w} = {made.replace('N', n)}\nlet {v}{shown} = move || {w}.seen()"

    def closure(self, values, many):
        r = self.r
        parts, moves = [], True
        takes_one = False
        for v, kind, _ in values:
            if kind in ("closure", "owned"):
                parts.append(f"{v}()")
            elif not many and r.random() < 0.5:
                takes_one = True
                taken = f"{r.choice(['takes', 'takes_too'])}(move {v})"
                parts.append(f"if k == {r.randrange(3)} {{ {taken} }} else {{ 5 }}" if r.random() < 0.2 else taken)
            else:
                parts.append(f"{v}.seen()")
        if takes_one and r.random() < 0.3:
            moves = False
        lets, shown = [], []
        if r.random() < 0.15:
            lets.append(f"let o = {r.choice(['text(k)', 'list(k)'])}; ")
            shown.append("o.seen()")
        for x in parts:
            if x[:3] == "if ":
                q = self.name("q")
                lets.append(f"let {q} = {x}; ")
                x = q
            shown.append(x)
        return moves, "".join(lets), " + ".join(shown) or "4"

    def function(self, i):
        r = self.r
        table = dict(ONCE) if r.random() < 0.6 else {**OFTEN}
        way = r.choice([w for w in table if w not in WITHOUT])
        many = way in OFTEN
        inner = r.choice(SHARED if way in ON_THREADS else list(INNER))
        if r.random() < 0.4:
            inner = "counting"
        outside = [self.value() for _ in range(r.choice([0, 1, 1, 2]))]
        inside = [self.value() for _ in range(r.choice([0, 0, 1]) if outside else 1)]
        between = [self.value() for _ in range(r.choice([0, 0, 0, 1]))]
        if way in GIVEN and r.random() < 0.7:
            inside, outside, between = inside + outside + between, [], []
        captured = outside + inside + between
        r.shuffle(captured)
        moves, lets, body = self.closure(captured, many)
        head = "move ||" if moves else "||"
        text = table[way]
        caller = r.choice(["", "", "plain", "generic"])
        if caller:
            text = re.sub(rf"(?<![.\w])({'|'.join(BESIDE)})\(", r"\1_beside(mut q, ", text)
        text = text.replace("CL", f"{head} {{ {lets}{body} }}").replace("ONE", f"move |i| {{ {lets}i + {body} }}").replace("TEXT", f"move |s| {{ {lets}s.len + {body} }}")
        text = re.sub(r"\bYES\b", r.choice(["k == 1", "k != 1", "k < 9"]), text)
        text = text.replace("DEEPER", INNER[r.choice(SHARED if way in ON_THREADS else list(INNER))].replace("(b)", "(c)"))
        for old in "FGT":
            text = re.sub(rf"\b{old}\b", self.name(old.lower()), text)
        lines = [v[2] for v in outside]
        middle = [f"provide Alloc = {INNER[inner]}"] + [v[2] for v in inside]
        if between:
            middle = [f"provide Alloc = {INNER[r.choice(SHARED)].replace('(b)', '(c)')}"] + [v[2] for v in between] + middle
        after = r.choice(["", "got += noise(3)", "let last = text(k)\ngot += last.len"])
        if caller:
            after = after.replace("noise(", "noise_beside(mut q, ") + r.choice(["", "\nq.tick(text(k + 1))", "\nq.again(text(k + 1))"])
        needs = "needs shared Alloc" if way in ON_THREADS else "needs Alloc"
        around = r.choice([[], [], ["provide Alloc = Counting.new(c)"], ["let store = Store { alloc: Counting.new(c), n: 1 }", "provide Alloc = store.alloc"]])
        lines = around + lines + ["var got = 0usize"]
        if r.random() < 0.5:
            again = [self.value() for _ in range(r.choice([1, 2]))]
            seen = " + ".join(f"{v}()" if kind in ("closure", "owned") else f"{v}.seen()" for v, kind, _ in again)
            lines += ["{"] + middle + [text, after, "}"] + [v[2] for v in again] + [f"got += {seen}", "got"]
        else:
            lines += middle + [text, after, "got"]
        generics, last = ("<Q: Ticks>", "Q") if caller == "generic" else ("", "Tick")
        return way in ON_THREADS, way + (", " + caller if caller else ""), f"@noinline\nfn way{i}{generics}(k: usize, b: Ledger, c: Ledger, seen: view Atomic<usize>, mut q: {last}) -> usize {needs} {{\n" + "\n".join(x for x in lines if x) + "\n}\n"

    def program(self, count):
        ways = [self.function(i) for i in range(count)]
        lines = ["let seen = Atomic.new(0usize)", "let (a, b, c) = (ledger(), ledger(), ledger())", "var x = 0usize"]
        rounds = []
        for i, (on_threads, way, _) in enumerate(ways):
            for outer in ["counting"] + self.r.sample([k for k in (SHARED if on_threads else INNER) if k != "counting"], 2):
                made = INNER[outer].replace("(b)", "(a)")
                lines.append(f"for k in 0..3usize {{\nvar r = 0usize\n{{ provide Alloc = {made}\nr = round{i}(k, b, c, seen) }}\nOut.println(\"way{i} {{k}} {{r}}\")\n}}")
            lines.append(f"{{ let p = a.count()\nif p > x {{ Out.println(\"LEFT way{i} {{p - x}}\") }}\nx = p }}")
            needs = "needs shared Alloc" if on_threads else "needs Alloc"
            rounds.append(f"@noinline\nfn round{i}(k: usize, b: Ledger, c: Ledger, seen: view Atomic<usize>) -> usize {needs} {{\nlet before = text(k)\nvar q = Tick {{ n: 0 }}\nlet r = way{i}(k, b, c, seen, mut q) + way{i}(k + 1, b, c, seen, mut q) + seen.load() + q.n\nlet after = text(k)\nif before.seen() != after.seen() {{ panic(\"reads what was given back\") }}\nr\n}}\n")
        return HEAD + "".join(w[2] for w in ways) + "".join(rounds) + "fn main() needs Out {\nprovide Alloc = Heap {}\n" + "\n".join(lines) + "\n}\n", [w[1] for w in ways]


def finished(command, folder, seconds=60):
    try:
        p = subprocess.run(command, cwd=folder, capture_output=True, stdin=subprocess.DEVNULL, timeout=seconds, env={**os.environ, "DREAM_DIAGNOSTICS": "text", "DREAM_WAITS_FOR_STD": "1"})
    except subprocess.TimeoutExpired:
        return "no end", b"", b""
    return p.returncode, p.stdout, p.stderr


def judged(dream, seed, home, count):
    folder = home / str(seed)
    folder.mkdir()
    shutil.copy(HERE / "counting.dream", folder / "counting.dream")
    (folder / "lent.dream").write_text(LENT)
    text, ways = Carried(random.Random(seed)).program(count)
    (folder / "main.dream").write_text(text)
    said, left, first = [], set(), None
    for way, times in MODES.items():
        out = "program" + way.strip("-")
        built = finished([dream, "build", "--no-cache", "-j1", "--accept-assume", way, "-o", out, "main.dream"], folder)
        if built[0]:
            code = re.search(rb"error (E\d+)|error\[(E\d+)", built[2])
            if not code:
                return "WRONG: the compiler stops", seed, built[2][-400:].decode(errors="replace"), ways
            shutil.rmtree(folder)
            return "refused " + (code[1] or code[2]).decode(), seed, built[2][:900].decode(errors="replace"), ways
        for _ in range(times):
            ran = finished([f"./{out}"], folder)
            if ran[0] != 0:
                return "WRONG: " + ("a second time or to another Alloc" if b"given back twice" in ran[2] or b"already has back" in ran[2] else "reads what was given back" if b"reads what" in ran[2] else f"ends with {ran[0]}"), seed, f"{way}: {ran[2][-600:].decode(errors='replace')}", ways
            shown = b"\n".join(x for x in ran[1].split(b"\n") if not x.startswith(b"LEFT"))
            if first is None:
                first = shown
            if shown != first:
                return "WRONG: differs", seed, way, ways
            left |= {x.decode() for x in ran[1].split(b"\n") if x.startswith(b"LEFT")}
        (folder / out).unlink()
    if left:
        told = finished([dream, "check", "--no-cache", "--leaks", "main.dream"], folder)
        lines = text.split("\n")
        begins = {n: i for i, x in enumerate(lines, 1) if (n := (re.match(r"fn (way\d+)[<(]", x) or [None, None])[1])}
        ends = {n: next(j for j in range(i, len(lines) + 1) if lines[j - 1] == "}") for n, i in begins.items()}
        at = {int(x) for x in re.findall(rb"(?:main\.dream:|, |at )(\d+):\d+", told[1] + told[2])}
        silent = sorted({x for x in left if not any(begins[x.split()[1]] <= n <= ends[x.split()[1]] for n in at)})
        if silent:
            return "stays without a word", seed, "; ".join(silent), ways
        shutil.rmtree(folder)
        return "stays and is named", seed, "", ways
    shutil.rmtree(folder)
    return "right", seed, "", ways


def main():
    if len(sys.argv) < 2:
        sys.exit("usage: carried.py COMPILER [SECONDS] [SEED]")
    dream = str(pathlib.Path(sys.argv[1]).resolve())
    seconds, seed = float(sys.argv[2]) if len(sys.argv) > 2 else 60, int(sys.argv[3]) if len(sys.argv) > 3 else random.randrange(1 << 30)
    home = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-carried-"))
    home.mkdir(parents=True, exist_ok=True)
    jobs, count = int(os.environ.get("JOBS") or os.cpu_count()), int(os.environ.get("PROGRAMS") or 1 << 60)
    shown = (os.environ.get("SHOW") or "WRONG").split(",")
    counts, per_way, until, at = collections.Counter(), collections.defaultdict(collections.Counter), time.time() + seconds, seed
    wrong = 0
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        waiting = set()
        while waiting or time.time() < until and at < seed + count:
            while len(waiting) < 2 * jobs and time.time() < until and at < seed + count:
                waiting.add(pool.submit(judged, dream, at, home, FUNCTIONS))
                at += 1
            done, waiting = concurrent.futures.wait(waiting, return_when=concurrent.futures.FIRST_COMPLETED)
            for x in done:
                what, n, said, ways = x.result()
                counts[what] += 1
                wrong += what.startswith("WRONG")
                for w in ways:
                    per_way[w][what] += 1
                if any(what.startswith(s) for s in shown):
                    print(f"{what} {home}/{n} {ways if len(ways) == 1 else ''}: {said}", flush=True)
    if os.environ.get("PER_WAY"):
        for w, c in sorted(per_way.items()):
            print(f"{w}: " + ", ".join(f"{n} {what}" for what, n in c.most_common()))
    print(f"seed {seed}: " + ", ".join(f"{n} {what}" for what, n in counts.most_common()))
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
