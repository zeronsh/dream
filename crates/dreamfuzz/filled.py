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

DREAM = os.environ.get("DREAM") or str(pathlib.Path(__file__).resolve().parents[2] / "target/fastrel/dream")
OLD = os.environ.get("OLD", "")
KEEP = pathlib.Path(tempfile.gettempdir()) / "dreamfuzz-filled"
CASES = 40
BAD = ("failed", "accepted", "only accepted now")
HEAD = """use std.alloc.{Arena, Heap}
use std.lock.Lock
use std.refs.Ref

struct Node { n: usize, tag: Ref<usize>, next: Ref<Node>? = None }

fn text(n: usize) -> String needs Alloc { "a text that is number {n}" }
fn node(n: usize) -> Ref<Node> needs Alloc { Ref.new(Node { n, tag: Ref.new(n * 10) }) }
fn list(n: usize) -> Lock<Vec<String>> needs Alloc { Lock.new([text(n)]) }
fn part(n: usize) -> Ref<[usize]> needs Alloc { Ref.new([n, n + 1, n + 2].to_vec().leak()) }
struct Shelf { p: [usize], n: usize }
fn shelf(n: usize) -> Ref<Shelf> needs Alloc { Ref.new(Shelf { p: [n, n + 1, n + 2].to_vec().leak(), n: 3 }) }
fn sum_of(s: str) -> usize { var t = 0usize; for b in s.bytes() { t = t *% 3 +% b as usize }; t % 1000 }
fn junk() -> usize { provide Alloc = Arena.new(1000); let a = "zzzzzzzzzzzzzzzzzzzzzzzzzz{7usize}"; let b = [99usize, 98, 97, 96].to_vec(); let c = "yyyyyyyyyyyyyyyyyyyyyyyy{a.len}"; a.len + b.len + c.len }
fn seen_node(x: Ref<Node>) -> usize { x.n + x.tag.get() + if x.next is Some(y) { y.n * 7 + y.tag.get() } else { 0 } }
fn seen_part(x: Ref<[usize]>) -> usize { let p = x.get(); var s = p.len; for v in p { s = s * 5 + v }; s }
fn seen_shelf(x: Ref<Shelf>) -> usize { var s = x.n; for v in x.p { s = s * 5 + v }; s }
fn seen_list(x: Lock<Vec<String>>) -> usize { x.read(|v| { var s = v.len; for t in v { s += sum_of(t) }; s }) }
"""
TYPES = {"node": "Ref<Node>", "list": "Lock<Vec<String>>", "part": "Ref<[usize]>", "shelf": "Ref<Shelf>"}


def number(n):
    t = 0
    for c in f"a text that is number {n}".encode():
        t = (t * 3 + c) % (1 << 64)
    return t % 1000


JUNK = 27 + 4 + 26


class Cell:
    def __init__(self, kind, n):
        self.kind, self.n, self.tag, self.next, self.texts = kind, n, n, None, [n]

    def seen(self):
        if self.kind in ("part", "shelf"):
            s = 3
            for n in self.texts:
                for v in (n, n + 1, n + 2):
                    s = s * 5 + v
            return s
        if self.kind == "list":
            return len(self.texts) + sum(map(number, self.texts))
        return self.n + self.tag * 10 + (self.next.n * 7 + self.next.tag * 10 if self.next else 0)


def set_to(cell, **what):
    for k, v in what.items():
        setattr(cell, k, v)
    return cell.n


def grown(cell, n):
    cell.texts = cell.texts + [n]
    return len(cell.texts)


def put_as(cell, texts):
    cell.texts = texts[:1]
    return texts[0]


def whole(cell, n):
    cell.n, cell.tag, cell.next = n, n, None
    return n


MADE = {
    "node": [
        ("x.n + x.tag.get()", False, False, lambda x, y: x.n + x.tag * 10),
        ("{ x.n += 3; x.n }", False, False, lambda x, y: set_to(x, n=x.n + 3)),
        ("{ x.next = None; x.n }", False, False, lambda x, y: set_to(x, next=None)),
        ("{ let all = [x, y].to_vec(); all[0].n + all.len }", True, False, lambda x, y: x.n + 2),
        ('{ let t = "{x.tag.get()}-{x.n}"; t.len }', True, False, lambda x, y: 1 + len(f"{x.tag * 10}{x.n}")),
        ("{ var w: Vec<Ref<Node>> = []; w.push(x); w.push(y); w[1].n }", True, False, lambda x, y: y.n),
        ("{ let c = x.get(); c.n + c.tag.get() }", False, False, lambda x, y: x.n + x.tag * 10),
        ("{ let z = node(8); z.next = Some(x); z.n + x.n }", True, False, lambda x, y: 8 + x.n),
        ("{ y.n += x.n; y.n }", False, False, lambda x, y: set_to(y, n=y.n + x.n)),
        ("{ x.next = Some(node(5)); x.n }", True, True, lambda x, y: set_to(x, next=Cell("node", 5))),
        ("{ x.tag = Ref.new(60); x.n }", True, True, lambda x, y: set_to(x, tag=6)),
        ("{ x.tag = y.tag; x.n }", False, None, lambda x, y: set_to(x, tag=y.tag)),
        ("{ x.tag.set(70); x.n }", False, False, lambda x, y: set_to(x, tag=7)),
        ("{ x.set(Node { n: 4, tag: Ref.new(40) }); x.n }", True, True, lambda x, y: whole(x, 4)),
        ("{ x.next = Some(y); x.n }", False, None, lambda x, y: set_to(x, next=y)),
        ("{ if x.next is None { x.next = Some(y) }; x.n }", False, None, lambda x, y: set_to(x, next=x.next or y)),
    ],
    "list": [
        ("x.read(|v| v.len)", False, False, lambda x, y: len(x.texts)),
        ("{ let c = x.read(|v| v.clone()); c.len }", True, False, lambda x, y: len(x.texts)),
        ("{ let c = x.read(|v| v[0].clone()); c.len }", True, False, lambda x, y: 23),
        ("x.read(|v| sum_of(v[0]))", False, False, lambda x, y: number(x.texts[0])),
        ("{ let c = text(3); x.read(|v| v.len + c.len) }", True, False, lambda x, y: len(x.texts) + 23),
        ("{ x.change(|mut v| v.push(text(3))); x.read(|v| v.len) }", True, True, lambda x, y: grown(x, 3)),
        ("{ let c = text(9); x.change(|mut v| v.push(c.clone())); x.read(|v| v.len) }", True, True, lambda x, y: grown(x, 9)),
    ],
    "part": [
        ("x.get()[1]", False, False, lambda x, y: x.texts[0] + 1),
        ("{ x.set(y.get()); x.get()[0] }", False, None, lambda x, y: put_as(x, y.texts)),
        ("{ let p = y.get(); if p.len > 2 { x.set(p) }; p[0] }", False, None, lambda x, y: put_as(x, y.texts)),
        ("{ let c = x.get().to_vec(); c[2] }", True, False, lambda x, y: x.texts[0] + 2),
        ("{ x.set([5usize, 6, 7].to_vec().leak()); x.get()[0] }", True, True, lambda x, y: put_as(x, [5])),
        ("{ y.set(x.get()); y.get()[0] }", False, False, lambda x, y: put_as(y, x.texts)),
    ],
    "shelf": [
        ("x.p[1]", False, False, lambda x, y: x.texts[0] + 1),
        ("{ x.p = y.p; x.p[0] }", False, None, lambda x, y: put_as(x, y.texts)),
        ("{ let all = y.get(); x.set(all); x.n }", False, None, lambda x, y: put_as(x, y.texts) * 0 + 3),
        ("{ x.set(Shelf { p: y.p[..], n: 3 }); x.n }", False, None, lambda x, y: put_as(x, y.texts) * 0 + 3),
        ("{ let c = x.p.to_vec(); c[2] + y.n }", True, False, lambda x, y: x.texts[0] + 5),
        ("{ y.p = x.p; y.p[0] }", False, False, lambda x, y: put_as(y, x.texts)),
        ("{ x.p = [5usize, 6, 7].to_vec().leak(); x.p[0] }", True, True, lambda x, y: put_as(x, [5])),
    ],
}
SHAPES = ["plain", "loop", "closure", "moved", "each", "method", "changing", "option", "tuple", "list", "slice", "record", "generic", "again", "each_other", "any", "service", "way", "given", "caught", "fold", "lazily", "yielded", "kept", "default", "failed"]
KINDS = [k for k in ["node", "node", "list", "part", "part", "shelf"] if k not in os.environ.get("WITHOUT", "").split()]
QUIET = ["shown", "equal", "less", "added"]
SHAPES = [s for s in (SHAPES + QUIET) if s not in os.environ.get("WITHOUT", "").split()]


class Case:
    def __init__(self, r, k):
        self.r, self.k, self.count, self.out = r, k, 0, []
        self.kind = r.choice(KINDS)
        self.t = TYPES[self.kind]
        body, needs, short, self.does = r.choice(MADE[self.kind])
        self.near = r.random() < 0.5
        self.wrong = self.near if short is None else short
        f = self.name("put")
        self.out.append(f"fn {f}(x: {self.t}, y: {self.t}) -> usize{self.needs(needs)} {{ {body} }}")
        self.after = []
        self.call, self.allocates = lambda x, y: f"{f}({x}, {y})", needs
        self.shapes = [r.choice(SHAPES) for _ in range(r.randint(0, 4))]
        for shape in self.shapes:
            self.wrap(shape)

    def name(self, stem):
        self.count += 1
        return f"{stem}{self.k}_{self.count}"

    def needs(self, allocates, more=""):
        all_ = [n for n in ["Alloc" if allocates else "", more] if n]
        return f" needs {', '.join(all_)}" if all_ else ""

    def wrap(self, shape):
        if shape in QUIET and self.allocates:
            shape = "plain"
        f, t, before, n = self.name("go"), self.t, self.call, self.needs(self.allocates)
        inner, both = before("x", "y"), f"x: {t}, y: {t}"
        call = lambda x, y: f"{f}({x}, {y})"
        add = self.out.append
        if shape == "plain":
            add(f"fn {f}({both}) -> usize{n} {{ {inner} }}")
        elif shape == "loop":
            add(f"fn {f}({both}) -> usize{n} {{ var r = 0usize; for i in 0..1usize {{ r += {inner} + i }}; r }}")
        elif shape == "closure":
            add(f"fn {f}({both}) -> usize{n} {{ let g = || {{ {inner} }}; g() }}")
        elif shape == "moved":
            add(f"fn {f}({both}) -> usize{n} {{ let g = move || {{ {inner} }}; g() }}")
        elif shape == "each":
            add(f"fn {f}({both}) -> usize{n} {{ var r = 0usize; [1usize].iter().each(|_| {{ r += {inner} }}); r }}")
        elif shape == "fold":
            add(f"fn {f}({both}) -> usize{n} {{ [1usize].iter().fold(0usize, |a, _| a + {inner}) }}")
        elif shape in ("method", "changing"):
            s = self.name("On")
            m = "mut " if shape == "changing" else ""
            add(f"struct {s} {{ x: {self.held()}, y: {self.held()}, calls: usize = 0 }}")
            add(f"impl {s} {{ fn go({m}self) -> usize{n} {{ {'self.calls += 1; ' if m else ''}{before('self.x', 'self.y')} }} }}")
            add(f"fn {f}({both}) -> usize{n} {{ {'var' if m else 'let'} s = {s} {{ x, y }}; s.go() }}")
        elif shape == "option":
            add(f"fn {f}(x: {self.held()}?, y: {t}) -> usize{n} {{ if x is Some(x) {{ {inner} }} else {{ 0 }} }}")
            call = lambda x, y: f"{f}(Some({x}), {y})"
        elif shape == "tuple":
            add(f"fn {f}(p: ({self.held()}, {self.held()})) -> usize{n} {{ {before('p.0', 'p.1')} }}")
            call = lambda x, y: f"{f}(({x}, {y}))"
        elif shape == "list":
            add(f"fn {f}(p: Vec<{self.held()}>) -> usize{n} {{ {before('p[0]', 'p[1]')} }}")
            call = lambda x, y: f"{f}([{x}, {y}].to_vec())"
            self.allocates = True
        elif shape == "slice":
            add(f"fn {f}(p: [{self.held()}]) -> usize{n} {{ {before('p[0]', 'p[1]')} }}")
            call = lambda x, y: f"{f}([{x}, {y}])"
        elif shape == "record":
            s = self.name("Both")
            add(f"struct {s} {{ x: {self.held()}, y: {self.held()} }}")
            add(f"fn {f}(p: {s}) -> usize{n} {{ {before('p.x', 'p.y')} }}")
            call = lambda x, y: f"{f}({s} {{ x: {x}, y: {y} }})"
        elif shape == "generic":
            add(f"fn {f}_with<T>(x: T, y: T, f: fn(T, T) -> usize{n}) -> usize{n} {{ f(x, y) }}")
            add(f"fn {f}({both}) -> usize{n} {{ {f}_with(x, y, |x, y| {inner}) }}")
        elif shape == "again":
            add(f"fn {f}_down({both}, n: usize) -> usize{n} {{ if n == 0 {{ {inner} }} else {{ {f}_down(x, y, n - 1) }} }}")
            call = lambda x, y: f"{f}_down({x}, {y}, 2)"
        elif shape == "each_other":
            add(f"fn {f}_even({both}, n: usize) -> usize{n} {{ if n == 0 {{ 0 }} else {{ {f}_odd(x, y, n - 1) }} }}")
            add(f"fn {f}_odd({both}, n: usize) -> usize{n} {{ if n == 0 {{ {inner} }} else {{ {f}_even(x, y, n - 1) }} }}")
            call = lambda x, y: f"{f}_even({x}, {y}, 3)"
        elif shape == "any":
            s = self.name("Does")
            add(f"trait {s}T {{ fn go(self) -> usize{n} }}")
            add(f"struct {s} {{ x: {self.held()}, y: {self.held()} }}")
            add(f"impl {s}T for {s} {{ fn go(self) -> usize{n} {{ {before('self.x', 'self.y')} }} }}")
            add(f"fn {f}_any(a: any {s}T) -> usize{n} {{ a.go() }}")
            add(f"fn {f}({both}) -> usize{n} {{ let s = {s} {{ x, y }}; {f}_any(s) }}")
        elif shape == "service":
            s = self.name("Offers")
            add(f"service {s} {{ fn go({both}) -> usize{n} }}")
            add(f"struct {s}By {{}}")
            add(f"impl {s} for {s}By {{ fn go(self, {both}) -> usize{n} {{ {inner} }} }}")
            add(f"fn {f}_asks({both}) -> usize{self.needs(self.allocates, s)} {{ {s}.go(x, y) }}")
            add(f"fn {f}({both}) -> usize{n} {{ provide {s} = {s}By {{}}; {f}_asks(x, y) }}")
        elif shape == "way":
            add(f"fn {f}({both}, n: usize) -> usize{n} {{ match n {{ 0 => 0, 1 => {inner}, _ => 9 }} }}")
            call = lambda x, y: f"{f}({x}, {y}, 1)"
        elif shape == "given":
            add(f"fn {f}_same(x: {t}) -> {t} {{ x }}" if self.kind == "node" else f"fn {f}_same(x: {t}) -> view {t} {{ x }}")
            add(f"fn {f}({both}) -> usize{n} {{ {before(f'{f}_same(x)', 'y')} }}")
        elif shape == "caught":
            add(f"fn {f}_may({both}) -> usize{n} fails usize {{ let r = {inner}; if r == 77777 {{ fail r }}; r }}")
            add(f"fn {f}({both}) -> usize{n} {{ {f}_may(x, y) catch {{ e => e }} }}")
        elif shape == "lazily":
            add(f"fn {f}({both}) -> usize{n} {{ [1usize].iter().map(|_| {inner}).sum() }}")
        elif shape == "yielded":
            add(f"fn {f}_all({both}) -> Iter<usize>{n} {{ yield {inner} }}")
            add(f"fn {f}({both}) -> usize{n} {{ var r = 0usize; for v in {f}_all(x, y) {{ r += v }}; r }}")
        elif shape == "kept":
            s = self.name("Keeps")
            add(f"struct {s} {{ f: move fn({t}, {t}) -> usize{n} }}")
            add(f"fn {f}_run(k: {s}, {both}) -> usize{n} {{ (k.f)(x, y) }}")
            add(f"fn {f}({both}) -> usize{n} {{ let k = {s} {{ f: move |x, y| {inner} }}; {f}_run(k, x, y) }}")
        elif shape == "default":
            s, h = self.name("Gives"), self.held()
            add(f"trait {s}T {{ fn first(self) -> {h}; fn other(self) -> {h}; fn go(self) -> usize{n} {{ {before('self.first()', 'self.other()')} }} }}")
            add(f"struct {s} {{ x: {h}, y: {h} }}")
            add(f"impl {s}T for {s} {{ fn first(self) -> {h} {{ self.x }}; fn other(self) -> {h} {{ self.y }} }}")
            add(f"fn {f}({both}) -> usize{n} {{ {s} {{ x, y }}.go() }}")
        elif shape == "failed":
            s = self.name("Why")
            add(f"struct {s} {{ x: {self.held()}, y: {self.held()} }}")
            add(f"struct {s}So {{ r: usize }}")
            add(f"impl From<{s}> for {s}So {{ fn from(move e: {s}) -> {s}So{n} {{ {s}So {{ r: {before('e.x', 'e.y')} }} }} }}")
            add(f"fn {f}_fails({both}) -> usize fails {s} {{ fail {s} {{ x, y }} }}")
            add(f"fn {f}_on({both}) -> usize{n} fails {s}So {{ {f}_fails(x, y)? }}")
            add(f"fn {f}({both}) -> usize{n} {{ {f}_on(x, y) catch {{ e => e.r }} }}")
        elif shape in QUIET:
            s, h = self.name("Of"), self.held()
            add(f"struct {s} {{ x: {h}, n: usize = 0 }}")
            runs = before("self.x", "other.x")
            if shape == "shown":
                add(f"struct {s}Two {{ x: {h}, y: {h} }}")
                add(f"impl Display for {s}Two {{ fn fmt(self, mut out: Fmt) {{ let r = {before('self.x', 'self.y')}; if r == 77777 {{ out.write(\"z\") }}; out.write(\"a\") }} }}")
                add(f"fn {f}({both}) -> usize needs Alloc {{ let s = {s}Two {{ x, y }}; let t = \"{{s}}\"; t.len }}")
                self.allocates = True
            elif shape == "added":
                add(f"impl Add for {s} {{ fn add(self, other: {s}) -> {s} {{ let n = {runs}; {s} {{ x: self.x, n }} }} }}")
                add(f"fn {f}({both}) -> usize {{ let a = {s} {{ x }}; let b = {s} {{ x: y }}; (a + b).n }}")
            else:
                add(f"impl Eq for {s} {{ fn eq(self, other: {s}) -> bool {{ {runs if shape == 'equal' else '1'} == 77777 }} }}")
                if shape == "less":
                    add(f"impl Ord for {s} {{ fn cmp(self, other: {s}) -> Ordering {{ if {runs} == 77777 {{ Greater }} else {{ Less }} }} }}")
                add(f"fn {f}({both}) -> usize {{ let a = {s} {{ x }}; let b = {s} {{ x: y }}; if a {'==' if shape == 'equal' else '>'} b {{ 9 }} else {{ 1 }} }}")
            if shape != "added":
                self.after.append(1)
        self.call = call

    def held(self):
        return self.t if self.kind == "node" else f"view {self.t}"

    def text(self):
        k, t, made = self.k, self.t, self.kind
        near = f"let y = {made}(3); " if self.near else ""
        short = "Arena.new(1000)" if self.r.random() < 0.8 else "Heap {}"
        self.expected = self.value()
        self.out.append(f"fn case{k}_short(x: {t}, far: {t}) -> usize {{ provide Alloc = {short}; {near}{self.call('x', 'y' if self.near else 'far')} }}")
        self.out.append(f"fn case{k}() -> usize needs Alloc {{ let x = {made}(1); let far = {made}(2); let r = case{k}_short(x, far); let j = junk(); r + j + seen_{made}(x) + seen_{made}(far) }}")
        return self.out

    def value(self):
        x, far = Cell(self.kind, 1), Cell(self.kind, 2)
        r = self.does(x, Cell(self.kind, 3) if self.near else far)
        return (self.after or [r])[-1] + JUNK + x.seen() + far.seen()


def written(path, cases):
    lines, of = HEAD.split("\n"), {}
    for c in cases:
        for line in c.lines:
            lines.append(line)
            of[len(lines)] = c
    for c in cases:
        lines.append(f'test "{c.k}" {{ expect case{c.k}() == {c.expected} }}')
    path.write_text("\n".join(lines) + "\n")
    return of


def asked(dream, path, cases):
    left, refused = list(cases), {}
    for _ in range(12):
        of, more = written(path, left), {}
        ran = subprocess.run([dream, "check", "--no-cache", str(path)], capture_output=True, text=True, timeout=120)
        for said in re.split(r"\n(?=\S*main\.dream:\d+:\d+: )", ran.stderr):
            if m := re.match(r"\S*main\.dream:(\d+):\d+: error (E\d+): ([^\n]*)", said):
                also = re.search(r"\n  also at ([\d:, ]+)", said)
                for line in [m[1], *(re.findall(r"(\d+):", also[1]) if also else [])]:
                    if int(line) in of:
                        more.setdefault(of[int(line)], f"{m[2]} {m[3]}")
        if not more:
            break
        refused |= more
        left = [c for c in left if c not in more]
    return ran, refused, left


def judge(seed):
    home = KEEP / str(seed)
    home.mkdir(parents=True, exist_ok=True)
    path, r = home / "main.dream", random.Random(seed)
    cases = [Case(r, k) for k in range(CASES)]
    for c in cases:
        c.lines = c.text()
    ran, refused, left = asked(DREAM, path, cases)
    found = [("stopped" if c.wrong else "refused", c, why) for c, why in refused.items()]
    if OLD:
        before = asked(OLD, path, cases)
        found += [("only accepted now", c, before[1][c]) for c in left if c in before[1] and c.wrong]
        found += [("only refused now", c, why) for c, why in refused.items() if c in before[2] and not c.wrong and not before[0].returncode]
        found += [("no longer refused", c, "") for c in left if c in before[1] and not c.wrong]
        written(path, left)
    if ran.returncode:
        return seed, [("failed", None, ran.stderr[-300:])]
    found += [("accepted", c, "") for c in left if c.wrong]
    for how in (["test"], ["test", "-O"]):
        ran = subprocess.run([DREAM, *how, str(path)], capture_output=True, text=True, timeout=120)
        said = ran.stdout + ran.stderr
        failed = re.findall(r"^FAILED (\d+)\n((?:(?!FAILED |\d+ passed).*\n)*)", said, re.M)
        wrong = {int(k) for k, why in failed if any("never given back" not in line for line in why.strip().split("\n"))}
        found += [("failed", c, " ".join(how)) for c in left if c.k in wrong]
        if ran.returncode and not failed:
            found.append(("failed", None, said[-300:]))
    found += [("agreed", c, "") for c in left if not c.wrong]
    if not any(f[0] in BAD for f in found):
        shutil.rmtree(home)
    return seed, found


def main():
    if len(sys.argv) < 3:
        sys.exit(f"usage: {pathlib.Path(sys.argv[0]).name} FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        results = list(pool.map(judge, range(first, first + count)))
    print(dict(collections.Counter(how for _, found in results for how, _, _ in found)))
    whys = collections.Counter((re.sub(r"`[^`]*`|\d+", "#", why)[:110], c.shapes[-1] if c.shapes else "-") for _, found in results for how, c, why in found if how == "refused")
    for (why, shape), n in whys.most_common(12):
        print(f"{n} right ones refused, last {shape}: {why}")
    for (why, shape), n in collections.Counter((re.sub(r"`[^`]*`|\d+", "#", why)[:110], c.shapes[-1] if c.shapes else "-") for _, found in results for how, c, why in found if how == "only refused now").most_common(12):
        print(f"{n} right ones refused only now, last {shape}: {why}")
    bad = [(seed, how, c, why) for seed, found in results for how, c, why in found if how in BAD]
    for seed, how, c, why in bad[:12]:
        print(KEEP / str(seed), how, f"case {c.k} {c.shapes} wrong={c.wrong}" if c else "", why)


if __name__ == "__main__":
    main()
