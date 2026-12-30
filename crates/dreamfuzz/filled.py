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
os.environ.setdefault("DREAM_VERIFY", "1")

DREAM = os.environ.get("DREAM") or str(pathlib.Path(__file__).resolve().parents[2] / "target/fastrel/dream")
OLD = os.environ.get("OLD", "")
RETURNED = float(os.environ.get("RETURNED", "0.3"))
KEEP = pathlib.Path(tempfile.gettempdir()) / "dreamfuzz-filled"
CASES = 40
BAD = ("failed", "accepted", "only accepted now")
HEAD = """use std.alloc.{Arena, Heap, SharedArena}
use std.box.Box
use std.lock.Lock
use std.room.Room
use std.refs.{Cells, Key, Ref, Slots}
use std.task.{Channel, TaskIo}

struct Node { n: usize, tag: Ref<usize>, next: Ref<Node>? = None }

fn text(n: usize) -> String needs Alloc { "a text that is number {n}" }
fn node(n: usize) -> Ref<Node> needs Alloc { Ref.new(Node { n, tag: Ref.new(n * 10) }) }
fn list(n: usize) -> Lock<Vec<String>> needs Alloc { Lock.new([text(n)]) }
fn part(n: usize) -> Ref<[usize]> needs Alloc { Ref.new([n, n + 1, n + 2].to_vec().leak()) }
struct Shelf { p: [usize], n: usize }
fn shelf(n: usize) -> Ref<Shelf> needs Alloc { Ref.new(Shelf { p: [n, n + 1, n + 2].to_vec().leak(), n: 3 }) }
struct Two { x: Ref<Node>, y: Ref<Node> }
struct Three { d: Ref<Two>, n: usize }
struct Row { x: view Ref<Shelf>, rows: [usize] }
struct Duo<T> { x: T, y: T }
fn deep(n: usize) -> Ref<Two> needs Alloc { Ref.new(Two { x: node(n), y: node(n + 20) }) }
fn deeper(n: usize) -> Ref<Three> needs Alloc { Ref.new(Three { d: deep(n), n }) }
fn cross(r: Ref<Two>) -> usize { r.x.next = Some(r.y); r.x.n }
fn cross_back(r: Ref<Two>) -> usize { r.y.next = Some(r.x); r.y.n }
fn round(r: Ref<Node>) -> usize { if r.next is Some(a) { a.next = Some(r); a.n } else { 0 } }
fn rows_in(r: Ref<Row>) -> usize { r.x.p = r.rows; r.x.p[0] }
fn made_of<T: Copy>(v: T) -> Ref<T> needs Alloc { Ref.new(v) }
fn sum_of(s: str) -> usize { var t = 0usize; for b in s.bytes() { t = t *% 3 +% b as usize }; t % 1000 }
struct Name { t: str }
const OLD_ROWS: [usize] = [1, 2, 3]
fn rows(n: usize) -> Vec<usize> needs Alloc { [n, n + 1, n + 2].to_vec() }
fn sum_in(p: [usize]) -> usize { var s = p.len; for v in p { s = s * 5 + v }; s }
fn junk() -> usize { provide Alloc = Arena.new(1000); let a = "zzzzzzzzzzzzzzzzzzzzzzzzzz{7usize}"; let b = [99usize, 98, 97, 96].to_vec(); let c = "yyyyyyyyyyyyyyyyyyyyyyyy{a.len}"; a.len + b.len + c.len }
fn seen_node(x: Ref<Node>) -> usize { x.n + x.tag.get() + if x.next is Some(y) { y.n * 7 + y.tag.get() } else { 0 } }
fn seen_part(x: Ref<[usize]>) -> usize { let p = x.get(); var s = p.len; for v in p { s = s * 5 + v }; s }
fn seen_shelf(x: Ref<Shelf>) -> usize { var s = x.n; for v in x.p { s = s * 5 + v }; s }
fn seen_deep(x: Ref<Two>) -> usize { seen_node(x.x) * 3 + seen_node(x.y) }
fn seen_deeper(x: Ref<Three>) -> usize { seen_deep(x.d) + x.n }
fn seen_list(x: Lock<Vec<String>>) -> usize { x.read(|v| { var s = v.len; for t in v { s += sum_of(t) }; s }) }
"""
TYPES = {"node": "Ref<Node>", "list": "Lock<Vec<String>>", "part": "Ref<[usize]>", "shelf": "Ref<Shelf>", "deep": "Ref<Two>", "deeper": "Ref<Three>"}


def number(n):
    t = 0
    for c in f"a text that is number {n}".encode():
        t = (t * 3 + c) % (1 << 64)
    return t % 1000


JUNK = 27 + 4 + 26


class Cell:
    def __init__(self, kind, n):
        self.kind, self.n, self.tag, self.next, self.texts = kind, n, n, None, [n]
        if kind == "deep":
            self.x, self.y = Cell("node", n), Cell("node", n + 20)
        if kind == "deeper":
            self.d = Cell("deep", n)

    def seen(self):
        if self.kind == "deep":
            return self.x.seen() * 3 + self.y.seen()
        if self.kind == "deeper":
            return self.d.seen() + self.n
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


def linked(a, b):
    a.next = b
    return a.n


def deep_put(cell, **what):
    for k, v in what.items():
        setattr(cell, k, v)
    return 0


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
        ("{ y.next = Some(x); round(y) }", False, None, lambda x, y: linked(y, x) * 0 + linked(x, y)),
        ("{ let z = node(8); z.next = Some(x); round(z) }", True, True, lambda x, y: linked(x, Cell("node", 8))),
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
        ("rows_in(Ref.new(Row { x, rows: y.p }))", True, None, lambda x, y: put_as(x, y.texts)),
        ("{ let own = [5usize, 6, 7]; rows_in(Ref.new(Row { x, rows: own })) }", True, True, lambda x, y: put_as(x, [5])),
    ],
}
DEEP = [
    ("X.x.n + X.y.tag.get()", False, False, lambda x, y: x.x.n + x.y.tag * 10),
    ("cross(X)", False, False, lambda x, y: linked(x.x, x.y)),
    ("{ X.x.next = Some(X.y); X.x.n }", False, False, lambda x, y: linked(x.x, x.y)),
    ("{ X.x.next = Some(Y.y); X.x.n }", False, None, lambda x, y: linked(x.x, y.y)),
    ("{ X.y = Y.x; 0 }", False, None, lambda x, y: deep_put(x, y=y.x)),
    ("{ Y.x = X.x; cross(Y) }", False, None, lambda x, y: deep_put(y, x=x.x) + linked(y.x, y.y)),
    ("{ Y.x = X.x; Y.x.n }", False, False, lambda x, y: deep_put(y, x=x.x) + x.x.n),
    ("{ X.set(Y.get()); 0 }", False, None, lambda x, y: deep_put(x, x=y.x, y=y.y)),
    ("{ X.y = node(5); 0 }", True, True, lambda x, y: deep_put(x, y=Cell("node", 5))),
    ("{ X.x.next = Some(node(5)); 0 }", True, True, lambda x, y: linked(x.x, Cell("node", 5)) * 0),
    ("cross(Ref.new(Two { x: X.x, y: Y.y }))", True, None, lambda x, y: linked(x.x, y.y)),
    ("{ let r = Ref.new(Two { x: X.x, y: Y.y }); r.x.next = Some(r.y); r.x.n }", True, None, lambda x, y: linked(x.x, y.y)),
    ("cross(Ref.new(Two { x: X.x, y: node(5) }))", True, True, lambda x, y: linked(x.x, Cell("node", 5))),
    ("cross(Ref.new(Two { x: Y.x, y: X.y }))", True, False, lambda x, y: linked(y.x, x.y)),
    ("cross_back(Ref.new(Two { x: Y.x, y: X.y }))", True, None, lambda x, y: linked(x.y, y.x)),
]
MADE["deep"] = [(body.replace("X", "x").replace("Y", "y"), *rest) for body, *rest in DEEP]
MADE["deeper"] = [(body.replace("X", "x.d").replace("Y", "y.d"), *rest[:-1], lambda x, y, does=rest[-1]: does(x.d, y.d)) for body, *rest in DEEP] + [
    ("{ x.d = y.d; x.n }", False, None, lambda x, y: deep_put(x, d=y.d) + x.n),
    ("{ x.d = Ref.new(Two { x: x.d.x, y: x.d.y }); x.n }", True, True, lambda x, y: x.n),
]
SHAPES = ["plain", "loop", "closure", "moved", "each", "method", "changing", "option", "tuple", "list", "slice", "record", "generic", "again", "each_other", "any", "service", "way", "given", "caught", "fold", "lazily", "yielded", "kept", "default", "failed", "part_of_list", "leaked", "many", "slices", "apart", "list_of_slices", "both_ways"]
LOCAL = {"part": "Ref.new({})", "shelf": "Ref.new(Shelf {{ p: {}, n: 3 }})"}
CARRIERS = ["in_struct", "in_tuple", "in_enum", "in_option", "in_array", "in_slice", "in_duo", "in_ref", "in_box", "in_cells", "in_slots", "in_channel", "in_lock", "in_lock_list", "in_lock_map", "in_lock_pushed"]
LOCKS = ["in_lock", "in_lock_list", "in_lock_map", "in_lock_pushed"]
MAKERS = ["here", "here", "named", "later", "helper", "generic", "method", "service"]
WAYS_ON = ["on", "on_closure", "on_generic", "on_cell", "on_cell", "on_list", "on_option", "on_record", "on_lock", "on_service", "on_any", "on_error", "on_yielded", "on_loop"]
KINDS = [k for k in ["node", "node", "node", "list", "part", "part", "shelf", "deep", "deeper"] if k not in os.environ.get("CASES_WITHOUT", "").split()]
QUIET = ["shown", "equal", "less", "added"]
SHAPES = [s for s in (SHAPES + QUIET + CARRIERS) if s not in os.environ.get("CASES_WITHOUT", "").split()]


class Case:
    def __init__(self, r, k):
        self.r, self.k, self.count, self.out = r, k, 0, []
        self.kind = r.choice(KINDS)
        self.t = TYPES[self.kind]
        body, needs, short, self.does = r.choice(MADE[self.kind])
        self.near = r.random() < 0.5
        self.wrong = self.near if short is None else short
        self.lends = short is None or "let own = " in body
        f = self.name("put")
        self.out.append(f"fn {f}(x: {self.t}, y: {self.t}) -> usize{self.needs(needs)} {{ {body} }}")
        self.after = []
        self.call, self.allocates = lambda x, y: f"{f}({x}, {y})", needs
        self.one, self.shapes = None, []
        for shape in [r.choice(SHAPES) for _ in range(r.randint(0, 4))]:
            self.shapes.append(shape)
            self.wrap(shape)

    def name(self, stem):
        self.count += 1
        return f"{stem}{self.k}_{self.count}"

    def needs(self, allocates, more=""):
        all_ = [n for n in ["Alloc" if allocates else "", more] if n]
        return f" needs {', '.join(all_)}" if all_ else ""

    def wrap(self, shape):
        if shape in [*QUIET, "failed"] and self.allocates:
            shape = "plain"
        if shape in ("list", "part_of_list", "leaked", "many", "slices", "apart", "list_of_slices", "both_ways") and self.kind == "list":
            shape = "slice"
        if shape in LOCKS and self.held() != self.t:
            shape = "in_slots"
        if shape in ("in_slice", "in_array", "in_tuple", "in_duo") and self.kind == "list":
            shape = "in_struct"
        if shape == "moved" and self.kind == "list":
            shape = "closure"
        if shape == "moved":
            self.allocates = True
        if shape != self.shapes[-1]:
            self.shapes[-1] = shape
        f, t, before, n = self.name("go"), self.t, self.call, self.needs(self.allocates)
        inner, both = before("x", "y"), f"x: {t}, y: {t}"
        call = lambda x, y: f"{f}({x}, {y})"
        add = self.out.append
        self.one = None
        if shape in CARRIERS:
            return self.carry(shape, f, before, n)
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
        elif shape in ("part_of_list", "leaked", "many", "slices", "apart", "list_of_slices", "both_ways"):
            h = self.r.choice([self.held(), t])
            ways = {
                "part_of_list": (f"[{h}]", "p[0]", "p[1]", "v[..]"),
                "leaked": (f"[{h}]", "p[0]", "p[1]", "v.leak()"),
                "slices": (f"[[{h}]]", "p[0][0]", "p[0][1]", "[v[..]]"),
                "apart": (f"[[{h}]]", "p[0][0]", "p[1][1]", "[v[..], v[..]]"),
                "list_of_slices": (f"Vec<[{h}]>", "p[0][0]", "p[1][1]", "[v[..], v[..]].to_vec()"),
                "both_ways": (f"([{h}], [{h}])", "p.0[0]", "p.1[1]", "(v[..], v[..])"),
            }
            if shape == "many":
                s = self.name("Many")
                add(f"struct {s} {{ all: [{h}], n: usize = 0 }}")
                ways["many"] = s, "p.all[0]", "p.all[1]", f"{s} {{ all: v[..] }}"
            of, a, b, given = ways[shape]
            add(f"fn {f}(p: {of}) -> usize{n} {{ {before(a, b)} }}")
            call = lambda x, y: f"{{ let v = [{x}, {y}].to_vec(); {f}({given}) }}"
            self.allocates = True
        elif shape == "record":
            s = self.name("Both")
            add(f"struct {s} {{ x: {self.held()}, y: {self.held()} }}")
            add(f"fn {f}(p: {s}) -> usize{n} {{ {before('p.x', 'p.y')} }}")
            call = lambda x, y: f"{f}({s} {{ x: {x}, y: {y} }})"
        elif shape == "generic":
            add(f"fn {f}_with<T>(x: T, y: T, f: fn(T, T) -> usize) -> usize{n} {{ f(x, y) }}")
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
            add(f"fn {f}_same(x: {t}) -> {t} {{ x }}" if self.kind in ("node", "deep", "deeper") else f"fn {f}_same(x: {t}) -> view {t} {{ x }}")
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

    def carry(self, shape, f, before, n):
        h, t, add, r = self.held(), self.t, self.out.append, self.r
        s = self.name("Held")
        two = f"struct {s} {{ x: {h}, y: {h} }}"
        pair = lambda x, y: f"{s} {{ x: {x}, y: {y} }}"
        fields = lambda p: before(f"{p}.x", f"{p}.y")
        cell, value, copied = f"Ref<{s}>", pair, True
        make, run = None, fields
        if shape == "in_struct":
            add(two)
        elif shape == "in_tuple":
            cell, value, run = f"Ref<({h}, {h})>", lambda x, y: f"({x}, {y})", lambda p: before(f"{p}.0", f"{p}.1")
        elif shape == "in_enum":
            add(f"enum {s} {{ Pair({h}, {h}), Not }}")
            value, run = lambda x, y: f"{s}.Pair({x}, {y})", lambda p: f"match {p}.get() {{ Pair(a, b) => {before('a', 'b')}, Not => 0 }}"
        elif shape == "in_option":
            add(f"struct {s} {{ x: {h}?, y: {h}? }}")
            value, run = lambda x, y: f"{s} {{ x: Some({x}), y: Some({y}) }}", lambda p: f"if {p}.x is Some(a) && {p}.y is Some(b) {{ {before('a', 'b')} }} else {{ 0 }}"
        elif shape == "in_array":
            cell, value, run = f"Ref<[{h}; 2]>", lambda x, y: f"[{x}, {y}]", lambda p: f"{{ let c = {p}.get(); {before('c[0]', 'c[1]')} }}"
        elif shape == "in_slice":
            add(f"struct {s} {{ all: [{h}] }}")
            value, run = lambda x, y: f"{s} {{ all: [{x}, {y}].to_vec().leak() }}", lambda p: before(f"{p}.all[0]", f"{p}.all[1]")
        elif shape == "in_duo":
            cell, value = f"Ref<Duo<{h}>>", lambda x, y: f"Duo {{ x: {x}, y: {y} }}"
        elif shape == "in_ref":
            add(two)
            cell, value, run = f"Ref<Ref<{s}>>", lambda x, y: f"Ref.new({pair(x, y)})", lambda p: f"{{ let d = {p}.get(); {fields('d')} }}"
        elif shape == "in_box":
            add(two)
            cell, copied, make, run = f"Box<{s}>", False, lambda v: f"Box.new({v})", lambda p: f"{{ let d = {p}.contents(); {fields('d')} }}"
        elif shape == "in_cells":
            add(two)
            cell, make, run = f"Cells<{s}>", lambda v: f"Cells.new(1, {v})", lambda p: f"{{ let d = {p}.at(0); {fields('d')} }}"
        elif shape == "in_slots":
            add(two)
            add(f"struct {s}In {{ all: Slots<{s}>, key: Key<{s}> }}")
            cell, copied, make = f"{s}In", False, lambda v: f"{{ var all: Slots<{s}> = Slots.new(); let key = all.insert({v}); {s}In {{ all: move all, key }} }}"
            run = lambda p: f"if {p}.all.get({p}.key) is Some(d) {{ {fields('d')} }} else {{ 0 }}"
        elif shape == "in_channel":
            add(two)
            n = self.needs(self.allocates, "Io")
            cell, make, run = f"Channel<{s}>", lambda v: f"{{ let c: Channel<{s}> = Channel.new(1); c.send({v}) catch {{ _ => {{}} }}; c }}", lambda p: f"if {p}.receive_now() is Some(d) {{ {fields('d')} }} else {{ 0 }}"
        elif shape == "in_lock":
            add(two)
            cell, copied, make, run = f"Lock<{s}>", False, lambda v: f"Lock.new({v})", lambda p: f"{p}.read(|d| {fields('d')})"
        elif shape == "in_lock_map":
            cell, copied = f"Lock<Map<usize, {h}>>", False
            value = lambda x, y: f"{{ var m: Map<usize, {h}> = Map.new(); m.insert(0, {x}); m.insert(1, {y}); move m }}"
            make, run = lambda v: f"Lock.new({v})", lambda p: f"{p}.read(|m| if m.get(0) is Some(a) && m.get(1) is Some(b) {{ {before('a', 'b')} }} else {{ 0 }})"
        else:
            cell, copied, value, run = f"Lock<Vec<{h}>>", False, lambda x, y: f"[{x}, {y}].to_vec()", lambda p: f"{p}.read(|v| {before('v[0]', 'v[1]')})"
            make = lambda v: f"Lock.new({v})"
        add(f"fn {f}(p: {cell}) -> usize{n} {{ {run('p')} }}")
        maker = r.choice(MAKERS)
        whole = lambda x, y: make(value(x, y)) if make else f"Ref.new({value(x, y)})"
        if shape == "in_lock_pushed":
            whole = lambda x, y: f"{{ let b = {y}; let l: {cell} = Lock.new([{x}].to_vec()); l.change(|mut v| v.push(b)); l }}"
        if maker == "later" and shape in ("in_struct", "in_duo", "in_cells"):
            first = whole
            at = ".at(0)" if shape == "in_cells" else ""
            whole = lambda x, y: f"{{ let own_x = {x}; let own_y = {y}; let c = {first('own_x', 'own_x')}; c{at}.y = own_y; c }}"
        elif maker == "generic" and make is None:
            whole = lambda x, y: f"made_of({value(x, y)})"
        needs = self.needs(True, "Io" if shape == "in_channel" else "")
        given = f"x: {t}, y: {t}"
        if maker == "helper":
            inner, helper = whole("x", "y"), self.name("mk")
            add(f"fn {helper}({given}) -> {cell}{needs} {{ {inner} }}")
            whole = lambda x, y: f"{helper}({x}, {y})"
        elif maker == "method":
            inner, g = whole("self.x", "self.y"), self.name("Makes")
            add(f"trait {g}T {{ fn make(self) -> {cell}{needs} }}")
            add(f"struct {g} {{ x: {h}, y: {h} }}")
            add(f"impl {g}T for {g} {{ fn make(self) -> {cell}{needs} {{ {inner} }} }}")
            whole = lambda x, y: f"{g} {{ x: {x}, y: {y} }}.make()"
        elif maker == "service" and shape != "in_channel":
            inner, g = whole("x", "y"), self.name("Makes")
            add(f"service {g} {{ fn make({given}) -> {cell}{needs} }}")
            add(f"struct {g}By {{}}")
            add(f"impl {g} for {g}By {{ fn make(self, {given}) -> {cell}{needs} {{ {inner} }} }}")
            whole = lambda x, y: f"{{ provide {g} = {g}By {{}}; {g}.make({x}, {y}) }}"
        ways = [r.choice(WAYS_ON) for _ in range(r.choice([0, 0, 1, 1, 2, 3]))] if shape != "in_channel" else []
        for i, way in enumerate(ways):
            if way == "on_lock" and h != t:
                ways[i] = way = "on_cell"
            if not copied:
                ways[i] = r.choice(["on", "on_loop", "on_closure", "on_generic", "on_service"])
            copied = copied and way != "on_lock"
        runs = lambda p: f"{f}({p})"
        for way in ways:
            whole, runs, cell = self.go_on(way, whole, runs, cell, n)
        self.shapes[-1] = " ".join([shape, maker, *ways])
        named = maker == "named" or shape == "in_channel"
        if shape == "in_channel":
            go = self.name("go")
            add(f"fn {go}({given}) -> usize needs Alloc {{ provide Io = TaskIo.with_fake_time(); let p = {whole('x', 'y')}; {runs('p')} }}")
            self.call = lambda x, y: f"{go}({x}, {y})"
        else:
            self.call = lambda x, y: f"{{ let p = {whole(x, y)}; {runs('p')} }}" if named else runs(whole(x, y))
            self.one = cell, whole, runs
        self.allocates = True

    def go_on(self, way, whole, runs, cell, n):
        add, g = self.out.append, self.name("on")
        call = lambda p: f"{g}({p})"
        s = self.name("Way")
        if way == "on":
            add(f"fn {g}(p: {cell}) -> usize{n} {{ {runs('p')} }}")
        elif way == "on_loop":
            add(f"fn {g}(p: {cell}) -> usize{n} {{ var r = 0usize; for i in 0..1usize {{ r += {runs('p')} + i }}; r }}")
        elif way == "on_closure":
            add(f"fn {g}(p: {cell}) -> usize{n} {{ let f = || {{ {runs('p')} }}; f() }}")
        elif way == "on_generic":
            add(f"fn {g}_with<T>(p: T, f: fn(T) -> usize) -> usize{n} {{ f(p) }}")
            add(f"fn {g}(p: {cell}) -> usize{n} {{ {g}_with(p, |p| {runs('p')}) }}")
        elif way == "on_cell":
            add(f"struct {s} {{ d: {cell} }}")
            add(f"fn {g}(p: Ref<{s}>) -> usize{n} {{ {runs('p.d')} }}")
            return (lambda x, y: f"Ref.new({s} {{ d: {whole(x, y)} }})"), call, f"Ref<{s}>"
        elif way == "on_list":
            many = "Vec<%s>" if n else "[%s]"
            add(f"fn {g}(p: {many % cell}) -> usize{n} {{ {runs('p[0]')} }}")
            return whole, (lambda p: f"{g}([{p}]{'.to_vec()' if n else ''})"), cell
        elif way == "on_option":
            add(f"fn {g}(p: {cell}?) -> usize{n} {{ if p is Some(p) {{ {runs('p')} }} else {{ 0 }} }}")
            return whole, (lambda p: f"{g}(Some({p}))"), cell
        elif way == "on_record":
            add(f"struct {s} {{ d: {cell}, n: usize = 0 }}")
            add(f"fn {g}(p: {s}) -> usize{n} {{ {runs('p.d')} + p.n }}")
            return whole, (lambda p: f"{g}({s} {{ d: {p} }})"), cell
        elif way == "on_lock":
            add(f"struct {s} {{ d: {cell} }}")
            add(f"fn {g}(p: Lock<{s}>) -> usize{n} {{ p.read(|l| {runs('l.d')}) }}")
            return (lambda x, y: f"Lock.new({s} {{ d: {whole(x, y)} }})"), call, f"Lock<{s}>"
        elif way == "on_service":
            add(f"service {s} {{ fn go(p: {cell}) -> usize{n} }}")
            add(f"struct {s}By {{}}")
            add(f"impl {s} for {s}By {{ fn go(self, p: {cell}) -> usize{n} {{ {runs('p')} }} }}")
            add(f"fn {g}(p: {cell}) -> usize{n} {{ provide {s} = {s}By {{}}; {s}.go(p) }}")
        elif way == "on_any":
            add(f"trait {s}T {{ fn go(self) -> usize{n} }}")
            add(f"struct {s} {{ d: {cell} }}")
            add(f"impl {s}T for {s} {{ fn go(self) -> usize{n} {{ {runs('self.d')} }} }}")
            add(f"fn {g}_any(a: any {s}T) -> usize{n} {{ a.go() }}")
            add(f"fn {g}(p: {cell}) -> usize{n} {{ let s = {s} {{ d: p }}; {g}_any(s) }}")
        elif way == "on_error":
            add(f"enum {s} {{ Bad({cell}), Other }}")
            add(f"fn {g}_fails(p: {cell}) -> usize fails {s} {{ fail {s}.Bad(p) }}")
            add(f"fn {g}(p: {cell}) -> usize{n} {{ {g}_fails(p) catch {{ Bad(p) => {runs('p')}, Other => 0 }} }}")
        elif way == "on_yielded":
            add(f"fn {g}_all(p: {cell}) -> Iter<{cell}> {{ yield p }}")
            add(f"fn {g}(p: {cell}) -> usize{n} {{ var r = 0usize; for q in {g}_all(p) {{ r += {runs('q')} }}; r }}")
        return whole, call, cell

    def held(self):
        return self.t if self.kind in ("node", "deep", "deeper") else f"view {self.t}"

    def text(self):
        k, t, made = self.k, self.t, self.kind
        near = f"let y = {made}(3); " if self.near else ""
        short = "Arena.new(1000)" if self.r.random() < 0.8 else "Heap {}"
        self.expected = self.value()
        if made in LOCAL and self.r.random() < 0.4:
            return self.text_of_locals(short)
        if self.one and self.r.random() < 0.6:
            return self.text_of_one(short)
        self.out.append(f"fn case{k}_short(x: {t}, far: {t}) -> usize {{ provide Alloc = {short}; {near}{self.call('x', 'y' if self.near else 'far')} }}")
        self.out.append(f"fn case{k}() -> usize needs Alloc {{ let x = {made}(1); let far = {made}(2); let r = case{k}_short(x, far); let j = junk(); r + j + seen_{made}(x) + seen_{made}(far) }}")
        return self.out

    def text_of_locals(self, short):
        k, t, made, r = self.k, self.t, self.kind, self.r
        view = lambda name, n: f"let {name}s = [{n}usize, {n + 1}, {n + 2}].to_vec(); let {name} = {LOCAL[made].format(f'{name}s[..]')}; "
        near = view("y", 3) if self.near else ""
        run = self.call("x", "y" if self.near else "far")
        seen = f"let j = junk(); r + j + seen_{made}(x) + seen_{made}(far) }}"
        whole = r.random() < 0.5
        self.shapes.append("all in one" if whole else "view of a local")
        if whole:
            own = f"provide Alloc = {short}; " if r.random() < 0.5 else ""
            self.wrong = self.wrong and bool(own or self.lends)
            self.out.append(f"fn case{k}() -> usize needs Alloc {{ {view('x', 1)}{view('far', 2)}let r = {{ {own}{near}{run} }}; {seen}")
        else:
            self.out.append(f"fn case{k}_short(x: {t}, far: {t}) -> usize {{ provide Alloc = {short}; {near}{run} }}")
            self.out.append(f"fn case{k}() -> usize needs Alloc {{ let x = {made}(1); let far = {made}(2); let r = case{k}_short(x, far); {seen}")
        return self.out

    def text_of_one(self, short):
        k, t, made = self.k, self.t, self.kind
        cell, whole, runs = self.one
        seen = f"let j = junk(); r + j + seen_{made}(x) + seen_{made}(far) }}"
        before = f"fn case{k}() -> usize needs Alloc {{ let x = {made}(1); let far = {made}(2); let r = case{k}_short"
        if self.near:
            self.shapes.append("made within")
            self.out.append(f"fn within{k}(x: {t}) -> {cell} needs Alloc {{ {whole('x', f'{made}(3)')} }}")
            self.out.append(f"fn case{k}_short(x: {t}) -> usize {{ provide Alloc = {short}; {runs(f'within{k}(x)')} }}")
            self.out.append(f"{before}(x); {seen}")
        else:
            self.shapes.append("made before")
            self.out.append(f"fn case{k}_short(p: {cell}) -> usize {{ provide Alloc = {short}; {runs('p')} }}")
            self.out.append(f"{before}({whole('x', 'far')}); {seen}")
        return self.out

    def value(self):
        x, far = Cell(self.kind, 1), Cell(self.kind, 2)
        r = self.does(x, Cell(self.kind, 3) if self.near else far)
        return (self.after or [r])[-1] + JUNK + x.seen() + far.seen()




def chosen(names):
    return [n for n in names if n not in os.environ.get("CASES_WITHOUT", "").split()]


VIEWS = {
    "str": ("str", '"old"', "text({})", "{}[..]", "sum_of({})"),
    "part": ("[usize]", "OLD_ROWS", "rows({})", "{}[..]", "sum_in({})"),
    "name": ("Name", 'Name {{ t: "old" }}', "text({})", "Name {{ t: {}[..] }}", "sum_of({}.t)"),
}
CELLS = chosen(["ref"] * 6 + ["channel", "cells", "lock"])
COPIES = {"str": ("{}.to_string()", "{}.leak()"), "part": ("{}.to_vec()", "{}.leak()"), "name": ("{}.t.to_string()", "Name {{ t: {}.leak() }}")}
CONTAINERS = ["room", "none", "none", "slice", "slice", "list", "option", "tuple", "struct", "array", "map", "cell", "box", "duo", "iterator", "cells", "slices"]
GIVERS = chosen(["here", "function", "function", "method", "trait", "any", "service", "callback", "generic", "closure", "parameter", "lent", "error", "filling"])
RESULTS = ["bare", "bare", "bare", "maybe", "pair", "out", "many", "cell", "cell", "whole", "whole", "holder", "holder", "before"]
HOLDERS = ["slice", "list", "option", "tuple", "struct", "array", "map", "duo", "cell", "box", "cells"]
RUNS = ["call", "call", "run", "closure", "method", "caught", "loop", "into", "failing"]


def seen_as(kind, n):
    if kind == "part":
        s = 3
        for v in (1, 2, 3) if n is None else (n, n + 1, n + 2):
            s = s * 5 + v
        return s
    t = 0
    for c in ("old" if n is None else f"a text that is number {n}").encode():
        t = t * 3 + c
    return t % 1000


class Returned:
    def __init__(self, r, k, ends_early=False):
        self.r, self.k, self.count, self.out, self.services, self.ends_early = r, k, 0, [], [], ends_early
        self.kind = r.choice(list(VIEWS))
        self.v, self.old, *_ = VIEWS[self.kind]
        self.old = self.old.format()
        self.s, self.shapes, self.lies, self.given = f"Slot{k}", [], False, None
        self.out.append(f"struct {self.s} {{ v: {self.v}, w: {self.v}, n: usize = 0 }}")
        self.out.append(f"fn put{k}(to: Ref<{self.s}> from t, t: {self.v}) {{ to.v = t }}")
        self.out.append(f"fn read{k}(c: Ref<{self.s}>) -> {self.v} {{ c.v }}")
        self.out.append(f"fn fill{k}<T: Copy>(to: Ref<T> from t, t: T) {{ to.set(t) }}")
        cell = r.choice(CELLS)
        self.channel, self.lock, self.owned = cell == "channel", cell == "lock", cell in ("channel", "lock")
        self.copy, self.kept = COPIES[self.kind]
        self.at = ".at(0)" if cell == "cells" else ""
        slot = f"{self.s} {{ v: {self.old}, w: {self.old} }}"
        kept = "Vec<usize>" if self.kind == "part" else "String"
        self.t, self.fresh = {
            "ref": (f"Ref<{self.s}>", f"Ref.new({slot})"),
            "channel": (f"Channel<{self.v}>", "Channel.new(4)"),
            "cells": (f"Cells<{self.s}>", f"Cells.new(1, {slot})"),
            "lock": (f"Lock<Vec<{kept}>>", f"{{ let first = {self.copy.format(self.old)}; let l: Lock<Vec<{kept}>> = Lock.new([move first]); l }}"),
        }[cell]
        if self.channel:
            self.services.append("Io")
        value, self.call = "t", None
        stages = r.choice([1, 1, 1, 2, 2, 3])
        for i in range(stages):
            value = self.stage(value, i, stages)
        self.value = value

    def name(self, stem):
        self.count += 1
        return f"{stem}{self.k}_{self.count}"

    def held_in(self, how, t, made, copied=True):
        s = self.name("In")
        if not copied and how in ("slice", "list"):
            made = f"{{ var all: Vec<{t}> = []; all.push({made}); {'all.leak()' if how == 'slice' else 'move all'} }}"
            return f"[{t}]" if how == "slice" else f"Vec<{t}>", made, lambda p, body: body(f"{p}[0]"), how == "slice"
        if how == "slice":
            return f"[{t}]", f"[{made}].to_vec().leak()", lambda p, body: body(f"{p}[0]"), True
        if how == "slices":
            return f"[[{t}]]", f"[[{made}].to_vec().leak()].to_vec().leak()", lambda p, body: body(f"{p}[0][0]"), True
        if how == "list":
            return f"Vec<{t}>", f"[{made}].to_vec()", lambda p, body: body(f"{p}[0]"), False
        if how == "option":
            return f"{t}?", f"Some({made})", lambda p, body: f"if {p} is Some(q) {{ {body('q')} }} else {{ NONE }}", True
        if how == "tuple":
            return f"({t}, usize)", f"({made}, 1)", lambda p, body: body(f"{p}.0"), True
        if how == "struct":
            self.out.append(f"struct {s} {{ c: {t}, n: usize = 0 }}")
            return s, f"{s} {{ c: {made} }}", lambda p, body: body(f"{p}.c"), True
        if how == "array":
            return f"[{t}; 2]", f"[{made}, {made}]", lambda p, body: body(f"{p}[1]"), True
        if how == "room":
            return f"Room<{t}, 4>", f"{{ var all: Room<{t}, 4> = Room.new(); all.push({made}); move all }}", lambda p, body: body(f"{p}.as_slice()[0]"), False
        if how == "map":
            return f"Map<usize, {t}>", f"{{ var m: Map<usize, {t}> = Map.new(); m.insert(7, {made}); move m }}", lambda p, body: f"if {p}.get(7) is Some(q) {{ {body('q')} }} else {{ NONE }}", False
        if how == "duo":
            return f"Duo<{t}>", f"{{ let one = {made}; Duo {{ x: one, y: one }} }}", lambda p, body: body(f"{p}.y"), True
        if how == "iterator":
            all_ = self.name("each")
            self.out.append(f"fn {all_}() -> Iter<{t}> needs Alloc {{ yield {made} }}")
            return f"Iter<{t}>", f"{all_}()", lambda p, body: f"{{ var r = NONE; for q in {p} {{ r = {body('q')} }}; r }}", False
        self.out.append(f"struct {s} {{ c: {t}, n: usize = 0 }}")
        if how == "cell":
            return f"Ref<{s}>", f"Ref.new({s} {{ c: {made} }})", lambda p, body: body(f"{p}.c"), True
        if how == "box":
            return f"Box<{s}>", f"Box.new({s} {{ c: {made} }})", lambda p, body: body(f"{p}.contents().c"), False
        return f"Cells<{s}>", f"Cells.new(1, {s} {{ c: {made} }})", lambda p, body: body(f"{p}.at(0).c"), True

    def body_of_channel(self, cell, given, came):
        r, now, says = self.r, None, []
        for i in range(r.choice([1, 1, 2])):
            what, value = (given, came) if i == 0 else r.choice([("t", "t"), ("u", "u"), (self.old, None)])
            now = value if i == 0 else now
            send = f"{cell}.send({what}) catch {{ _ => {{}} }}"
            says.append(r.choice([send, send, f"{{ let f = || {{ {send} }}; f() }}", f"for i in 0..1usize {{ {send} }}"]))
        text = f"if {cell}.receive_now() is Some(got) {{ got }} else {{ {self.old} }}"
        return says, r.choice([text, f"{{ let f = || {text}; f() }}"]), {"v": now, "w": None}, now

    def body_of_lock(self, cell, given, came):
        r, says, now = self.r, [], "ao"
        for i in range(r.choice([1, 1, 2])):
            what, now = (given, f"a{(came or 'o')[-1]}") if i == 0 else r.choice([("t", "at"), ("u", "au"), (self.old, "ao")])
            copy = self.copy.format(what)
            says.append(r.choice([
                f"{cell}.change(|mut v| {{ v[0] = {copy} }})",
                f"{{ let c = {copy}; {cell}.change(|mut v| {{ v.clear(); v.push(move c) }}) }}",
                f"{{ let f = || {cell}.change(|mut v| {{ v[0] = {copy} }}); f() }}",
                f"for i in 0..2usize {{ {cell}.change(|mut v| {{ v.clear(); v.push({copy}) }}) }}",
            ]))
        return says, f"{{ let c = {cell}.read(|v| v[0].clone()); {self.kept.format('c')} }}", {"v": now, "w": None}, now

    def body(self, cell, given, came):
        if self.channel:
            return self.body_of_channel(cell, given, came)
        if self.lock:
            return self.body_of_lock(cell, given, came)
        cell += self.at
        r, k, now = self.r, self.k, {"v": None, "w": None}
        old, says = self.old, []

        def write(what, value):
            if r.random() < 0.2:
                copy = self.copy.format(what)
                what, value = f"{{ let c = {copy}; {self.kept.format('c')} }}", f"a{(value or 'o')[-1]}"
            how = r.choice(["field", "field", "set", "put", "again", "closure", "if", "loop", "fill", "other", "both"])
            whole = f"{self.s} {{ v: {what}, w: {old} }}"
            text = {
                "field": f"{cell}.v = {what}",
                "set": f"{cell}.set({whole})",
                "put": f"put{k}({cell}, {what})",
                "again": f"{{ let d = {cell}; d.v = {what} }}",
                "closure": f"{{ let f = || {{ {cell}.v = {what} }}; f() }}",
                "if": f"if {cell}.n == 0 {{ {cell}.v = {what} }}",
                "loop": f"for i in 0..2usize {{ {cell}.v = {what} }}",
                "fill": f"fill{k}({cell}, {whole})",
                "other": f"{cell}.w = {what}",
                "both": f"{{ {cell}.w = {what}; {cell}.v = {cell}.w }}",
            }[how]
            if how != "other":
                now["v"] = value
            if how in ("set", "fill"):
                now["w"] = None
            if how in ("other", "both"):
                now["w"] = value
            says.append(text)

        write(given, came)
        if r.random() < 0.35:
            other = r.choice(["u", "t", None])
            write(other or old, other)
        how = r.choice(["field", "field", "field", "whole", "read", "again", "closure", "if", "other", "match"])
        text = {
            "field": f"{cell}.v",
            "whole": f"{cell}.get().v",
            "read": f"read{k}({cell})",
            "again": f"{{ let d = {cell}; d.v }}",
            "closure": f"{{ let f = || {cell}.v; f() }}",
            "if": f"if {cell}.n == 0 {{ {cell}.v }} else {{ {old} }}",
            "other": f"{cell}.w",
            "match": f"match {cell}.n {{ 0 => {cell}.v, _ => {old} }}",
        }[how]
        return says, text, now, now["w" if how == "other" else "v"]

    def stage(self, came, i, stages):
        r, k, v = self.r, self.k, self.v
        last = i == stages - 1
        t, made, uses, copied = self.t, self.fresh, [], not self.owned
        for _ in range(r.choice([0, 1, 1, 1, 2])):
            how = r.choice(CONTAINERS)
            if how != "none" and (copied or uses and uses[-1][0] != "iterator" and how in ("list", "option", "tuple", "struct")
                or self.owned and not uses and how in ("slice", "iterator", "box", "map", "room")):
                t, made, use, still = self.held_in(how, t, made, copied)
                copied = still if self.owned and not copied and how == "slice" else copied and still
                uses.append((how, use))
        giver = r.choice(GIVERS)
        reads_all = any(how == "iterator" for how, _ in uses)
        if giver in ("parameter", "lent") and (stages != 1 or reads_all or giver == "lent" and not copied):
            giver = "function"
        if giver in ("error", "filling") and (reads_all or not copied):
            giver = "function"
        result = r.choice(RESULTS) if last else "bare"
        if self.owned and (result == "before" or result in ("cell", "holder") and uses or result == "whole" and uses and not copied):
            result = "bare"
        if result == "whole" and (not copied and not self.owned or not uses):
            result = "cell"
        if result in ("cell", "holder", "before") and reads_all:
            result = "bare"
        if giver in ("parameter", "lent") and r.random() < 0.4:
            result = "nothing"
        out = self.name("Out")
        kinds = {"bare": v, "maybe": f"{v}?", "pair": f"({v}, usize)", "out": out, "many": f"Vec<{v}>", "cell": self.t, "whole": t, "nothing": "usize", "before": f"({self.t}, {v})"}
        if result == "holder":
            holder = r.choice(["slice", "list", "option", "tuple", "struct", "box"] if self.owned else HOLDERS)
            kinds["holder"], around, self.hold, _ = self.held_in(holder, self.t, "HELD", copied)
        kind = kinds[result]
        if result == "out":
            self.out.append(f"struct {out} {{ v: {v}, n: usize = 0 }}")
        given_away = lambda c: "move p" if self.owned and c == "p" else c
        give = {
            "bare": lambda e, c: e, "maybe": lambda e, c: f"Some({e})", "pair": lambda e, c: f"({e}, 1)", "out": lambda e, c: f"{out} {{ v: {e} }}",
            "many": lambda e, c: f"[{e}].to_vec()", "cell": lambda e, c: given_away(c), "whole": lambda e, c: "p", "holder": lambda e, c: around.replace("HELD", given_away(c)),
            "before": lambda e, c: f"({c}, {e})", "nothing": lambda e, c: "0",
        }[result]
        none = give(self.old, self.fresh)
        read = {}

        def inside(cell):
            if "text" in read:
                return read["text"]
            says, text, now, value = self.body(cell, "given" if i else "t", came)
            read["now"], read["value"] = now, now["v"] if result in ("cell", "whole", "holder") else value
            what = give(text, cell)
            if result == "before":
                other = r.choice(["u", None])
                says += [f"let seen = {text}", f"{cell}{self.at}.v = {other or self.old}"]
                now["v"], what = other, f"({cell}, seen)"
            read["text"] = f"{{ {'; '.join(says)}; {what} }}"
            return read["text"]

        def through(p, body, none):
            for _, use in uses:
                body = (lambda use, body: lambda q: use(q, body).replace("NONE", none))(use, body)
            return body(p)

        self.through = through
        whole = through("p", inside, none)
        value = read["value"] if result != "nothing" else None
        sig = "" if result == "nothing" else r.choice(["", "", "", "", "", " from (t, u, Alloc)", " from (t, u, Alloc)", " from (u, Alloc)", " from (t, Alloc)"])
        allowed = {"": "tu", " from (u, Alloc)": "u", " from (t, Alloc)": "t"}.get(sig, "tu")
        if value and value[0] != "a" and value not in allowed:
            self.lies = True
        f, g = self.name("show"), self.name("Gives" if giver == "service" else "gives")
        add, both = self.out.append, f"t: {v}, u: {v}"
        inner = f"let given = {self.call('t', 'u')}; " if i else ""
        needs = lambda: " needs " + ", ".join(["Alloc", *self.services])
        text = f"let p = {{}}; {whole}"
        if giver == "error":
            add(f"struct {g}Why {{ c: {t} }}")
            add(f"fn {g}() -> {t} needs Alloc fails {g}Why {{ fail {g}Why {{ c: {made} }} }}")
            source = f"{g}() catch {{ e => e.c }}"
        elif giver == "filling":
            add(f"struct {g}Hall {{ c: {t} }}")
            add(f"fn {g}(mut h: {g}Hall) needs Alloc {{ h.c = {made} }}")
            source = f"{{ var h = {g}Hall {{ c: {made} }}; {g}(mut h); h.c }}"
        elif giver == "function":
            add(f"fn {g}() -> {t} needs Alloc {{ {made} }}")
            source = f"{g}()"
        elif giver in ("method", "trait", "any"):
            if giver != "method":
                add(f"trait {g}T {{ fn make(self) -> {t} needs Alloc }}")
            add(f"struct {g}By {{ n: usize = 0 }}")
            add(f"impl {g + 'T for ' if giver != 'method' else ''}{g}By {{ fn make(self) -> {t} needs Alloc {{ {made} }} }}")
            source = f"{g}By {{}}.make()"
            if giver != "method" and r.random() < 0.6:
                of = f"a: any {g}T from (t, u, Alloc)" if giver == "any" else f"a: A from (t, u, Alloc)"
                generic = "" if giver == "any" else f"<A: {g}T>"
                add(f"fn {f}_in{generic}({of}, {both}) -> {kind} from (a, t, u, Alloc){needs()} {{ {inner}{text.replace('{}', 'a.make()', 1)} }}")
                add(f"fn {f}({both}) -> {kind}{sig}{needs()} {{ {f}_in({g}By {{}}, t, u) }}")
                source = None
        elif giver == "service":
            self.services.append(g)
            add(f"service {g} {{ fn make() -> {t} needs Alloc }}")
            add(f"struct {g}By {{}}")
            add(f"impl {g} for {g}By {{ fn make(self) -> {t} needs Alloc {{ {made} }} }}")
            source = f"{g}.make()"
        elif giver == "callback":
            again = r.choice(["", "", "mut "])
            says = "" if result == "nothing" else r.choice(["", "", "", " from (t, u, make, Alloc)", " from (make, Alloc)"])
            add(f"fn {f}_in({both}, {again}make: (fn() -> {t}) from (t, u, Alloc)) -> {kind}{says}{needs()} {{ {inner}{text.replace('{}', 'make()', 1)} }}")
            add(f"fn {f}({both}) -> {kind}{sig}{needs()} {{ {f}_in(t, u, {again}|| {made}) }}")
            source = None
        elif giver == "generic":
            add(f"fn {g}<T>(move x: T) -> T {{ move x }}" if not copied else f"fn {g}<T>(x: T) -> T {{ x }}")
            source = f"{g}({made})"
        elif giver == "closure":
            source = f"{{ let f = || {made}; f() }}"
        else:
            source = made
        if giver in ("parameter", "lent"):
            tells = r.random() < 0.75
            now = read["now"]
            if not tells and any(n and n[0] != "a" for n in now.values()):
                self.lies = True
            self.given = t, made, now
            self.changed = "mut " if t.startswith("[") and giver == "parameter" else ""
            says = " from (t, u, Alloc)" if tells else ""
            taken = f"make: (fn() -> {t}){says}" if giver == "lent" else f"{self.changed}p: {t}{says}"
            first = "let p = make(); " if giver == "lent" else ""
            if giver == "lent" and r.random() < 0.5:
                first, whole = "", re.sub(r"\bp\b", "make()", whole)
            add(f"fn {f}({both}, {taken}) -> {kind}{(sig[:-1] + (', make)' if giver == 'lent' else ', p)')) if sig else ''}{needs()} {{ {inner}{first}{whole} }}")
        elif source is not None:
            add(f"fn {f}({both}) -> {kind}{sig}{needs()} {{ {inner}{text.replace('{}', source, 1)} }}")
        self.call = self.run(f, kind, needs, made if result == "whole" else none, value) if giver not in ("parameter", "lent") else lambda x, y: f"{f}({x}, {y}, {'|| ' if giver == 'lent' else self.changed}g)"
        self.shapes += [f"{giver} {' '.join(how for how, _ in uses) or 'cell alone'}", result + (f" {holder}" if result == "holder" else "") + (sig or " without from")]
        self.result = result, kind
        return value

    def run(self, f, kind, needs, none, value):
        r, add, v = self.r, self.out.append, self.v
        how, g = r.choice(RUNS), self.name("runs")
        call = lambda x, y: f"{f}({x}, {y})"
        both = f"t: {v}, u: {v}"
        if how == "call":
            return call
        if how == "run":
            add(f"fn {g}<T>(f: fn() -> T) -> T {{ f() }}")
            return lambda x, y: f"{g}(|| {f}({x}, {y}))"
        if how == "into" and kind.startswith("["):
            how = "failing"
        if how in ("into", "failing"):
            sig = r.choice(["", " from (t, u, Alloc)", " from (t, u, Alloc)", " from (t, u, Alloc)", " from (u, Alloc)"])
            self.lies = self.lies or bool(value and value[0] != "a" and f"{value}," not in sig and (sig or how == "into"))
            self.shapes.append(how + (sig or " without from"))
        if how == "into":
            add(f"fn {g}({both}, mut o: {kind}{sig}){needs()} {{ o = {f}(t, u) }}")
            return lambda x, y: f"{{ var o = {none}; {g}({x}, {y}, mut o); {'move ' if kind.startswith(('Vec', 'Map', 'Box', 'Channel')) else ''}o }}"
        if how == "failing":
            add(f"struct {g}Why {{ v: {kind} }}")
            add(f"fn {g}({both}) -> usize{needs()} fails {g}Why{sig} {{ fail {g}Why {{ v: {f}(t, u) }} }}")
            add(f"fn {g}_told({both}) -> {kind}{needs()} {{ {g}(t, u) catch {{ e => {{ return e.v }} }}; {none} }}")
            return lambda x, y: f"{g}_told({x}, {y})"
        if how == "closure":
            return lambda x, y: f"{{ let f = |t: {v}, u: {v}| {f}(t, u); f({x}, {y}) }}"
        if how == "method":
            add(f"struct {g} {{ n: usize = 0 }}")
            add(f"impl {g} {{ fn go(self, {both}) -> {kind}{needs()} {{ {f}(t, u) }} }}")
            return lambda x, y: f"{g} {{}}.go({x}, {y})"
        if how == "caught":
            add(f"fn {g}({both}) -> {kind}{needs()} fails usize {{ if t.len == 7777 {{ fail 1 }}; {f}(t, u) }}" if self.kind != "name" else f"fn {g}({both}) -> {kind}{needs()} fails usize {{ if t.t.len == 7777 {{ fail 1 }}; {f}(t, u) }}")
            return lambda x, y: f"{g}({x}, {y}) catch {{ e => {f}({x}, {y}) }}"
        add(f"fn {g}({both}) -> {kind}{needs()} {{ for i in 0..9usize {{ if i == 2 {{ return {f}(t, u) }} }}; {f}(u, t) }}")
        return lambda x, y: f"{g}({x}, {y})"

    def text(self):
        r, k = self.r, self.k
        _, _, make, view, seen = VIEWS[self.kind]
        result, kind = self.result
        lives = {"t": r.random() < 0.5, "u": r.random() < 0.7}
        if self.ends_early:
            lives[self.value[-1]] = lives.get(self.value[-1], True) and self.value[0] == "a"
            self.shapes.append("ends early")
        numbers = {"t": 5, "u": 6}
        number = lambda came: numbers.get((came or "o")[-1])
        own_alloc = r.random() < 0.25 or self.ends_early and self.value[0] == "a"
        lives |= dict.fromkeys(["at", "au", "ao"], not own_alloc)
        before = "".join(f"let own_{n} = {make.format(numbers[n])}; " for n in "tu" if lives[n])
        within = "".join(f"let own_{n} = {make.format(numbers[n])}; " for n in "tu" if not lives[n])
        holds_cell = result in ("cell", "whole", "holder", "many", "before")
        if own_alloc:
            within = f"provide Alloc = {r.choice(['Arena.new(1000)', 'Heap {}', 'SharedArena.new()', 'SharedHeap {}'])}; " + within
        self.wrong = self.lies or bool(self.value and not lives[self.value]) or own_alloc and holds_cell
        if self.given:
            t, made, now = self.given
            before += f"{'var' if self.changed else 'let'} g = {made}; "
            for n in now.values():
                self.wrong = self.wrong or bool(n and not lives[n])
            self.seen_after = now["v"]
        both = [view.format(f"own_{n}") for n in "tu"]
        provided = "".join(f"provide {s} = {'TaskIo.with_fake_time()' if s == 'Io' else s + 'By {}'}; " for s in self.services)
        self.expected, more = 0, ""
        show = lambda e: seen.format(e)
        inside = lambda c: f"{c}.read(|v| {(show('v[0]') if self.kind != 'name' else seen.replace('.t', '').format('v[0]'))})" if self.lock else f"if {c}.receive_now() is Some(got) {{ {show('got')} }} else {{ 0 }}" if self.channel else show(f"{c}{self.at}.v")
        look = {
            "bare": lambda: show("r"), "maybe": lambda: f"if r is Some(q) {{ {show('q')} }} else {{ 0 }}", "pair": lambda: show("r.0"), "out": lambda: show("r.v"),
            "many": lambda: show("r[0]"), "cell": lambda: inside("r"), "holder": lambda: self.hold("r", inside).replace("NONE", "0usize"), "whole": lambda: self.through("r", inside, "0usize"),
            "before": lambda: show("r.1"), "nothing": lambda: "r",
        }[result]()
        if self.given and (not self.channel or result == "nothing"):
            more = f"let after = {self.through('g', inside, '0usize')}; after * 1000 + "
            self.expected = seen_as(self.kind, number(self.seen_after)) * 1000
        self.out.append(f"fn case{k}() -> usize needs Alloc {{ {provided}{before}let r = {{ {within}{self.call(*both)} }}; let j = junk(); let s = {look}; {more}s + j }}")
        self.expected += (seen_as(self.kind, number(self.value)) if result != "nothing" else 0) + JUNK
        return self.out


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


def last_of(case):
    shape = case.shapes[-1] if case.shapes else "-"
    return shape.split()[0] if shape.startswith("in_") else shape


def returned(r, k):
    how = r.random()
    case = Returned(random.Random(how), k)
    case.lines = case.text()
    if case.wrong or not case.value:
        return [case]
    twin = Returned(random.Random(how), k + CASES, True)
    twin.lines = twin.text()
    return [case, twin]


def judge(seed):
    home = KEEP / str(seed)
    home.mkdir(parents=True, exist_ok=True)
    path, r = home / "main.dream", random.Random(seed)
    cases = []
    for k in range(CASES):
        if r.random() < RETURNED:
            cases += returned(r, k)
        else:
            cases.append(Case(r, k))
            cases[-1].lines = cases[-1].text()
    ran, refused, left = asked(DREAM, path, cases)
    found = [("stopped" if c.wrong else "refused", c, why) for c, why in refused.items()]
    if OLD:
        before = asked(OLD, path, cases)
        found += [("only accepted now", c, before[1][c]) for c in left if c in before[1] and c.wrong]
        found += [("only refused now", c, why) for c, why in refused.items() if c in before[2] and not c.wrong and not before[0].returncode]
        found += [("no longer refused", c, before[1][c]) for c in left if c in before[1] and not c.wrong]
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
        shutil.rmtree(home, ignore_errors=True)
    return seed, found


def main():
    if len(sys.argv) < 3:
        sys.exit(f"usage: {pathlib.Path(sys.argv[0]).name} FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        results = list(pool.map(judge, range(first, first + count)))
    print(dict(collections.Counter(how for _, found in results for how, _, _ in found)))
    whys = collections.Counter((re.sub(r"`[^`]*`|\d+", "#", why)[:110], last_of(c)) for _, found in results for how, c, why in found if how == "refused")
    for (why, shape), n in whys.most_common(12):
        print(f"{n} right ones refused, last {shape}: {why}")
    for (why, shape), n in collections.Counter((re.sub(r"`[^`]*`|\d+", "#", why)[:110], last_of(c)) for _, found in results for how, c, why in found if how == "only refused now").most_common(12):
        print(f"{n} right ones refused only now, last {shape}: {why}")
    for (why, shape), n in collections.Counter((re.sub(r"`[^`]*`|\d+", "#", why)[:110], last_of(c)) for _, found in results for how, c, why in found if how == "no longer refused").most_common(12):
        print(f"{n} right ones no longer refused, last {shape}: {why}")
    bad = [(seed, how, c, why) for seed, found in results for how, c, why in found if how in BAD]
    for seed, how, c, why in bad[:12]:
        print(KEEP / str(seed), how, f"case {c.k} {c.shapes} wrong={c.wrong}" if c else "", why)


if __name__ == "__main__":
    main()
