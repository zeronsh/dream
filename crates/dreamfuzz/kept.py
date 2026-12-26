import collections
import concurrent.futures
import os
import pathlib
import random
import re
import sys

from facts import BATCH, KEEP, REPAIRS, Node, ask, cat, repaired, shown

PRELUDE = """use std.alloc.{Alloc, Arena, Heap}
use std.json.Value
use std.mem.{replace, swap, take}
use std.refs.Ref

struct Word { name: String, parts: Vec<String>, times: usize, tree: Value }
enum Shape { Dot, Named(String), Many(Vec<String>), Both(Word, String) }
struct Odd { k: usize, why: Vec<String> }
struct Link { word: str, times: usize, next: Ref<Link>? = None }
struct Room { texts: Vec<String>, by: Map<String, Vec<String>>, last: Word, seen: str, some: Option<Vec<String>> }

service Log {
    fn note(text: str)
    fn sum() -> usize
}
struct Lines { all: Vec<String> = [] }
impl Log for Lines {
    fn note(mut self, text: str)
        needs Alloc
    {
        self.all.push(text.to_string())
    }
    fn sum(self) -> usize { self.all.sum() }
}

trait Sum { fn sum(self) -> usize }
impl Sum for str {
    fn sum(self) -> usize {
        var n = self.len
        for b in self.bytes() { n = n *% 31 +% b as usize }
        n
    }
}
impl Sum for usize { fn sum(self) -> usize { self } }
impl Sum for String { fn sum(self) -> usize { self.as_str().sum() } }
impl<T: Sum> Sum for Vec<T> { fn sum(self) -> usize { self.iter().map(|x| x.sum()).fold(7, |a, b| a *% 31 +% b) } }
impl<T: Sum> Sum for Map<String, T> {
    fn sum(self) -> usize {
        var n = self.len
        for (k, v) in self { n = n +% (k.sum() ^ v.sum() *% 5) }
        n
    }
}
impl Sum for Word { fn sum(self) -> usize { self.name.sum() *% 7 +% self.parts.sum() +% self.times +% self.tree.sum() } }
impl Sum for Value {
    fn sum(self) -> usize {
        match self {
            Text(t) => t.sum()
            Int(n) => n as usize
            List(xs) => {
                var n = xs.len()
                for x in xs.iter() { n = n *% 17 +% x.sum() }
                n
            }
            Object(xs) => {
                var n = xs.len()
                for (name, x) in xs.iter() { n = n *% 19 +% name.sum() *% 3 +% x.sum() }
                n
            }
            _ => 1
        }
    }
}
impl Word {
    fn into_name(move self, i: usize) -> String
        needs Alloc
    {
        if i % 3 == 0 { return self.name.clone() }
        let Word { name: move name, parts, .. } = move self
        if i % 3 == 1 { return parts[0].clone() }
        move name
    }
}
impl<T: Sum> Sum for T? { fn sum(self) -> usize { if self is Some(x) { x.sum() +% 1 } else { 0 } } }
impl Sum for Shape {
    fn sum(self) -> usize {
        match self {
            Dot => 1
            Named(s) => s.sum()
            Many(v) => v.sum() +% 3
            Both(w, s) => w.sum() ^ s.sum()
        }
    }
}
impl Sum for Room { fn sum(self) -> usize { self.texts.sum() +% self.by.sum() *% 3 +% self.last.sum() +% self.seen.sum() +% self.some.sum() } }
impl Sum for Ref<Link>? {
    fn sum(self) -> usize {
        var (n, at) = (0, self)
        while at is Some(x) {
            n = n *% 31 +% x.word.sum() +% x.times
            at = x.next
        }
        n
    }
}

fn text(i: usize) -> String
    needs Alloc
{
    "text {i} and {i *% i}"
}
fn texts(i: usize) -> Vec<String>
    needs Alloc
{
    ["first {i}", text(i / 2), "x"]
}
fn counts(i: usize) -> Vec<usize>
    needs Alloc
{
    var all: Vec<usize> = []
    for k in 0..i % 5 + 1 { all.push(k *% i) }
    all
}
const TREES: [str; 6] = [
    "[]", "\\{\\"a\\": [1, 2, [3, \\"four\\"]], \\"b\\": \\{\\}\\}", "[\\"a\\\\nb\\", \\{\\"c\\\\t\\": [[], \\"\\\\u00e9\\"]\\}, 5, [\\"x\\"]]", "7", "[[1], [2, 3], [4, 5, 6]]", "[1, \\"a\\\\n\\", ["
]
fn tree(i: usize) -> Value
    needs Alloc
{
    let v = Value.parse(TREES[i % 6]) else { return Value.Null }
    if i % 4 == 3 { v.clone() } else { move v }
}
fn first_part(v: Value) -> Value from v {
    var at = v.as_part()
    while at.at(0) is Some(x) { at = move x }
    move at
}
fn take_tree(mut w: Word) -> Value from w { replace(mut w.tree, Value.Null) }
fn word(i: usize) -> Word
    needs Alloc
{
    Word { name: text(i), parts: texts(i + 1), times: i, tree: tree(i) }
}
fn shape(i: usize) -> Shape
    needs Alloc
{
    match i % 4 {
        0 => Shape.Dot
        1 => Shape.Named(text(i))
        2 => Shape.Many(texts(i))
        _ => Shape.Both(word(i), text(i))
    }
}
fn table(i: usize) -> Map<String, Vec<String>>
    needs Alloc
{
    var out: Map<String, Vec<String>> = Map.new()
    for k in 0..i % 5 + 1 { out.insert("key {k *% i}", texts(k)) }
    out
}
fn maybe(i: usize) -> Option<Vec<String>>
    needs Alloc
{
    if i % 3 == 0 { None } else { Some(texts(i)) }
}
fn attempt(i: usize) -> Vec<String>
    fails Odd
    needs Alloc
{
    let own = texts(i)
    if i % 4 == 1 { fail Odd { k: own.len, why: texts(i + 3) } }
    move own
}
fn found<T: Sum>(move x: T, i: usize) -> T
    fails Odd
    needs Alloc
{
    let why = texts(i)
    let more: Vec<String> = [why[0].to_string(), "{x.sum()}"]
    if (x.sum() ^ more.sum()) % 6 == 5 { fail Odd { k: i, move why } }
    move x
}
fn both(i: usize) -> usize
    fails Odd
    needs Alloc
{
    let a = attempt(i)?
    let b = attempt(i + 2)?
    a.sum() +% b.sum()
}
fn many(n: usize) -> Iter<String>
    needs Alloc
{
    var before: Vec<String> = []
    for i in 0..n {
        before.push("name {i}")
        let gone = texts(i)
        yield "{before[i / 2]} and {gone[1]}"
    }
}
fn stash(mut all: Vec<String>, move s: String)
    needs Alloc
{
    all.push(move s)
}
fn same<T>(move x: T) -> T { move x }
fn longest(a: str, b: str) -> str { if a.len > b.len { a } else { b } }
fn note(i: usize) -> usize
    needs Alloc, Log
{
    let t = texts(i)
    Log.note(t[1])
    t.sum()
}
fn deep(n: usize) -> usize
    needs Alloc
{
    if n == 0 { return 0 }
    let mine = word(n)
    mine.sum() +% deep(n - 1)
}
fn deeper(n: usize, mut all: Vec<String>) -> usize
    needs Alloc
{
    let mine = word(n)
    if n > 0 {
        let k = deeper(n - 1, mut all)
        if k % 2 == 0 { all.push("{mine.name} {k}") }
    }
    mine.sum()
}
fn slow(n: usize) -> usize
    needs Alloc, Io
{
    var all: Vec<String> = []
    var sum = n
    for k in 0..n % 7 + 2 {
        let t = texts(k)
        if (k + n) % 2 == 0 { Io.yield() else {} }
        all.push(t[1].to_string())
        let w = word(k)
        Io.yield() else {}
        sum +%= w.sum()
    }
    sum +% all.sum()
}
fn at_once(i: usize) -> usize
    needs Alloc, Io
{
    let mine = texts(i)
    let (a, b) = Io.both(|| slow(i), || {
        var n = 0
        for k in 0..3usize {
            let t = word(k)
            n +%= slow(i + k) +% t.sum()
        }
        n
    })
    a ^ b +% mine.sum()
}
@noinline
fn once_apart<R>(f: once fn() -> R) -> R { f() }
@noinline
fn if_even<R>(i: usize, f: once fn() -> R, other: once fn() -> R) -> R { if i % 2 == 0 { f() } else { other() } }
fn run(f: fn(usize) -> usize, i: usize) -> usize { f(i) +% f(i + 1) }
fn fill<T>(mut t: T, f: fn(mut T)) { f(mut t) }
fn put<T: Copy>(mut out: Vec<T>, xs: [T])
    needs Alloc
{
    for x in xs { out.push(x) }
}
fn put_one<T: Copy>(mut out: Vec<T>, x: T)
    needs Alloc
{
    out.push(x)
}
fn set<T: Copy>(mut out: T, x: T) { out = x }
@noinline
fn each_of<T: Copy>(xs: [T], f: fn(T)) { for x in xs { f(x) } }
fn pick_of<T: Copy>(xs: [T], i: usize) -> T from xs { xs[i % xs.len] }

struct Holder { texts: Vec<String>, one: String, word: Word?, by: Map<String, Vec<String>> }
impl Sum for Holder { fn sum(self) -> usize { self.texts.sum() +% self.one.sum() *% 3 +% self.word.sum() +% self.by.sum() } }
fn holder(i: usize) -> Holder
    needs Alloc
{
    Holder { texts: texts(i), one: text(i + 1), word: if i % 2 == 0 { Some(word(i)) } else { None }, by: table(i) }
}
impl Holder {
    fn let_go(mut self, k: str) { self.by.remove(k) }
    fn empty(mut self) { self.texts = [] }
    fn renew(mut self, move s: String) { self.one = move s }
    fn change(mut self, move s: String) -> String { replace(mut self.one, move s) }
    fn turned(mut self from w, move w: Word) { self.word = Some(move w) }
    fn last(mut self, i: usize) -> usize { if self.texts.pop() is Some(t) { t.sum() } else { i } }
    fn through(mut self from w, move w: Word, move s: String, i: usize) {
        self.turned(move w)
        if i % 2 == 0 { self.renew(move s) } else { self.empty() }
    }
    fn shortened(mut self, n: usize) {
        self.texts.truncate(n)
        self.texts.retain(|s| s.len % 3 != 1)
        if n == 2 { self.texts.clear() }
    }
    fn noted(mut self, s: str, i: usize)
        needs Alloc
    {
        if i % 2 == 0 { self.one = "{s} {i}" } else { self.texts.push(s.to_string()) }
        if i % 5 > 2 { self.noted(s, i / 2) }
    }
    fn over(move self) -> usize { self.texts.sum() }
    fn into_one(move self, i: usize) -> String {
        if i % 3 == 0 { return move self.one }
        let Holder { texts: move texts, one, .. } = move self
        for t in move texts { if t.len % 4 == i % 4 { return move t } }
        move one
    }
}
trait Keeps {
    fn keep(mut self from w, move w: Word)
    fn parted(move self, i: usize) -> Word?
}
impl Keeps for Holder {
    fn keep(mut self from w, move w: Word) {
        if w.times % 2 == 0 { return }
        self.word = Some(move w)
    }
    fn parted(move self, i: usize) -> Word? { if i % 2 == 0 { move self.word } else { None } }
}
impl Keeps for Vec<String> {
    fn keep(mut self from w, move w: Word) { self = move w.parts }
    fn parted(move self, i: usize) -> Word? { None }
}
fn drop_it<T>(move x: T) {}
fn drop_word(move w: Word) -> usize { w.sum() }
fn keep_in<K: Keeps>(mut k: K, move w: Word) { k.keep(move w) }
fn part_of<K: Keeps>(move k: K, i: usize) -> Word? { k.parted(i) }
fn let_go<T>(move all: Vec<T>)
    needs Alloc
{
    all.free()
}
fn shrink(mut all: Vec<String>, n: usize) -> usize { if n > 0 && all.pop() is Some(t) { t.sum() +% shrink(mut all, n - 1) } else { 0 } }
fn either(move a: Vec<String>, move b: Vec<String>, i: usize) -> Vec<String> { if i % 2 == 0 { move a } else { move b } }
fn early(move a: Word, move b: Vec<String>, i: usize) -> Vec<String>
    fails usize
{
    if i % 5 == 3 { fail i }
    var out = move b
    if i % 2 == 0 { out = move a.parts }
    if i % 7 == 2 { fail out.len }
    move out
}
fn each_gone(mut h: Holder, xs: [usize]) -> usize {
    var sum = 0usize
    xs.iter().each(|x| {
        if h.texts.pop() is Some(t) { sum +%= t.sum() ^ x }
        if x % 3 == 0 { h.one = String.new() }
    })
    sum
}
fn swapped(mut a: Holder, mut b: Vec<String>, i: usize) {
    swap(mut a.texts, mut b)
    if i % 3 == 1 { b = take(mut a.texts) }
    defer { if i % 2 == 1 { a.texts = [] } }
    b.pop()
}
fn aside<T: Sum>(move x: T, i: usize) -> usize {
    provide Alloc = Heap {}
    let own = texts(i)
    let n = x.sum()
    if i % 2 == 0 { drop_it(move x) } else { drop_it(same(move x)) }
    n ^ own.sum()
}
fn aside_kept<K: Keeps>(mut k: K, move w: Word, i: usize) -> usize {
    provide Alloc = Heap {}
    let own = word(i)
    k.keep(move w)
    drop_it(word(i + 1))
    own.sum()
}
fn turned<T>(move x: T, i: usize)
    needs Alloc
{
    let y = same(move x)
    var z = Some(move y)
    if i % 2 == 0 { z = None }
}
fn first_is<T>(mut all: Vec<T>, move x: T) { if all.len > 0 { all[0] = move x } }
fn latest<T>(mut own: T, move x: T, i: usize) { if i % 3 != 0 { own = move x } }
fn length(s: str) -> usize { s.sum() }
fn all_of(xs: [String]) -> usize { xs.iter().map(|x| x.sum()).sum() }
fn only_first(a: str, b: str) -> str { if b.len % 3 == 1 { "short" } else { a } }
fn found_in(all: Vec<String>, key: str) -> str? {
    for a in all { if a == key || a.len % 4 == key.len % 4 { return Some(a) } }
    None
}
fn looked(all: Vec<String>, key: str, i: usize) -> str
    fails usize
{
    if i % 4 == 1 { fail i +% key.len }
    all.at(i % 3).map(|s| s.as_str()).or(key)
}
fn part_in(all: [String], i: usize) -> [String] { if i < all.len { all[i..] } else { all } }
fn name_in(w: Word, h: Holder) -> str { if w.times % 2 == 0 { w.name } else { h.one } }
fn drops_here<T>(move x: T, i: usize)
    needs Alloc
{
    if i % 3 == 0 { return }
    var all: Vec<T> = []
    all.push(move x)
    if i % 3 == 1 { all = [] }
}
fn drops_or_fails<T: Sum>(move x: T, i: usize) -> usize
    needs Alloc
    fails usize
{
    let n = x.sum()
    if i % 4 == 1 { fail n }
    let y = Some((move x, text(i)))
    if i % 4 == 2 { found(text(i), 3) catch { _ => fail n } }
    if y is Some((a, b)) { a.sum() ^ b.sum() } else { n }
}
fn writes_over<T>(mut own: T, move a: T, move b: T, i: usize)
    needs Alloc
{
    var x = move a
    if i % 2 == 0 { x = move b }
    if i % 3 == 0 { own = move x }
}
fn drops_later<T: Sum>(move x: T, i: usize) -> usize
    needs Alloc
{
    let f = move |k: usize| x.sum() +% k
    if i % 2 == 0 { f(i) } else { i }
}
"""

GUARD = """
const ROOM: usize = 256
struct Guard { heap: Heap = Heap {}, at: [usize; ROOM] = [0; ROOM], long: [usize; ROOM] = [0; ROOM], open: usize = 0, blind: bool = false }
impl Guard {
    fn made(mut self, at: usize, size: usize) {
        self.open += 1
        if self.open > ROOM / 2 { self.blind = true }
        if size == 0 || self.blind { return }
        var k = (at >> 3) *% 40503 % ROOM
        while self.at[k] > 1 { k = (k + 1) % ROOM }
        self.at[k] = at
        self.long[k] = size
    }
    fn gone(mut self, at: usize, size: usize) {
        self.open -%= 1
        if size == 0 || self.blind { return }
        var k = (at >> 3) *% 40503 % ROOM
        for _ in 0..ROOM {
            if self.at[k] == at || self.at[k] == 0 { break }
            k = (k + 1) % ROOM
        }
        if self.at[k] != at { panic("a block that was not made here comes back") }
        if self.long[k] != size { panic("a block comes back with another size") }
        self.at[k] = 1
        while self.at[k] == 1 && self.at[(k + 1) % ROOM] == 0 {
            self.at[k] = 0
            k = (k + ROOM - 1) % ROOM
        }
    }
}
impl Alloc for Guard {
    fn alloc(mut self, size: usize, align: usize) -> ptr<u8> {
        let p = self.heap.alloc(size, align)
        self.made(p.address(), size)
        p
    }
    fn grow(mut self, p: ptr<u8>, old: usize, new: usize, align: usize) -> ptr<u8> {
        let q = self.heap.grow(p, old, new, align)
        self.gone(p.address(), old)
        self.made(q.address(), new)
        q
    }
    fn free(mut self, p: ptr<u8>, size: usize, align: usize) {
        self.gone(p.address(), size)
        self.heap.free(p, size, align)
    }
    fn alloc_zeroed(mut self, size: usize, align: usize) -> ptr<u8> {
        let p = self.heap.alloc_zeroed(size, align)
        self.made(p.address(), size)
        p
    }
}
"""

BY_HAND = """
fn over<T>(x: T)
    needs Alloc
{
    dispose(x)
}
fn over_after<T>(x: T, turns: usize)
    needs Alloc
{
    if turns == 0 { over(x) } else { over_after(x, turns - 1) }
}
fn over_all<T>(move x: T)
    needs Alloc
{
    dispose(x)
}
fn lent_to<T>(x: T, f: fn(T)) { f(x) }
trait Ends {
    fn ended(self)
        needs Alloc
    {
        dispose(self)
    }
}
impl Ends for String {}
impl Ends for Word {}
impl Ends for Vec<String> {}

struct Pin { number: usize, twice: usize }
fn pin_at(at: usize) -> ptr<Pin>
    requires aligned<Pin>(at)
{
    int_to_ptr<Pin>(at)
}
@sealed
struct Pinned {
    at: usize
    invariant at != 0 && aligned<Pin>(at) && lasting(pin_at(at), 1)
}
impl Copy for Pinned {}
fn pinned(number: usize) -> Pinned
    needs Alloc
{
    let pin = Alloc.alloc(size_of<Pin>(), align_of<Pin>()).cast<Pin>()
    pin.store(Pin { number, twice: number *% 2 })
    Pinned { at: pin.address() }
}
fn number_at(p: Pinned) -> usize {
    let pin = pin_at(p.at).peek()
    if pin.twice != pin.number *% 2 { panic("what lies at a number was given back") }
    pin.number
}
"""

BY_THREADS = """
fn over_there<T: Sum + Owned>(move x: T) -> usize
    needs shared Alloc
{
    let n: Atomic<usize> = Atomic.new(0)
    let held: Lock<Vec<T>> = Lock.new([move x])
    threads(|mut t| { t.start(|| held.change(|mut all| if all.pop() is Some(y) { n.store(y.sum()) })) })
    n.load()
}
"""
OTHERS = """
@noinline
fn NAME_of_others(i: usize) -> KIND
    needs shared Alloc
{
    var made = [i, i + 1, i, i + 2].par_map(|k| NAME_here(k))
    made.swap_remove(i % 2 *% 2)
}
"""
SENT = """
@noinline
fn NAME_of_another(i: usize) -> KIND
    needs shared Alloc
{
    let made: Lock<Vec<KIND>> = Lock.new([])
    threads(|mut t| {
        t.start(|| {
            let mine = NAME_here(i)
            NAME_here(i + 1).sum()
            made.change(|mut all| all.push(move mine))
        })
    })
    var all = made.change(|mut all| take(mut all))
    all.pop().unwrap()
}
@noinline
fn NAME_sent(i: usize) -> KIND
    needs shared Alloc
{
    provide Io = Cores.new(2)
    let way: Channel<KIND> = Channel.new(1)
    var got: Vec<KIND> = []
    Io.scope(|mut tasks| {
        tasks.spawn(|| {
            way.send(NAME_here(i)) else {}
            way.send(NAME_here(i + 1)) else {}
            way.close()
        })
        for _ in 0..3 {
            if (way.receive() else { None }) is Some(x) { if got.len == 0 { got.push(move x) } }
        }
    })
    got.pop().unwrap()
}
"""
THREADS = bool(os.environ.get("KEPT_THREADS"))
BORROW = ("Word", "Shape", "Holder")
ALLOC = "shared Alloc" if THREADS else "Alloc"
if THREADS:
    PRELUDE = PRELUDE.replace("needs Alloc", "needs shared Alloc").replace("provide Alloc = Heap {}", "provide Alloc = SharedHeap {}")
    PRELUDE = "use std.cores.Cores\nuse std.lock.Lock\nuse std.sync.Atomic\nuse std.task.Channel\nuse std.thread.threads\n" + PRELUDE
    for name, kind in {"text": "String", "texts": "Vec<String>", "counts": "Vec<usize>", "word": "Word", "shape": "Shape", "table": "Map<String, Vec<String>>"}.items():
        head = f"fn {name}(i: usize) -> {kind}\n    needs shared Alloc\n{{\n"
        assert head in PRELUDE
        ways = [f"if i % 7 == {k} {{ return {name}_{way}(i) }}\n" for k, way in ((2, "of_others"), (4, "of_another"), (6, "sent")) if k == 2 or kind not in BORROW]
        PRELUDE = PRELUDE.replace(head, head + "".join(ways) + f"{name}_here(i)\n}}\n" + head.replace(name + "(", name + "_here(", 1))
        PRELUDE += (OTHERS if kind in BORROW else OTHERS + SENT).replace("NAME", name).replace("KIND", kind)
    PRELUDE += BY_THREADS

KINDS = {
    "String": "text", "Vec<String>": "texts", "Word": "word", "Shape": "shape", "Map<String, Vec<String>>": "table", "Option<Vec<String>>": "maybe", "Vec<usize>": "counts", "Holder": "holder",
}


ALLOCS = [f"{a} {{}}" for a in os.environ.get("KEPT_IN", "").split()] or (["", "", "SharedArena.new()", "SharedHeap {}", "SharedHeap {}"] if THREADS else [])
BY_HAND_TOO = any("Guard" in a for a in ALLOCS)


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.count = 0
        self.may_fail = True

    def fresh(self, stem):
        self.count += 1
        return f"{stem}{self.count}"

    def line(self, *parts):
        return Node(*parts, "\n", removable=True)

    def number(self):
        return self.r.choice([*self.numbers, "sum % 9", str(self.r.randrange(9))])

    def of(self, kind, loose=False):
        known = [v for v, k, level in self.owned if k == kind and (not loose or level >= self.floor)]
        return self.r.choice(known) if known else None

    def text(self):
        r = self.r
        k = r.random()
        if k < 0.35 and self.views:
            return r.choice(self.views)
        if k < 0.6 and self.of("String"):
            return self.of("String") + r.choice(["", ".as_str()"])
        if k < 0.75 and self.of("Vec<String>"):
            return f"{self.of('Vec<String>')}.at({self.number()}).map(|s| s.as_str()).or(\"\")"
        if k < 0.85:
            return f"{self.of('Word') or 'room.last'}.name.as_str()"
        if k < 0.88:
            return f"longest({self.text()}, {self.text()})"
        return '"a literal"'

    def make(self, kind):
        r = self.r
        k = r.random()
        self.nested += 1
        if self.nested > 12:
            k = 1
        if k < 0.25:
            own = self.of(kind, True)
            if own:
                self.owned = [x for x in self.owned if x[0] != own]
                how = r.random()
                if how < 0.25:
                    return f"once_apart(|| move {own})"
                if how < 0.35:
                    return f"if_even({self.number()}, || move {own}, || {KINDS[kind]}(2))"
                if how < 0.4:
                    return f"(if {self.number()} % 3 == 1 {{ move {own} }} else {{ {KINDS[kind]}(4) }})"
                return f"move {own}"
        if k < 0.3:
            return f"same({self.make(kind)})"
        if k < 0.36:
            return f"(if {self.number()} % 2 == 0 {{ {KINDS[kind]}({self.number()}) }} else {{ {KINDS[kind]}(3) }})"
        if k < 0.38 and self.may_fail:
            return f"found({self.make(kind)}, {self.number()})?"
        if k < 0.42 and kind == "String":
            return f'"{{{self.number()}}} {{sum % 7}}"'
        if k < 0.5 and kind == "String":
            return f"{self.text()}.to_string()"
        if k < 0.5 and kind == "Vec<String>":
            return f"[{self.make('String')}, {self.make('String')}]"
        if k < 0.5 and kind == "Word":
            return f"Word {{ name: {self.make('String')}, parts: {self.make('Vec<String>')}, times: {self.number()}, tree: tree({self.number()}) }}"
        if k < 0.5 and kind == "Option<Vec<String>>":
            return f"Some({self.make('Vec<String>')})"
        if k < 0.55 and kind == "Vec<String>" and self.may_fail:
            return f"attempt({self.number()})?"
        if k < 0.6 and kind == "Vec<String>":
            return f"(attempt({self.number()}) catch {{ e => {r.choice(['e.why.clone()', 'texts(e.k)', '[]'])} }})"
        return f"{KINDS[kind]}({self.number()})"

    def scoped(self, head, count, depth, end="}\n", loop=False, first=()):
        saved = [*self.owned], [*self.views], [*self.numbers], self.level, self.loops, self.floor
        self.level += 1
        self.loops += loop
        if loop:
            self.floor = self.level
        lead = [f(self) for f in first]
        inside = [self.statement(depth - 1) for _ in range(count)]
        inside += [self.line(f"sum = sum *% 31 +% {v}.sum()") for v, _, level in self.owned if level == self.level and self.r.random() < 0.5]
        moved = {v for v, *_ in saved[0]} - {v for v, *_ in self.owned}
        self.owned, self.views, self.numbers, self.level, self.loops, self.floor = saved
        self.owned = [x for x in self.owned if x[0] not in moved]
        return Node(head, " {\n", *lead, *inside, end, removable=True)

    def turn(self, depth):
        r = self.r
        k = self.fresh("k")

        def number(name):
            def add(gen):
                gen.numbers.append(name)
                return ""
            return add

        def view(name):
            def add(gen):
                gen.views.append(name)
                return ""
            return add

        kind = r.randrange(6)
        count = r.randrange(2, 7)
        if kind < 3:
            return self.scoped(f"for {k} in 0..{r.randrange(2, 9)}usize", count, depth, loop=True, first=[number(k)])
        if kind == 3:
            node = self.scoped(f"while {k} < {r.randrange(2, 9)}", count, depth, loop=True, first=[lambda g: f"{k} += 1\n", number(k)])
            return Node(f"var {k} = 0\n", node, removable=True)
        if kind == 4:
            return self.scoped(f"for {k} in many({self.number()})", count, depth, loop=True, first=[view(k)])
        node = self.scoped("loop", count, depth, loop=True, first=[lambda g: f"{k} += 1\nif {k} > {r.randrange(1, 7)} {{ break }}\n", number(k)])
        return Node(f"var {k} = 0\n", node, removable=True)

    def lent(self):
        r = self.r
        self.may_fail = False
        self.nested = 0
        own, all_, x, n = self.make("String"), self.make("Vec<String>"), self.fresh("x"), self.number()
        named = [v for v in self.views if v[0] == "w"]
        w = r.choice(named) if named else None
        if r.random() < 0.15:
            v, kind = self.fresh("v"), r.choice(["Vec<String>", "Vec<usize>"])
            how = r.choice([f"{x}.clone()", f"{{{x}}}".join(['"', '"'])]) if kind == "Vec<String>" else f"{x}.sum()"
            self.owned.append((v, kind, self.level))
            return self.line(f"var {v}: {kind} = {all_}.iter().map(|{x}| {how}).collect()")
        ways = [
            f"put(mut seen, [{own}.as_str(), \"x\"])", f"put_one(mut seen, {own}.as_str())", f"seen.push({own}.as_str())",
            f"each_of([{own}.as_str(), \"y\"], |{x}| seen.push({x}))", f"{all_}.iter().each(|{x}| seen.push({x}.as_str()))",
            f"sum +%= {all_}.iter().map(|{x}| {{\nseen.push({x}.as_str())\n{x}.len\n}}).sum()",
            f"for {x} in {all_}.iter() {{ if {x}.len % 3 != 1 {{ seen.push({x}.as_str()) }} }}",
            f"sum +%= {all_}.iter().map(|{x}| {x}.sum()).fold(3, |a, b| a *% 5 +% b)", f"if {all_}.iter().any(|{x}| {x}.len % 5 == {n} % 5) {{ sum +%= 1 }}",
            f"sum +%= {all_}.iter().filter(|{x}| {x}.len > {n} % 9).count()", f"sum +%= {all_}.iter().zip({self.make('Vec<String>')}.iter()).map(|(a, b)| a.sum() ^ b.sum()).sum()",
            f"sum +%= {all_}.iter().enumerate().map(|(i, {x})| i ^ {x}.len).max().or(0)", f"sum +%= \"{{text({n})}} {{texts({n})[1]}}\".sum()",
            f"if {all_}.iter().find(|{x}| {x}.len > {n} % 7) is Some({x}) {{ sum +%= {x}.sum() }}", f"sum +%= pick_of([{own}.as_str(), \"z\"], {n}).sum()",
        ]
        if w:
            ways += [f"set(mut {w}, {own}.as_str())", f"each_of([{own}.as_str()], |{x}| {{ {w} = {x} }})", f"{all_}.iter().each(|{x}| {{ {w} = {x}.as_str() }})", f"{w} = pick_of([{own}.as_str(), \"z\"], {n})", f"{w} = longest({own}, {self.make('String')})"]
        near = "".join(f"var {v} = \"\"\n" for v in ([w] if w else []))
        return self.line(f"{{\n{near}var seen: Vec<str> = []\n{r.choice(ways)}\nfor s in seen {{ sum = sum *% 31 +% s.sum() }}\n{f'sum +%= {w}.sum()' if w else ''}\n}}")

    def unnamed(self):
        r = self.r
        self.may_fail, self.nested = False, 0
        n, x = self.number(), self.fresh("x")
        s, t, all_, h, w = (self.make(k) for k in ["String", "String", "Vec<String>", "Holder", "Word"])
        view = r.choice([
            f"longest({s}, {t})", f"longest({self.text()}, {s})", f"only_first({self.text()}, {t})", f"only_first({s}, {t})", f"found_in({all_}, {t}).or(\"\")", f"found_in({all_}, {s}).or({self.text()})",
            f"(looked({all_}, {t}, {n}) catch {{ _ => \"none\" }})", f"part_in({all_}[0..], {n})[0].as_str()", f"name_in({w}, {h})", f"{all_}[0].as_str()", f"{w}.parts.at({n}).map(|s| s.as_str()).or(\"\")", f"{h}.one.trim()",
            f"longest(only_first({s}, {t}), found_in({all_}, \"x\").or(\"y\"))",
        ])
        kind = r.choice(list(KINDS))
        ways = [
            f"let {x} = {view}\nsum = sum *% 31 +% {x}.sum()", f"if {view}.len > {n} {{ sum +%= 3 }}", f"let {x} = {view}\nif {n} % 5 == 2 {{ return {self.result()} }}\nsum +%= {x}.sum()",
            f"var {x} = 0usize\nwhile {x} < 4 && {view}.len > {x} {{\n{x} += 1\nif {x} == {n} {{ continue }}\nsum +%= {x}\n}}", f"match found_in({all_}, {t}) {{\nSome({x}) => sum +%= {x}.sum()\nNone => sum +%= 1\n}}",
            f"for {x} in part_in({all_}, {n}) {{\nif {x}.len % 5 == 1 {{ {r.choice(['break', 'continue'])} }}\nsum +%= {x}.sum()\n}}", f"sum +%= {{\nlet {x} = {view}\n{x}.sum() ^ {view}.len\n}}",
            f"let {x} = looked({all_}, {t}, {n}) catch {{ e => fail Odd {{ k: e, why: {self.make('Vec<String>')} }} }}\nsum +%= {x}.sum()", f"[1usize, {n}].iter().each(|{x}| {{ sum +%= longest(text({x}), text({x} +% 1)).sum() }})",
            f"sum +%= {h}.last({n})", f"{h}.renew({s})", f"sum +%= {h}.change({s}).sum()", f"{h}.shortened({n} % 3)", f"sum +%= shrink(mut {all_}, {n} % 4)", f"stash(mut {all_}, {s})", f"stash(mut {w}.parts, {s})", f"{h}.empty()",
            f"latest(mut {self.make(kind)}, {self.make(kind)}, {n})", f"for {x} in mut {all_}[0..] {{ {x}.push_str({self.text()}) }}", f"sum +%= length({view})", f"{all_}.push({s})",
            f"drops_here({self.make(kind)}, {n})", f"sum +%= drops_or_fails({self.make(kind)}, {n}) catch {{ e => e }}", f"writes_over(mut {self.make(kind)}, {self.make(kind)}, {self.make(kind)}, {n})", f"sum +%= drops_later({self.make(kind)}, {n})",
            f"drops_here(({self.make(kind)}, {self.make('String')}), {n})", f"drops_here(Some({self.make(kind)}), {n})", f"drops_here([{self.make(kind)}], {n})",
        ]
        own = self.of(kind)
        if own:
            ways += [f"writes_over(mut {own}, {self.make(kind)}, {self.make(kind)}, {n})"] * 3
        return self.line(f"if true {{\n{r.choice(ways)}\n}}")

    def piece(self, deep=0):
        r = self.r
        n, k = self.number(), r.random()
        if k < 0.5:
            return f'"{{{n}}} {{{self.text()}}} {{sum % 7}}"'
        if k < 0.6:
            t = self.text()
            return f"{t}[{t}.len / 2..]" if t in self.views else t
        if k < 0.75 or deep > 2:
            return self.text()
        if k < 0.82:
            x = self.fresh("x")
            return f"{{\nlet {x} = \"{{{n}}} {{sum}}\"\nif {n} % 3 == 0 {{ {x} }} else {{ {self.piece(deep + 1)} }}\n}}"
        if k < 0.9:
            return f"match {n} % 3 {{\n0 => {self.piece(deep + 1)}\n1 => \"one\"\n_ => {self.piece(deep + 1)}\n}}"
        return f"if {n} % 3 != 1 {{ {self.piece(deep + 1)} }} else {{ {self.piece(deep + 1)} }}"

    def chosen(self):
        r = self.r
        self.may_fail, self.nested = False, 0
        n, t = self.number(), self.fresh("t")
        node = self.line(f"let {t} = if {n} % {r.randrange(2, 5)} != 1 {{ {self.piece()} }} else {{ {self.piece()} }}")
        self.views.append(t)
        h = self.of("Holder")
        if h and r.random() < 0.5:
            return Node(node, self.line(f"{h}.noted({r.choice([t, self.piece(3)])}, {n})"), removable=True)
        return node

    def without_an_alloc(self):
        r = self.r
        self.may_fail, self.nested = False, 0
        n, x = self.number(), self.fresh("x")
        kind = r.choice(list(KINDS))
        own = self.of(kind)
        ways = [
            f"sum +%= aside({self.make(r.choice(list(KINDS)))}, {n})", f"turned({self.make(r.choice(list(KINDS)))}, {n})", *([f"latest(mut {own}, {self.make(kind)}, {n})"] if own else []),
            f"drop_it({self.make(r.choice(list(KINDS)))})", f"sum +%= drop_word({self.make('Word')})", f"sum +%= {self.make('Holder')}.over()",
            f"sum +%= {self.make('Holder')}.into_one({n}).sum()", f"sum +%= part_of({self.make(r.choice(['Holder', 'Vec<String>']))}, {n}).sum()",
            f"sum +%= either({self.make('Vec<String>')}, {self.make('Vec<String>')}, {n}).sum()",
            f"sum +%= (early({self.make('Word')}, {self.make('Vec<String>')}, {n}) catch {{ e => texts(e) }}).sum()",
            f"sum +%= length(if {n} % 2 == 0 {{ \"{{sum}} {{{n}}}\" }} else {{ {self.text()} }})",
            f"sum +%= length(match {n} % 3 {{\n0 => text({n})\n1 => \"one {{{n}}}\"\n_ => {self.text()}\n}})",
            f"sum +%= all_of(if {n} % 3 != 0 {{ texts({n}) }} else {{\nlet {x} = text({n})\neither([{x}.to_string()], texts({n}), {n})\n}})",
            f"sum +%= length(if {n} % 2 == 0 {{ if {n} % 3 == 0 {{ return {self.result()} }}\n\"{{sum}}\" }} else {{ text({n}) }})",
        ]
        all_ = self.of("Vec<String>")
        if all_:
            ways += [f"first_is(mut {all_}, {self.make('String')})", f"sum +%= aside_kept(mut {all_}, {self.make('Word')}, {n})", f"sum +%= shrink(mut {all_}, {n})", f"keep_in(mut {all_}, {self.make('Word')})", f"{all_}.keep({self.make('Word')})"]
        h = self.of("Holder")
        if h:
            more = [
                f"{h}.let_go(\"key {r.randrange(4)}\")", f"{h}.empty()", f"{h}.renew({self.make('String')})", f"sum +%= {h}.change({self.make('String')}).sum()", f"{h}.change({self.make('String')})",
                f"{h}.turned({self.make('Word')})", f"sum +%= {h}.last({n})", f"{h}.through({self.make('Word')}, {self.make('String')}, {n})", f"{h}.shortened({n} % 4)",
                f"{h}.keep({self.make('Word')})", f"keep_in(mut {h}, {self.make('Word')})", f"sum +%= each_gone(mut {h}, [{n}, 3, sum % 7])", f"swapped(mut {h}, mut room.texts, {n})",
                f"swapped(mut {h}, mut {h}.texts, {n})", f"[1usize, {n}].iter().each(|{x}| {{ {h}.shortened({x} % 3) }})", f"fill(mut {h}, |mut q| q.empty())",
            ]
            ways += more + more
        return self.line(r.choice(ways))

    def by_hand(self):
        r = self.r
        self.may_fail = False
        if self.apart == 0 and r.random() < 0.4:
            return self.line(r.choice([f"pins.push(pinned({self.number()}))", f"last_pin = pinned({self.number()})\nsum +%= number_at(last_pin)", f"for p in 0..3usize {{\nlet lines = texts({self.number()})\npins.push(pinned(p +% lines.len))\n}}", f"let pin_{self.fresh('p')} = |n: usize| pinned(n)\npins.push(pin_p{self.count}({self.number()}))\npins.push(pin_p{self.count}({self.number()}))"]))
        kind = r.choice(["String", "Vec<String>", "Word"])
        v = self.fresh("h")
        end = r.choice([f"over({v})", f"over_after({v}, {r.randrange(4)})", f"over_all(move {v})", f"lent_to({v}, over)", f"lent_to({v}, |x| over(x))", f"let f{v} = |x: {kind}| over(x)\nf{v}({v})", f"let f{v} = |x: {kind}| over(x)\nlent_to({v}, f{v})", f"{v}.ended()", f"if sum % 2 == 0 {{ over({v}) }} else {{ {v}.ended() }}"])
        return self.line(f"let {v}: {kind} = {KINDS[kind]}({self.number()})\nsum +%= {v}.sum()\n{end}")

    def statement(self, depth):
        r = self.r
        self.nested = 0
        if BY_HAND_TOO and r.random() < 0.12:
            return self.by_hand()
        if r.random() < 0.15:
            return self.without_an_alloc()
        if r.random() < 0.1:
            return self.lent()
        if r.random() < 0.16:
            return self.unnamed()
        if r.random() < 0.1:
            return self.chosen()
        if r.random() < 0.08:
            return self.freed()
        self.may_fail = True
        kind = r.choice(list(KINDS))
        k = r.random()
        if depth > 0 and k < 0.2:
            return self.turn(depth)
        if depth > 0 and k < 0.27:
            head = r.choice([f"if {self.number()} % 3 != 1", "if true", "do"])
            return self.scoped(head if head != "do" else "if sum % 2 == 0", r.randrange(2, 6), depth)
        if depth > 0 and k < 0.31:
            self.apart += 1
            node = self.scoped("if true", r.randrange(2, 6), depth)
            self.apart -= 1
            node.parts.insert(2, self.line(f"provide Alloc = {r.choice(ALLOCS or ['Arena(4.kib)', 'Arena {}', 'Heap {}'])}"))
            return node
        if k < 0.45:
            v = self.fresh("v")
            node = self.line(f"var {v}: {kind} = {self.make(kind)}")
            self.owned.append((v, kind, self.level))
            return node
        if k < 0.55:
            into = self.of(kind)
            if into:
                return self.line(f"{into} = {self.make(kind)}")
        if k < 0.62:
            into = self.of("Vec<String>")
            if into:
                return self.line(r.choice([f"{into}.push({self.make('String')})", f"stash(mut {into}, {self.make('String')})", f"if {into}.len > 0 {{ {into}[0] = {self.make('String')} }}", f"if {into}.len > 0 && {into}[0].len < 999 {{ {into}[0].push_str({self.text()}) }}", f"{into}.clear()", f"let _ = {into}.pop()", f"{into}.pop()", f"{into}.truncate({self.number()})", f"{into}.retain(|s| s.len % 3 != {r.randrange(3)})", f"if {into}.pop() is Some(last) {{ {r.choice(['sum +%= last.sum()', f'{into}.push(move last)', 'room.texts.push(move last)'])} }}"]))
        if k < 0.66:
            into = self.of("Map<String, Vec<String>>")
            if into:
                return self.line(r.choice([f"{into}.insert({self.make('String')}, {self.make('Vec<String>')})", f"{into}.remove(\"key {self.r.randrange(4)}\")", f"{into}.remove({self.make('String')})", f"if {into}.remove(text({self.number()})) is Some(old) {{ sum +%= old.sum() }}", f"{into}.retain(|k, v| (k.len + v.len) % 3 != {r.randrange(3)})", f"{into}.clear()", f"{into}.insert(\"key {{{self.number()}}}\", {self.make('Vec<String>')})"]))
        if k < 0.68:
            self.may_fail = False
            x = self.fresh("x")
            return self.line(r.choice([
                self.make(kind), f"sum +%= {KINDS[kind]}({self.number()}).sum()", f"sum +%= {KINDS['Vec<String>']}({self.number()})[1].len",
                f"sum +%= word({self.number()}).parts.len", f"for {x} in {self.make('Vec<String>')} {{ sum = sum *% 31 +% {x}.sum() }}",
                f"for {x} in texts({self.number()}) {{ if {x}.len % 3 == 1 {{ {r.choice(['break', 'continue', f'room.texts.push({x}.to_string())'])} }} }}",
                f"for ({x}, y) in table({self.number()}) {{ sum = sum *% 31 +% {x}.sum() +% y.sum() }}",
                f"match shape({self.number()}) {{\nNamed(s) => room.texts.push(move s)\nBoth(w, s) => {{ sum +%= w.sum() ^ s.sum() }}\nMany(v) => room.last.parts = move v\nDot => {{}}\n}}",
                f"if text({self.number()}) == text({self.number()}) {{ sum +%= 1 }}",
                f"let ({x}, y{x}) = (word({self.number()}), {self.make('String')})\nsum +%= {x}.sum() ^ y{x}.sum()",
            ]))
        if k < 0.7 and r.random() < 0.6 or k > 0.98:
            return self.parted(kind)
        if k < 0.7:
            v = self.fresh("w")
            node = self.line(f"var {v} = {self.text()}")
            self.views.append(v)
            return node
        named = [v for v in self.views if v[0] == "w"]
        if k < 0.75 and named:
            return self.line(f"{r.choice(named)} = {self.text()}")
        if k < 0.79:
            what = r.choice([f"room.texts.push({self.make('String')})", f"room.last = {self.make('Word')}", f"room.by.insert({self.make('String')}, {self.make('Vec<String>')})", f"room.seen = {self.text()}", f"room.last.tree = tree({self.number()})", f"room.last.tree = if room.last.tree.at({self.number()} % 3) is Some(x) {{ x.clone() }} else {{ Value.Null }}", f"sum +%= first_part(room.last.tree).sum()", f"sum +%= first_part(tree({self.number()})).sum()", f"sum +%= take_tree(mut room.last).sum()", f"room.some = {self.make('Option<Vec<String>>')}", f"swap(mut room.last.parts, mut room.texts)", f"room.texts = take(mut room.last.parts)", f"if room.last.name.len < 999 {{ room.last.name.push_str({self.text()}) }}"])
            return self.line(what)
        if k < 0.81 and not self.apart:
            return self.line(f'''chain = Some(Ref.new(Link {{ word: {r.choice(['given', '"a literal"'])}, times: {self.number()}, next: chain }}))''')
        if k < 0.85:
            into = self.of(kind)
            self.may_fail = False
            if into:
                return self.line(r.choice([f"fill(mut {into}, |mut q| {{ q = {self.make(kind)} }})", f"sum +%= replace(mut {into}, {self.make(kind)}).sum()", f"{{\nvar other = {self.make(kind)}\nswap(mut {into}, mut other)\n}}"]))
        if k < 0.88:
            return self.line(r.choice([f"sum +%= run(|q| word(q).sum() +% {self.text()}.len, {self.number()})", f"sum +%= note({self.number()})", f"Log.note({self.text()})", f"sum +%= deep({self.number()})", f"sum +%= at_once({self.number()})", f"sum +%= slow({self.number()})", f"sum +%= deeper({self.number()}, mut room.texts)", f"sum +%= both({self.number()}) catch {{ e => e.why.sum() }}", 'Out.println("{sum}")']))
        if k < 0.91 and not self.apart:
            self.may_fail = False
            v = self.fresh("f")
            return self.line(f"let {v}: move fn(usize) -> usize = {{\nlet held: Vec<String> = {self.make('Vec<String>')}\nmove |q| q +% held.sum()\n}}\nkeep.push(move {v})")
        if k < 0.94 and self.loops:
            return self.line(f"if {self.number()} % 5 == 2 {{ {r.choice(['break', 'continue'])} }}")
        if k < 0.95:
            return self.line(f"if sum % 11 == 3 {{ return {self.result()} }}")
        if k < 0.96:
            return self.line(f"if {self.number()} % 7 == 3 {{ fail Odd {{ k: sum % 9, why: {self.make('Vec<String>')} }} }}")
        if k < 0.965:
            return self.line(f"sum +%= both({self.number()})?")
        if k < 0.97:
            return self.line(f"defer {{ sum = sum *% 3 +% {self.text()}.sum() }}")
        shown_kind = self.of(kind)
        return self.line(f"sum = sum *% 31 +% {shown_kind or self.text()}.sum()")

    def freed(self):
        r = self.r
        kind = r.choice(["String", "String", "Vec<String>", "Word", "Shape", "Option<Vec<String>>", "Holder", "Map<String, Vec<String>>"])
        own = self.of("Vec<String>", True) if kind == "String" and r.random() < 0.6 else None
        if own:
            self.owned = [x for x in self.owned if x[0] != own]
            lead = ""
        elif r.random() < 0.15:
            return self.line(f"{self.make('Vec<String>')}.free()")
        else:
            own = self.fresh("v")
            lead = f"var {own}: Vec<{kind}> = [{', '.join(self.make(kind) for _ in range(r.randrange(1, 4)))}]\n"
        lead += r.choice(["", "", f"if {own}.pop() is Some(last) {{ sum +%= last.sum() }}\n", f"for x in {own} {{ sum +%= x.sum() }}\n", f"{own}.push({KINDS[kind]}({self.number()}))\n", f"while {own}.pop() is Some(last) {{ sum = sum *% 3 +% last.sum() }}\n"])
        last = r.choice([f"{own}.free()"] * 4 + [f"let_go(move {own})", f"if {self.number()} % 3 == 1 {{ {own}.free() }}", f"defer {own}.free()", f"if {self.number()} % 3 == 1 {{ let_go(move {own}) }} else {{ {own}.free() }}"])
        return self.line(lead + last)

    def parted(self, kind):
        r = self.r
        self.may_fail = False
        own = self.of(kind, True)
        how = r.randrange(11)
        if how == 5:
            a, b = self.fresh("v"), self.fresh("v")
            node = self.line(f"var Word {{ name: move {a}, parts: move {b}, .. }} = {self.make('Word')}")
            self.owned += [(a, "String", self.level), (b, "Vec<String>", self.level)]
            return node
        if how == 6:
            self.owned.append((self.fresh("v"), "String", self.level))
            return self.line(f"var {self.owned[-1][0]} = {self.make('Word')}.into_name({self.number()})")
        if how == 7 and self.loops:
            outer = [(v, k) for v, k, level in self.owned if 0 <= level < self.level]
            if outer:
                v, k = r.choice(outer)
                return self.line(f"if {self.number()} % 4 == 2 {{\nsum +%= same(move {v}).sum()\n{r.choice(['break', f'{v} = {self.make(k)}', f'return {self.result()}'])}\n}}")
        if not own:
            own = self.fresh("v")
            lead = f"var {own}: {kind} = {KINDS[kind]}({self.number()})\n"
        else:
            lead = ""
        self.owned = [x for x in self.owned if x[0] != own]
        gone = f"over_there(move {own})" if THREADS and kind not in BORROW and r.random() < 0.5 else f"same(move {own}).sum()"
        away = f"{lead}if {self.number()} % 3 == 1 {{ sum +%= {gone} }}"
        if how >= 9:
            return self.line(away)
        if how == 8:
            self.owned.append((own, kind, self.level))
            return self.line(f"{away}\n{own} = {self.make(kind)}")
        if how < 2 and kind[:3] != "Vec" and kind != "String":
            how = 2
        if how == 0:
            return self.line(f"{lead}sum +%= {own}.sum()\n{own}.free()")
        self.owned.append((own, kind, -1))
        if how == 1:
            return self.line(f"{lead}defer {own}.free()")
        if how == 2:
            return self.line(f"{lead}defer sum = sum *% 31 +% same(move {own}).sum()")
        if how == 3:
            return self.line(f"{lead}defer {{ if sum % 2 == 0 {{ sum +%= same(move {own}).sum() }} }}")
        return self.line(f"{lead}defer {{\nsum = sum *% 31 +% {own}.sum()\n{own} = {self.make(kind)}\n}}")

    def result(self):
        own = self.of(self.gives)
        return f"move {own}" if own and self.r.random() < 0.7 else f"{KINDS[self.gives]}(sum % 9)"

    def function(self, name):
        r = self.r
        self.gives = r.choice(list(KINDS))
        self.owned, self.views, self.numbers, self.level, self.loops, self.floor, self.apart = [], ["given"], ["at"], 0, 0, 0, 0
        body = []
        if r.random() < 0.6:
            body.append(self.line(f"var held = holder({self.number()})"))
            self.owned.append(("held", "Holder", 0))
        body += [self.statement(3) for _ in range(r.randrange(7, 18))]
        ends = [self.line(f"sum = sum *% 31 +% {v}.sum()") for v, _, _ in self.owned] + [self.line(f"sum = sum *% 31 +% {v}.sum()") for v in self.views]
        last = [self.line(f"if true {{ return {self.result()} }}")]
        head = f"\nfn {name}(at: usize, given: str, mut room: Room, mut sum: usize) -> {self.gives}\n    fails Odd\n    needs {ALLOC}, Log, Out, Io\n{{\n"
        head += "var chain: Ref<Link>? = None\nvar keep: Vec<move fn(usize) -> usize> = []\nvar seen: Vec<str> = []\n"
        if BY_HAND_TOO:
            head += "var pins: Vec<Pinned> = []\nvar last_pin = pinned(1)\n"
        tail = "for p in pins { sum = sum *% 31 +% number_at(p) }\nsum +%= number_at(last_pin)\n" if BY_HAND_TOO else ""
        tail += "sum = sum *% 31 +% chain.sum()\nfor f in keep { sum = sum *% 31 +% f(3) }\nfor s in seen { sum = sum *% 31 +% s.sum() }\n"
        return cat(head, *body, tail, *ends, *last, f"{KINDS[self.gives]}(1)\n}}\n")

    def program(self):
        r = self.r
        names = [self.fresh("made") for _ in range(2)]
        made = [self.function(n) for n in names]
        given = r.choice(ALLOCS or ["", "", "Arena {}", "Arena {}", "Arena(4.kib)", "Heap {}"])
        main = f"\nfn main()\n    needs {ALLOC}, Out, Io\n{{\n{given and f'provide Alloc = {given}'}\nprovide Log = Lines {{}}\n"
        main += 'var room = Room { texts: [], by: Map.new(), last: word(1), seen: "", some: None }\nvar sum = 1usize\n'
        main += f"for i in 0..{r.randrange(3, 7)}usize {{\n"
        for n in names:
            main += f'match try {n}(i, "given", mut room, mut sum) {{\nOk(r) => Out.println("{{sum}} {{r.sum()}}")\nErr(e) => Out.println("{{sum}} failed {{e.k}} {{e.why.sum()}}")\n}}\n'
        main += '}\nOut.println("{sum} {room.sum()} {Log.sum()}")\n}\n'
        return cat("@trusted\n\nuse std.intrinsics.{align_of, dispose, int_to_ptr, size_of}\nuse std.memory.{aligned, lasting}\n" if BY_HAND_TOO else "", PRELUDE, GUARD + BY_HAND if BY_HAND_TOO else "", *made, main)


def judge(seeds):
    trees = {str(KEEP / f"{seed}.dream"): Gen(seed).program() for seed in seeds}
    done, open_ = {}, dict(trees)
    for _ in range(REPAIRS * 2):
        for path, tree in open_.items():
            pathlib.Path(path).write_text(shown(tree)[0])
        said = ask(open_)
        again = {}
        for path, tree in open_.items():
            if said[path].startswith("rejected") and repaired(tree, said[path]):
                again[path] = tree
            else:
                done[path] = said[path]
        open_ = again
        if not open_:
            break
    done.update({path: "rejected, too often" for path in open_})
    for path, said in done.items():
        if said.startswith("agreed"):
            os.remove(path)
    return list(done.items())


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: kept.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    batches = [range(at, min(at + BATCH, first + count)) for at in range(first, first + count, BATCH)]
    with concurrent.futures.ProcessPoolExecutor(jobs) as pool:
        results = [x for batch in pool.map(judge, batches) for x in batch]
    agreed = sum(said.startswith("agreed") for _, said in results)
    rejected = [x for x in results if x[1].startswith("rejected")]
    bad = [x for x in results if not x[1].startswith(("agreed", "rejected"))]
    print(f"{count} programs: {agreed} agreed, {len(rejected)} rejected, {len(bad)} failed")
    for said, n in collections.Counter(re.sub(r"\d+", "#", " ".join(said.split())[:240]) for _, said in rejected).most_common(8):
        print(f"{n} times {said}")
    for path, said in bad[:12]:
        print(f"{path}: {' '.join(said.split())[:400]}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
