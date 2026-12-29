import collections
import concurrent.futures
import os
import pathlib
import re
import subprocess
import sys
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or ROOT / "target/whose_is_it")
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug,-O,--interp").split(",")
JOBS = int(os.environ.get("JOBS") or os.cpu_count())
MARKED = """@trusted
use std.alloc.{Alloc, Heap}

pub struct Marked { pub heap: Heap, pub id: usize }

impl Marked {
    fn check(self, p: ptr<u8>, front: usize) {
        let of = p.at(p.address() - front).cast<usize>().load()
        if of != self.id { panic("block of {of} given to {self.id}") }
    }
}

impl Alloc for Marked {
    fn alloc(mut self, size: usize, align: usize) -> ptr<u8> {
        let front = align.max(16)
        let p = self.heap.alloc(size + front, front)
        p.cast<usize>().store(self.id)
        p.add(front)
    }
    fn grow(mut self, p: ptr<u8>, old: usize, new: usize, align: usize) -> ptr<u8> {
        let front = align.max(16)
        self.check(p, front)
        self.heap.grow(p.at(p.address() - front), old + front, new + front, front).add(front)
    }
    fn free(mut self, p: ptr<u8>, size: usize, align: usize) {
        let front = align.max(16)
        self.check(p, front)
        self.heap.free(p.at(p.address() - front), size + front, front)
    }
    fn alloc_zeroed(mut self, size: usize, align: usize) -> ptr<u8> {
        let front = align.max(16)
        let p = self.heap.alloc_zeroed(size + front, front)
        p.cast<usize>().store(self.id)
        p.add(front)
    }
}
"""
HEAD = """use std.alloc.{Alloc, Heap}
use std.box.Box
use std.map.{Map, Set}
use std.btree.{BTree, SortedSet}
use std.collections.{Deque, MinHeap, Slab}
use std.lock.{Lock, Once}
use std.iter.{from_fn, once, unzip}
use std.mem.{replace, swap}
use std.refs.Slots
use std.task.{Channel, TaskIo}
use std.time.{millis, seconds}
MORE
enum Bad { Off }
@derive(Eq, Ord, Hash, Clone) struct Rec { name: String, all: Vec<usize> }
@noinline fn text(n: usize) -> String needs Alloc { var s = "text {n} ".to_string(); for i in 0..WIDE { s.push('a') }; s }
@noinline fn list(n: usize) -> Vec<usize> needs Alloc { (n..n + 3 + WIDE / 8).collect() }
@noinline fn rec(n: usize) -> Rec needs Alloc { Rec { name: text(n), all: list(n) } }
@noinline fn pair(n: usize) -> (String, usize) needs Alloc { (text(n), n) }
@noinline fn even(n: usize) -> bool { n % 2 == 0 }
@noinline fn fills<T>(mut v: Vec<T>, f: fn(usize) -> T) needs Alloc { v.push(f(7)) }
@noinline fn once_more<T>(f: fn(usize) -> T) -> usize needs Alloc { let v = f(8); 1 }
@noinline fn puts<K: Hash + Eq>(mut s: Set<K>, move k: K) needs Alloc { s.insert(move k); }
@noinline fn sets<K: Hash + Eq>(move a: K, move b: K) -> usize needs Alloc { var s: Set<K> = Set.new(); s.insert(move a); s.insert(move b); s.len() }
@noinline fn two<T>(f: fn(usize) -> T, n: usize) -> Vec<T> needs Alloc { [f(n), f(n + 1)] }
@noinline fn asks_owned<T>(move f: move fn(usize) -> T) -> usize needs Alloc { let v = f(8); let more = f(9); 1 }
@noinline fn asks_failing<T>(f: fn(usize) -> T fails String, n: usize) -> usize needs Alloc { match try f(n) { Ok(v) => 1, Err(e) => e.len } }
@noinline fn third<T>(move v: T, n: usize) -> usize needs Alloc { let kept: Vec<T> = [move v]; kept.len + n }
@noinline fn second<T>(move v: T, n: usize) -> usize needs Alloc { third(move v, n + 1) }
@noinline fn first<T>(move v: T) -> usize needs Alloc { second(move v, 1) }
@noinline fn first_asks<T>(f: fn(usize) -> T) -> usize needs Alloc { first(f(1)) + second(f(2), 0) }
@noinline fn down<T>(move v: T, n: usize, f: fn(usize) -> T) -> usize needs Alloc { if n == 0 { 0 } else { down(f(n), n - 1, f) + 1 } }
@noinline fn to_and_fro<T>(move v: T, move w: T, n: usize) -> usize needs Alloc { if n == 0 { return 0 }; let one = Box.new(1usize); to_and_fro(move w, move v, n - 1) + one.contents() }
@noinline fn handed_back<T>(move v: T) -> T needs Alloc { let more = Box.new(1usize); v }
@noinline fn or_that<T>(move v: T, move w: T, c: bool) -> T needs Alloc { if c { v } else { w } }
@noinline fn in_a_pair<T, U>(move v: T, move w: U) -> (U, T) needs Alloc { (move w, move v) }
@noinline fn writes<T>(mut to: T, move v: T) needs Alloc { to = move v }
trait Size { fn size(self) -> usize }
impl Size for String { fn size(self) -> usize { self.len } }
impl Size for Vec<usize> { fn size(self) -> usize { self.len } }
impl Size for Rec { fn size(self) -> usize { self.name.len } }
impl Size for (String, usize) { fn size(self) -> usize { self.0.len } }
@noinline fn size<T: Size>(v: T) -> usize { v.size() }
trait Eats<T> {
    fn eats(self, move v: T) -> usize needs Alloc { let kept: Vec<T> = [move v]; kept.len }
    fn asks(self, f: fn(usize) -> T) -> usize needs Alloc { self.eats(f(3)) + self.eats(f(4)) }
    fn holds(mut self, move v: T) needs Alloc
}
struct Shelf<T> { all: Vec<T> }
impl<T> Eats<T> for Shelf<T> { fn holds(mut self, move v: T) needs Alloc { self.all.push(move v) } }
@noinline fn by_trait<T, E: Eats<T>>(e: E, move v: T) -> usize needs Alloc { e.eats(move v) }
struct Kept<K, V> { last: Option<K>, all: Map<K, V> }
impl<K: Hash + Eq + Clone, V> Kept<K, V> {
    fn put(mut self, move k: K, move v: V) needs Alloc { self.last = Some(k.clone()); self.all.insert(move k, move v); }
}
@noinline fn trees<K: Ord>(move all: Vec<K>, k: K) -> usize needs Alloc { var s = SortedSet.from_iter(all.into_iter()); s.remove(k); s.len() }
"""
KNOWN = {("FALSE", "a list handed back")}
TYPES = {"String": "text", "Vec<usize>": "list", "Rec": "rec", "(String, usize)": "pair"}
SOURCES = {"outer": "far(n)", "here": "MAKE(n)", "both": "if even(n) { far(n) } else { MAKE(n) }"}
THREE = "(0..3usize).map(|i| v(i))"
SIX = "(0..6usize).map(|i| v(i % 3))"
USES = {
    "a literal": ("", "let l = [v(0), v(1)]; l.len"),
    "Vec.push": ("", "var l: Vec<T> = []; l.push(v(0)); l.push(v(1)); l.len"),
    "Vec.insert": ("", "var l: Vec<T> = []; l.insert(0, v(0)); l.insert(0, v(1)); l.len"),
    "collect": ("", f"let l: Vec<T> = {THREE}.collect(); l.len"),
    "filter and collect": ("", f"let l: Vec<T> = {THREE}.filter(|x| x != far(1)).collect(); l.len"),
    "Vec.extend_iter": ("", f"var l: Vec<T> = [MAKE(9)]; l.extend_iter({THREE}); l.len"),
    "Vec.append": ("", "var l: Vec<T> = [MAKE(9)]; l.append(mut [v(0), v(1)]); l.len"),
    "Vec of an Option": ("", "var l: Vec<Option<T>> = []; l.push(Some(v(0))); l.push(None); l.truncate(1); l.len"),
    "Vec of a Vec": ("", "var l: Vec<Vec<T>> = []; l.push([v(0)]); l.push([v(1), v(2)]); l.len"),
    "a place of a Vec": ("", "var l: Vec<T> = [v(0), v(1)]; l[0] = v(2); l.len"),
    "replace": ("", "var l: Vec<T> = [v(0), v(1)]; let was = replace(mut l[0], v(2)); l.len + (was == l[1]) as usize"),
    "swap": ("", "var (a, b) = (v(0), v(1)); swap(mut a, mut b); (a == b) as usize"),
    "Vec.dedup, made here": ("", "var l: Vec<T> = [v(0), v(0), v(1)]; l.dedup(); l.len"),
    "Vec.retain, made here": ("", "var l: Vec<T> = [v(0), v(1), v(2)]; l.retain(|x| x != far(1)); l.len"),
    "Vec.drain, made here": ("", "var l: Vec<T> = [v(0), v(1), v(2)]; let d = l.drain(0, 2); l.len * 10 + d.len"),
    "a generic push": ("", "var l: Vec<T> = []; fills(mut l, v); l.len"),
    "a generic look": ("", "once_more(v) + once_more(v)"),
    "a generic insert": ("", "var s: Set<T> = Set.new(); puts(mut s, v(0)); puts(mut s, v(0)); s.len()"),
    "a generic set": ("", "sets(v(0), v(0)) * 10 + sets(v(0), v(1))"),
    "a generic tree": ("", "trees([v(0), v(1), v(1)], v(0))"),
    "a callback that is handed over": ("", "asks_owned(move |n| v(n))"),
    "a callback that fails": ("", "asks_failing(|n| if n == 1 { v(1) } else { fail text(n) }, 1) + asks_failing(|n| if n == 1 { v(1) } else { fail text(n) }, 2)"),
    "a chain of three": ("", "first(v(0)) + second(v(1), 5)"),
    "a chain that asks": ("", "first_asks(v)"),
    "recursion": ("", "down(v(9), 3, v)"),
    "recursion of two": ("", "to_and_fro(v(0), v(1), 3)"),
    "handed back": ("", "let k = handed_back(v(0)); (k == far(0)) as usize"),
    "one of two": ("", "let k = or_that(v(0), v(1), v(0) == far(1)); (k == far(1)) as usize"),
    "in a pair": ("", "let (a, b) = in_a_pair(v(0), v(1)); (a == far(1)) as usize * 2 + (b == far(0)) as usize"),
    "a method of a trait": ("", "let s: Shelf<T> = Shelf { all: [] }; s.eats(v(0)) + by_trait(s, v(1))"),
    "a method of a trait that asks": ("", "let s: Shelf<T> = Shelf { all: [] }; s.asks(v)"),
    "a method that holds": ("", "var s: Shelf<T> = Shelf { all: [] }; s.holds(v(0)); s.holds(v(1)); s.all.len"),
    "a record that holds": ("", "var s: Kept<T, T> = Kept { last: None, all: Map.new() }; s.put(v(0), v(1)); s.put(v(0), v(2)); s.all.len"),
    "a list that is written again": ("let some = |n: usize| two(far, n)", "var l: Vec<T> = [v(0)]; let was = l.len; l = some(1); l.len * 10 + was"),
    "two lists swapped": ("let some = |n: usize| two(far, n)", "var l: Vec<T> = [v(0)]; var k: Vec<T> = some(1); swap(mut l, mut k); l.len * 10 + k.len"),
    "a list handed back": ("", "var l: Vec<T> = handed_back([v(0), v(1)]); l.len"),
    "a list of an outer list handed back": ("let some = |n: usize| two(far, n)", "let l: Vec<T> = handed_back(some(1)); l.len"),
    "a list of an if": ("let some = |n: usize| two(far, n)", "let l: Vec<T> = if v(0) == far(1) { [v(0)] } else { some(1) }; l.len"),
    "a list of the other if": ("let some = |n: usize| two(far, n)", "let l: Vec<T> = if v(0) == far(0) { [MAKE(0)] } else { some(1) }; l.len"),
    "a list of a match": ("let some = |n: usize| two(far, n)", "let l: Vec<T> = match v(0) == far(1) { true => [v(0), v(1)], false => { let k = some(1); k } }; l.len"),
    "Map.insert a value": ("", "var m: Map<usize, T> = Map.new(); m.insert(1, v(0)); m.insert(1, v(1)); m.len"),
    "Map.insert a key": ("", "var m: Map<T, usize> = Map.new(); m.insert(v(0), 1); m.insert(v(0), 2); m.len"),
    "Map.get_or_insert": ("", "var m: Map<T, T> = Map.new(); m.get_or_insert(v(0), v(1)); m.get_or_insert(v(0), v(2)); m.len"),
    "Map.update": ("", "var m: Map<T, usize> = Map.new(); m.update(v(0), 0, |mut n| n += 1); m.update(v(0), 0, |mut n| n += 1); m.len"),
    "Map.from_iter, keys": ("", "let m: Map<T, usize> = Map.from_iter((0..6usize).map(|i| (v(i % 3), i))); m.len"),
    "Map.from_iter, values": ("", "let m: Map<usize, T> = Map.from_iter((0..6usize).map(|i| (i % 3, v(i)))); m.len"),
    "Map.from_iter, both": ("", "let m: Map<T, T> = Map.from_iter((0..6usize).map(|i| (v(i % 3), v(i)))); m.len"),
    "Set.insert": ("", "var m: Set<T> = Set.new(); m.insert(v(0)); m.insert(v(0)); m.len()"),
    "Set.from_iter": ("", f"let m: Set<T> = Set.from_iter({SIX}); m.len()"),
    "BTree.insert": ("", "var m: BTree<T, usize> = BTree.new(); m.insert(v(0), 1); m.insert(v(0), 2); m.len"),
    "BTree.update": ("", "var m: BTree<T, T> = BTree.new(); m.update(v(0), v(1), |mut x| {}); m.update(v(0), v(1), |mut x| {}); m.len"),
    "BTree.from_iter": ("", "let m: BTree<T, usize> = BTree.from_iter((0..6usize).map(|i| (v(i % 3), i))); m.len"),
    "BTree.from_iter, values": ("", "let m: BTree<usize, T> = BTree.from_iter((0..6usize).map(|i| (i % 3, v(i)))); m.len"),
    "SortedSet.from_iter": ("", f"let m: SortedSet<T> = SortedSet.from_iter({SIX}); m.len()"),
    "SortedSet.insert": ("", "var m: SortedSet<T> = SortedSet.new(); m.insert(v(0)); m.insert(v(0)); m.len()"),
    "Deque.push": ("", "var d: Deque<T> = Deque.new(); d.push_back(v(0)); d.push_front(v(1)); d.len"),
    "Deque.extend": ("", f"var d: Deque<T> = Deque.new(); d.extend({THREE}); d.len"),
    "Deque.from_iter": ("", f"let d: Deque<T> = Deque.from_iter({THREE}); d.len"),
    "MinHeap.push": ("", "var d: MinHeap<T> = MinHeap.new(); d.push(v(1)); d.push(v(0)); d.len()"),
    "MinHeap.replace_first": ("", "var d: MinHeap<T> = MinHeap.new(); d.push(v(1)); let was = d.replace_first(v(0)); d.len() + (was is Some(_)) as usize"),
    "MinHeap.from_vec": ("", "let d = MinHeap.from_vec([v(2), v(1), v(0)]); d.into_sorted().len"),
    "Slab.insert": ("", "var d: Slab<T> = Slab.new(); let k = d.insert(v(0)); d.insert(v(1)); d.remove(k); d.len"),
    "Slots.insert": ("", "var d: Slots<T> = Slots.new(); let k = d.insert(v(0)); d.insert(v(1)); d.remove(k); d.len"),
    "Box.new": ("", "let b = Box.new(v(0)); (b.contents() == far(0)) as usize"),
    "Box.unbox": ("", "let b = Box.new(v(0)); let l = b.unbox(); (l == far(0)) as usize"),
    "Lock.new": ("", "let b = Lock.new(v(0)); b.read(|x| (x == far(0)) as usize)"),
    "Lock.change": ("", "let b = Lock.new(v(0)); b.change(|mut x| { x = v(1) }); b.read(|x| (x == far(0)) as usize)"),
    "Lock.end": ("", "let b = Lock.new(v(0)); let x = b.end(); (x == far(0)) as usize"),
    "Once.get": ("", "let o: Once<T> = Once.new(); (o.get(|| v(0)) == far(0)) as usize"),
    "unzip": ("", "let (a, b) = unzip((0..3usize).map(|i| (v(i), v(i + 1)))); a.len * 10 + b.len"),
    "once": ("", "let l: Vec<T> = once(v(0)).chain(once(v(1))).collect(); l.len"),
    "fold": ("", "let k = (0..3usize).map(|i| v(i)).fold(v(9), |a, b| if a < b { a } else { b }); (k == far(0)) as usize"),
    "max": ("", f"let k = {THREE}.max(); (k is Some(_)) as usize"),
    "last": ("", f"let k = {THREE}.last(); (k is Some(_)) as usize"),
    "count": ("", f"{THREE}.count()"),
    "peekable": ("", f"var it = {THREE}.peekable(); let k = (it.peek() is Some(_)) as usize; for x in it {{ if x == far(1) {{ return k }} }}; k"),
    "Option.or": ("", "let k = Some(v(0)).filter(|x| x == far(5)).or(v(1)); (k == far(1)) as usize"),
    "Option.or_else": ("", "let k = Some(v(0)).filter(|x| x == far(5)).or_else(|| v(1)); (k == far(1)) as usize"),
    "Option.insert": ("", "var k: Option<T> = Some(v(0)); let was = k.insert(v(1)); (was is Some(_)) as usize"),
    "Option.zip": ("", "let k = Some(v(0)).zip(Some(v(1))); (k is Some(_)) as usize"),
    "Option.take": ("", "var k: Option<T> = Some(v(0)); let t = k.take(); (t is Some(_)) as usize"),
    "Option.or_try": ("", "let k = Some(v(0)).filter(|x| x == far(5)).or_try(Some(v(1))); (k is Some(_)) as usize"),
    "Option.and_then": ("", "let k = Some(v(0)).and_then(|move x| if x == far(0) { Some(v(1)) } else { None }); (k is Some(_)) as usize"),
    "Option.unwrap": ("", "let k = Some(v(0)).unwrap(); (k == far(0)) as usize"),
    "Option.ok_or": ("", "let k = Some(v(0)).filter(|x| x == far(5)).ok_or(v(1)); (k is Err(_)) as usize"),
    "Result.map_err": ("", "let r: Result<T, T> = Err(v(0)); let k = r.map_err(|move x| [move x, v(1)]); (k is Err(_)) as usize"),
    "Result.and_then": ("", "let r: Result<T, T> = Ok(v(0)); let k = r.and_then(|move x| if x == far(0) { Err(v(1)) } else { Ok(move x) }); (k is Err(_)) as usize"),
    "Result.ok": ("", "let r: Result<T, T> = Ok(v(0)); let q: Result<T, T> = Err(v(0)); let (a, b) = (r.ok(), q.ok()); (a is Some(_)) as usize * 2 + (b is Some(_)) as usize"),
    "Result.err": ("", "let r: Result<T, T> = Ok(v(0)); let q: Result<T, T> = Err(v(0)); let (a, b) = (r.err(), q.err()); (a is Some(_)) as usize * 2 + (b is Some(_)) as usize"),
    "from_fn": ("", "var i = 0usize; let l: Vec<T> = from_fn(|| { i += 1; if i < 4 { Some(v(i)) } else { None } }).collect(); l.len"),
    "Peekable.next_if": ("", f"var it = {THREE}.peekable(); let a = it.next_if(|x| x == far(0)); let b = it.next_if(|x| x == far(0)); (a is Some(_)) as usize * 2 + (b is Some(_)) as usize"),
    "Vec.with_capacity": ("", "var l: Vec<T> = Vec.with_capacity(1); l.push(v(0)); l.push(v(1)); l.reserve(9); l.shrink_to_fit(); l.len"),
    "a place of a Map": ("", "var m: Map<usize, T> = Map.new(); m.insert(1, v(0)); if m.get_mut(1) is Some(mut x) { x = v(1) }; m.len"),
    "Map.each_mut": ("", "var m: Map<usize, T> = Map.new(); m.insert(1, v(0)); m.each_mut(|k, mut x| { x = v(k) }); m.len"),
    "Map.values_mut": ("", "var m: Map<usize, T> = Map.new(); m.insert(1, v(0)); for mut x in m.values_mut() { x = v(2) }; m.len"),
    "Map.reserve": ("", "var m: Map<T, T> = Map.with_capacity(2); m.insert(v(0), v(1)); m.reserve(99); m.insert(v(2), v(1)); m.len"),
    "a place of a tree": ("", "var m: BTree<usize, T> = BTree.new(); m.insert(1, v(0)); if m.get_mut(1) is Some(mut x) { x = v(1) }; m.len"),
    "BTree.each_mut": ("", "var m: BTree<usize, T> = BTree.new(); m.insert(1, v(0)); m.each_mut(|k, mut x| { x = v(k) }); m.len"),
    "Lock.try_change": ("", "let b = Lock.new(v(0)); b.try_change(|mut x| { x = v(1) }); b.read(|x| (x == far(1)) as usize)"),
    "Lock.change_when": ("", "let b = Lock.new(v(0)); b.change_when(|x| x == far(0), |mut x| { x = v(1) }); b.read(|x| (x == far(1)) as usize)"),
    "Channel.receive_now": ("", "let c: Channel<T> = Channel.new(4); try c.send(v(0)); try c.send(v(1)); let x = c.receive_now(); (x is Some(_)) as usize"),
    "Io.spawn": ("", "let t = Io.spawn(|| 1usize); let x = v(0); Io.wait(move t) + (x == far(0)) as usize"),
    "a closure": ("", "let x = v(0); let f = move || (x == far(0)) as usize; f()"),
    "a closure, replaced": ("", "let x = v(0); var f: move fn() -> usize = move || size(x); let was = replace(mut f, move || 1usize); was() * 0 + f()"),
    "a closure that replaces": ("", "let x = v(0); var f: move fn() -> usize = move || 1usize; let was = replace(mut f, move || size(x)); was() + f() * 0"),
    "two closures swapped": ("", "let (x, y) = (v(0), MAKE(1)); var f: move fn() -> usize = move || size(x); var g: move fn() -> usize = move || size(y); swap(mut f, mut g); (f() == g()) as usize"),
    "a closure written over by a generic": ("", "let x = v(0); var f: move fn() -> usize = move || size(x); writes(mut f, move || 2usize); f()"),
    "a closure a generic writes": ("", "let x = v(0); var f: move fn() -> usize = move || 2usize; writes(mut f, move || size(x)); f() * 0 + 1"),
    "a closure taken out of an Option": ("", "let x = v(0); var f: Option<move fn() -> usize> = Some(move || size(x)); let was = f.take(); if was is Some(g) { g() * 0 + 1 } else { 0 }"),
    "a match": ("", "match Some(v(0)) { Some(x) => (x == far(0)) as usize, None => 7 }"),
    "a clone": ("", "let l = [v(0)].clone(); l.len"),
    "Channel.send": ("", "let c: Channel<T> = Channel.new(4); try c.send(v(0)); try c.send(v(1)); let x = try c.receive(); (x is Ok(Some(_))) as usize"),
    "Io.map": ("", "let l = try Io.map([0usize, 1, 2], 2, |i| v(i)); if l is Ok(all) { all.len } else { 9 }"),
    "Io.both": ("", "let l = Io.both(|| v(0), || v(1)); (l.0 == l.1) as usize"),
    "Io.both, one fails": ("", "let l = try Io.both(|| v(0), || { if even(2) { fail Bad.Off }; v(1) }); (l is Ok(_)) as usize"),
    "Io.both, the other fails": ("", "let l = try Io.both(|| { if even(2) { fail Bad.Off }; v(1) }, || v(0)); (l is Ok(_)) as usize"),
    "Io.within": ("", "let l = try Io.within(seconds(9), || v(0)); (l is Ok(Some(_))) as usize"),
    "Io.within, late": ("", "let l = try Io.within(millis(0), || { let k = v(0); Io.sleep(millis(5))?; k }); (l is Ok(Some(_))) as usize"),
    "Io.race": ("", "let l = try Io.race(|| v(0), || { Io.sleep(seconds(9))?; v(1) }); (l is Ok(_)) as usize"),
    "Io.map, one fails": ("", "let l = try Io.map([0usize, 1, 2], 2, |i| { if i == 2 { fail Bad.Off }; v(i) }); (l is Ok(_)) as usize"),
    "Io.each": ("", f"let l = try Io.each({THREE}, 2, |move x| {{ let y = move x; }}); (l is Ok(_)) as usize"),
    "Io.scope": ("", "var t: Option<T> = None; Io.scope(|mut s| { s.spawn(|| { t = Some(v(0)) }) }); (t is Some(_)) as usize"),
    "clear": ("var l: Vec<T> = [far(0), far(1)]", "l.clear(); l.len"),
    "truncate": ("var l: Vec<T> = [far(0), far(1)]", "l.truncate(1); l.len"),
    "retain": ("var l: Vec<T> = [far(0), far(1), far(2)]", "l.retain(|x| x != far(1)); l.len"),
    "dedup": ("var l: Vec<T> = [far(0), far(0), far(1)]", "l.dedup(); l.len"),
    "dedup_by_key": ("var l: Vec<T> = [far(0), far(2), far(1)]", "l.dedup_by_key(|x| x == far(1)); l.len"),
    "pop": ("var l: Vec<T> = [far(0), far(1)]", "let x = l.pop(); l.len + (x is Some(_)) as usize"),
    "remove": ("var l: Vec<T> = [far(0), far(1)]", "let x = l.remove(0); l.len + (x == far(0)) as usize"),
    "swap_remove": ("var l: Vec<T> = [far(0), far(1)]", "l.swap_remove(0); l.len"),
    "drain": ("var l: Vec<T> = [far(0), far(1), far(2)]", "let d = l.drain(0, 2); l.len * 10 + d.len"),
    "split_off": ("var l: Vec<T> = [far(0), far(1), far(2)]", "let d = l.split_off(1); l.len * 10 + d.len"),
    "drain_front": ("var l: Vec<T> = [far(0), far(1), far(2)]", "l.drain_front(1); l.len"),
    "sort": ("var l: Vec<T> = [far(1), far(0)]", "l.sort(); l.len"),
    "a new place": ("var l: Vec<T> = [far(1), far(0)]", "l[0] = v(3); l.len"),
    "into_iter": ("let l: Vec<T> = [far(1), far(0)]", "var n = 0usize; for x in l { n += (x == far(0)) as usize }; n"),
    "into_iter, broken off": ("let l: Vec<T> = [far(1), far(0), far(2)]", "var n = 0usize; for x in l { if x == far(0) { break }; n += 1 }; n"),
    "to a Set": ("let l: Vec<T> = [far(0), far(0), far(1)]", "let k: Set<T> = Set.from_iter(l.into_iter()); k.len()"),
    "to a Map": ("let l: Vec<T> = [far(0), far(0), far(1)]", "let k: Map<T, usize> = Map.from_iter(l.into_iter().map(|move s| (move s, 1usize))); k.len"),
    "to a tree": ("let l: Vec<T> = [far(0), far(0), far(1)]", "let k: SortedSet<T> = SortedSet.from_iter(l.into_iter()); k.len()"),
    "to a Vec": ("let l: Vec<T> = [far(0), far(0), far(1)]", "let k: Vec<T> = l.into_iter().collect(); k.len"),
    "Map.remove": ("var m: Map<T, T> = Map.new(); m.insert(far(1), far(2))", "let x = m.remove(far(1)); m.len + (x is Some(_)) as usize"),
    "Map.clear": ("var m: Map<T, T> = Map.new(); m.insert(far(1), far(2))", "m.clear(); m.len"),
    "Map.retain": ("var m: Map<T, T> = Map.new(); m.insert(far(1), far(2))", "m.retain(|a, b| a == b); m.len"),
    "Map.into_iter": ("var m: Map<T, T> = Map.new(); m.insert(far(1), far(2))", "var n = 0usize; for (a, b) in m { n += (a == b) as usize + 1 }; n"),
    "Set.union": ("let a: Set<T> = Set.from_iter([far(0), far(1)].into_iter())", "let b: Set<T> = Set.from_iter([MAKE(1), MAKE(2)].into_iter()); a.union(b).len()"),
    "Slab.clear": ("var d: Slab<T> = Slab.new(); d.insert(far(1))", "d.clear(); d.len"),
    "Deque.pop": ("var d: Deque<T> = Deque.new(); d.push_back(far(1)); d.push_back(far(2))", "d.pop_front(); d.len"),
    "BTree.pop_first": ("var m: BTree<T, T> = BTree.new(); m.insert(far(1), far(2)); m.insert(far(2), far(0))", "let x = m.pop_first(); let y = m.pop_last(); (x is Some(_)) as usize + (y is Some(_)) as usize + m.len"),
    "SortedSet.pop_first": ("var m: SortedSet<T> = SortedSet.new(); m.insert(far(1)); m.insert(far(2))", "let x = m.pop_last(); (x is Some(_)) as usize + m.len()"),
    "Set.difference": ("let a: Set<T> = Set.from_iter([far(0), far(1)].into_iter())", "let b: Set<T> = Set.from_iter([MAKE(1), MAKE(2)].into_iter()); a.difference(b).len() * 10 + a.intersect(b).len()"),
    "MinHeap.pop": ("var d: MinHeap<T> = MinHeap.new(); d.push(far(1)); d.push(far(2))", "d.pop(); d.len()"),
}


def written(use, of, source, heaps, is_one=False):
    make = TYPES[of]
    before, inside = USES[use]
    outer, inner = heaps
    text = f"provide Io = TaskIo {{}}; provide Alloc = {outer}; let far = |n: usize| {make}(n); {before}; {'' if is_one else f'provide Alloc = {inner}; '}let v = |n: usize| {SOURCES[source]}; {inside}"
    return re.sub(r"; ;", ";", re.sub(r"\bT\b", of, text.replace("MAKE", make)))


def ask(*args):
    env = {**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "text", "DREAM_CLOSES": "always"}
    r = subprocess.run([DREAM, *args], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace", env=env, timeout=600)
    return r.returncode, r.stdout


def lines_of(said, what):
    found = {}
    for part in re.split(r"\n(?=\S+?:\d+:\d+: |(?:error|warning)\[)", "\n" + said):
        m = re.search(r"(\d+):\d+: " + what, part) or re.search(what + r"[\s\S]*?-->\s*\S+?:(\d+):\d+", part)
        if m:
            for at in [m[1], *re.findall(r"(\d+):\d+", " ".join(re.findall(r"also at ([^\n]*)", part)))]:
                found.setdefault(int(at), part.strip())
    return found


def look_at(of, source, wide):
    name = f"whose_{TYPES[of]}_{source}_{wide}"
    heaps = {"marked": ("Marked { heap: Heap {}, id: 1 }", "Marked { heap: Heap {}, id: 2 }"), "real": ("Heap {}", "Heap {}")}
    head = {k: HEAD.replace("WIDE", str(wide)).replace("MORE\n", "use whose_marked.Marked\n" if k == "marked" else "") for k in heaps}
    told, left, named = {}, list(USES), set()

    def write(kind):
        path = KEEP / f"{name}_{kind}.dream"
        bodies = [f"fn m{k}() -> usize {{ {written(use, of, source, heaps[kind])} }}" for k, use in enumerate(left)]
        one = [f"fn o{k}() -> usize {{ {written(use, of, source, heaps[kind], True)} }}" for k, use in enumerate(left)]
        tests = [f'test "m{k}" {{ expect m{k}() == o{k}() }}' for k in range(len(left))]
        path.write_text(head[kind] + "\n".join(bodies + one + tests) + "\nfn main() {}\n")
        return path

    while True:
        above = head["real"].count("\n") + 1
        code, said = ask("check", "--leaks", "--no-cache", str(write("real")))
        wrong = {l - above: m for l, m in lines_of(said, r"error").items()}
        if code == 0:
            break
        if not wrong or any(not 0 <= k < 2 * len(left) for k in wrong):
            return [((use, of, source), "BROKEN", said[-900:]) for use in left[:1]]
        for k, m in wrong.items():
            told[left[k % len(left)]] = ("REFUSED" if k < len(left) and re.search(r"error(\[|: )?\s*E05|error E05", m) and (source != "here" or USES[left[k % len(left)]][0]) else "BROKEN", m)
        left = [use for k, use in enumerate(left) if k not in wrong and k + len(left) not in wrong]
    named = {left[l - above]: m for l, m in lines_of(said, r"warning").items() if 0 <= l - above < len(left)}
    for kind in heaps:
        path = write(kind)
        for mode in [m for m in MODES if m != "--interp" or not wide]:
            code, said = ask("test", mode, "--no-cache", *(["--accept-assume"] if kind == "marked" else []), str(path))
            if not re.search(r"\d+ passed", said):
                told[left[0]] = ("WRONG", f"{path} {mode} {said[-600:]}")
                continue
            for part in re.split(r"(?m)^(?=FAILED )", said)[1:]:
                use = left[int(re.match(r"FAILED m(\d+)", part)[1])]
                if mode == "--interp" and all(re.fullmatch(r"\d+ (passed|warnings?|tests?)\b.*|", l) for l in part.split("\n")[1:]) and not re.search("given back before|panic|no longer live", said):
                    part += said[said.find("never given back"):][:16]
                is_leak = kind == "real" and "never given back" in part and not re.search("given back before|panic|expect", part)
                if kind == "marked" and "never given back" in part and "block of" not in part:
                    continue
                if told.get(use, ("",))[0] != "WRONG":
                    told[use] = (("NAMED" if use in named else "SILENT") if is_leak else "WRONG", f"{path} {mode} {part[:500]}")
    return [((use, of, source), *told.get(use, ("FALSE", named[use]) if use in named else ("RIGHT", ""))) for use in USES]


def main():
    first, count = int(sys.argv[1]), int(sys.argv[2])
    KEEP.mkdir(parents=True, exist_ok=True)
    (KEEP / "whose_marked.dream").write_text(MARKED)
    every = [(of, source, wide) for wide in (0, 72000) for source in SOURCES for of in TYPES]
    every = [every[(first + k) % len(every)] for k in range(min(count, len(every)))]
    counts, texts = collections.Counter(), collections.defaultdict(dict)
    with concurrent.futures.ThreadPoolExecutor(max(1, JOBS // 2)) as pool:
        for found in pool.map(lambda x: look_at(*x), every):
            for what, kind, why in found:
                counts[kind] += 1
                texts[kind].setdefault(what[0], []).append((what, why))
                if kind in ("WRONG", "BROKEN"):
                    print(kind, *what, why, flush=True)
    print(f"{sum(counts.values())} uses of std:", dict(counts))
    for kind in ("REFUSED", "NAMED", "SILENT", "FALSE"):
        print(kind, {use: len(all) for use, all in texts[kind].items()})
    if os.environ.get("SHOW"):
        for use, all in texts[os.environ["SHOW"]].items():
            print(*all[0][0], all[0][1])
    unlike = [(kind, use) for kind in ("SILENT", "FALSE") for use in texts[kind] if (kind, use) not in KNOWN]
    for kind, use in unlike:
        what, why = texts[kind][use][0]
        print("what is kept and what is named are not the same:", kind, *what, why)
    sys.exit(bool(counts["WRONG"] or counts["BROKEN"] or unlike))


if __name__ == "__main__":
    main()
