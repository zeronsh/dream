import collections
import concurrent.futures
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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-made-in-heads-"))
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug").split()
ENV = {**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "text"}
TEXT = "abc and more, text"

HEAD = """use std.alloc.Heap
use std.refs.Ref
use std.task.{Cancelled, Tasks, TaskIo}
use std.thread.{Threads, threads}
use std.time.millis
struct Kept { f: Vec<move fn() -> bool>, t: Vec<str>, last: str, seen: Seen }
struct Seen { t: str }
struct Runs { f: move fn() -> bool }
trait Dup { fn dup(self) -> Self needs Alloc }
impl Dup for str { fn dup(self) -> str needs Alloc { "{self}" } }
struct Two<T> { a: T, n: usize }
trait Asks { fn asks(self) -> bool }
impl Asks for Seen { fn asks(self) -> bool { is_it(self.t) } }
trait Keeps { fn hold(mut self, move f: move fn() -> bool) needs Alloc }
impl Keeps for Kept { fn hold(mut self, move f: move fn() -> bool) needs Alloc { self.f.push(move f) } }
impl Kept {
    fn keep(mut self, move f: move fn() -> bool) needs Alloc { self.f.push(move f) }
    fn keep_runs(mut self, move r: Runs) needs Alloc { self.f.push(move r.f) }
    fn keep_text(mut self from text, text: str) needs Alloc { self.t.push(text) }
    fn keep_seen(mut self from s, s: Seen) { self.seen = s }
    fn keep_twice(mut self, move f: move fn() -> bool) needs Alloc { self.keep(move f) }
    fn keep_any<F: move fn() -> bool>(mut self from f, move f: F) needs Alloc { self.f.push(move || f()) }
}
struct Page { n: usize, t: str, l: [(str, str)] }
@noinline
fn over(s: str) needs Alloc { let l: Vec<String> = ["zzz and more, {s}", "yyyyyyyyyyyy {s}", "xxxxx {s}"]; if l.len != 3 { panic("a list") } }
fn asked(s: Seen) { check(s.t) }
fn shown(s: Seen) -> str from s { s.t }
fn shown_in(p: Page) -> str from p { p.l[0].1 }
fn moved(move s: Seen) -> Seen from s { move s }
fn paged(p: Page) { check(p.t); for (_, b) in p.l { check(b) } }
fn moved_page(move p: Page) { check(p.t) }
fn paired(p: (i64, str)) { check(p.1) }
fn counted(mut n: usize, p: Page) { n += 1; check(p.t) }
fn put_any<T>(mut l: Vec<T> from t, move t: T) needs Alloc { l.push(move t) }
fn second<T>(move p: (i64, T)) -> T from p { let (_, t) = move p; move t }
fn is_it(t: str) -> bool { t == "TEXT" }
fn check(t: str) { if !is_it(t) { panic("a view of what was given back") } }
fn wrapped(t: str) -> (move fn() -> bool) from t needs Alloc { move || is_it(t) }
fn put(mut k: Vec<move fn() -> bool>, move f: move fn() -> bool) needs Alloc { k.push(move f) }
fn may(k: bool, f: once fn()) { if k { f() } }
fn later(t: str) needs Io { Io.sleep(millis(1)) else { return }; check(t) }
fn runs(move f: move fn()) { f() }
fn hands(move f: move fn()) { runs(move f) }
fn same(t: str) -> str from t { t }
fn list(s: str) -> Vec<str> needs Alloc { ["{s}, text"] }
fn maybe(s: str) -> Option<str> from Alloc needs Alloc { Some("{s}, text") }
fn text(s: str) -> str from Alloc needs Alloc { "{s}, text" }
fn lend<T: Copy>(c: fn(T), t: T) { c(t) }
fn lend_made<T: Dup + Copy>(c: fn(T), t: T) needs Alloc { c(t.dup()) }
fn lend_once<T: Dup + Copy>(c: once fn(T), t: T) needs Alloc { c(t.dup()) }
fn lend_moved<T: Dup + Copy>(move c: move fn(T), t: T) needs Alloc { c(t.dup()) }
fn lend_two<T: Dup + Copy>(c: fn(Two<T>), t: T) needs Alloc { c(Two { a: t.dup(), n: 1 }) }
fn lend_all<T: Dup + Copy>(c: fn(T), t: [T]) needs Alloc { for x in t { c(x.dup()) } }
fn each(s: str) -> Iter<str> from Alloc needs Alloc { yield "{s}, text" }
""".replace("TEXT", TEXT)

MADE = '"{s}, text"'
HEADS = {
    "a list": ('for v in [E] { BODY }', "v"),
    "a list of two": ('for v in [E, E] { BODY }', "v"),
    "a list and a text": ('for v in ["TEXT", E] { BODY }', "v"),
    "a list repeated": ('for v in [E; 1] { BODY }', "v"),
    "a list of a function": ('for v in list(s) { BODY }', "v"),
    "a list with places": ('for (i, v) in [E].iter().enumerate() { BODY; _ = i }', "v"),
    "a list of lists": ('for l in [[E]] { for v in l { BODY } }', "v"),
    "a list in a list": ('for l in [[E]] { BODY }', "l[0]"),
    "a list of pairs": ('for (n, v) in [(1, E)] { BODY; _ = n }', "v"),
    "a list of structs": ('for x in [Seen { t: E }] { BODY }', "x.t"),
    "a list of options": ('for x in [Some(E)] { if x is Some(v) { BODY } }', "v"),
    "a chain": ('for v in [E].iter().filter(|x| x.len > 0) { BODY }', "v"),
    "a chain that changes": ('for v in [E].iter().map(|x| x[0..]) { BODY }', "v"),
    "a generator": ('for v in each(s) { BODY }', "v"),
    "a part of a list": ('for v in [E, E][0..1] { BODY }', "v"),
    "a list in a variable": ('let all = [E]; for v in all { BODY }', "v"),
    "a match": ('match E { v => { BODY } }', "v"),
    "a match of a list": ('match [E] { [v] => { BODY }, _ => {} }', "v"),
    "a match of an option": ('match maybe(s) { Some(v) => { BODY }, None => {} }', "v"),
    "if is": ('if maybe(s) is Some(v) { BODY }', "v"),
    "if is made here": ('if Some(E) is Some(v) { BODY }', "v"),
    "if is a list": ('if [E] is [v] { BODY }', "v"),
    "while is": ('var n = 0; while maybe(s) is Some(v) { if n == 1 { break }; n += 1; BODY }', "v"),
    "else": ('let v = maybe(s) else { return }; BODY', "v"),
    "a block": ('let v = { let w = E; w }; BODY', "v"),
    "a name": ('let v = E; BODY', "v"),
    "a list and a field": ('for v in (Kept { f: [], t: [E], last: "", seen: Seen { t: "" } }).t { BODY }', "v"),
    "a text cut": ('for v in E.split(";") { BODY }', "v"),
    "a text cut in a variable": ('let all = E; for v in all.split(";") { BODY }', "v"),
    "a chain over a variable": ('let all = [E]; for v in all.iter().map(|x| x[0..]) { BODY }', "v"),
    "in place": ('BODY', "E"),
    "a pair with a name": ('let p = (1, E); BODY', "p.1"),
    "a pair of a struct": ('let p = (Seen { t: E }, 1); BODY', "p.0.t"),
    "a struct with a name": ('let x = Seen { t: E }; BODY', "x.t"),
    "a struct that changes": ('var x = Seen { t: "abc" }; x = Seen { t: E }; let y = Seen { ..x }; BODY', "y.t"),
    "a var of a struct": ('var x = Page { n: 0, t: E, l: [] }; x.n += 1; BODY', "x.t"),
    "a struct with a list": ('let x = Page { n: 0, t: "a", l: [("a", E)] }; BODY', "x.l[0].1"),
    "a struct that owns": ('let x = Kept { f: [], t: [], last: E, seen: Seen { t: E } }; BODY', "x.last"),
    "a struct by a name": ('let e = E; let x = Seen { t: e }; BODY', "x.t"),
    "a struct handed on": ('let x = Seen { t: E }; let y = (x, 2); BODY', "y.0.t"),
    "an option with a name": ('let o = Some(E); if o is Some(v) { BODY }', "v"),
    "a list with a name": ('let l = [E, "a"]; BODY', "l[0]"),
    "a growing list": ('let l: Vec<str> = [E, "a"]; BODY', "l[0]"),
    "one of two": ('let x = Seen { t: if s.len > 90 { "a" } else { E } }; BODY', "x.t"),
    "a text of a function": ('let x = Seen { t: same(E) }; BODY', "x.t"),
}
WAYS = {
    "a method keeps it": ("c.keep(move || is_it(V))", "kept", "Alloc"),
    "a method that asks another": ("c.keep_twice(move || is_it(V))", "kept", "Alloc"),
    "a method of a trait": ("c.hold(move || is_it(V))", "kept", "Alloc"),
    "a function keeps it": ("put(mut c.f, move || is_it(V))", "kept", "Alloc"),
    "a closure pushed": ("c.f.push(move || is_it(V))", "kept", "Alloc"),
    "a closure in a struct": ("c.keep_runs(move Runs { f: move || is_it(V) })", "kept", "Alloc"),
    "a closure in a closure": ("let g = move || is_it(V); c.keep(move || g())", "kept", "Alloc"),
    "a closure by a name": ("let g = move || is_it(V); c.keep(move g)", "kept", "Alloc"),
    "a closure of a function": ("c.keep(wrapped(V))", "kept", "Alloc"),
    "a closure over a name": ("let w: str = V; c.keep(move || is_it(w))", "kept", "Alloc"),
    "a closure over a part": ("let w: str = V[0..]; c.keep(move || is_it(w))", "kept", "Alloc"),
    "a closure over a struct": ("let w = Seen { t: V }; c.keep(move || is_it(w.t))", "kept", "Alloc"),
    "a view pushed": ("c.t.push(V)", "kept", "Alloc"),
    "a view kept": ("c.keep_text(V)", "kept", "Alloc"),
    "a struct kept": ("c.keep_seen(Seen { t: V })", "kept", "Alloc"),
    "a view assigned": ("c.last = V", "kept", "Alloc"),
    "a thread": ("h.start(|| check(V))", "threads", "Alloc"),
    "a thread of a function": ("starts(mut h, V)", "threads", "Alloc"),
    "a task": ("h.spawn(|| check(V))", "tasks", "Alloc, Io"),
    "a task that waits": ("h.spawn(|| later(V))", "tasks", "Alloc, Io"),
    "a struct assigned": ("c.seen = Seen { t: V }", "kept", "Alloc"),
    "a view of a struct": ("c.last = shown(Seen { t: V })", "kept", "Alloc"),
    "a view of a page": ("c.last = shown_in(Page { n: 0, t: \"a\", l: [(\"a\", V)] })", "kept", "Alloc"),
    "a struct moved and kept": ("c.keep_seen(moved(move Seen { t: V }))", "kept", "Alloc"),
    "a generic keeper": ("put_any(mut c.t, V)", "kept", "Alloc"),
    "a generic pair": ("c.t.push(second((1, V)))", "kept", "Alloc"),
    "an open callback keeps it": ("lend(|k| c.t.push(k), V)", "kept", "Alloc"),
    "an open callback keeps what is made": ("lend_made(|k| c.t.push(k), V)", "kept", "Alloc"),
    "an open callback keeps it once": ("lend_once(|k| c.last = k, V)", "kept", "Alloc"),
    "an owned open callback keeps it": ("let r: Ref<str> = Ref.new(\"\"); lend_moved(move |k| r.set(k), V); c.last = r.get()", "kept", "Alloc"),
    "an open callback keeps a part": ("lend_two(|k| c.t.push(k.a), V)", "kept", "Alloc"),
    "an open callback keeps each of a list": ("lend_all(|k| c.t.push(k), [V, V])", "kept", "Alloc"),
    "an open callback looks at it": ("lend_made(|k| check(k), V)", "calm", "Alloc"),
    "a closure over a pair": ("let w = (V, 1); c.keep(move || is_it(w.0))", "kept", "Alloc"),
    "a task over a struct": ("let w = Seen { t: V }; h.spawn(move || later(w.t))", "tasks", "Alloc, Io"),
    "a struct looked at": ("asked(Seen { t: V })", "calm", "Alloc"),
    "a page looked at": ("paged(Page { n: 0, t: V, l: [(\"a\", V)] })", "calm", "Alloc"),
    "a page moved": ("moved_page(move Page { n: 0, t: V, l: [] })", "calm", "Alloc"),
    "a pair looked at": ("paired((1, V))", "calm", "Alloc"),
    "a page that changes something": ("var q = Seen { t: \"\" }; var n = 0; counted(mut n, Page { n: 0, t: V, l: [] }); _ = q.t.len; q.t = \"\"; if n != 1 { panic(\"not one\") }", "calm", "Alloc"),
    "read when all is over": ('var best = "abc and more, text"; defer check(best); defer over(s); best = V', "calm", "Alloc"),
    "read out of a list at the end": ("var all = [\"abc and more, text\"].to_vec(); defer { for t in all { check(t) } }; defer over(s); all.push(shown(Seen { t: V }))", "calm", "Alloc"),
    "read by a loop later": ('var best = "abc and more, text"; for turn in 0..3 { check(best); over(s); if turn == 1 { best = (V, 1).0 } }', "calm", "Alloc"),
    "looked at": ("check(V)", "calm", "Alloc"),
    "taken and run": ("runs(move || check(V))", "calm", "Alloc"),
    "taken and handed on": ("hands(move || check(V))", "calm", "Alloc"),
    "run in a function": ("may(s.len > 0, || check(V))", "calm", "Alloc"),
}


def cases():
    for head, way, place in itertools.product(HEADS, WAYS, ("at once", "in an if", "in a loop")):
        yield head, way, place


def program(k, case):
    head, way, place = case
    form, item = HEADS[head]
    does, kind, needs = WAYS[way]
    body = form.replace("BODY", does.replace("V", item)).replace("E", MADE).replace(f'"T{MADE}XT"', f'"{TEXT}"')
    body = {"at once": body, "in an if": f"if s.len > 0 {{ {body} }}", "in a loop": f"for turn in 0..2 {{ if turn == 0 {{ continue }}; {body} }}"}[place]
    junk = 'let junk: [String] = ["zzzzzzzzzzzzzz {s.len}".to_string(), "yyyyyyyyyyyyyy {s.len}".to_string()]; expect junk.len == 2'
    text, says = "", "" if place == "at once" else " from (s, Alloc)"
    if way == "a thread of a function":
        text += f"fn starts{k}(mut h: Threads<never> from t, t: str) {{ h.start(|| check(t)) }}\n"
        body = body.replace("starts(", f"starts{k}(")
    if kind in ("kept", "calm"):
        first = f"mut c: Kept{says}, " if kind == "kept" else ""
        text += f"fn start{k}({first}s: str) needs {needs} {{ {body} }}\n"
        reads = 'for f in c.f { expect f() }; for t in c.t { expect is_it(t) }; expect c.last == "" || is_it(c.last); expect c.seen.t == "" || is_it(c.seen.t)'
        run = f'let s = "abc and more"; var c = Kept {{ f: [], t: [], last: "", seen: Seen {{ t: "" }} }}; start{k}(mut c, s); {junk}; {reads}' if kind == "kept" else f'let s = "abc and more"; start{k}(s); {junk}'
        return text + f'test "{k}" {{ provide Alloc = Heap {{}}; {run} }}\n'
    if kind == "threads":
        text += f"fn start{k}(mut h: Threads<never>{says}, s: str) needs {needs} {{ {body} }}\n"
        return text + f'test "{k}" {{ provide Alloc = Heap {{}}; threads(|mut h| {{ let s = "abc and more"; start{k}(mut h, s); {junk} }}) }}\n'
    text += f"fn start{k}(mut h: Tasks<never>{says}, s: str) needs {needs} {{ {body} }}\n"
    return text + f'fn all{k}() needs Alloc, Io {{ Io.scope(|mut h| {{ let s = "abc and more"; start{k}(mut h, s); {junk} }}) }}\ntest "{k}" {{ provide Alloc = Heap {{}}; all{k}() }}\n'


def run(args, path):
    r = subprocess.run([DREAM, *args, path], capture_output=True, text=True, errors="replace", env=ENV, timeout=300)
    return r.returncode, r.stdout + r.stderr


def judge(item):
    k, case = item
    path = KEEP / f"{k}.dream"
    path.write_text(HEAD + program(k, case) + "fn main() {}\n")
    status, said = run(["check", "--no-cache"], path)
    if status:
        path.unlink()
        return k, case, "refused", re.search(r"error\[.*", said)[0]
    is_told = "W0526" in said
    for mode in MODES:
        for _ in range(3 if WAYS[case[1]][1] == "threads" else 1):
            status, said = run(["test", "--no-cache", mode], path)
            if status == 0:
                continue
            leaks = "never given back" in said and not re.search(r"fatal|panic|expected|expect ", said)
            if not leaks:
                return k, case, "WRONG", said[-300:]
            if not is_told:
                return k, case, "SILENT", said[-200:]
            path.unlink()
            return k, case, "told", ""
    path.unlink()
    return k, case, "right", ""


def main():
    every = list(enumerate(cases()))
    random.Random(0).shuffle(every)
    if len(sys.argv) > 2 and sys.argv[1] == "show":
        print(HEAD + program(int(sys.argv[2]), dict(every)[int(sys.argv[2])]) + "fn main() {}")
        return
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    only = os.environ.get("CASES_WITH")
    way = os.environ.get("WAY") or ""
    here = [x for x in every if (not only or x[1][0] in only.split(",")) and way in x[1][1]][part::of]
    KEEP.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS") or 6)) as pool:
        found = list(pool.map(judge, here))
    print(f"{len(here)} programs:", dict(collections.Counter(f[2] for f in found)))
    faults = [f for f in found if f[2] == "WRONG"]
    if os.environ.get("ALL"):
        for f in found:
            print("|".join([*f[1], f[2], f[3].replace("\n", " ")[:140]]))
    for f in faults[:int(os.environ.get("SHOW") or 8)]:
        print(*f)
    for kind in ("WRONG", "SILENT"):
        for i in range(3):
            print(kind, collections.Counter(f[1][i] for f in found if f[2] == kind).most_common(12))
    sys.exit(bool(faults))


if __name__ == "__main__":
    main()
