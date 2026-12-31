import collections
import concurrent.futures as cf
import os
import pathlib
import re
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-lent-where-it-lies-"))
HEAD = """@trusted

use std.alloc.Heap
use std.intrinsics.{addr_of, ptr_to_int, size_of}
use std.lock.Lock

foreign "c" { type Thing }

struct Large { a: u64, b: u64, c: u64, d: u64, own: String }
struct Wide { a: u64, b: u64, c: u64, own: String, l: Lock<u64> }
struct Small { a: u64, l: Lock<u64> }
struct Around { before: u64, t: T }
struct Behind { at: ptr<T>, n: usize }

@noinline
fn seen(of: view T) -> usize { ptr_to_int(addr_of(of)) }
@noinline
fn open<X>(of: view X) -> usize { ptr_to_int(addr_of(of)) }
@noinline
fn plain(of: T) -> usize { ptr_to_int(addr_of(of)) }
@noinline
fn with_more(n: usize, of: view T, m: usize) -> usize { if n + m == 7 { ptr_to_int(addr_of(of)) } else { 0 } }
@noinline
fn maybe(of: Option<view T>) -> usize { if of is Some(x) { seen(x) } else { 0 } }
@noinline
fn shown(of: view T) -> view T { of }
@noinline
fn four(p: ptr<T>) -> usize { if ptr_to_int(p) == 0 { 3 } else { 4 } }
trait Where { fn place_of(self) -> usize }
impl Where for T { @noinline fn place_of(self) -> usize { BODY } }
@noinline
fn by_trait<W: Where>(of: view W) -> usize { of.place_of() }
impl Behind { fn get(self) -> view T { self.at.place() } }
"""
TYPES = {
    "a type of C": ("Thing", "8", None, None),
    "a large struct": ("Large", "size_of<Large>()", 'Large { a: 1, b: 2, c: 3, d: 4, own: "a text of its own" }', None),
    "a lock": ("Lock<u64>", "size_of<Lock<u64>>()", "Lock.new(5u64)", "OF.change(|x| x += 1)"),
    "a large struct with a lock": ("Wide", "size_of<Wide>()", 'Wide { a: 1, b: 2, c: 3, own: "a text of its own", l: Lock.new(5u64) }', "OF.l.change(|x| x += 1)"),
    "a struct with a lock": ("Small", "size_of<Small>()", "Small { a: 1, l: Lock.new(5u64) }", "OF.l.change(|x| x += 1)"),
}
IN_MEMORY = {"a type of C", "a large struct", "a large struct with a lock"}
FROM = {
    "a place": ("", "p.place()"),
    "a place with a name": ("let w = p.place()", "w"),
    "a place by its type": ("let w: view T = p.place()", "w"),
    "a place of a field": ("let b = Behind { at: p, n: 1 }", "b.at.place()"),
    "a view of a method": ("let b = Behind { at: p, n: 1 }", "b.get()"),
    "a place of a pointer further on": ("let before = p.cast<u8>().at(ptr_to_int(p))", "before.cast<T>().place()"),
}
INTO = {
    "a view": "seen(IT)",
    "a view of an open type": "open(IT)",
    "a value that is read": "plain(IT)",
    "between numbers": "with_more(3, IT, 4)",
    "before a call": "with_more(3, IT, four(p))",
    "an option": "maybe(Some(IT))",
    "itself": "ptr_to_int(addr_of(IT))",
    "a function that shows it": "seen(shown(IT))",
    "a closure": "{ let f = |x: view T| seen(x); f(IT) }",
    "a method of a trait": "IT.place_of()",
    "a bound": "by_trait(IT)",
    "two of them": "(if seen(IT) == seen(IT) { with_more(3, IT, 4) } else { 1 })",
}


def every():
    return [(t, f, i) for t in TYPES for f in FROM for i in INTO]


def program(case):
    t, f, i = case
    name, size, value, change = TYPES[t]
    first, it = FROM[f]
    store = f"p.store({value})" if value else "p.cast<u64>().store(77)"
    more = ""
    if change:
        fill = re.sub(r"\bOF\b", "of", change)
        more = f"@noinline\nfn changed(of: view T) -> usize {{ {fill}; ptr_to_int(addr_of(of)) }}\n"
    into = INTO[i].replace("IT", it)
    if change:
        into = into.replace("seen(", "changed(")
    if t not in IN_MEMORY and i == "itself":
        into = "with_more(3, IT, 4)".replace("IT", it)
    count = "0" if not change else change.replace("OF", "p.place()").replace("change(|x| x += 1)", "read(|x| x)")
    calls = into.count("changed(") if change else 0
    want = 5 + calls if change else 0
    lies = "found == ptr_to_int(p)" if t in IN_MEMORY else "found > 0"
    text = f"""{HEAD}{more}
fn main() needs Out {{
    provide Alloc = Heap {{}}
    let p = Alloc.alloc({size}, 8).cast<T>()
    {store}
    {first}
    let found = {into}
    let n = {count}
    Out.println("|{{{lies}}}|{{n}}|")
}}
"""
    text = text.replace("BODY", "ptr_to_int(addr_of(self))" if t in IN_MEMORY else "1")
    return re.sub(r"\bT\b", name, text), want


def one(job):
    i, case = job
    path = KEEP / f"{i}" / "main.dream"
    path.parent.mkdir(parents=True, exist_ok=True)
    text, want = program(case)
    path.write_text(text)
    for mode in ("--debug", "--release", "--interp"):
        got = subprocess.run([DREAM, "run", "--accept-assume", mode, "--no-cache", str(path)], capture_output=True, stdin=subprocess.DEVNULL, env={**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short"})
        said = (got.stdout + got.stderr).decode(errors="replace")
        code = re.search(r"\.dream:\d+:\d+: error (E\d+): (.*)", said)
        if code:
            return i, case, "no program", " ".join(code.groups())
        if got.returncode or f"|true|{want}|" not in said:
            return i, case, "WRONG", f"{mode} wants {want}: " + re.sub(r"\s+", " ", said)[-100:]
    return i, case, "right", ""


def main():
    all_ = list(enumerate(every()))
    if len(sys.argv) > 2 and sys.argv[1] == "show":
        print(program(dict(all_)[int(sys.argv[2])])[0])
        return
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    with cf.ThreadPoolExecutor(int(os.environ.get("JOBS") or 6)) as pool:
        found = list(pool.map(one, all_[part::of]))
    print(dict(collections.Counter(x[2] for x in found)))
    for kind in ("WRONG", "no program"):
        for (f, i), n in collections.Counter(c[1:] for _, c, got, _ in found if got == kind).most_common(int(os.environ.get("SHOW") or 20)):
            first = next(x for x in found if x[2] == kind and x[1][1:] == (f, i))
            print("  ", kind, n, f, "|", i, "|", first[0], first[1][0], first[3][:170])
    sys.exit(any(x[2] != "right" for x in found))


if __name__ == "__main__":
    main()
