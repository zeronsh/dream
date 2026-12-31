import collections
import concurrent.futures as cf
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-memory-under-a-name-of-c-"))
HEAD = """@trusted

use std.alloc.{Arena, Heap}
use std.intrinsics.{addr_of, int_to_ptr, ptr_to_int}

foreign "c" {
    type Thing
    type Other
}

struct Held { at: ptr<Thing> }
struct Pair { at: ptr<Thing>, n: usize }
struct Of<T> { at: ptr<T> }
enum Way { One(ptr<Thing>), None }

@noinline
fn room(n: usize) -> ptr<usize> needs Alloc {
    let p = Alloc.alloc(64, 8).cast<usize>()
    p.store(n)
    p
}
fn read(p: ptr<Thing>) -> usize { p.cast<usize>().load() }
fn of_held(h: Held) -> usize { read(h.at) }
@noinline
fn other(n: usize) -> usize needs Alloc { room(n).load() }
"""
MAKES = {
    "cast at once": ("", "room(n).cast<Thing>()"),
    "cast by a name": ("", "{ let p = room(n); let q = p.cast<Thing>(); q }"),
    "cast by way of bytes": ("", "room(n).cast<u8>().cast<Thing>()"),
    "cast by way of another": ("", "room(n).cast<Other>().cast<Thing>()"),
    "what an `Alloc` gives": ("", "{ let p = Alloc.alloc(64, 8); p.cast<usize>().store(n); p.cast<Thing>() }"),
    "by a generic function": ("fn seen_as<T>(p: ptr<usize>) -> ptr<T> { p.cast<T>() }", "seen_as<Thing>(room(n))"),
    "by two generic functions": ("fn seen_as<T>(p: ptr<usize>) -> ptr<T> { p.cast<T>() }\nfn made_as<T>(n: usize) -> ptr<T> needs Alloc { seen_as<T>(room(n)) }", "made_as<Thing>(n)"),
    "by a method of a generic type": ("impl<T> Of<T> { fn made(n: usize) -> Of<T> needs Alloc { Of { at: room(n).cast<T>() } } }", "Of<Thing>.made(n).at"),
    "by a method of a trait": ("trait Names { fn seen(self) -> ptr<Thing> }\nimpl Names for Of<usize> { fn seen(self) -> ptr<Thing> { self.at.cast<Thing>() } }\nfn by<N: Names>(x: N) -> ptr<Thing> { x.seen() }", "by(Of<usize> { at: room(n) })"),
    "by a callback": ("fn by(f: fn(ptr<usize>) -> ptr<Thing>, p: ptr<usize>) -> ptr<Thing> { f(p) }", "by(|p| p.cast<Thing>(), room(n))"),
    "by its address": ("", "int_to_ptr<Thing>(ptr_to_int(room(n)))"),
    "by its address, by a name": ("", "{ let a = ptr_to_int(room(n)); int_to_ptr<Thing>(a) }"),
    "by its address, handed over": ("fn at(a: usize) -> ptr<Thing> { int_to_ptr<Thing>(a) }", "at(ptr_to_int(room(n)))"),
    "by its address, in a struct": ("struct Kept { a: usize }\nfn kept(a: usize) -> Kept { Kept { a } }", "{ let k = kept(ptr_to_int(room(n))); int_to_ptr<Thing>(k.a) }"),
    "by its address, by a generic function": ("fn seen<T>(a: usize) -> ptr<T> { int_to_ptr<T>(a) }", "seen<Thing>(ptr_to_int(room(n)))"),
    "by its address, by two generic functions": ("fn seen<T>(a: usize) -> ptr<T> { int_to_ptr<T>(a) }\nfn shown<T>(b: usize, a: usize) -> ptr<T> { seen<T>(a + b) }\nfn at(a: usize) -> ptr<Thing> { shown<Thing>(0, a) }", "at(ptr_to_int(room(n)))"),
    "by its address, given back": ("fn told(p: ptr<usize>) -> usize { ptr_to_int(p) }", "int_to_ptr<Thing>(told(room(n)))"),
    "by its address, in a variant": ("enum At { Is(usize), No }\nfn kept(a: usize) -> At { At.Is(a) }", "{ let k = kept(ptr_to_int(room(n))); match k { At.Is(a) => int_to_ptr<Thing>(a), At.No => int_to_ptr<Thing>(0) } }"),
    "by its address, put in later": ("struct Kept { a: usize }\nfn put(mut k: Kept, a: usize) { k.a = a }", "{ var k = Kept { a: 0 }; put(mut k, ptr_to_int(room(n))); int_to_ptr<Thing>(k.a) }"),
    "by its address, that changes": ("", "{ var a = 0usize; if n > 0 { a = ptr_to_int(room(n)) }; int_to_ptr<Thing>(a) }"),
    "by a generic function that is a value": ("fn seen_as<T>(p: ptr<usize>) -> ptr<T> { p.cast<T>() }\nfn by(f: fn(ptr<usize>) -> ptr<Thing>, p: ptr<usize>) -> ptr<Thing> { f(p) }", "by(seen_as<Thing>, room(n))"),
    "by way of another, given by a function": ("fn others(p: ptr<usize>) -> ptr<Other> { p.cast<Other>() }", "others(room(n)).cast<Thing>()"),
    "read out of a place": ("", "{ let c = Alloc.alloc(8, 8).cast<ptr<usize>>(); c.store(room(n)); c.cast<ptr<Thing>>().load() }"),
    "read out of a place, as a struct": ("", "{ let c = Alloc.alloc(8, 8).cast<Of<usize>>(); c.store(Of { at: room(n) }); c.cast<Of<Thing>>().load().at }"),
    "in one of two ways": ("", "if n > 1 { room(n).cast<Thing>() } else { room(1).cast<Thing>() }"),
    "a place of a struct": ("struct Room { a: usize }", "{ let p = room(n).cast<Room>(); addr_of(p.place().a).cast<Thing>() }"),
    "out of a constant": ("const PLACES: [usize; 8] = [0, 1, 2, 3, 4, 5, 6, 7]", "addr_of(PLACES[n]).cast<Thing>()"),
    "out of a constant, in a struct": ("struct Places { a: usize, all: [usize; 8] }\nconst PLACES: Places = Places { a: 9, all: [0, 1, 2, 3, 4, 5, 6, 7] }", "{ let p = addr_of(PLACES.all[n]); p.cast<Thing>() }"),
    "out of a constant or made": ("const PLACES: [usize; 8] = [0, 1, 2, 3, 4, 5, 6, 7]", "if n == 2 { addr_of(PLACES[n]).cast<Thing>() } else { room(n).cast<Thing>() }"),
}
IN_A_CONSTANT = {"out of a constant", "out of a constant, in a struct"}
MAY_HOLD_MORE = {"a struct of a type", "a struct beside a text"}
HOLDS = {
    "a struct": ("Held", "Held { at: AT }", "read(X.at)"),
    "a struct with more": ("Pair", "Pair { at: AT, n }", "read(X.at)"),
    "a struct of a type": ("Of<Thing>", "Of { at: AT }", "read(X.at)"),
    "a pair": ("(ptr<Thing>, usize)", "(AT, n)", "read(X.0)"),
    "a struct beside a text": ("(Held, String)", '(Held { at: AT }, "t{n}")', "read(X.0.at)"),
    "itself": ("ptr<Thing>", "AT", "read(X)"),
    "an option": ("Option<Held>", "Some(Held { at: AT })", "if X is Some(x) { read(x.at) } else { 0 }"),
    "a variant": ("Way", "Way.One(AT)", "match X { Way.One(p) => read(p), Way.None => 0 }"),
}
USES = {
    "the best of a loop": "var best = made(1); for i in 2..6usize { let h = made(i); if i == 3 { best = move h } }; let o = other(9); GET(best) + o - 9",
    "the best of a loop, without its text": "var best = made(1).0; for i in 2..6usize { let h = made(i).0; if i == 3 { best = move h } }; let o = other(9); of_held(best) + o - 9",
    "out of a `provide`": "let h = { provide Alloc = Arena.new(4096); made(3) }; let o = { provide Alloc = Arena.new(4096); other(9) }; GET(h) + o - 9",
    "out of a `provide`, into a name": "var h = made(1); if true { provide Alloc = Arena.new(4096); h = made(3) }; let o = { provide Alloc = Arena.new(4096); other(9) }; GET(h) + o - 9",
    "used where it was made": "let n = { let h = made(3); GET(h) }; let o = other(9); n + o - 9",
    "in a list": "var all = Vec<HELD>.new(); for i in 1..6usize { all.push(made(i)) }; let o = other(9); let h = all.remove(2); GET(h) + o - 9",
    "each turn for itself": "var n = 0usize; for i in 1..6usize { let h = made(i); let o = other(9); if i == 3 { n = GET(h) + o - 9 } }; n",
}
KEEPS_A_LOAN = {"by a method of a trait", "by a generic function that is a value"}
ALLOCS = {"Heap": "Heap {}", "Arena": "Arena.new(4096)"}


def program(case):
    make, hold, use, alloc = case
    top, at = MAKES[make]
    ty, value, get = HOLDS[hold]
    body = re.sub(r"GET\((\w+)\)", r"first(\1)", USES[use]).replace("HELD", ty).replace("; ", "\n    ")
    return f"{HEAD}{top}\n@noinline\nfn made(n: usize) -> ({ty}) needs Alloc {{ {value.replace('AT', at)} }}\nfn first(h: {ty}) -> usize {{ {get.replace('X', 'h')} }}\nfn run() -> usize needs Alloc {{\n    {body}\n}}\nfn main() needs Out {{\n    provide Alloc = {ALLOCS[alloc]}\n    Out.println(\"|{{run()}}|\")\n}}\n"

BESIDE_HEAD = """@trusted

use counting.{Counting, ledger}
use std.intrinsics.addr_of

foreign "c" { type Thing }

const PLACES: [usize; 8] = [0, 1, 2, 3, 4, 5, 6, 7]
struct Row { a: usize, all: [usize; 8] }
const ROW: Row = Row { a: 9, all: [0, 1, 2, 3, 4, 5, 6, 7] }
struct Held { at: AT }
struct Named { at: AT, own: String }
struct Listed { own: Vec<usize>, at: AT }
struct Around { held: Held, own: String }
struct Of<T> { at: T, own: String }
enum Way { One(Named), Two(AT, String), None }

@noinline
fn text(n: usize) -> String needs Alloc { "a text of its own, number {n}" }
@noinline
fn list(n: usize) -> Vec<usize> needs Alloc { (n..n + 4).collect() }
@noinline
fn right(at: usize, own: usize, n: usize) -> usize { if at == n && own == 27 { n } else { 1000 + at * 100 + own } }
@noinline
fn other(n: usize) -> usize needs Alloc { let a = text(n); let b = list(n); a.len + b[0] - 27 - n }
"""
BESIDE_PLACES = {
    "a place of a constant": "addr_of(PLACES[N]).cast<Thing>()",
    "a place of a field of a constant": "addr_of(ROW.all[N]).cast<Thing>()",
    "one of two constants": "(if N % 2 == 1 { addr_of(PLACES[N]) } else { addr_of(ROW.all[N]) }).cast<Thing>()",
}
BESIDE = {
    "a struct with a text": ("Named", "Named { at: AT, own: text(n) }", "right(READ(h.at), h.own.len, n)"),
    "a struct with a list": ("Listed", "Listed { at: AT, own: list(n) }", "right(READ(h.at), 23 + h.own.len + h.own[3] - n - 3, n)"),
    "a struct with a struct": ("Around", "Around { held: Held { at: AT }, own: text(n) }", "right(READ(h.held.at), h.own.len, n)"),
    "a pair": ("(Held, String)", "(Held { at: AT }, text(n))", "right(READ(h.0.at), h.1.len, n)"),
    "a struct of a type": ("Of<AT_TYPE>", "Of { at: AT, own: text(n) }", "right(READ(h.at), h.own.len, n)"),
    "an option": ("Option<Named>", "Some(Named { at: AT, own: text(n) })", "if h is Some(x) { right(READ(x.at), x.own.len, n) } else { 2000 }"),
    "a variant": ("Way", "Way.One(Named { at: AT, own: text(n) })", "match h { Way.One(x) => right(READ(x.at), x.own.len, n), Way.Two(at, own) => 3000, Way.None => 2000 }"),
    "a variant of two": ("Way", "Way.Two(AT, text(n))", "match h { Way.Two(at, own) => right(READ(at), own.len, n), Way.One(x) => 3000, Way.None => 2000 }"),
    "a list of them": ("Vec<Named>", "[Named { at: AT, own: text(n) }]", "right(READ(h[0].at), h[0].own.len, n)"),
}
BESIDE_USES = {
    "in its block": "let h = made(3); let o = other(9); first(h, 3) + o",
    "each turn for itself": "var n = 0usize; for i in 1..6usize { let h = made(i); let o = other(9); if i == 3 { n = first(h, i) + o } }; n",
    "the best of a loop": "var best = made(1); for i in 2..6usize { let h = made(i); if i == 3 { best = move h } }; let o = other(9); first(best, 3) + o",
    "written over in a loop": "var h = made(1); for i in 2..4usize { h = made(i) }; let o = other(9); first(h, 3) + o",
    "returned by another": "let h = passed(3); let o = other(9); first(h, 3) + o",
    "returned on a way": "let h = either(3); let k = either(1); let o = other(9); first(h, 3) + first(k, 1) + o - 1",
    "below an inner `provide`": "let n = { provide Alloc = Counting.new(book); let h = made(3); let o = other(9); first(h, 3) + o }; n + other(9)",
    "made outside of an inner `provide`": "let h = made(3); let n = { provide Alloc = Counting.new(book); let k = made(4); let o = other(9); first(h, 3) + first(k, 4) + o }; n - 4 + other(9)",
    "each turn below a `provide`": "var n = 0usize; for i in 1..4usize { provide Alloc = Counting.new(book); let h = made(i); n = first(h, i) }; n + other(9)",
    "in a list": "var all = Vec<HELD>.new(); for i in 1..6usize { all.push(made(i)) }; let o = other(9); let h = all.remove(2); first(h, 3) + o",
    "handed over": "let n = eaten(made(3), 3); n + other(9)",
    "handed there and back": "let h = back(made(3)); let o = other(9); first(h, 3) + o",
    "held by a closure": "let h = made(3); let f = move || first(h, 3); let o = other(9); f() + o",
    "left early": "early(2) + early(3) - 2 + other(9)",
}


def beside(case, is_twin):
    place, hold, use = case
    ty, value, get = BESIDE[hold]
    kind = "ptr<u8>" if is_twin else "ptr<Thing>"
    at = BESIDE_PLACES[place].replace("cast<Thing>", "cast<u8>" if is_twin else "cast<Thing>")
    ty = ty.replace("AT_TYPE", kind)
    value = value.replace("AT", "(" + at.replace("N", "n") + ")")
    get = re.sub(r"READ\(([\w.\[\]]+)\)", r"\1.cast<usize>().load()", get)
    body = BESIDE_USES[use].replace("HELD", ty).replace("; ", "\n    ")
    head = re.sub(r"\bAT\b", kind, BESIDE_HEAD)
    return f"""{head}
@noinline
fn made(n: usize) -> {ty} needs Alloc {{ {value} }}
@noinline
fn first(h: {ty}, n: usize) -> usize {{ {get} }}
@noinline
fn passed(n: usize) -> {ty} needs Alloc {{
    let h = made(n)
    let o = other(n)
    if o > 0 {{ return made(o) }}
    h
}}
@noinline
fn either(n: usize) -> {ty} needs Alloc {{ if n > 2 {{ made(n) }} else {{ passed(n) }} }}
@noinline
fn eaten(move h: {ty}, n: usize) -> usize {{ first(h, n) }}
@noinline
fn back(move h: {ty}) -> {ty} {{ h }}
@noinline
fn early(n: usize) -> usize needs Alloc {{
    let h = made(n)
    if n == 2 {{ return first(h, n) }}
    let k = made(n + 1)
    first(h, n) + first(k, n + 1) - n - 1
}}
@noinline
fn run(book: Ledger) -> usize needs Alloc {{
    {body}
}}
fn main() needs Out {{
    let book = ledger()
    let n = {{
        provide Alloc = Counting.new(book)
        run(book)
    }}
    Out.println("|{{n}}|{{book.count()}}|")
}}
""".replace("{Counting, ledger}", "{Counting, Ledger, ledger}")


def one_beside(job):
    i, case = job
    said = []
    for is_twin in (True, False):
        path = KEEP / f"{i}_{int(is_twin)}" / "main.dream"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(beside(case, is_twin))
        shutil.copy(ROOT / "crates/dreamfuzz/counting.dream", path.parent)
        for mode in ("--debug", "--release", "--interp"):
            got = subprocess.run([DREAM, "run", "--accept-assume", mode, "--no-cache", str(path)], capture_output=True, stdin=subprocess.DEVNULL, env={**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short", "DREAM_CLOSES": "always"})
            text = (got.stdout + got.stderr).decode(errors="replace")
            codes = re.findall(r"\.dream:\d+:\d+: error (E\d+): (.*)", text)
            if codes and is_twin:
                break
            if codes:
                return i, case, "REFUSED", " ".join(codes[0])
            found = re.search(r"\|(\d+)\|(\d+)\|", text)
            if got.returncode or not found or found[1] != "3":
                return i, case, "no program" if is_twin else "WRONG", mode + " " + re.sub(r"\s+", " ", text)[-160:]
            said.append(found[2])
    if len(said) == 3 and set(said) != {"0"}:
        return i, case, "WRONG", f"{said} left"
    if len(said) == 6 and said[:3] != said[3:]:
        return i, case, "WRONG", f"{said[:3]} left with a pointer to bytes, {said[3:]} with one to a type of C"
    return i, case, "right" if set(said) == {"0"} else "right, the own part stays with both pointers", str(said[:3])



def every():
    return [(m, h, u, a) for m in MAKES for h in HOLDS for u in USES for a in ALLOCS if "text" not in u or "text" in h]


def every_beside():
    return [(p, h, u) for p in BESIDE_PLACES for h in BESIDE for u in BESIDE_USES]


def one(job):
    i, case = job
    if case[0] in BESIDE_PLACES:
        return one_beside(job)
    path = KEEP / f"{i}" / "main.dream"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(program(case))
    seen = []
    for mode in ("--debug", "--release", "--interp"):
        got = subprocess.run([DREAM, "run", "--accept-assume", mode, "--no-cache", str(path)], capture_output=True, stdin=subprocess.DEVNULL, env={**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short"})
        said = (got.stdout + got.stderr).decode(errors="replace")
        codes = re.findall(r"\.dream:\d+:\d+: error (E\d+): (.*)", said)
        if codes:
            may_be = "provide" in case[2] and (case[0] not in IN_A_CONSTANT or case[1] in MAY_HOLD_MORE) or case[0] in KEEPS_A_LOAN
            return i, case, "no program" if not all(c[0].startswith("E05") for c in codes) else "refused" if may_be else "REFUSED", " ".join(codes[0])
        if "|3|" not in said:
            seen.append(mode + " " + re.sub(r"\s+", " ", said)[-120:])
    return i, case, "WRONG" if seen else "right", "; ".join(seen)


def main():
    all_ = list(enumerate(every() + every_beside()))
    if len(sys.argv) > 2 and sys.argv[1] == "show":
        case = dict(all_)[int(sys.argv[2])]
        print(beside(case, len(sys.argv) > 3) if case[0] in BESIDE_PLACES else program(case))
        return
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    about = os.environ.get("ABOUT") or ""
    KEEP.mkdir(parents=True, exist_ok=True)
    with cf.ThreadPoolExecutor(int(os.environ.get("JOBS") or 6)) as pool:
        found = list(pool.map(one, [x for x in all_ if about in ", ".join(x[1])][part::of]))
    print(dict(collections.Counter(x[2] for x in found)))
    print("the own part stays with both pointers:", dict(collections.Counter(c[1] for _, c, got, _ in found if got.startswith("right, "))))
    for kind in ("WRONG", "REFUSED", "no program", "refused"):
        for (make, use), n in collections.Counter((c[0], c[2]) for _, c, got, _ in found if got == kind).most_common(int(os.environ.get("SHOW") or 20)):
            first = next(x for x in found if x[2] == kind and (x[1][0], x[1][2]) == (make, use))
            print("  ", kind, n, make, "|", use, "|", first[0], first[3][:200])
    sys.exit(any(x[2] in ("WRONG", "REFUSED", "no program") for x in found))


if __name__ == "__main__":
    main()
