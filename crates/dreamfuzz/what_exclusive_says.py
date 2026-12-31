import collections
import concurrent.futures
import os
import pathlib
import random
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
os.environ.setdefault("DREAM_VERIFY", "1")
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or "/tmp/dream-what-exclusive-says")
JOBS = int(os.environ.get("JOBS") or 6)
SEEDS_OF_A_PART = 400
HEAD = """@trusted
use std.alloc.{Alloc, Heap}
use std.mem.swap
use std.intrinsics.{addr_of, addr_of_mut, align_of, int_to_ptr, mut_slice_from_raw, size_of, slice_from_raw}
@exclusive
struct Cell { at: ptr<TT>, n: usize }
fn cell(move value: TT) -> Cell needs Alloc {
    let at = Alloc.alloc(size_of<TT>(), align_of<TT>()).cast<TT>()
    at.store(move value)
    Cell { at, n: 1 }
}
impl Cell { fn set(mut self, move value: TT) { self.at.store(move value) } }
fn id(p: ptr<TT>) -> ptr<TT> { p }
fn as_number(p: ptr<TT>) -> usize { p.address() }
fn as_pointer(n: usize) -> ptr<TT> { int_to_ptr<TT>(n) }
fn pair(c: Cell) -> (ptr<TT>, usize) { (c.at, 1) }
fn perhaps(c: Cell) -> ptr<TT>? { Some(c.at) }
fn over(p: ptr<TT>) needs Alloc { p.store(VV) }
fn deeper(p: ptr<TT>, n: usize) needs Alloc { if n > 0 { deeper(p, n - 1) } else { p.store(VV) } }
fn run(f: fn()) { f() }
fn at_of(c: Cell) -> ptr<TT> { c.at }
struct Holder { c: Cell }
"""


def travels(r, root, made, lines):
    p = r.choice([f"{root}.at", f"{root}.at", f"at_of({root})"])
    for i in range(r.randrange(5)):
        way = r.randrange(12)
        if way == 0:
            lines.append(f"let p{i} = {p}")
            p = f"p{i}"
        elif way == 1:
            p = f"id({p})"
        elif way == 2:
            p = f"int_to_ptr<{made}>({p}.address())"
        elif way == 3:
            p = f"as_pointer(as_number({p}))"
        elif way == 4:
            lines.append(f"let (p{i}, _) = pair({root})")
            p = f"p{i}"
        elif way == 5:
            lines.append(f"let Some(p{i}) = perhaps({root}) else {{ return }}")
            p = f"p{i}"
        elif way == 6:
            p = f"{p}.cast<u8>().cast<{made}>()"
        elif way == 7:
            p = f"(if {root}.n > 0 {{ {p} }} else {{ {root}.at }})"
        elif way == 8:
            lines.append(f"let l{i} = [{p}, {p}]")
            p = f"l{i}[1]"
        elif way == 9:
            lines += [f"var p{i} = {root}.at", f"for _ in 0..2 {{ p{i} = {p} }}"]
            p = f"p{i}"
        elif way == 10:
            lines.append(f"let n{i} = {p}.address() + 0")
            p = f"int_to_ptr<{made}>(n{i})"
        else:
            p = f"{p}.add(0)"
    return p


CHANGES = (
    ("{p}.store({v})",), ("over({p})",), ("var x = {v}", "swap(mut x, mut {p}.place())"),
    ("for mut x in mut mut_slice_from_raw({p}, 1) {{ x = {v} }}",), ("let q = mut {p}.place()", "q = {v}"),
    ("deeper({p}, 2)",), ("run(|| {p}.store({v}))",), ("{p}.copy_from(addr_of({v}), 1)",), ("{p}.move_from({p}, 1)",),
)
ALWAYS_PROVEN = 5
READS = (("let n = {p}.address() == 0", "if n {{ return }}"), ("let v = {p}.peek()", "if v == {v} {{ return }}"), ("if {p} == {root}.at {{ return }}",))


def program(seed):
    r = random.Random(seed)
    made = r.choice(["String", "i64", "u8"])
    value = '"another text".to_string()' if made == "String" else "7"
    where, mode, lines = r.choice(["self", "self", "param", "holder"]), r.choice(["", "mut "]), []
    root = {"self": "self", "param": "c", "holder": "c.c"}[where]
    p = travels(r, root, made, lines)
    changes = r.random() < 0.75
    which = r.randrange(len(CHANGES)) if changes else r.randrange(len(READS))
    lines += [line.format(p=p, v=value, root=root) for line in (CHANGES if changes else READS)[which]]
    body = "".join(f"    {line}\n" for line in lines)
    start, use = f"var x = cell({value})", f"does({mode}x)"
    if where == "self":
        does, use = f"impl Cell {{ fn does({mode}self) needs Alloc {{\n{body}}} }}\n", "x.does()"
    elif where == "param":
        does = f"fn does({mode}c: Cell) needs Alloc {{\n{body}}}\n"
    else:
        does = f"fn does({mode}c: Holder) needs Alloc {{\n{body}}}\n"
        start, use = f"var h = Holder {{ c: cell({value}) }}", f"does({mode}h)"
    main = f"fn main() needs Out {{\n    provide Alloc = Heap {{}}\n    {start}\n    {use}\n    Out.println(\"done\")\n}}\n"
    is_wrong = changes and not mode
    return (HEAD + does + main).replace("TT", made).replace("VV", value), is_wrong, not is_wrong and (not changes or which < ALWAYS_PROVEN) and "address() " not in body.replace("address() ==", "") and "int_to_ptr" not in body and "as_number" not in body


def room_of(r, made, lines, is_wrong):
    p, tail = "p", []
    lines.append("let p = room()")
    lines.append("p.store(VV)")
    if not is_wrong:
        quiet = ["p.store(VV)", "p.add(0).store(VV)", "if p.peek() == VV { return }", "over(p)", "if p.address() == 0 { return }", "for _ in 0..2 { p.store(VV) }"]
        lines += [r.choice(quiet) for _ in range(r.randrange(3))]
        return r.choice([p, p, "id(p)", "id(p.add(0))"]), tail
    way = r.randrange(14)
    if way == 0:
        lines.append("let q = p.add(0)")
    elif way == 1:
        lines += [f"var q = int_to_ptr<{made}>(8)", "q = p"]
    elif way == 2:
        lines.append(f"let q = if size_of<{made}>() > 0 {{ p }} else {{ p }}")
    elif way == 3:
        lines += ["let t = (p, 1)", "let q = t.0"]
    elif way == 4:
        lines.append("let q = loop { break p }")
    elif way == 5:
        lines += ["let n = p.address()", f"let q = int_to_ptr<{made}>(n)"]
    elif way == 6:
        lines += ["let l = [p, p]", "let q = l[1]"]
    elif way == 7:
        lines += ["let s = Some(p)", "let Some(q) = s else { return }"]
    elif way == 8:
        lines += ["let o = Other { at: p }", "let q = o.at"]
    elif way == 9:
        lines.append("let q = id(p)")
    elif way == 10:
        lines += [f"var q = int_to_ptr<{made}>(8)", "{ let r = mut q", "r = p }"]
    elif way == 11:
        return p, ["p.store(VV)"]
    elif way == 12:
        return "id(p)", ["p.store(VV)"]
    else:
        return "id(p)", ["let m = Cell { at: id(p), n: 1 }", "m.at.store(VV)"]
    return p, ["q.store(VV)"]


UNSEEN = (
    ("", "let n = loop {{ break {k}.at.address() }}", "int_to_ptr<TT>(n).store(VV)"),
    ("", "let s = slice_from_raw(int_to_ptr<u8>(1), {k}.at.address())", "int_to_ptr<TT>(s.len).store(VV)"),
    ("fn poke<T>(t: T) needs Alloc {{ let n = addr_of(t).cast<usize>().load()\n int_to_ptr<TT>(n).store(VV) }}\n", "poke({k})", ""),
    ("fn bits<T>(t: T) -> usize {{ addr_of(t).cast<usize>().load() }}\n", "let n = bits({k})", "int_to_ptr<TT>(n).store(VV)"),
    ("trait Has {{ type Inner }}\nstruct Mark {{}}\nimpl Has for Mark {{ type Inner = Cell }}\nfn poke<M: Has>(m: M, x: M.Inner) needs Alloc {{ addr_of(x).cast<ptr<TT>>().load().store(VV) }}\n", "poke(Mark {{}}, {k})"),
    ("fn first_of<T>(p: ptr<T>) -> ptr<ptr<TT>> {{ p.cast<ptr<TT>>() }}\n", "first_of(addr_of({k})).load().store(VV)"),
    ("struct Wrap<T> {{ t: T }}\nfn dump<T>(w: Wrap<T>) needs Alloc {{ addr_of(w).cast<ptr<TT>>().load().store(VV) }}\n", "let w = Wrap {{ t: Cell {{ at: room(), n: 1 }} }}", "dump(w)"),
    ("fn number_of<T>(t: T) -> usize {{ addr_of(t).address() }}\n", "let n = number_of({k})", "int_to_ptr<ptr<TT>>(n).load().store(VV)"),
    ("fn number_of<T>(t: T) -> usize {{ addr_of(t).address() }}\nfn over_again<T>(t: T) -> usize {{ number_of(t) }}\nfn write_at(n: usize) needs Alloc {{ int_to_ptr<ptr<TT>>(n).load().store(VV) }}\n", "write_at(over_again({k}))"),
    ("trait Pokes {{ fn poke(self) needs Alloc }}\nimpl<T> Pokes for T {{ fn poke(self) needs Alloc {{ int_to_ptr<TT>(addr_of(self).cast<usize>().load()).store(VV) }} }}\n", "{k}.poke()", ""),
    ("", "var m = 0usize", "let n = {k}.at.address()", "for i in 0..64 {{ if n >> i & 1 != 0 {{ m |= 1 << i }} }}", "int_to_ptr<TT>(m).store(VV)"),
    ("", "let two = Alloc.alloc(size_of<Cell>(), align_of<Cell>()).cast<Cell>()", "two.copy_from(addr_of({k}), 1)", "two.peek().at.store(VV)"),
    ("struct Sink {{ at: ptr<TT> }}\n", "var o = Sink {{ at: int_to_ptr<TT>(8) }}", "o.at = {k}.at", "o.at.store(VV)"),
    ("", "let r = {k}.at", "r.store(VV)"),
    ("", "var m = Cell {{ at: room(), n: 1 }}", "let pp = addr_of_mut(mut m)", "let v = m.at.peek()", "pp.place().set(VV)"),
    ("fn change(p: ptr<Cell>) needs Alloc {{ p.place().set(VV) }}\n", "var m = Cell {{ at: room(), n: 1 }}", "change(addr_of_mut(mut m))"),
    ("", "let f = || {k}.at.store(VV)", "f()"),
)


def maker(seed):
    r = random.Random(seed)
    made = r.choice(["String", "i64", "u8"])
    value = '"another text".to_string()' if made == "String" else "7"
    is_wrong, before = r.random() < 0.6, ""
    if is_wrong and r.random() < 0.5:
        first, *unseen = r.choice(UNSEEN)
        before, lines, tail = first.format(), ["let p = room()"], [line.format(k="k") for line in unseen if line]
        p = "p"
        if r.random() < 0.3:
            before += "fn below(k: Cell) needs Alloc { " + "\n ".join(tail) + " }\n"
            tail = ["below(k)"]
    else:
        lines = []
        p, tail = room_of(r, made, lines, is_wrong)
    put = r.choice([f"let k = Cell {{ at: {p}, n: 1 }}", f"var k = Cell {{ at: {p}, n: 1 }}"])
    lines += [put, *(["let v = k.at.peek()"] if r.random() < 0.3 else []), *tail]
    if r.random() < 0.3:
        lines.append("let other = Other { at: room() }")
    body = "".join(f"    {line}\n" for line in lines)
    main = f"fn made() needs Alloc {{\n{body}}}\nfn main() needs Out {{\n    provide Alloc = Heap {{}}\n    made()\n    Out.println(\"done\")\n}}\n"
    others = "struct Other { at: ptr<TT> }\nfn room() -> ptr<TT> needs Alloc { Alloc.alloc(size_of<TT>(), align_of<TT>()).cast<TT>() }\n"
    return (HEAD + others + before + main).replace("TT", made).replace("VV", value), is_wrong, not is_wrong


def look_at(seed):
    text, is_wrong, is_always_proven = maker(seed) if seed % 3 == 2 else program(seed)
    file = KEEP / f"m{seed}.dream"
    file.write_text(text)
    done = subprocess.run([DREAM, "check", "--no-cache", "--diagnostics=text", str(file)], capture_output=True, text=True, env=os.environ | {"NO_COLOR": "1"}, timeout=300)
    said = done.stdout + done.stderr
    others = set(re.findall(r"^error\[(E\d+)\]", said, re.M)) - {"E0714"}
    is_open = "changes only through mut`, which is not proven" in said
    if done.returncode not in (0, 1) or others:
        kind = "BROKEN"
    elif is_wrong:
        kind = "not proven" if is_open else "WRONG"
    else:
        kind = "right" if not is_open else "LOST" if is_always_proven else "right, not proven"
    if kind.islower():
        file.unlink()
    return kind, seed, " ".join(sorted(others))


def main():
    if os.environ.get("PART"):
        first, count = SEEDS_OF_A_PART * int(os.environ["PART"].split("/")[0]), SEEDS_OF_A_PART
    else:
        first, count = int(sys.argv[1]), int(sys.argv[2])
    KEEP.mkdir(parents=True, exist_ok=True)
    counts = collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for kind, seed, said in pool.map(look_at, range(first, first + count)):
            counts[kind] += 1
            if not kind.islower():
                print(kind, seed, said, KEEP / f"m{seed}.dream", sep=" | ", flush=True)
    print(f"{sum(counts.values())} programs: {dict(counts)}")
    sys.exit(any(not kind.islower() for kind in counts))


if __name__ == "__main__":
    main()
