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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-reached-"))
JOBS = int(os.environ.get("JOBS") or 6)

HEAD = """use std.refs.Ref
use std.alloc.{Arena, Heap}
struct Kept { r: Ref<str>, rr: Ref<Ref<str>>, l: Vec<str>, m: Map<u32, str>, t: str }
struct Light { r: Ref<str>, rr: Ref<Ref<str>> }
struct S<T> { x: T }
trait Holds { fn cell(self) -> Ref<str> from self }
trait Deep { fn deep(self) -> Ref<Ref<str>> from self }
trait Gives { type Out  fn out(self) -> Self.Out from self }
trait Gets<C> { fn got(self) -> C from self }
trait Lists { fn list(mut self) -> mut Vec<str> from self }
trait Maps { fn map(mut self) -> mut Map<u32, str> from self }
trait Takes { fn take(mut self from s, s: str) }
fn passed<T: Copy>(c: Ref<T>) -> Ref<T> from c { c }
fn same<T: Copy>(x: T) -> T from x { x }
fn made(s: str) -> str from Alloc needs Alloc { "{s}" }
"""
BOTH = """impl Holds for X { fn cell(self) -> Ref<str> { self.r } }
impl Deep for X { fn deep(self) -> Ref<Ref<str>> { self.rr } }
impl Gives for X { type Out = Ref<str>  fn out(self) -> Ref<str> { self.r } }
impl Gets<Ref<str>> for X { fn got(self) -> Ref<str> { self.r } }
"""
HEAD += BOTH.replace("X", "Kept") + BOTH.replace("X", "Light") + """impl Lists for Kept { fn list(mut self) -> mut Vec<str> { self.l } }
impl Maps for Kept { fn map(mut self) -> mut Map<u32, str> { self.m } }
impl Takes for Kept { fn take(mut self from s, s: str) { self.t = s } }
"""
WAYS = {
    "cell": ("Holds", "{0}.cell().set({1})", False),
    "cell let": ("Holds", "let r = {0}.cell(); r.set({1})", False),
    "cell in a cell": ("Deep", "{0}.deep().get().set({1})", False),
    "out": ("Gives<Out = Ref<str>>", "{0}.out().set({1})", False),
    "got": ("Gets<Ref<str>>", "{0}.got().set({1})", False),
    "list": ("Lists", "{0}.list().push({1})", True),
    "map": ("Maps", "{0}.map().insert(1, {1})", True),
    "take": ("Takes", "{0}.take({1})", True),
}
HOLDERS = {
    "T": ("T", "{0}", "{0}", False),
    "view": ("view T", "{0}", "{0}", False),
    "slice": ("[T]", "{0}[0]", "[{0}]", False),
    "array": ("[T; 1]", "{0}[0]", "[{0}]", False),
    "struct": ("S<T>", "{0}.x", "S {{ x: {0} }}", False),
    "pair": ("(T, u8)", "{0}.0", "({0}, 1)", False),
    "ref": ("Ref<T>", "{0}.get()", "Ref.new({0})", False),
    "ref same": ("Ref<T>", "same({0}.get())", "Ref.new({0})", False),
    "ref passed": ("Ref<T>", "passed({0}).get()", "Ref.new({0})", False),
    "ref struct": ("Ref<S<T>>", "{0}.get().x", "Ref.new(S {{ x: {0} }})", False),
    "struct ref": ("S<Ref<T>>", "{0}.x.get()", "S {{ x: Ref.new({0}) }}", False),
    "slice of refs": ("[Ref<T>]", "{0}[0].get()", "[Ref.new({0})]", False),
    "ref ref": ("Ref<Ref<T>>", "{0}.get().get()", "Ref.new(Ref.new({0}))", False),
    "mut": ("mut T", "{0}", "mut {0}", True),
    "mut struct": ("mut S<T>", "{0}.x", None, True),
    "mut list": ("mut Vec<T>", "{0}[0]", None, True),
    "mut ref": ("mut Ref<T>", "{0}.get()", None, False),
}
MADE = {"mut struct": "var h = S {{ x: {0} }}", "mut list": "var h: Vec<_> = [{0}]", "mut ref": "var h = Ref.new({0})"}
VALUES = {
    "text": ("s: str", "s", "x[..]"),
    "text in a cell": ("s: Ref<str>", "s.get()", "Ref.new(x[..])"),
    "text in a struct": ("s: S<str>", "s.x", "S {{ x: x[..] }}".replace("{{", "{").replace("}}", "}")),
    "text in a list": ("s: [str]", "s[0]", "[x[..]]"),
    "made": ("s: str", "made(s)", "x[..]"),
}
THROUGH = ["here", "one", "two", "closure"]


def cases():
    for way, holder, value, through, told in itertools.product(WAYS, HOLDERS, VALUES, THROUGH, [False, True]):
        needs_mut = WAYS[way][2]
        if needs_mut and not HOLDERS[holder][3]:
            continue
        if value != "text" and through == "two":
            continue
        yield way, holder, value, through, told


def program(case, ends):
    way, holder, value, through, told = case
    bound, does, needs_mut = WAYS[way]
    ty, reach, make, _ = HOLDERS[holder]
    param, inside, given = VALUES[value]
    is_mut = ty.startswith("mut ")
    bare = ty.removeprefix("mut ")
    copy = "" if is_mut and holder != "mut ref" else "Copy + "
    head = f"<T: {copy}{bound}>"
    link = (" from Alloc" if value == "made" else " from s") if told else ""
    name = ("mut " if is_mut else "") + "c: " + bare + link
    at = reach.format("c")
    out = []
    body = does.format(at, inside)
    if through in ("one", "two"):
        mode = "mut " if needs_mut else ""
        out.append(f"fn low<T: {bound}>({mode}c: T from s, s: str) needs Alloc {{ {does.format('c', 's')} }}")
        body = f"low({mode}{at}, {inside})"
        if through == "two":
            out.append(f"fn mid<T: {bound}>({mode}c: T from s, s: str) needs Alloc {{ low({mode}c, s) }}")
            body = f"mid({mode}{at}, {inside})"
    elif through == "closure":
        body = f"let g = |k: str| {{ {does.format(at, 'k')} }}; g({inside})"
    out.append(f"fn t{head}({name}, {param}) needs Alloc {{ {body} }}")
    kept = "Kept" if needs_mut or is_mut and holder != "mut ref" else "Light"
    more = ", l: [], m: Map.new(), t: \"none\"" if kept == "Kept" else ""
    make_it = f"let first = Ref.new(\"start\"); let k = {kept} {{ r: first, rr: Ref.new(first){more} }}"
    if is_mut:
        take = MADE.get(holder, "var h = {0}").format("k" if holder == "mut ref" else "move k")
        call, seen = "t(mut h, ARG)", "h"
        shown = {"mut": "h", "mut struct": "h.x", "mut list": "h[0]", "mut ref": "h.get()"}[holder]
        take += "; "
    else:
        call, shown, take = f"t({make.format('k')}, ARG)", "k", ""
    arg = given
    text = '"abc and more {n}".to_string()'
    show = {"take": f"{shown}.t", "list": f"{shown}.l[0]", "map": f"({shown}.m.get(1) else {{ \"none\" }})"}.get(way, f"{shown}.r.get()")
    junk = 'let z = "zzzzzzzzzzzzzzzzz {4u32}".to_string()'
    if ends:
        work = f"{make_it}; {take}{{ {'provide Alloc = Arena(1.kib); ' if value == 'made' else ''}let x = {text}; {call.replace('ARG', arg)} }}; {junk}; Out.println(\"{{{show.replace(chr(34), '')}}} {{z}}\")"
    else:
        work = f"let x: str = {text.replace('.to_string()', '')}; {make_it}; {take}{call.replace('ARG', arg)}; {junk}; Out.println(\"{{{show.replace(chr(34), '')}}} {{z}}\")"
    if way == "map":
        work = work.replace("{(" + shown + ".m.get(1) else { none })}", "{got}").replace("; Out.println", f"; let got = {shown}.m.get(1) else {{ return }}; Out.println")
    out.append(f"fn work(n: u32) needs Alloc, Out {{ {work} }}")
    out.append("fn main() needs Out { provide Alloc = Heap {}; work(3) }")
    return HEAD + "\n".join(out) + "\n"


def run(text, name):
    path = KEEP / name
    path.write_text(text)
    got = subprocess.run([DREAM, "run", "--interp", "--no-cache", str(path)], capture_output=True, stdin=subprocess.DEVNULL)
    said = (got.stdout + got.stderr).decode(errors="replace")
    codes = re.findall(r"error (E\d+): (.*)", said)
    if codes:
        return "refused " + codes[0][0], codes[0][1]
    if got.stdout.startswith(b"abc and more 3 z"):
        return "right", ""
    return "wrong", said[:120]


def one(job):
    i, case = job
    told = case[-1]
    good, bad = run(program(case, False), f"{i}-good.dream"), run(program(case, True), f"{i}-bad.dream")
    return i, case, good, bad


def main():
    every = list(cases())
    part = [int(x) for x in (os.environ.get("PART") or "0/1").split("/")]
    jobs = [(i, c) for i, c in enumerate(every) if i % part[1] == part[0]]
    KEEP.mkdir(parents=True, exist_ok=True)
    kinds, holes, odd, refused = collections.Counter(), [], [], collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for i, case, good, bad in pool.map(one, jobs):
            told = case[-1]
            kinds["told" if told else "not told", "lives", good[0]] += 1
            kinds["told" if told else "not told", "ends", bad[0]] += 1
            if not bad[0].startswith("refused E05"):
                holes.append((i, case, bad))
            if good[0] == "wrong":
                holes.append((i, case, good))
            if told and good[0] != "right":
                odd.append((i, case, good))
    for k, n in sorted(kinds.items()):
        print(n, *k)
    print(len(holes), "to look at,", len(odd), "right ones refused")
    for name, all_ in (("WRONG", holes), ("REFUSED", odd)):
        for at in range(4):
            print(name, collections.Counter(x[1][at] for x in all_).most_common(20))
        for x in all_[: int(os.environ.get("SHOW") or 6)]:
            print(name, *x)
    sys.exit(bool(holes))


if __name__ == "__main__":
    main()
