import collections
import concurrent.futures
import itertools
import os
import pathlib
import random
import re
import subprocess
import sys

from whose_is_it import MARKED

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or ROOT / "target/heaps_in_turns")
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug,-O").split(",")
KINDS = (os.environ.get("KINDS") or "marked,real").split(",")
JOBS = int(os.environ.get("JOBS") or os.cpu_count())
AT_ONCE = 40
HEAD = """use std.alloc.{Alloc, Arena, Heap}
use std.box.Box
use std.map.Map
use std.mem.replace
use std.task.TaskIo
MORE
struct Rec { name: String, all: Vec<usize> }
struct Keeps<F> { f: F }
struct Holds { f: move fn() -> usize, name: String }
struct One<A> { a: A }
struct Two<A, B> { a: A, b: B }
struct Three<A, B, C> { a: A, b: B, c: C }
trait Sized { fn size(self) -> usize }
impl Sized for String { fn size(self) -> usize { self.len } }
impl Sized for Vec<usize> { fn size(self) -> usize { self.len } }
impl Sized for Vec<String> { fn size(self) -> usize { var n = self.len; for x in self { n += x.len }; n } }
impl Sized for Rec { fn size(self) -> usize { self.name.len + self.all.len } }
impl<A: Sized> Sized for One<A> { fn size(self) -> usize { self.a.size() } }
impl<A: Sized, B: Sized> Sized for Two<A, B> { fn size(self) -> usize { self.a.size() + self.b.size() } }
impl<A: Sized, B: Sized, C: Sized> Sized for Three<A, B, C> { fn size(self) -> usize { self.a.size() + self.b.size() + self.c.size() } }
@noinline fn text(n: usize) -> String needs Alloc { var s = "t{n % 9} ".to_string(); for i in 0..WIDE { s.push('a') }; s }
@noinline fn list(n: usize) -> Vec<usize> needs Alloc { (n..n + 3 + WIDE / 8).collect() }
@noinline fn texts(n: usize) -> Vec<String> needs Alloc { [text(n), text(n + 1)] }
@noinline fn rec(n: usize) -> Rec needs Alloc { Rec { name: text(n), all: list(n) } }
fn numbers(n: usize) -> Iter<usize> { for i in 0..n { yield i } }
@noinline fn asks(f: fn() -> usize) -> usize { f() + 1 }
@noinline fn runs(move f: move fn() -> usize) -> usize { f() + 1 }
@noinline fn runs_twice(move f: move fn() -> usize) -> usize needs Alloc { let more = Box.new(3usize); f() + f() + more.contents() }
@noinline fn ends(move f: move fn() -> usize) {}
@noinline fn runs_any<F: move fn() -> usize>(move f: F) -> usize { f() }
@noinline fn once_only(f: once fn() -> usize) -> usize { f() + 1 }
struct Bad
fn checked(k: usize) -> usize fails Bad { if k == 1 { fail Bad }; k }
@noinline fn once_with(f: once fn() -> usize, k: usize) -> usize { f() + k }
@noinline fn once_after(k: usize, f: once fn() -> usize) -> usize { f() + k }
@noinline fn move_with(move f: move fn() -> usize, k: usize) -> usize { f() + k }
@noinline fn any_with<F: move fn() -> usize>(move f: F, k: usize) -> usize { f() + k }
@noinline fn never_with(f: once fn() -> usize, k: usize) -> usize { k }
@noinline fn two_with(f: once fn() -> usize, g: once fn() -> usize, k: usize) -> usize { f() + g() + k }
@noinline fn value_with<T: Sized>(move v: T, k: usize) -> usize { v.size() + k }
@noinline fn sized_with(move v: any Sized, k: usize) -> usize { v.size() + k }
fn small_with(f: once fn() -> usize, k: usize) -> usize { f() + k }
@noinline fn own_with(move f: once fn() -> usize, k: usize) -> usize { f() + k }
@noinline fn own_after(k: usize, move f: once fn() -> usize) -> usize { f() + k }
@noinline fn own_never(move f: once fn() -> usize, k: usize) -> usize { k }
struct Beside<F> { f: F, k: usize }
@noinline fn never(f: once fn() -> usize) -> usize { 1 }
@noinline fn once_gives<T>(f: once fn() -> T) -> T { f() }
@noinline fn same<T>(move v: T) -> T { v }
@noinline fn drops<T>(move v: T) {}
"""
TYPES = {"String": "text", "Vec<usize>": "list", "Vec<String>": "texts", "Rec": "rec"}
LOOPS = {
    "for": ("", "for k in 0..3usize { TURN }"),
    "while": ("var j = 0usize", "while j < 3 { let k = j; j += 1; TURN }"),
    "loop": ("var j = 0usize", "loop { let k = j; j += 1; if j > 3 { break }; TURN }"),
    "for over a list": ("let turns = [0usize, 1, 2]", "for k in turns { TURN }"),
    "for over a generator": ("", "for k in numbers(3) { TURN }"),
    "two loops": ("", "for i in 0..2usize { for k in 0..2usize { TURN } }"),
    "a Heap in each loop": ("", "for i in 0..2usize { provide Alloc = OTHER; let o = MAKE(i); n += o.size(); for k in 0..2usize { TURN } }"),
    "a list that is used up": ("let turns: Vec<T> = [MAKE(0), MAKE(1), MAKE(2)]", "var k = 0usize; for given in move turns { k += 1; TURN }"),
    "a list that is popped": ("var turns: Vec<T> = [MAKE(0), MAKE(1), MAKE(2)]", "while turns.pop() is Some(given) { let k = turns.len; TURN }"),
    "in a callback": ("", "(0..3usize).each(|k| { TURN })"),
    "no loop": ("", "{ let k = 1usize; TURN }"),
}
PLACES = {
    "in the turn": "GIVEN; provide Alloc = H2; let c = MAKE(k)",
    "in the turn, after": "GIVEN; let b = MAKE(k + 1); provide Alloc = H2; let c = MAKE(k)",
    "two in the turn": "GIVEN; provide Alloc = H2; let b = MAKE(k + 1); provide Alloc = H3; let c = MAKE(k)",
    "a callback of the first": "GIVEN; provide Alloc = H2; let near = |i: usize| MAKE(i); provide Alloc = H3; let b = near(k + 1); let c = MAKE(k)",
    "none in the turn": "GIVEN; let c = MAKE(k)",
}
CLOSURES = {
    "lent": "let f = || CALC; EXIT; n += f()",
    "lent, not called": "let f = || CALC; EXIT",
    "lent to a function": "let f = || CALC; EXIT; n += asks(f)",
    "lent where it stands": "EXIT; n += asks(|| CALC)",
    "move": "let f = move || CALC; EXIT; n += f()",
    "move, twice": "let f = move || CALC; n += f(); EXIT; n += f()",
    "move, not called": "let f = move || CALC; EXIT",
    "move, handed over": "let f = move || CALC; EXIT; n += runs(move f)",
    "move, handed over with Alloc": "let f = move || CALC; EXIT; n += runs_twice(move f)",
    "move, handed over where it stands": "EXIT; n += runs(move || CALC)",
    "move, lent": "let f = move || CALC; EXIT; n += asks(f)",
    "move, dropped": "let f = move || CALC; EXIT; ends(move f)",
    "move, dropped by a generic": "let f = move || CALC; EXIT; drops(move f)",
    "move, dropped sometimes": "let f = move || CALC; if k % 2 == 0 { ends(move f) }; EXIT",
    "move, through a generic": "let f = same(move || CALC); EXIT; n += f()",
    "boxed": "let f: move fn() -> usize = move || CALC; EXIT; n += f()",
    "boxed, not called": "let f: move fn() -> usize = move || CALC; EXIT",
    "boxed, a new name": "let f: move fn() -> usize = move || CALC; let g = move f; EXIT; n += g()",
    "overwritten": "var f: move fn() -> usize = move || CALC; n += f(); EXIT; f = move || k; n += f()",
    "overwritten, holding": "var f: move fn() -> usize = move || k; n += f(); EXIT; f = move || CALC; n += f()",
    "overwritten sometimes": "var f: move fn() -> usize = move || CALC; if k % 2 == 0 { f = move || k }; EXIT; n += f()",
    "overwritten by its like": "let z = far(k + 2); let y = MAKE(k + 3); var f: move fn() -> usize = move || CALC; EXIT; f = move || z.size() + y.size(); n += f()",
    "replaced": "var f: move fn() -> usize = move || CALC; let was = replace(mut f, move || k); EXIT; n += was() + f()",
    "of an if": "let f: move fn() -> usize = if k % 2 == 0 { move || CALC } else { move || k }; EXIT; n += f()",
    "of a match": "let f: move fn() -> usize = match k { 0 => move || k, _ => move || CALC }; EXIT; n += f()",
    "of a block": "let f = { let g = move || CALC; g }; EXIT; n += f()",
    "in a struct": "let s = Keeps { f: move || CALC }; EXIT; n += (s.f)()",
    "in a struct, not called": "let s = Keeps { f: move || CALC }; EXIT",
    "in a struct beside a text": "let s = Holds { f: move || CALC, name: text(k) }; EXIT; n += (s.f)() + s.name.len",
    "in a struct beside a far text": "let y = far(k + 4); let s = Two { a: Keeps2 { f: move || CALC }, b: move y }; EXIT; n += s.b.size()",
    "in a struct, taken out": "let s = Holds { f: move || CALC, name: text(k) }; EXIT; let f = move s.f; n += f()",
    "in a struct, overwritten": "var s = Holds { f: move || CALC, name: text(k) }; EXIT; s.f = move || k; n += (s.f)()",
    "in a list": "let l: Vec<move fn() -> usize> = [move || CALC, move || k]; EXIT; for f in l { n += f() }",
    "in a list, read": "let l: Vec<move fn() -> usize> = [move || k, move || CALC]; EXIT; n += (l[1])()",
    "in a list, pushed": "var l: Vec<move fn() -> usize> = []; l.push(move || CALC); EXIT; n += l.len",
    "in a list, popped": "var l: Vec<move fn() -> usize> = [move || k, move || CALC]; EXIT; if l.pop() is Some(f) { n += f() }",
    "in a list, cleared": "var l: Vec<move fn() -> usize> = [move || k, move || CALC]; EXIT; l.clear(); n += l.len",
    "in a list, overwritten": "var l: Vec<move fn() -> usize> = [move || k, move || CALC]; EXIT; l[1] = move || 5usize; n += (l[1])()",
    "in a Box": "let l = Box.new(Holds { f: move || CALC, name: text(k) }); EXIT; let h = l.contents(); n += (h.f)()",
    "in a Map": "var m: Map<usize, move fn() -> usize> = Map.new(); m.insert(k, move || CALC); EXIT; m.insert(k, move || 4usize); n += m.len",
    "in an Option": "let o: Option<move fn() -> usize> = Some(move || CALC); EXIT; if o is Some(f) { n += f() }",
    "in an Option, taken": "var o: Option<move fn() -> usize> = Some(move || CALC); EXIT; if o.take() is Some(f) { n += f() }",
    "in an Option, overwritten": "var o: Option<move fn() -> usize> = Some(move || CALC); EXIT; o = None; n += (o is None) as usize",
    "in a pair": "let o = (move || CALC, k); EXIT; n += (o.0)() + o.1",
    "once": "EXIT; n += once_only(|| { let all = HELD; all.size() })",
    "once, a name": "let f = || { let all = HELD; all.size() }; EXIT; n += once_only(f)",
    "once, never run": "EXIT; n += never(|| { let all = HELD; all.size() })",
    "once, gives": "let all = once_gives(|| HELD); EXIT; n += all.size()",
    "once, sometimes": "let f = || { let all = HELD; all.size() }; EXIT; if k % 2 == 0 { n += once_only(f) }",
    "any": "let all: any Sized = HELD; EXIT; n += all.size()",
    "any, overwritten": "var all: any Sized = HELD; EXIT; all = MAKE(k + 5); n += all.size()",
    "any in a list": "let l: Vec<any Sized> = [HELD, MAKE(k + 5)]; EXIT; for x in l { n += x.size() }",
    "any in a closure": "let all: any Sized = HELD; let f = move || all.size(); EXIT; n += f()",
    "a record": "let all = HELD; EXIT; n += all.size()",
    "a record in a closure": "let all = HELD; let f = move || all.size(); EXIT; n += f()",
    "a record, taken apart": "let all = HELD; let x = move all.a; EXIT; n += x.size()",
    "a closure in a closure": "let f = move || { let g = || CALC; g() + 1 }; EXIT; n += f()",
    "a closure held by one": "let f = move || CALC; let g = move || f() + 1; EXIT; n += g()",
    "a closure held by one, boxed": "let f: move fn() -> usize = move || CALC; let g: move fn() -> usize = move || f() + 1; EXIT; n += g()",
    "a closure beside a value": "let y = far(k + 4); let f = move || CALC; let g = move || f() + y.size(); EXIT; n += g()",
    "a task of a scope": "EXIT; var t = 0usize; Io.scope(|mut s| { s.spawn(|| { t += CALC }) }); n += t",
    "a task": "let t = Io.spawn(move || CALC); EXIT; n += Io.wait(move t)",
    "a task, stopped": "let t = Io.spawn(move || { let one = 1usize; one + CALC }); Io.cancel(t); n += 1; Io.wait(move t)",
    "both": "EXIT; let (p, q) = Io.both(|| CALC, || k); n += p + q",
    "in hand, once": "n += once_with(move || CALC, LEAVES)",
    "in hand, once, small": "n += small_with(move || CALC, LEAVES)",
    "in hand, once, after": "n += once_after(LEAVES, move || CALC)",
    "in hand, once, used up": "n += once_with(move || { let all = HELD; all.size() }, LEAVES)",
    "in hand, once, a name": "let f = move || CALC; n += once_with(f, LEAVES)",
    "in hand, once, a name used up": "let f = move || { let all = HELD; all.size() }; n += once_with(f, LEAVES)",
    "in hand, once, a name beside a look": "let y = far(k + 4); let f = || { let all = HELD; all.size() + y.size() }; n += once_with(f, LEAVES)",
    "in hand, once, a name called by another": "let y = far(k + 4); let f = move || { let all = HELD; all.size() }; n += once_with(move || f() + y.size(), LEAVES)",
    "in hand, once, never run": "n += never_with(move || CALC, LEAVES)",
    "in hand, owned once": "n += own_with(move || CALC, LEAVES)",
    "in hand, owned once, after": "n += own_after(LEAVES, move || CALC)",
    "in hand, owned once, used up": "n += own_with(move || { let all = HELD; all.size() }, LEAVES)",
    "in hand, owned once, a name": "let f: once fn() -> usize = move || { let all = HELD; all.size() }; n += own_with(move f, LEAVES)",
    "in hand, owned once, never run": "n += own_never(move || CALC, LEAVES)",
    "in hand, move": "n += move_with(move || CALC, LEAVES)",
    "in hand, move, a name": "let f: move fn() -> usize = move || CALC; n += move_with(move f, LEAVES)",
    "in hand, generic": "n += any_with(move || CALC, LEAVES)",
    "in hand, two": "let z = far(k + 2); let y = MAKE(k + 3); n += two_with(move || CALC, move || z.size() + y.size(), LEAVES)",
    "in hand, two in turn": "let z = far(k + 2); n += once_with(move || CALC, small_with(move || z.size(), LEAVES))",
    "in hand, for a struct": "let s = Beside { f: move || CALC, k: LEAVES }; n += (s.f)() + s.k",
    "in hand, for a list": "var l: Vec<move fn() -> usize> = []; l.push(move || CALC); l.insert(LEAVES * 0, move || k); n += l.len",
    "in hand, for a pair": "let o = (move || CALC, LEAVES); n += (o.0)() + o.1",
    "in hand, for a Map": "var m: Map<usize, move fn() -> usize> = Map.new(); m.insert(LEAVES, move || CALC); n += m.len",
    "in hand, a record": "n += value_with(HELD, LEAVES)",
    "in hand, a value": "n += value_with(move c, LEAVES)",
    "in hand, any": "n += sized_with(HELD, LEAVES)",
    "in hand, in a sum": "n += once_with(move || CALC, 1) + LEAVES",
    "in hand, of an if": "n += move_with({ let g: move fn() -> usize = if k == 0 { move || CALC } else { move || CALC }; g }, LEAVES)",
    "kept outside": "@var keep: move fn() -> usize = move || 0usize@keep = move || CALC; EXIT@; n += keep()",
    "kept in a list outside": "@var keep: Vec<move fn() -> usize> = []@keep.push(move || CALC); EXIT@; for f in keep { n += f() }",
    "kept in a struct outside": "@var keep = Holds { f: move || 0usize, name: text(1) }@keep.f = move || CALC; EXIT@; n += (keep.f)()",
}
EXITS = {"": "", "continue": "if k == 1 { continue }", "break": "if k == 1 { break }", "return": "if k == 1 { return n }", "fail": "n += checked(k)?", "handled": "n += checked(k) else { WAY }"}

LEAVES = {
    "to the end": "k",
    "continue": "if k == 1 { continue } else { k }",
    "break": "if k == 1 { break } else { k }",
    "return": "if k == 1 { return RESULT } else { k }",
    "fail": "checked(k)?",
    "handled": "(checked(k) else { break })",
}


def values(loop, place):
    of = [("a", "outer"), ("c", "here")] + ([("b", "between")] if "let b" in PLACES[place] else [])
    return of


def cases():
    for loop, place, form, way, type_ in itertools.product(LOOPS, PLACES, CLOSURES, EXITS, TYPES):
        if way and not re.search("EXIT|LEAVES", CLOSURES[form]) or way in ("continue", "break", "handled") and loop in ("in a callback", "no loop") or way == "fail" and loop == "in a callback":
            continue
        names = [x[0] for x in values(loop, place)]
        for count in range(1, len(names) + 1):
            for held in itertools.combinations(names, count):
                yield loop, place, form, way or "to the end", type_, "".join(held)


def body(case, heaps):
    loop, place, form, way, type_, held = case
    before, around = LOOPS[loop]
    form = CLOSURES[form].replace("Keeps2 {", "Keeps {")
    outside, after = "", ""
    if form.startswith("@"):
        _, outside, form, after = form.split("@")
    calc = " + ".join(f"{x}.size()" for x in held)
    kind = {1: "One", 2: "Two", 3: "Three"}[len(held)]
    all_ = f"{kind} {{ " + ", ".join(f"{n}: move {x}" for n, x in zip("abc", held)) + " }"
    given = "let a = move given" if "given" in around else "let a = far(k)"
    turn = PLACES[place].replace("GIVEN", given) + "; " + form
    turn = turn.replace("CALC", calc).replace("HELD", all_).replace("LEAVES", LEAVES[way]).replace("EXIT", EXITS.get(way, "").replace("WAY", "continue").replace("return n", "return" if loop == "in a callback" else "return n")).replace("return RESULT", "return" if loop == "in a callback" else "return n")
    whole = f"provide Io = TaskIo {{}}; provide Alloc = H1; let far = |i: usize| MAKE(i); var n = 0usize; {outside}; {before}; {around.replace('TURN', turn)}{after}; n"
    for name, heap in zip(("H1", "H2", "H3", "OTHER"), heaps):
        whole = whole.replace(name, heap)
    whole = re.sub(r"\bT\b", type_, whole.replace("MAKE", TYPES[type_]))
    return re.sub(r"(; ?)+", "; ", whole).replace("{ ; ", "{ ")


def fails(case):
    return " fails Bad" if case[3] == "fail" else ""


def called(name, k, case):
    return f"({name}{k}() else {{ 77 }})" if case[3] == "fail" else f"{name}{k}()"


HEAPS = {
    "marked": [f"Marked {{ heap: Heap {{}}, id: {k} }}" for k in (1, 2, 3, 4)],
    "real": ["Heap {}"] * 4,
}


def ask(*args):
    env = {**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "text", "DREAM_CLOSES": "always", "DREAM_VERIFY": "1"}
    try:
        r = subprocess.run([DREAM, *args], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace", env=env, timeout=300)
    except subprocess.TimeoutExpired:
        return -9, "it does not end"
    return r.returncode, r.stdout


def lines_of(said, what):
    found = {}
    for part in re.split(r"\n(?=\S+?:\d+:\d+: |(?:error|warning)\[)", "\n" + said):
        m = re.search(r"(\d+):\d+: " + what, part) or re.search(what + r"[\s\S]*?-->\s*\S+?:(\d+):\d+", part)
        if m:
            for at in [m[1], *re.findall(r"(\d+):\d+", " ".join(re.findall(r"also at ([^\n]*)", part)))]:
                found.setdefault(int(at), part.strip())
    return found


def look_at(name, chosen, wide):
    head = {k: HEAD.replace("WIDE", str(wide)).replace("MORE\n", "use turns_marked.Marked\n" if k == "marked" else "") for k in HEAPS}
    left, found = list(chosen), []

    def write(kind):
        path = KEEP / f"{name}_{kind}.dream"
        bodies = [f"fn m{k}() -> usize{fails(c)} {{ {body(c, HEAPS[kind])} }}" for k, c in enumerate(left)]
        ones = [f"fn o{k}() -> usize{fails(c)} {{ {re.sub(r'provide Alloc = Heap {}; ', '', body(c, HEAPS['real'])).replace('provide Io = TaskIo {}; ', 'provide Io = TaskIo {}; provide Alloc = Arena {}; ', 1)} }}" for k, c in enumerate(left)]
        tests = [f'test "m{k}" {{ expect {called("m", k, c)} == {called("o", k, c)} }}' for k, c in enumerate(left)]
        path.write_text(head[kind] + "\n".join(bodies + ones + tests) + "\nfn main() {}\n")
        return path

    while left:
        above = head["real"].count("\n") + 1
        code, said = ask("check", "--leaks", "--no-cache", str(write("real")))
        if code == 0:
            break
        wrong = {l - above: m for l, m in lines_of(said, r"error").items()}
        if not wrong or any(not 0 <= k < 2 * len(left) for k in wrong):
            return found + [(left[0], "BROKEN", said[-900:])]
        for k in sorted({k % len(left) for k in wrong}):
            m = wrong.get(k) or wrong[k + len(left)]
            found.append((left[k], "REFUSED" if re.search(r"error(\[|: | )?E05", m) else "BROKEN", m))
        left = [c for k, c in enumerate(left) if k not in wrong and k + len(left) not in wrong]
    if not left:
        return found
    named = {l - above: m for l, m in lines_of(said, r"warning(?:\[| )?W0526").items() if 0 <= l - above < len(left)}
    told = {}
    for kind in KINDS:
        path = write(kind)
        for mode in MODES:
            code, said = ask("test", mode, "--no-cache", *(["--accept-assume"] if kind == "marked" else []), str(path))
            if code not in (0, 1) or not re.search(r"\d+ passed", said):
                if len(left) > 1:
                    half = len(left) // 2
                    return found + look_at(name + "a", left[:half], wide) + look_at(name + "b", left[half:], wide)
                told[0] = ("WRONG", f"{path} {mode} {said[-700:]}")
                continue
            only_leaks = mode == "--interp" and all("never given back" in x or re.match(r"FAILED m\d+$|\d+ passed|$", x) for x in said.split("\n"))
            for part in re.split(r"(?m)^(?=FAILED )", said)[1:]:
                k = int(re.match(r"FAILED m(\d+)", part)[1])
                is_leak = only_leaks or "never given back" in part and not re.search("given back before|panic|expect|block of|no longer", part)
                if is_leak and kind == "marked":
                    continue
                if told.get(k, ("",))[0] != "WRONG":
                    told[k] = (("NAMED" if k in named else "SILENT") if is_leak else "WRONG", f"{path} {mode} {part[:700]}")
    return found + [(c, *told.get(k, ("FALSE", named[k]) if k in named else ("RIGHT", ""))) for k, c in enumerate(left)]


def main():
    KEEP.mkdir(parents=True, exist_ok=True)
    (KEEP / "turns_marked.dream").write_text(MARKED)
    every = list(cases())
    random.Random(7).shuffle(every)
    only = os.environ.get("CASES_WITH") or ""
    every = [c for c in every if only in " | ".join(c)]
    print(len(every), "cases in all", flush=True)
    if os.environ.get("PART"):
        part, parts = map(int, os.environ["PART"].split("/"))
        every = every[part::parts]
        first, count = 0, len(every)
    else:
        first, count = int(sys.argv[1]), int(sys.argv[2])
    chosen = [every[(first + k) % len(every)] for k in range(min(count, len(every)))]
    counts, about = collections.Counter(), collections.defaultdict(collections.Counter)
    shown = collections.Counter()
    parts = [(f"t{first}_{i}", chosen[i:i + AT_ONCE], [0, 9001][i // AT_ONCE % 2]) for i in range(0, len(chosen), AT_ONCE)]
    each = open(os.environ["EACH"], "w") if os.environ.get("EACH") else None
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for found in pool.map(lambda x: look_at(*x), parts):
            for case, kind, why in found:
                counts[kind] += 1
                if each:
                    print(kind, *case, sep="|", file=each)
                for k in case:
                    about[kind][k] += 1
                if kind in ("WRONG", "BROKEN", "SILENT") or os.environ.get("SHOW") == kind:
                    shown[kind, case[2]] += 1
                    if shown[kind, case[2]] <= int(os.environ.get("MOST") or 2):
                        print(kind, case, why, flush=True)
    print(f"{sum(counts.values())} programs:", dict(counts))
    for kind in ("WRONG", "SILENT", "FALSE", "REFUSED", "NAMED"):
        print(kind, about[kind].most_common(30))
    sys.exit(bool(counts["WRONG"] or counts["BROKEN"] or counts["SILENT"]))


if __name__ == "__main__":
    main()
