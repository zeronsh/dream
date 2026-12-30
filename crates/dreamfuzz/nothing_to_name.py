import collections
import concurrent.futures
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.path.abspath(os.environ.get("DREAM") or ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-nothing-to-name-"))
JOBS = int(os.environ.get("JOBS") or os.cpu_count())
AT_ONCE = int(os.environ.get("AT_ONCE") or 60)
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug").split()
ENV = {k: v for k, v in os.environ.items() if not k.startswith("DREAM_")} | {"NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short", "DREAM_VERIFY": "1"}
ITEMS = [(1, "one"), (3, "three"), (5, "fives"), (4, "four")]

HEAD = """@trusted
use std.alloc.Heap
use std.intrinsics.{align_of, size_of}
use back.drop_all
use std.cells.Cell
use std.mem.dangling
use std.shader.Group

foreign "c" { type Thing }
fn thing(n: usize) -> ptr<Thing> { if n > 0 { dangling() } else { panic("none") } }
struct Message { id: u32, text: String }
fn all_of_them() -> Vec<Message>
    needs Alloc
{ [Message { id: 1, text: "one" }, Message { id: 3, text: "three" }, Message { id: 5, text: "fives" }, Message { id: 4, text: "four" }] }
fn runs(f: fn() -> usize) -> usize { f() }
fn runs_once(f: once fn() -> usize) -> usize { f() }
fn runs_moved(move f: move fn() -> usize) -> usize { f() }
fn past<T>(move x: T) -> usize { 1 }
fn there<T>(move x: T?) -> T { match move x { Some(v) => v, None => panic("none") } }
fn whole(o: Option<Vec<Message>>) -> [Message] { if o is Some(l) { l } else { [] } }
fn made_by_hand() -> ptr<Vec<Message>>
    needs Alloc
{
    let at = Alloc.alloc(size_of<Vec<Message>>(), align_of<Vec<Message>>()).cast<Vec<Message>>()
    at.store(all_of_them())
    at
}
fn over(at: ptr<Vec<Message>>)
    needs Alloc
{
    drop_all(at.load())
    Alloc.free(at.cast<u8>(), size_of<Vec<Message>>(), align_of<Vec<Message>>())
}
"""
BACK = """pub fn drop_all<T>(move all: Vec<T>)
    needs Alloc
{}
"""
HOLDERS = {
    "list": ("all: Vec<Message>", "all: all_of_them()", "self.all", "", ""),
    "ptr": ("all: ptr<Vec<Message>>", "all: held", "self.all.peek()", "let held = made_by_hand()", "over(held)"),
    "box": ("all: Box<Vec<Message>>", "all: Box.new(all_of_them())", "self.all", "", ""),
    "slice": ("all: [Message]", "all: held", "self.all", "let held = all_of_them()", ""),
    "option": ("all: Option<Vec<Message>>", "all: Some(all_of_them())", "whole(self.all)", "", ""),
}
CHAINS = {
    "bare": ("", lambda l: l, "m"),
    "filter": (".filter(|m| m.id >= 3)", lambda l: [m for m in l if m[0] >= 3], "m"),
    "filter twice": (".filter(|m| m.id >= 3).filter(|m| m.text.len < 5)", lambda l: [m for m in l if m[0] >= 3 and len(m[1]) < 5], "m"),
    "skip": (".skip(1)", lambda l: l[1:], "m"),
    "take": (".take(2)", lambda l: l[:2], "m"),
    "take_while": (".take_while(|m| m.id < 5)", lambda l: l[:2], "m"),
    "skip_while": (".skip_while(|m| m.id < 5)", lambda l: l[2:], "m"),
    "step_by": (".step_by(2)", lambda l: l[::2], "m"),
    "inspect": (".inspect(|m| { let _ = m.id })", lambda l: l, "m"),
    "chain": (".chain(LIST.iter())", lambda l: l + l, "m"),
    "chain filter": (".chain(LIST.iter().filter(|m| m.id == 1))", lambda l: l + l[:1], "m"),
    "zip": (".zip(LIST.iter().skip(1)).map(|p| p.1)", lambda l: l[1:], "m"),
    "enumerate": (".enumerate().filter(|p| p.0 > 0).map(|p| p.1)", lambda l: l[1:], "m"),
    "map to text": (".map(|m| m.text.as_str())", lambda l: [m[1] for m in l], "s"),
    "map to a pair": (".map(|m| (m, m.text.as_str())).map(|p| p.1)", lambda l: [m[1] for m in l], "s"),
    "map to number": (".map(|m| m.id as usize)", lambda l: [m[0] for m in l], "n"),
    "filter_map": (".filter_map(|m| if m.id > 1 { Some(m.id as usize) } else { None })", lambda l: [m[0] for m in l if m[0] > 1], "n"),
    "flat_map": (".flat_map(|m| m.text.as_str().bytes().iter()).map(|b| b as usize)", lambda l: [ord(c) for m in l for c in m[1]], "n"),
    "scan": (".scan(0usize, |s, m| { s += m.id as usize; Some(s) })", lambda l: [sum(m[0] for m in l[: i + 1]) for i in range(len(l))], "n"),
}
ENDS = {
    "count": ("CHAIN.count()", len, "mns"),
    "for": ("{ var n = 0usize; for x in CHAIN { n += NUMBER }; n }", None, "mns"),
    "for that leaves": ("{ var n = 0usize; for x in CHAIN { n += NUMBER; if n > 3 { break } }; n }", "leaves", "mns"),
    "for that returns": ("{ for x in CHAIN { if NUMBER > 3 { return NUMBER } }; 0 }", "returns", "mns"),
    "fold": ("CHAIN.fold(0usize, |n, x| n + NUMBER)", None, "mns"),
    "any": ("if CHAIN.any(|x| NUMBER > 4) { 1 } else { 0 }", lambda l: int(any(x > 4 for x in l)), "mns"),
    "find": ("if CHAIN.find(|x| NUMBER > 3) is Some(x) { NUMBER } else { 0 }", "returns", "mns"),
    "last": ("if CHAIN.last() is Some(x) { NUMBER } else { 0 }", lambda l: l[-1] if l else 0, "mns"),
    "nth": ("if CHAIN.nth(1) is Some(x) { NUMBER } else { 0 }", lambda l: l[1] if len(l) > 1 else 0, "mns"),
    "max_by_key": ("if CHAIN.max_by_key(|x| NUMBER) is Some(x) { NUMBER } else { 0 }", lambda l: max(l, default=0), "mns"),
    "named": ("{ var i = CHAIN; if i.next() is Some(x) { NUMBER } else { 0 } }", lambda l: l[0] if l else 0, "mns"),
    "given up": ("{ let _ = CHAIN; 7 }", lambda l: 7, "mns"),
    "peekable": ("{ var i = CHAIN.peekable(); var n = 0usize; if i.peek() is Some(_) { while i.next() is Some(_) { n += 1 } }; n }", len, "mns"),
    "sum": ("CHAIN.sum()", sum, "n"),
}
KINDS = {"m": ("view Message", "x.id as usize", lambda x: x[0]), "n": ("usize", "x", lambda x: x), "s": ("str", "x.len", len)}
INNER = ["here", "handed", "generic", "given"]
OUTER = {
    "plain": "H.late()",
    "trait": "shownI(H)",
    "any": "behindI(H)",
    "own": "H.show()",
    "closure": "runs(|| H.late())",
    "once": "runs_once(|| H.late())",
    "trait in a closure": "runs(|| shownI(H))",
    "service": "{ provide CountedI = CountsI {}; CountedI.count(H) }",
    "list": "[H.late()][0]",
}
TYPES = {
    "numbers": ("struct FarI { a: usize, b: u32 }", "FarI { a: 1, b: 2 }"),
    "views": ("struct FarI { a: str, b: [Message] }", 'FarI { a: "a", b: [] }'),
    "a closure that keeps nothing": ("struct FarI<F> { f: F }", "FarI { f: |x: usize| x + 1 }"),
    "a closure in hand": ("", "|x: usize| x + 1"),
    "a closure that keeps numbers": ("", "|| n + 1"),
    "a handle of C": ("struct FarI { at: ptr<Thing>, next: ptr<Thing>? }", "FarI { at: thing(n), next: None }"),
    "a pair of handles": ("struct FarI { at: ptr<Thing>, n: usize }", "(FarI { at: thing(n), n }, thing(n))"),
    "an iterator": ("", "all.iter()"),
    "a filter": ("", "all.iter().filter(|m| m.id >= 3)"),
    "a map": ("", "all.iter().map(|m| m.id)"),
    "a zip": ("", "all.iter().zip(all.iter())"),
    "characters": ("", '"some text".chars()'),
    "parts of a text": ("", '"some text".split(\' \')'),
    "a range": ("", "0..n"),
    "a range that filters": ("", "(0..n).filter(|k| k % 2 == 0)"),
    "a pair of views": ("", '("a", all.as_slice())'),
    "a group": ("", "Group<16>.of(0, 16)"),
    "lanes": ("", "Group<16>.of(0, 16).each(|k| k.run)"),
    "what a group shares": ("", "Group<16>.of(0, 16).share(|k| k.run)"),
    "what a group deals": ("", "Group<16>.of(0, 16).deal<u32, 32>(|k, spots| spots.put(k.index * 2 + 1, k.index))"),
    "what a group sorts": ("", "Group<16>.of(0, 16).sorted<u32, 2, 16>(32, |k| 31 - k, |x| x % 16)"),
    "a tally": ("", "Group<16>.of(0, 16).tally<4>(|k, tally| tally.add(k.index % 4, 1))"),
    "shared in a struct": ("struct FarI<S> { s: S, n: usize }", "FarI { s: Group<16>.of(0, 16).share(|k| k.run), n }"),
    "a cell of a crew": ("", "Cell.of(1, 2, n)"),
    "maybe a view": ("", "all.first()"),
}
DROPS = {
    "handed on": "past(X)",
    "handed on as a maybe": "past(Some(X))",
    "there": "past(there(Some(X)))",
    "in a pair": "past((X, 1))",
    "a name": "{ let x = X; past(move x) }",
    "ignored": "{ let _ = X; 1 }",
    "a statement": "{ let x = X; let _ = (1, move x); 1 }",
    "by a method": "{ let o = Some(X).map(|x| past(move x)); if o is Some(n) { n } else { 0 } }",
}


def model(chain, end):
    _, of, kind = CHAINS[chain]
    items = of(list(ITEMS))
    numbers = [KINDS[kind][2](x) for x in items]
    f = ENDS[end][1]
    if f is len:
        return len(items)
    if f is None:
        return sum(numbers)
    if f == "leaves":
        n = 0
        for x in numbers:
            n += x
            if n > 3:
                break
        return n
    if f == "returns":
        return next((x for x in numbers if x > 3), 0)
    return f(numbers)


def taken_over(finish):
    return finish.replace("= CHAIN;", "= move all;").replace("CHAIN", "all")


def cases():
    chains, ends, holders, outer = list(CHAINS), list(ENDS), list(HOLDERS), list(OUTER)
    for a, chain in enumerate(chains):
        kind = CHAINS[chain][2]
        for b, end in enumerate(ends):
            if kind not in ENDS[end][2]:
                continue
            inners = INNER if end != "peekable" else ["here", "given"]
            for c, holder in enumerate(holders):
                for d, way in enumerate(outer):
                    for e, inner in enumerate(inners):
                        if os.environ.get("EVERY") or (a + b + c + d) % len(inners) == e:
                            yield ("chain", holder, chain, end, inner, way)
    for kept in TYPES:
        for how in DROPS:
            for way in ("plain", "generic", "trait"):
                yield ("value", kept, how, way)


def text(i, case):
    if case[0] == "value":
        _, kept, how, way = case
        declared, value = TYPES[kept]
        does = DROPS[how].replace("X", value.replace("FarI", f"Far{i}"))
        lines = [declared.replace("FarI", f"Far{i}")] if declared else []
        lines.append(f"struct H{i} {{ all: Vec<Message> }}")
        lines.append(f"fn m{i}(all: Vec<Message>, n: usize) -> usize {{ {does} }}")
        lines.append(f"trait Shown{i} {{ fn show(self) -> usize }}")
        lines.append(f"impl Shown{i} for H{i} {{ fn show(self) -> usize {{ m{i}(self.all, 3) }} }}")
        lines.append(f"fn shown{i}<S: Shown{i}>(s: S) -> usize {{ s.show() }}")
        call = {"plain": f"m{i}(h.all, 3)", "generic": f"shown{i}(h)", "trait": f"h.show()"}[way]
        lines.append(f'test "m{i}" {{ provide Alloc = Heap {{}}; let h = H{i} {{ all: all_of_them() }}; expect {call} == 1 }}')
        return lines, None
    _, holder, chain, end, inner, way = case
    field, made, place, before, after = HOLDERS[holder]
    suffix, _, kind = CHAINS[chain]
    of, number, _ = KINDS[kind]
    whole = f"{place}.iter(){suffix.replace('LIST', place)}"
    finish = ENDS[end][0].replace("NUMBER", number)
    lines = [f"struct H{i} {{ {field} }}"]
    if inner == "here":
        lines.append(f"impl H{i} {{ fn late(self) -> usize {{ {finish.replace('CHAIN', whole)} }} }}")
    elif inner == "handed":
        lines.append(f"fn taken{i}(move all: Iter<{of}>) -> usize {{ {taken_over(ENDS[end][0].replace('NUMBER', number))} }}")
        lines.append(f"impl H{i} {{ fn late(self) -> usize {{ taken{i}({whole}) }} }}")
    elif inner == "generic":
        lines.append(f"fn any{i}<T, I: Iter<T>>(move all: I, of: fn(T) -> usize) -> usize {{ {taken_over(ENDS[end][0].replace('NUMBER', 'of(x)')) if end != 'sum' else 'all.map(|x| of(x)).sum()'} }}")
        lines.append(f"impl H{i} {{ fn late(self) -> usize {{ any{i}({whole}, |x: {of}| {number}) }} }}")
    else:
        lines.append(f"impl H{i} {{ fn some(self) -> Iter<{of}> {{ {whole} }}; fn late(self) -> usize {{ {finish.replace('CHAIN', 'self.some()')} }} }}".replace("; fn late", "\n fn late"))
    lines = [x for l in lines for x in l.split("\n")]
    lines.append(f"trait Shown{i} {{ fn show(self) -> usize }}")
    lines.append(f"impl Shown{i} for H{i} {{ fn show(self) -> usize {{ self.late() }} }}")
    lines.append(f"fn shown{i}<S: Shown{i}>(s: S) -> usize {{ s.show() }}")
    lines.append(f"fn behind{i}(s: any Shown{i}) -> usize {{ s.show() }}")
    if way == "service":
        lines.append(f"service Counted{i} {{ fn count(h: H{i}) -> usize }}")
        lines.append(f"struct Counts{i} {{}}")
        lines.append(f"impl Counted{i} for Counts{i} {{ fn count(self, h: H{i}) -> usize {{ h.late() }} }}")
    call = re.sub(r"\bH\b", "h", OUTER[way]).replace("CountedI", f"Counted{i}").replace("CountsI", f"Counts{i}").replace("shownI", f"shown{i}").replace("behindI", f"behind{i}")
    lines.append(f'test "m{i}" {{')
    lines.append(f"provide Alloc = Heap {{}}; {before}")
    ours = len(lines)
    lines.append(f"let h = H{i} {{ {made} }}")
    lines.append(f"let n = {call}")
    lines.append(f"expect n == {model(chain, end)}; {after}")
    lines.append("}")
    return lines, ours if holder == "ptr" else None


def ask(*args):
    r = subprocess.run([DREAM, *args], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace", env=ENV)
    return r.stdout


def look(first, left):
    path, found = KEEP / f"n{first}" / "a.dream", []
    path.parent.mkdir(parents=True, exist_ok=True)
    (path.parent / "back.dream").write_text(BACK)
    while left:
        lines, whose, by_hand = HEAD.split("\n"), {}, set()
        for i, case in enumerate(left):
            made, ours = text(i, case)
            if ours is not None:
                by_hand |= {len(lines) + ours, len(lines) + ours + 1}
            for l in made:
                lines.append(l)
                whose[len(lines)] = i
        path.write_text("\n".join(lines) + "\nfn main() {}\n")
        said = ask("check", "--leaks", "--accept-assume", "--no-cache", str(path))
        wrong = {}
        for m in re.finditer(r"(?m)^\S+?:(\d+):\d+: error (.*)", said):
            wrong.setdefault(whose.get(int(m[1]), -1), m[2])
        if not wrong:
            break
        if -1 in wrong:
            return found + [("BROKEN", left[0], said[:600])]
        found += [("REFUSED", left[i], why) for i, why in wrong.items()]
        left = [c for i, c in enumerate(left) if i not in wrong]
    if not left:
        return found
    named = {}
    for part in re.split(r"\n(?=\S+?:\d+:\d+: )", "\n" + said):
        if "W0526" not in part:
            continue
        others = [int(n) for m in re.finditer(r"also at (.*)", part) for n in re.findall(r"(\d+):\d+", m[1])]
        for line in [int(n) for n in re.findall(r"^\n?\S+?:(\d+):", part)] + others:
            if line not in by_hand:
                named.setdefault(whose.get(line, -1), part.split("\n")[0] or part.split("\n")[1])
    if -1 in named:
        found.append(("NAMED", left[0], "in the head: " + named[-1]))
    wrong = {}
    for mode in MODES:
        said = ask("test", mode, "--accept-assume", "--no-cache", str(path))
        for part in re.split(r"(?m)^(?=FAILED )", said)[1:]:
            wrong[int(re.match(r"FAILED m(\d+)", part)[1])] = f"{mode} {part[:400]}"
        if not re.search(r"\d+ passed", said):
            return found + [("BROKEN", left[0], f"{mode} {path} {said[:600]}")]
    return found + [("WRONG" if i in wrong else "NAMED" if i in named else "RIGHT", c, wrong.get(i) or named.get(i) or "") for i, c in enumerate(left)]


def main():
    KEEP.mkdir(parents=True, exist_ok=True)
    every = [c for c in cases() if re.search(os.environ.get("CASES_WITH") or "", " | ".join(c))]
    random.Random(1).shuffle(every)
    if os.environ.get("PART"):
        part, parts = map(int, os.environ["PART"].split("/"))
        every = every[part::parts]
    counts, about = collections.Counter(), collections.defaultdict(collections.Counter)
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for found in pool.map(lambda i: look(i, every[i:i + AT_ONCE]), range(0, len(every), AT_ONCE)):
            for kind, case, why in found:
                counts[kind] += 1
                about[kind].update(case)
                if kind in ("WRONG", "BROKEN", "NAMED") or os.environ.get("SHOW") == kind:
                    print(kind, case, why.replace("\n", " / "), flush=True)
    print(f"{sum(counts.values())} programs:", dict(counts))
    for kind in ("NAMED", "REFUSED"):
        print(kind, about[kind].most_common(30))
    sys.exit(bool(counts["WRONG"] or counts["BROKEN"] or counts["NAMED"]))


if __name__ == "__main__":
    main()
