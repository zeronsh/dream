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

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-left-in-hand-"))
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug --interp --release --small").split()
JOBS = int(os.environ.get("JOBS") or 6)
AT_ONCE = 24

PRELUDE = """use std.alloc.{Heap, SharedHeap}
use std.task.{TaskIo, Tasks}
use std.map.Map
struct Bad
trait Sized { fn size(self) -> usize }
trait Runs { fn run(self, x: usize) -> usize }
struct Two { a: String, l: Vec<usize> }
struct Held<F> { f: F, n: usize }
struct Keeps { v: V, n: usize }
struct Ran { f: move fn(usize) -> usize }
impl Runs for Ran { fn run(self, x: usize) -> usize { (self.f)(x) } }
impl Sized for String { fn size(self) -> usize { self.len } }
impl Sized for Vec<usize> { fn size(self) -> usize { self.len } }
impl Sized for Two { fn size(self) -> usize { self.a.len + self.l.len } }
impl Sized for Vec<String> { fn size(self) -> usize { var s = 0usize; for x in self { s += x.len }; s } }
impl Sized for (String, usize) { fn size(self) -> usize { self.0.len + self.1 } }
impl Sized for Option<String> { fn size(self) -> usize { if self is Some(x) { x.len } else { 0 } } }
@noinline
fn text(s: str) -> String needs Alloc { var t = String.new(); t.push_str("a long text that needs a block of its own "); t.push_str(s); t }
@noinline
fn list(n: usize) -> Vec<usize> needs Alloc { [n + 1; n + 3] }
@noinline
fn texts() -> Vec<String> needs Alloc { [text("a"), text("b")] }
fn checked(k: usize) -> usize fails Bad { if k == 2 { fail Bad }; k }
fn maybe(k: usize) -> usize? { if k == 2 { None } else { Some(k) } }
fn once_moved(move f: once fn(usize) -> usize, n: usize) -> usize { f(n) }
fn once_lent(f: once fn(usize) -> usize, n: usize) -> usize { f(n) }
@noinline
fn once_lent_apart(f: once fn(usize) -> usize, n: usize) -> usize { f(n) }
@noinline
fn once_apart(move f: once fn(usize) -> usize, n: usize) -> usize { f(n) }
fn two_lent(f: once fn(usize) -> usize, g: once fn(usize) -> usize, n: usize) -> usize { f(n) + g(n) }
fn once_last(n: usize, move f: once fn(usize) -> usize) -> usize { f(n) }
fn two_moved(move f: once fn(usize) -> usize, move g: once fn(usize) -> usize, n: usize) -> usize { f(n) + g(n) }
@noinline
fn kept(move f: move fn(usize) -> usize, n: usize) -> usize { f(n) + f(n) }
@noinline
fn reads(f: fn(usize) -> usize, n: usize) -> usize { f(n) + f(n) }
fn open<F: move fn(usize) -> usize>(move f: F, n: usize) -> usize { f(n) }
fn runs_held<F: move fn(usize) -> usize>(move h: Held<F>, n: usize) -> usize { (h.f)(n) + h.n }
@noinline
fn runs_any(h: any Runs, n: usize) -> usize { h.run(n) }
@noinline
fn takes<T: Sized>(move s: T) -> usize { s.size() }
fn takes_with<T: Sized>(move s: T, n: usize) -> usize { s.size() + n }
fn takes_keeps(move s: Keeps, n: usize) -> usize { s.v.size() + s.n + n }
fn takes_pair<T: Sized>(move s: (T, usize), n: usize) -> usize { s.0.size() + s.1 + n }
fn takes_list<T: Sized>(move s: Vec<T>, n: usize) -> usize { var a = n; for x in s { a += x.size() }; a }
fn takes_option<T: Sized>(move s: Option<T>, n: usize) -> usize { if s is Some(x) { x.size() + n } else { n } }
fn hands<T>(move s: T) -> T { move s }
@noinline
fn begins(f: fn() -> usize) -> usize { f() }
"""

VALUES = {
    "a text": ("String", 'text("v")'),
    "a long list": ("Vec<usize>", "list(9001)"),
    "a short list": ("Vec<usize>", "list(4)"),
    "a struct": ("Two", 'Two { a: text("a"), l: list(5) }'),
    "a list of texts": ("Vec<String>", 'texts()'),
    "a pair": ("(String, usize)", '(text("a"), 5usize)'),
    "an option": ("Option<String>", 'Some(text("a"))'),
}
HOLDS = {
    "once, moved, used up": "once_moved(move |x| { takes(move v) + x }, NEXT)",
    "once, moved, read": "once_moved(move |x| { v.size() + x }, NEXT)",
    "once, used up": "once_last(NEXT, move |x| { takes(move v) + x })",
    "once, apart, used up": "once_apart(move |x| { takes(move v) + x }, NEXT)",
    "once, lent, used up": "once_lent(|x| { takes(move v) + x }, NEXT)",
    "once, lent apart, used up": "once_lent_apart(|x| { takes(move v) + x }, NEXT)",
    "once, lent, begun": "once_lent(|x| { let a = v.size(); if x == 1 { takes(move v) + a } else { a } }, NEXT)",
    "once, one looked at": "once_lent(|x| { takes(move v) + w.size() + x }, NEXT)",
    "two of one, used up": "two_lent(|x| takes(move v) + x, |y| takes(move w) + y, NEXT)",
    "once, apart, moved": "once_apart(move |x| { v.size() + x }, NEXT)",
    "read, moved": "reads(move |x| v.size() + x, NEXT)",
    "read": "reads(|x| v.size() + x, NEXT)",
    "kept": "kept(move |x| v.size() + x, NEXT)",
    "open, moved": "open(move |x| v.size() + x, NEXT)",
    "with a name": "{ let h = move |x: usize| v.size() + x; once_moved(move h, NEXT) }",
    "with a name, kept": "{ let h: move fn(usize) -> usize = move |x| v.size() + x; kept(move h, NEXT) }",
    "with a name, open": "{ let h = move |x: usize| v.size() + x; open(move h, NEXT) }",
    "in a struct": "runs_held(Held { f: move |x| v.size() + x, n: 1 }, NEXT)",
    "in an object": "runs_any(Ran { f: move |x: usize| v.size() + x }, NEXT)",
    "two of one": "two_moved(move |x| v.size() + x, move |y| w.size() + y, NEXT)",
    "two, the second leaves": "once_moved(move |x| v.size() + x, once_moved(move |y| w.size() + y, NEXT))",
    "both in one": "once_moved(move |x| v.size() + w.size() + x, NEXT)",
    "both in one, used up": "once_lent(|x| takes(move v) + takes(move w) + x, NEXT)",
    "one of three places": "once_moved(move |x| v.size() + takes(move far) + x, NEXT)",
    "a closure that holds one": "{ let h = move |x: usize| v.size() + x; once_moved(move |x| h(x) + w.size(), NEXT) }",
    "in a closure": "begins(|| { let u = MADE; once_moved(move |x| u.size() + x, k) }) + once_moved(move |x| v.size() + x, NEXT)",
    "a struct": "takes_keeps(Keeps { v: move v, n: 1 }, NEXT)",
    "a tuple": "takes_pair((move v, 1usize), NEXT)",
    "a list": "takes_list([move v, move w], NEXT)",
    "an option": "takes_option(Some(move v), NEXT)",
    "an argument": "takes_with(move v, NEXT)",
    "handed on": "takes_with(hands(move v), NEXT)",
    "made in place": "takes_with(MADE, NEXT)",
    "a list being made": "{ let l = [takes(move v), NEXT]; l[0] + l[1] }",
    "a list with a hole": "{ let l: Vec<V> = [move v, if k == 9 { move w } else { _ = NEXT; MADE }]; takes_list(move l, 1) }",
    "a struct being made": "{ let l = Keeps { v: move v, n: NEXT }; l.v.size() + l.n }",
    "a struct with a closure being made": "{ let l = Held { f: move |x: usize| v.size() + x, n: NEXT }; (l.f)(l.n) }",
    "a pair with a closure being made": "{ let l = (move |x: usize| v.size() + x, NEXT); (l.0)(l.1) }",
    "deferred": "{ defer { _ = v.size() }; once_moved(move |x| w.size() + x, NEXT) }",
    "begun": "once_moved(move |x| { let a = v.size(); if x == 1 { takes(move v) + a } else { a } }, NEXT)",
    "after a branch": "once_moved(move |x| { if x == 1 { takes(move v) } else { x } }, NEXT)",
    "a match": "match NEXT { 1 => once_moved(move |x| v.size() + x, 1), q => takes_with(move v, q) }",
    "an arm": "once_moved(move |x| v.size() + x, match k { 9 => 1, _ => NEXT })",
    "in a task": "Io.wait(Io.spawn(move || v.size())) + once_moved(move |x| w.size() + x, NEXT)",
}
NEXTS = {
    "fails": ("checked(k)?", "any"),
    "fail": ("(if k == 2 { fail Bad } else { k })", "any"),
    "returns": ("(if k == 2 { return 7 } else { k })", "any"),
    "returns else": ("{ let z = maybe(k) else { return 5 }; z }", "any"),
    "breaks": ("(if k == 2 { break } else { k })", "loop"),
    "continues": ("(if (k + i) % 3 == 2 { continue } else { k })", "loop"),
    "fails late": ("checked(k + i)?", "loop"),
    "breaks in a match": ("(match k { 2 => break, q => q })", "loop"),
    "holds itself": ("once_moved(move |y| y, checked(k)?)", "any"),
    "stays": ("(k + 1)", "any"),
}
LOOPS = {
    "no loop": "let i = 0usize; TURN",
    "a block": "{ let i = 0usize; TURN }",
    "for": "for i in 0..n { TURN }",
    "while": "var j = 0usize; while j < n { let i = j; j += 1; TURN }",
    "loop": "var j = 0usize; loop { let i = j; j += 1; if j > n { break }; TURN }",
    "over texts": "let names = [text(\"p\"), text(\"q\")]; for (i, name) in names.iter().enumerate() { total += name.len; TURN }",
    "over given texts": "let names = [text(\"p\"), text(\"q\")]; for name in move names { let i = name.len % 3; TURN }",
    "nested": "for j in 0..2usize { for i in 0..n { TURN }; total += j }",
    "nested, a text outside": "for j in 0..2usize { let o = text(\"o\"); for i in 0..n { TURN }; total += j + o.len }",
}
PLACES = {
    "in the turn": ("", "let v = MADE; let w = MADE2; let far = far0(); ", ""),
    "before the loop": ("var v0 = Some(MADE); ", "let v = v0.take() else { break }; let w = MADE2; let far = far0(); ", "loop"),
    "before a loop that runs once": ("let v = MADE; ", "let w = MADE2; let far = far0(); ", "once"),
    "before both": ("let v = MADE; let w = MADE2; let far = far0(); ", "", "once"),
    "a parameter": ("", "let v = move given; let w = MADE2; let far = far0(); ", "once"),
    "one of each": ("let w = MADE2; ", "let v = MADE; let far = far0(); ", "once"),
    "above a Heap in the turn": ("", "let v = MADE; let far = far0(); provide Alloc = Heap {}; let w = MADE2; ", ""),
    "both above a Heap in the turn": ("", "let v = MADE; let w = MADE2; let far = far0(); provide Alloc = Heap {}; let own = MADE; total += own.size(); ", ""),
    "made above a Heap in the turn": ("", "let g = || MADE; let far = far0(); provide Alloc = Heap {}; let v = g(); let w = MADE2; ", ""),
    "above a SharedHeap in the turn": ("", "let v = MADE; let far = far0(); provide Alloc = SharedHeap {}; let w = MADE2; ", ""),
    "outside of a Heap": ("let far0 = || text(\"far\"); provide Alloc = Heap {}; ", "let v = MADE; let w = MADE2; let far = far0(); ", "far"),
}


def cases():
    for (what, (ty, made)), (hold, how), (next_, (leaves, where)), (loop, around), (place, (before, inside, kind)) in itertools.product(VALUES.items(), HOLDS.items(), NEXTS.items(), LOOPS.items(), PLACES.items()):
        is_loop = loop not in ("no loop", "a block")
        if (where == "loop" or kind in ("loop", "once")) and not is_loop:
            continue
        if kind == "once" and next_ in ("continues", "fails late"):
            continue
        if kind == "once" and "nested" in loop:
            continue
        def whole(first):
            text = how
            if first:
                text = "{ let next = NEXT; " + text.replace("NEXT", "next") + " }"
            text = text.replace("NEXT", leaves)
            turn = inside + "total += " + text + ("; break" if kind == "once" else "")
            text = before + around.replace("TURN", turn) + "; total"
            if "far0" in text and kind != "far":
                text = 'let far0 = || text("far"); ' + text if "takes(move far)" in text else text.replace("let far = far0(); ", "")
            elif "takes(move far)" not in text:
                text = text.replace("let far = far0(); ", "").replace('let far0 = || text("far"); ', "")
            if not re.search(r"\bw\b", text.replace("let w = MADE2; ", "")):
                text = text.replace("let w = MADE2; ", "")
            return "var total = 0usize; " + text.replace("MADE2", made).replace("MADE", made).replace("<V>", f"<{ty}>")
        yield (what, hold, next_, loop, place), ty, made, whole(False), whole(True)


def dream(mode, *args):
    env = {**os.environ, "DREAM_VERIFY": "1", "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "text", "DREAM_CLOSES": "never" if "--interp" in args and not os.environ.get("FILLED") else "always"}
    try:
        r = subprocess.run([DREAM, mode, *args], capture_output=True, text=True, errors="replace", env=env, timeout=300)
    except subprocess.TimeoutExpired:
        return -1, "it does not end"
    return r.returncode, r.stdout + r.stderr


def named_in(text, what, above, count):
    found = set()
    for part in re.split(r"\n\n+", text):
        if re.match(what, part.strip()):
            found |= {int(x) for x in re.findall(r"(?:-->\s*\S+?:|also at |, )(\d+):\d+", part)}
            found |= {int(x) for more in re.findall(r"also at ([^\n]*)", part) for x in re.findall(r"(\d+):\d+", more)}
    return {(l - above) % count for l in found if 0 <= l - above < 2 * count}


def look_at(name, chosen):
    path, refused = KEEP / f"{name}.dream", []
    while chosen:
        n = len(chosen)
        prelude = PRELUDE.replace("struct Keeps { v: V", f"struct Keeps {{ v: {chosen[0][1]}")
        text = [f"fn m{i}(move given: {c[1]}, k: usize, n: usize) -> usize needs Alloc, Io fails Bad {{ {c[3]} }}\n" for i, c in enumerate(chosen)]
        text += [f"fn o{i}(move given: {c[1]}, k: usize, n: usize) -> usize needs Alloc, Io fails Bad {{ {c[4]} }}\n" for i, c in enumerate(chosen)]
        text += [f'test "m{i}" {{ provide Alloc = Heap {{}}; let was = text("was"); for k in 0..4usize {{ for n in 1..4usize {{ let r = m{i}({c[2]}, k, n) else {{ 99 }}; let (a, b, c) = (text("a"), list(9001), text("c")); let q = o{i}({c[2]}, k, n) else {{ 99 }}; expect r == q; expect a == text("a"); expect c == text("c"); expect b.len == 9004; expect b[7] == 9002; expect b[9003] == 9002; expect was == text("was") }} }} }}\n' for i, c in enumerate(chosen)]
        path.write_text(prelude + "".join(text) + "fn main() {}\n")
        above = prelude.count("\n") + 1
        code, said = dream("check", "--leaks", "--no-cache", str(path))
        if code == 0:
            break
        wrong = named_in(said, r"error", above, n)
        if not wrong:
            return [("BROKEN", f"{path} {said[-600:]}")]
        refused += [("REFUSED", chosen[i][0], said) for i in wrong]
        chosen = [c for i, c in enumerate(chosen) if i not in wrong]
    if not chosen:
        return refused
    named, bad = named_in(said, r"warning\[W0526\]", above, len(chosen)), {}
    for mode in MODES:
        code, said = dream("test", mode, "--no-cache", str(path))
        failed = {int(m[1]): part for part in re.split(r"(?m)^(?=FAILED )", said) if (m := re.match(r"FAILED m(\d+)", part))}
        if not re.search(r"\d+ passed", said) or code not in (0, 1) or "signal" in said:
            if len(chosen) > 1:
                half = len(chosen) // 2
                return refused + look_at(name + "a", chosen[:half]) + look_at(name + "b", chosen[half:])
            bad[0] = ("WRONG", chosen[0][0], f"{mode} {path} {said[-500:]}")
            continue
        for i, part in failed.items():
            is_leak = "never given back" in said and "given back before" not in said and all("never given back" in l or not l.strip() or re.match(r"\d+ passed", l) for l in part.split("\n")[1:])
            kind = ("NAMED" if i in named else "SILENT") if is_leak else "WRONG"
            if bad.get(i, ("",))[0] != "WRONG":
                bad[i] = (kind, chosen[i][0], f"{mode} {path} {part[:300]}")
    found = [bad.get(i) or ("RIGHT" if i not in named else "FALSE", c[0], "") for i, c in enumerate(chosen)]
    if not any(x[0] == "WRONG" for x in found) and not os.environ.get("KEEP_ALL"):
        path.unlink()
    return refused + found


def main():
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    every = list(cases())
    random.Random(int(os.environ.get("SEED") or 1)).shuffle(every)
    only, without = os.environ.get("CASES_WITH") or "", (os.environ.get("CASES_WITHOUT") or "").split(",")
    every = [c for i, c in enumerate(every) if i % of == part and only in " | ".join(c[0]) and c[0][1] not in without]
    every.sort(key=lambda c: list(VALUES).index(c[0][0]))
    KEEP.mkdir(parents=True, exist_ok=True)
    count, about, texts, groups = collections.Counter(), collections.defaultdict(collections.Counter), {}, []
    for _, group in itertools.groupby(every, key=lambda c: c[1]):
        group = list(group)
        groups += [group[i:i + AT_ONCE] for i in range(0, len(group), AT_ONCE)]
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for w in [pool.submit(look_at, f"{part}_{i}", g) for i, g in enumerate(groups)]:
            for x in w.result():
                count[x[0]] += 1
                if x[0] in ("WRONG", "BROKEN", "SILENT"):
                    print(*x, flush=True)
                if len(x) == 3 and os.environ.get("ALL"):
                    print("CASE", x[0], *x[1], sep=" | ")
                if len(x) == 3:
                    for k in range(5):
                        about[x[0]][x[1][k]] += 1
                    texts.setdefault((x[0], x[1][1]), x)
    print(len(every), "programs:", dict(count))
    for kind in ("WRONG", "SILENT", "REFUSED", "NAMED", "FALSE"):
        print(kind, about[kind].most_common(14))
    if os.environ.get("SHOW"):
        for (kind, _), x in texts.items():
            if kind == os.environ["SHOW"]:
                print(x[1], x[2][-900:] if kind == "REFUSED" else x[2])
    sys.exit(bool(count["WRONG"] or count["BROKEN"] or count["SILENT"]))


main()
