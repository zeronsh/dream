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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-handed-"))
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug --interp --release").split()
JOBS = int(os.environ.get("JOBS") or 6)
AT_ONCE = 40

PRELUDE = """use std.alloc.{Heap, SharedHeap, Arena}
use std.task.{TaskIo, Tasks}
struct Two { a: Vec<usize>, l: Vec<usize> }
struct Bad
@noinline
fn list(n: usize) -> Vec<usize> needs Alloc { [n + 1; n + 3] }
fn two(n: usize) -> Two needs Alloc { Two { a: list(n), l: list(n + 1) } }
@noinline
fn sum(v: [usize]) -> usize { var s = 0usize; for b in v { s +%= b }; s }
@noinline
fn eats(move v: Vec<usize>) -> usize { sum(v) }
@noinline
fn eats_two(move v: Two) -> usize { sum(v.l) + v.a.len }
fn hands(move v: Vec<usize>) -> Vec<usize> { move v }
@noinline
fn runs(f: fn() -> usize) -> usize { f() }
fn here(f: fn() -> usize) -> usize { f() }
@noinline
fn once_over(f: once fn() -> usize) -> usize { f() }
@noinline
fn may(f: once fn() -> usize, k: usize) -> usize { if k % 2 == 0 { f() } else { k } }
@noinline
fn gets<T>(f: fn() -> T) -> T { f() }
fn hard(f: fn() -> Vec<usize>, n: usize) -> Vec<usize>
    fails Bad
{
    if n % 7 == 6 { fail Bad }
    f()
}
trait Sized {
    fn size(self) -> usize
    fn twice(self) -> usize { self.size() * 2 }
}
impl Sized for Vec<usize> { fn size(self) -> usize { sum(self) } }
impl Sized for Two { fn size(self) -> usize { sum(self.a) + sum(self.l) } }
service Maker { fn make(n: usize) -> Vec<usize> }
struct Calls { f: move fn(usize) -> Vec<usize> }
impl Maker for Calls { fn make(self, n: usize) -> Vec<usize> { (self.f)(n) } }
trait Eats {
    fn eat(move self) -> usize needs Alloc
    fn eat_it(move self) -> usize needs Alloc { let me = move self; me.eat() }
}
impl Eats for Vec<usize> { fn eat(move self) -> usize needs Alloc { let l = move self; let m = list(l.len); sum(l) + sum(m) } }
"""
ABOVE = PRELUDE.count("\n") + 1


BODIES = {
    "dies": "let l = V; l.len",
    "is read": "let l = V; sum(l)",
    "a temporary": "sum(V)",
    "used up": "let l = V; eats(move l)",
    "used up on one way": "let l = V; if n % 2 == 0 { eats(move l) } else { sum(l) }",
    "replaced by ours": "var l = V; let a = sum(l); l = list(n + 2); a + sum(l)",
    "replaces ours": "var l = list(n + 2); let a = sum(l); l = V; a + sum(l)",
    "replaced on one way": "var l = V; if n % 2 == 0 { l = list(n) }; sum(l)",
    "one of an if": "let l = if n % 2 == 0 { V } else { list(n) }; sum(l)",
    "an option": "let l = Some(V); if l is Some(m) { sum(m) } else { 0 }",
    "a pair whose part goes": "let p = (V, list(n + 1)); eats(move p.0) + sum(p.1)",
    "a struct of both": "let t = Two { a: V, l: list(n) }; eats_two(move t)",
    "a struct whose part is replaced": "var t = Two { a: V, l: list(n) }; t.a = list(n); sum(t.a) + sum(t.l)",
    "in a list": "let v: Vec<Vec<usize>> = [V, list(n)]; sum(v[0]) + sum(v[1])",
    "pushed and popped": "var v: Vec<Vec<usize>> = []; v.push(V); v.push(list(n)); let l = v.pop() else { return 1 }; sum(l) + v.len",
    "grown": "var l = V; l.push(5); sum(l)",
    "grown much": "var l = V; for k in 0..40usize { l.push(k) }; sum(l)",
    "a loop over it": "var s = 0usize; for x in V { s += x }; s",
    "a loop that uses it up": "var s = 0usize; for x in move V { s += x }; s",
    "handed on": "let l = hands(V); sum(l)",
    "a text beside it": "let l = V; let t = \"{l.len} {n}\"; t.len + sum(l)",
    "a text of it": "let l = V; \"{l.len} {n}\".len",
    "a heap within": "let l = V; let s = { provide Alloc = Heap {}; let m = list(n); sum(m) + sum(l) }; s",
    "deferred": "let l = V; defer { _ = sum(l) }; l.len",
}
WAYS = {
    "a parameter": ("", "move v: Vec<usize>", "move v", "", "G()"),
    "a parameter by name": ("", "move v: Vec<usize>", "move v", "", "NAMED"),
    "a field": ("", "move t: Two", "move t.a", "", "Two { a: G(), l: G() }"),
    "a field beside ours": ("", "move t: Two", "move t.a", "", "Two { a: G(), l: list(n) }"),
    "an option": ("", "move o: Option<Vec<usize>>", "(move o).unwrap()", "", "Some(G())"),
    "a list": ("", "move o: Vec<Vec<usize>>", "{ var q = move o; q.pop().unwrap() }", "", "[G()]"),
    "a changed parameter": ("", "mut o: Vec<usize>", "replace(mut o, list(1))", "", "mut SLOT"),
    "a callback": ("", "f: fn() -> Vec<usize>", "f()", "", "g"),
    "a callback of a callback": ("", "f: fn() -> Vec<usize>", "gets(f)", "", "|| g()"),
    "a once callback": ("", "f: once fn() -> Vec<usize>", "f()", "", "|| g()"),
    "a kept callback": ("", "move f: move fn() -> Vec<usize>", "f()", "", "move || g()"),
    "an open callback": ("<T: Sized>", "f: fn() -> T", "OPENf()", "", "|| g()"),
    "an open parameter": ("<T: Sized>", "move v: T", "OPENmove v", "", "G()"),
    "an open pair": ("<T: Sized>", "move t: (T, usize)", "OPENmove t.0", "", "(G(), 1)"),
    "a trait": ("<T: Eats>", "move v: T", "TRAITmove v", "", "G()"),
    "a service": ("", "", "Maker.make(n)", ", Maker", ""),
    "a method": ("", "move v: Vec<usize>", "move v", "", "METHOD"),
    "an iterator": ("<I: Iterator<Vec<usize>>>", "mut it: I", "it.next().unwrap()", "", "MUTIT"),
}
OPEN = {"dies": "let l = V; l.size()", "is read": "let l = V; l.twice()", "a temporary": "(V).size()", "an option": "let l = Some(V); if l is Some(m) { m.size() } else { 0 }", "in a list": "let v: Vec<T> = [V]; v[0].size()", "a struct of both": "let p = (V, list(n)); p.0.size() + sum(p.1)", "deferred": "let l = V; defer { _ = l.size() }; l.twice()", "a text beside it": "let l = V; let t = \"{n} {n}\"; t.len + l.size()", "handed on": "let l = gets(|| 5usize); let k = V; k.size() + l"}
TRAIT = {"dies": "V.eat()", "is read": "V.eat_it()", "used up": "let l = V; l.eat_it()", "used up on one way": "let l = V; if n % 2 == 0 { l.eat() } else { n }"}
LAYERS = ["let g = || list(n)", "let g = || list(n); provide Alloc = Heap {}", "let g = || list(n); provide Alloc = SharedHeap {}", "let g = || list(n); provide Alloc = Arena {}", "let g = || list(n); provide Alloc = Heap {}; let own = list(n)", "provide Alloc = Heap {}; let g = || list(n); provide Alloc = Arena {}; provide Alloc = Heap {}", "let h = || list(n); provide Alloc = Heap {}; let g = move || h()"]
PLACES = {"here": "CALL", "in a closure": "runs(|| { CALL })", "in place": "here(|| { CALL })", "in a task": "Io.wait(Io.spawn(|| { CALL }))", "in a loop": "var s = 0usize; for k in 0..3usize { s += CALL + k }; s"}


def cases():
    for (way, w), body, layer, (place, around), inline in itertools.product(WAYS.items(), BODIES, LAYERS, PLACES.items(), ("", "@noinline ", "@inline ")):
        generics, params, value, needs, given = w
        text = BODIES[body]
        for mark, table in (("OPEN", OPEN), ("TRAIT", TRAIT)):
            if value.startswith(mark):
                text, value = table.get(body), value[len(mark):]
        if text is None:
            continue
        bare = value if value.endswith(")") and not value.startswith("(") else value
        text = text.replace("(V).", "(" + bare + ").").replace("V.eat", "(" + bare + ").eat")
        text = re.sub(r"\bV\b", lambda _: bare, text).replace("move move", "move")
        name = "rNUM"
        head = f"{inline}fn {name}{generics}({params + ', ' if params else ''}n: usize) -> usize needs Alloc{needs} {{ {text} }}"
        call = f"{name}({given + ', ' if given else ''}n)"
        if given == "NAMED":
            call = f"{{ let z = g(); {name}(move z, n) }}"
        elif given == "mut SLOT":
            call = f"{{ var z = g(); let q = {name}(mut z, n); q + z.len }}"
        elif given == "METHOD":
            head = f"struct S{name} {{ k: usize }} impl S{name} {{ {inline}fn go(self, {params}, n: usize) -> usize needs Alloc {{ {text} }} }}"
            call = f"S{name} {{ k: 1 }}.go(g(), n)"
            call = f"{{ let z = S{name} {{ k: 1 }}; z.go(g(), n) }}"
        elif given == "MUTIT":
            call = f"{{ var z = (0..2usize).map(|_| g()); {name}(mut z, n) }}"
        elif way == "a service":
            call = f"{{ provide Maker = Calls {{ f: move |k| list(k) }}; {name}(n) }}"
            if "g = " in layer:
                call = f"{{ provide Maker = Calls {{ f: move |_| g() }}; {name}(n) }}"
        call = call.replace("G()", "g()")
        yield (way, body, layer, place, inline.strip() or "plain"), f"{layer}; let total = {{ {around.replace('CALL', call)} }}; total" + (" + sum(own)" if "own" in layer else "") + "@@" + head


def of_one_heap(body):
    return re.sub(r"provide Alloc = \w+ \{\}(; )?", "", body)


def dream(mode, *args):
    env = {**os.environ, "DREAM_VERIFY": "1", "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "text", "DREAM_CLOSES": "never" if "--interp" in args else "always"}
    try:
        r = subprocess.run([DREAM, mode, *args], capture_output=True, text=True, errors="replace", env=env, timeout=300)
    except subprocess.TimeoutExpired:
        return -1, "it does not end"
    return r.returncode, r.stdout + r.stderr


def named_in(text, what, count):
    found = set()
    for part in re.split(r"\n\n+", text):
        if re.match(what, part.strip()):
            found |= {int(x) for x in re.findall(r"(?:-->\s*\S+?:|also at |, )(\d+):\d+", part)}
            found |= {int(x) for more in re.findall(r"also at ([^\n]*)", part) for x in re.findall(r"(\d+):\d+", more)}
    return {l - ABOVE for l in found if 0 <= l - ABOVE < count}


def look_at(name, chosen):
    path = KEEP / f"{name}.dream"
    refused = []
    while chosen:
        n = len(chosen)
        text = [f"fn m{i}(n: usize) -> usize needs Alloc, Io {{ {b.split('@@')[0].replace('NUM', str(i))} }}\n" for i, (_, b) in enumerate(chosen)]
        text += [f"fn o{i}(n: usize) -> usize needs Alloc, Io {{ {of_one_heap(b.split('@@')[0].replace('NUM', str(i)))} }}\n" for i, (_, b) in enumerate(chosen)]
        text += [b.split('@@')[1].replace('NUM', str(i)) + '\n' for i, (_, b) in enumerate(chosen)]
        text += [f'test "m{i}" {{ provide Alloc = Heap {{}}; for n in [4usize, 5, 6, 2000, 9001] {{ var kept = list(n); let was = sum(kept); expect m{i}(n) == o{i}(n); let more = list(n); expect sum(more) == was; kept.push(1); expect sum(kept) == was + 1; expect m{i}(n) == o{i}(n) }} }}\n' for i in range(n)]
        path.write_text(PRELUDE + "".join(text) + "fn main() {}\n")
        code, said = dream("check", "--leaks", "--no-cache", str(path))
        if code == 0:
            break
        wrong = named_in(said, r"error", 3 * n)
        if not wrong:
            return [("BROKEN", f"{path} {said[-600:]}")]
        refused += [("REFUSED", chosen[i][0], said) for i in range(n) if i in wrong or i + n in wrong or i + 2 * n in wrong]
        chosen = [c for i, c in enumerate(chosen) if i not in wrong and i + n not in wrong and i + 2 * n not in wrong]
    if not chosen:
        return refused
    named, found = named_in(said, r"warning\[W0526\]", 3 * len(chosen)), []
    bad = {}
    for mode in MODES:
        code, said = dream("test", mode, "--no-cache", str(path))
        failed = {int(m[1]): part for part in re.split(r"(?m)^(?=FAILED )", said) if (m := re.match(r"FAILED m(\d+)", part))}
        if not re.search(r"\d+ passed", said) or code not in (0, 1):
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
    if not any(x[0] == "WRONG" for x in found):
        path.unlink()
    return refused + found


def main():
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    every = list(cases())
    random.Random(int(os.environ.get("SEED") or 1)).shuffle(every)
    only, without = os.environ.get("ONLY") or "", (os.environ.get("WITHOUT") or "").split(",")
    every = [c for i, c in enumerate(every) if i % of == part and only in " | ".join(c[0]) and c[0][0] not in without]
    KEEP.mkdir(parents=True, exist_ok=True)
    count, about, texts = collections.Counter(), collections.defaultdict(collections.Counter), {}
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        work = [pool.submit(look_at, f"{part}_{i}", every[i:i + AT_ONCE]) for i in range(0, len(every), AT_ONCE)]
        for w in work:
            for x in w.result():
                count[x[0]] += 1
                if x[0] in ("WRONG", "BROKEN"):
                    print(*x, flush=True)
                if len(x) == 3 and os.environ.get("ALL"):
                    print("CASE", x[0], *x[1], sep=" | ")
                if len(x) == 3:
                    for k in (0, 1, 2):
                        about[x[0]][x[1][k]] += 1
                    texts.setdefault((x[0], x[1][0]), x)
    print(len(every), "programs:", dict(count))
    for kind in ("SILENT", "REFUSED", "NAMED", "FALSE"):
        print(kind, about[kind].most_common(12))
    if os.environ.get("SHOW"):
        for (kind, _), x in texts.items():
            if kind == os.environ["SHOW"]:
                print(x[1], x[2][-900:] if kind == "REFUSED" else x[2])
    sys.exit(bool(count["WRONG"] or count["BROKEN"]))


main()
