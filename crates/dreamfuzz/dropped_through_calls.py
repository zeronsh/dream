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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-dropped-"))
JOBS = int(os.environ.get("JOBS") or os.cpu_count())
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug --interp").split()
PART, PARTS = map(int, os.environ.get("PART", "0/1").split("/"))
SHOW = int(os.environ.get("SHOW") or 3)
HIDDEN = os.environ.get("HIDE", "RIGHT,FALSE,ENDS ALSO WITH A NAME").split(",")
IN_ONE = 30

ELEMENTS = {
    "text": ("String", 'text(n)', 'x.contains("2")', 'x.clone()'),
    "list": ("Vec<String>", '[text(n), text(n + 1)]', 'x.len > 0 && x[0].contains("2")', '"{x:?}"'),
    "struct": ("One", 'One { name: text(n), other: text(n + 1) }', 'x.name.contains("2")', '"{x.name} {x.other}"'),
    "maybe": ("Option<String>", 'if n % 2 == 0 { None } else { Some(text(n)) }', 'x is None', '"{x:?}"'),
    "box": ("Box<String>", 'Box.new(text(n))', 'x.contents().contains("2")', 'x.contents().clone()'),
}
FIELDS = {
    "list": ("Vec<E>", "[el(1), el(2), el(3)]"),
    "deque": ("Deque<E>", "deque()"),
    "room": ("Room<E, 4>", "room()"),
    "slab": ("Slab<E>", "slab()"),
    "map": ("Map<String, E>", "map()"),
    "tree": ("BTree<String, E>", "tree()"),
    "set": ("Set<String>", "set()"),
    "sorted": ("SortedSet<String>", "sorted()"),
    "heap": ("MinHeap<String>", "heap()"),
    "maybe": ("Option<E>", "Some(el(1))"),
    "one": ("E", "el(1)"),
    "text": ("String", "text(1)"),
}
METHODS = {
    "list": ["X.clear()", "X.truncate(1)", "X.truncate(N)", "X.drain_front(1)", "X.retain(|x| is_two(x))", "X.dedup_by_key(|_| 1u32)", "X.dedup()", "_ = X.pop()", "_ = X.remove(0)", "_ = X.swap_remove(0)", "_ = X.drain(0, 2)", "_ = X.split_off(1)", "X.insert(1, el(8))", "X = []", "X[1] = el(9)", "for x in X.drain(0, 2) { seen(x) }", "if X.pop() is Some(x) { seen(x) }", "X.push(el(4))", "X.extend_iter([el(4)].into_iter())", "let 0usize = X.len else { X.clear()\n return }\n seen(X.len)", "let 0usize = X.len else { _ = X.pop()\n return }\n seen(X.len)"],
    "deque": ["X.clear()", "_ = X.pop_front()", "_ = X.pop_back()", "X.push_front(el(4))", "X = Deque.new()", "_ = X.change(0, |mut e| { e = el(5) })"],
    "room": ["X.clear()", "X.truncate(1)", "X.truncate(N)", "_ = X.pop()", "X = room()"],
    "slab": ["X.clear()", "_ = X.remove(0)", "_ = X.insert(el(4))", "_ = X.change(0, |mut e| { e = el(5) })"],
    "map": ["X.clear()", "_ = X.remove(KEY)", "_ = X.insert(KEY, el(5))", "_ = X.insert(text(77), el(5))", "X.retain(|_, v| is_two(v))", "_ = X.get_or_insert(KEY, el(6))", "X.update(KEY, el(6), |mut v| { v = el(7) })", "_ = X.change(KEY, |mut v| { v = el(7) })", "X.each_mut(|_, mut v| { v = el(7) })", "X = Map.new()", "if X.get_mut(KEY) is Some(mut v) { v = el(3) }"],
    "tree": ["X.clear()", "_ = X.remove(KEY)", "_ = X.insert(KEY, el(5))", "_ = X.insert(text(77), el(5))", "_ = X.pop_first()", "_ = X.pop_last()", "X.update(KEY, el(6), |mut v| { v = el(7) })", "_ = X.change(KEY, |mut v| { v = el(7) })", "X = BTree.new()"],
    "set": ["X.clear()", "_ = X.remove(KEY)", "_ = X.insert(KEY)", "_ = X.insert(text(77))", 'X.retain(|k| k.contains("2"))', "X = Set.new()"],
    "sorted": ["X.clear()", "_ = X.remove(KEY)", "_ = X.insert(KEY)", "_ = X.pop_first()", "_ = X.pop_last()", "X = SortedSet.new()"],
    "heap": ["X.clear()", "_ = X.pop()", "X.push(text(4))", "_ = X.replace_first(text(4))", "X = MinHeap.new()"],
    "maybe": ["_ = X.take()", "_ = X.insert(el(4))", "X = None", "X = Some(el(5))"],
    "one": ["X = el(4)", "_ = replace(mut X, el(5))", "wipe(mut X)"],
    "text": ["X.clear()", "X.truncate(2)", 'X.push_str("and more of it")', "X = text(4)", "_ = X.pop()"],
}
WAYS = {
    "field": "a.row.F",
    "call": "a.row.F_mut()",
    "call_twice": "a.row_mut().F_mut()",
    "field_of_a_call": "a.row_mut().F",
    "chain": "a.row_mut().me().me().F_mut()",
    "function": "F_of(mut a.row)",
    "function_of_a_call": "F_of(mut a.row_mut())",
    "through": "through(mut a.row.F)",
    "through_a_call": "through(mut a.row.F_mut())",
    "index": "a.rows[0].F",
    "index_and_call": "a.rows[0].F_mut()",
    "index_of_a_call": "a.rows_mut()[0].F",
    "index_of_a_call_and_call": "a.rows_mut()[N].F_mut()",
    "first": "(a.rows.first_mut() else { return }).F",
    "last_and_call": "(a.rows.last_mut() else { return }).F_mut()",
    "tried": "a.tried(true)?.F",
    "tried_and_call": "a.tried(true)?.F_mut()",
    "box": "a.boxed.F",
    "box_and_call": "a.boxed.F_mut()",
    "contents": "a.boxed.contents_mut().F",
    "lent": "a.kept.F",
    "lent_and_call": "a.kept.F_mut()",
    "held": "a.kept.held_mut().F",
    "pick": "pick(mut a.row, mut a.kept.held_mut(), a.rows.len > 0).F",
    "trait": "a.slot().F",
}
AROUND = {
    "plain": "    BODY",
    "twice": "    for _ in 0..2 { BODY_AGAIN }",
    "branch": "    if a.rows.len > 0 { BODY } else { BODY }",
    "closure": "    once(|| { BODY })",
    "given": "    with(mut a, |mut a| { BODY })",
    "below": "    { provide Alloc = Arena {}\n BODY }",
    "deferred": "    defer { BODY }\n    seen(a.rows.len)",
}


def prelude(kind):
    e, el, two, shown = ELEMENTS[kind]
    fields = "".join(f"    {f}: {t.replace('E', e, 1) if f not in ('map', 'tree') else t.replace(', E>', f', {e}>')}\n" for f, (t, _) in FIELDS.items())
    of = lambda t: re.sub(r"\bE\b", e, t)
    fields = "".join(f"    {f}: {of(t)}\n" for f, (t, _) in FIELDS.items())
    lends = "".join(f"    fn {f}_mut(mut self) -> mut {of(t)} {{ self.{f} }}\n" for f, (t, _) in FIELDS.items())
    functions = "".join(f"fn {f}_of(mut r: Row) -> mut {of(t)} {{ r.{f} }}\n" for f, (t, _) in FIELDS.items())
    made = ", ".join(f"{f}: {v}" for f, (_, v) in FIELDS.items())
    return f"""use std.alloc.{{Arena, Heap}}
use std.btree.{{BTree, SortedSet}}
use std.collections.{{Deque, MinHeap, Slab}}
use std.mem.replace
use std.room.Room

enum Bad {{ No }}
struct One {{ name: String, other: String }}
struct Row {{
{fields}}}
@lends(held, held_mut)
struct Keeps<T> {{ v: T }}
impl<T> Keeps<T> {{
    fn held(self) -> view T {{ self.v }}
    fn held_mut(mut self) -> mut T {{ self.v }}
}}
struct Outer {{ row: Row, rows: Vec<Row>, boxed: Box<Row>, kept: Keeps<Row> }}
trait Slots {{
    type Of
    fn slot(mut self) -> mut Self.Of
}}
impl Slots for Outer {{
    type Of = Row
    fn slot(mut self) -> mut Row {{ self.row }}
}}
impl Row {{
    fn me(mut self) -> mut Row {{ self }}
{lends}}}
impl Outer {{
    fn row_mut(mut self) -> mut Row {{ self.row }}
    fn rows_mut(mut self) -> mut Vec<Row> {{ self.rows }}
    fn tried(mut self, ok: bool) -> mut Row fails Bad {{
        if !ok {{ fail Bad.No }}
        self.row
    }}
}}
{functions}fn through<T>(mut x: T) -> mut T {{ x }}
fn pick(mut a: Row, mut b: Row, c: bool) -> mut Row {{ if c {{ a }} else {{ b }} }}
@noinline
fn once(f: fn()) {{ f() }}
@noinline
fn with(mut a: Outer, f: fn(mut Outer)) {{ f(mut a) }}
fn seen<T>(x: T) {{}}
fn wipe(mut x: {e}) needs Alloc {{ x = el(3) }}
fn text(n: usize) -> String needs Alloc {{ "a text that is long enough for a block {{n}}" }}
fn el(n: usize) -> {e} needs Alloc {{ {el} }}
fn is_two(x: {e}) -> bool {{ {two} }}
fn told(x: {e}) -> String needs Alloc {{ {shown} }}
fn deque() -> Deque<{e}> needs Alloc {{
    var d: Deque<{e}> = Deque.new()
    for i in 1..4 {{ d.push_back(el(i)) }}
    d
}}
fn room() -> Room<{e}, 4> needs Alloc {{
    var r: Room<{e}, 4> = Room.new()
    r.push(el(1))
    r.push(el(2))
    r.push(el(3))
    r
}}
fn slab() -> Slab<{e}> needs Alloc {{
    var s: Slab<{e}> = Slab.new()
    for i in 1..4 {{ _ = s.insert(el(i)) }}
    s
}}
fn map() -> Map<String, {e}> needs Alloc {{
    var m: Map<String, {e}> = Map.new()
    for i in 1..4 {{ _ = m.insert(text(i), el(i)) }}
    m
}}
fn tree() -> BTree<String, {e}> needs Alloc {{
    var m: BTree<String, {e}> = BTree.new()
    for i in 1..4 {{ _ = m.insert(text(i), el(i)) }}
    m
}}
fn set() -> Set<String> needs Alloc {{
    var m: Set<String> = Set.new()
    for i in 1..4 {{ _ = m.insert(text(i)) }}
    m
}}
fn sorted() -> SortedSet<String> needs Alloc {{
    var m: SortedSet<String> = SortedSet.new()
    for i in 1..4 {{ _ = m.insert(text(i)) }}
    m
}}
fn heap() -> MinHeap<String> needs Alloc {{
    var m: MinHeap<String> = MinHeap.new()
    for i in 1..4 {{ m.push(text(i)) }}
    m
}}
fn row() -> Row needs Alloc {{ Row {{ {made} }} }}
fn outer() -> Outer needs Alloc {{ Outer {{ row: row(), rows: [row()], boxed: Box.new(row()), kept: Keeps {{ v: row() }} }} }}
fn add(mut out: String, r: Row) needs Alloc {{
    for x in r.list {{ out.push_str(told(x)) }}
    for x in r.deque.iter() {{ out.push_str(told(x)) }}
    for x in r.room.as_slice() {{ out.push_str(told(x)) }}
    for (_, x) in r.map.iter() {{ out.push_str(told(x)) }}
    for (_, x) in r.tree.iter() {{ out.push_str(told(x)) }}
    if r.maybe is Some(x) {{ out.push_str(told(x)) }}
    out.push_str(told(r.one))
    out.push_str(r.text)
    out.push_str("{{r.set.len}} {{r.sorted.len}} {{r.heap.items.len}} {{r.slab.len}}")
}}
fn shown(a: Outer) -> String needs Alloc {{
    var out = String.new()
    add(mut out, a.row)
    add(mut out, a.rows[0])
    add(mut out, a.boxed.contents())
    add(mut out, a.kept.held())
    out
}}
"""


def forms():
    for (field, methods), (w, way), (r, around) in itertools.product(METHODS.items(), WAYS.items(), AROUND.items()):
        for i, method in enumerate(methods):
            if ("return" in way + method or "?" in way) and r in ("closure", "given", "deferred"):
                continue
            yield f"{field}_{i}_{w}_{r}", field, method, way, around


def written(form):
    name, field, method, way, around = form
    place = way.replace("F", field)
    fill = lambda s: s.replace("KEY", "text(2)").replace("(N)", "(a.rows.len)").replace("[N]", "[a.rows.len - 1]")
    direct = fill(method.replace("X", place))
    named = fill(f"let e = mut {place}\n " + re.sub(r"\bX\b", "e", method))
    named = named.replace("e = ", "e = ", 1)
    if "a.rows.len" in method.replace("(N)", "(a.rows.len)"):
        named = f"let n = a.rows.len\n " + named.replace("(a.rows.len)", "(n)")
    out = ""
    for which, body in (("a", direct), ("b", named)):
        text = around.replace("BODY_AGAIN", "{ " + body + " }").replace("BODY", "{ " + body + " }")
        out += f"fn {which}_{name}(mut a: Outer) fails Bad needs Alloc {{\n{text}\n}}\n"
    return out + f"""test "{name}" {{
    provide Alloc = Heap {{}}
    var a = outer()
    a_{name}(mut a) catch {{ _ => {{}} }}
    let got = shown(a)
    var b = outer()
    b_{name}(mut b) catch {{ _ => {{}} }}
    expect got == shown(b)
}}
test "named {name}" {{
    provide Alloc = Heap {{}}
    var b = outer()
    b_{name}(mut b) catch {{ _ => {{}} }}
}}
"""


def run(at, kind, forms, mode):
    path = KEEP / f"{at}.dream"
    path.write_text(prelude(kind) + "".join(map(written, forms)))
    r = subprocess.run([DREAM, "test", "--no-cache", mode, str(path)], capture_output=True, text=True, timeout=600)
    said = r.stdout + r.stderr
    if not re.search(r"^\d+ passed, \d+ failed", said, re.M):
        if len(forms) == 1:
            return [(kind, forms[0][0], "REFUSED" if "error" in said else "BROKEN", next((l for l in said.splitlines() if "error" in l), said[:300]))]
        half = len(forms) // 2
        return run(f"{at}a", kind, forms[:half], mode) + run(f"{at}b", kind, forms[half:], mode)
    failed = {m[1]: m[2] for m in re.finditer(r"^FAILED ([^\n]+)\n(.*?)(?=^FAILED |\Z|^\d+ passed)", said, re.M | re.S)}
    for n in [n for n, w in failed.items() if not w.strip()]:
        alone = subprocess.run([DREAM, "test", "--no-cache", mode, str(path), n], capture_output=True, text=True, timeout=600)
        failed[n] = "\n".join(l for l in (alone.stdout + alone.stderr).splitlines() if not re.match(r"FAILED |\d+ passed", l))
    checked = subprocess.run([DREAM, "check", "--leaks", "--no-cache", str(path)], capture_output=True, text=True, timeout=600, env=os.environ | {"DREAM_DIAGNOSTICS": "short"})
    lines, at_line, here = path.read_text().splitlines(), {}, ""
    for i, l in enumerate(lines, 1):
        if m := re.match(r"fn ([ab]_\w+)\(mut a: Outer\)", l):
            here = m[1]
        elif re.match(r'(test|fn) ', l):
            here = ""
        at_line[i] = here
    told = set()
    for m in re.finditer(r"\.dream:(\d+):\d+: warning W0526[^\n]*(?:\n  also at ([^\n]*))?", checked.stdout + checked.stderr):
        told |= {at_line.get(int(n), "") for n in [m[1], *re.findall(r"(\d+):\d+", m[2] or "")]}
    out = []
    for f in forms:
        name = f[0]
        why, why_named = failed.get(name), failed.get(f"named {name}")
        named = f"a_{name}" in told
        leaks = lambda w: w is not None and "never given back" in w and "expect" not in w and "twice" not in w
        if why is None:
            out.append((kind, name, "FALSE" if named else "RIGHT", ""))
        elif "requires" in why and why_named and "requires" in why_named:
            out.append((kind, name, "ENDS ALSO WITH A NAME", ""))
            continue
        elif not leaks(why):
            out.append((kind, name, "WRONG", why))
        else:
            out.append((kind, name, ("NAMED" if named else "SILENT") + (" also with a name" if why_named is not None else ""), why))
        if why_named is not None and not leaks(why_named):
            out.append((kind, "named " + name, "WRONG", why_named))
    return out


def main():
    KEEP.mkdir(parents=True, exist_ok=True)
    only = sys.argv[1] if len(sys.argv) > 1 else ""
    all_of = [(kind, f) for kind in ELEMENTS for f in forms() if re.search(only, f"{kind}:{f[0]}")]
    all_of = [x for i, x in enumerate(all_of) if (i * 7919) % 100003 % PARTS == PART]
    jobs = []
    for kind in ELEMENTS:
        of = [f for k, f in all_of if k == kind]
        jobs += [(f"{kind}{i}", kind, of[i:i + IN_ONE]) for i in range(0, len(of), IN_ONE)]
    for kind in ELEMENTS:
        path = KEEP / f"prelude_{kind}.dream"
        path.write_text(prelude(kind) + 'test "made" { provide Alloc = Heap {}\n _ = shown(outer()) }\n')
        r = subprocess.run([DREAM, "test", "--no-cache", str(path)], capture_output=True, text=True)
        if r.returncode:
            sys.exit(r.stdout + r.stderr[:3000])
    count, shown = collections.Counter(), collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for mode, found in pool.map(lambda j: (j[1], run(f"{j[0][0]}{j[1]}", j[0][1], j[0][2], j[1])), [(j, m) for j in jobs for m in MODES]):
            for kind, name, what, why in found:
                count[what] += 1
                group = (what, re.sub(r"_(?=[a-z_]*$)", " ", name, count=1).split(" ")[0] if what != "REFUSED" else name.split("_")[0] + why[-60:])
                shown[group] += 1
                if what not in HIDDEN and shown[group] <= SHOW:
                    print(f"{what} {mode} {kind} {name}: {why.strip()[:260]}", flush=True)
    print(f"{sum(count.values())} programs: {dict(count)}")
    sys.exit(any(k in ("WRONG", "BROKEN") or k.startswith("SILENT") for k in count))


if __name__ == "__main__":
    main()
