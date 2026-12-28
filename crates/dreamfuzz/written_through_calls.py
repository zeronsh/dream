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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-written-"))
JOBS = int(os.environ.get("JOBS") or os.cpu_count())
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug --release").split()
IN_ONE = 24

PRELUDE = """use std.alloc.Heap

enum Bad { No }
struct One { name: String, other: String }
struct Row { names: Vec<String>, one: One, may: Option<String>, boxed: Box<String>, table: Map<u32, String> }
struct Pair<T> { v: T, w: T }

impl<T> Pair<T> {
    fn edit(mut self) -> mut T { self.v }
    fn me(mut self) -> mut Pair<T> { self }
}
trait Edits {
    type Of
    fn slot(mut self) -> mut Self.Of
}
impl<T> Edits for Pair<T> {
    type Of = T
    fn slot(mut self) -> mut T { self.w }
}
impl One {
    fn edit(mut self) -> mut String { self.name }
    fn me(mut self) -> mut One { self }
    fn tried(mut self, ok: bool) -> mut String fails Bad {
        if !ok { fail Bad.No }
        self.name
    }
    fn may(mut self, ok: bool) -> Option<mut String> { if ok { Some(mut self.name) } else { None } }
}
impl Row {
    fn list(mut self) -> mut Vec<String> { self.names }
    fn inner(mut self) -> mut One { self.one }
    fn option(mut self) -> mut Option<String> { self.may }
    fn at(mut self, i: usize) -> mut String { self.names[i] }
}
fn edit(mut n: One) -> mut String { n.name }
fn pick(mut a: String, mut b: String, c: bool) -> mut String { if c { a } else { b } }
fn last(mut l: [String]) -> Option<mut String> { l.last_mut() }
fn through<T>(mut x: T) -> mut T { x }
fn text(n: u32) -> String needs Alloc { "a text that is long enough for a block {n}" }
fn longer(s: str) -> String needs Alloc { "{s} and more than it was" }
fn tries(n: u32) -> String fails Bad needs Alloc {
    let t = text(n)
    if n > 50 { fail Bad.No }
    t
}
fn spot(ok: bool) -> usize fails Bad {
    if !ok { fail Bad.No }
    1
}
fn one(n: u32) -> One needs Alloc { One { name: text(n), other: text(n + 1) } }
fn row() -> Row needs Alloc {
    var table: Map<u32, String> = Map.new()
    table.insert(1, text(9))
    Row { names: [text(3), text(4)], one: one(5), may: Some(text(7)), boxed: Box.new(text(8)), table: move table }
}
fn shown(r: Row) -> String needs Alloc {
    "{r.names:?} {r.one.name} {r.one.other} {r.may is Some(_)} {r.boxed.contents()} {r.table.len}"
}
"""

ONE = "a.one."
TEXTS = {
    "call": "a.inner().edit()",
    "function": "edit(mut a.one)",
    "chain": "a.inner().me().me().edit()",
    "field": "a.inner().name",
    "field_of_me": "a.one.me().other",
    "index": "a.list()[1]",
    "index_that_fails": "a.list()[spot(OK)?]",
    "index_of_a_field": "a.names[spot(OK)?]",
    "argument": "a.at(1)",
    "argument_that_fails": "a.at(spot(OK)?)",
    "tried": "a.one.tried(OK)?",
    "pick": "pick(mut a.one.name, mut a.one.other, OK)",
    "through": "through(mut a.one.name)",
    "through_twice": "through(mut through(mut a.one.name))",
    "box": "a.boxed.contents_mut()",
    "get_or_insert": "a.table.get_or_insert(1, text(12))",
    "option": "(a.one.may(OK) else { return })",
    "last": "(a.names.last_mut() else { return })",
    "last_of_a_slice": "(last(mut a.names) else { return })",
    "in_a_slice": "through(mut a.names[..][1])",
    "of_a_map": "(a.table.get_mut(1) else { return })",
}
WHOLES = {
    "list": ("a.list()", ["[text(20)]", "[]", "a.list().clone()", "[tries(20)?, tries(OK_N)?]"]),
    "one": ("a.inner()", ["one(20)", "One { name: tries(20)?, other: tries(OK_N)? }", "One { name: longer(a.one.name), other: text(4) }"]),
    "maybe": ("a.option()", ["Some(text(20))", "None", "Some(tries(OK_N)?)", "if a.names.len > 1 { None } else { Some(text(3)) }"]),
}
VALUES = {
    "new": "text(20)",
    "reads": "longer(a.one.name)",
    "reads_the_same": "longer(PLACE_READ)",
    "clone": "a.one.other.clone()",
    "tried": "tries(OK_N)?",
    "branch": "if a.names.len > 1 { text(21) } else { text(22) }",
    "block": "{\n            let t = text(23)\n            longer(t)\n        }",
    "moved": "move given",
    "short": '"".to_string()',
}
AROUND = {
    "plain": "        BODY",
    "loop": "        for i in 0..3 {\n            BODY\n        }",
    "branch": "        if a.names.len > 0 { BODY } else { BODY }",
    "match": "        match a.may {\n            Some(_) => BODY\n            None => {}\n        }",
}


def forms():
    for (p, place), (v, value), (w, around), ok in itertools.product(TEXTS.items(), VALUES.items(), AROUND.items(), (True, False)):
        if not ok and "OK" not in place + value or v == "moved" and w != "plain":
            continue
        if v == "reads_the_same" and ("return" in place or "?" in place or "through" in p or "slice" in p):
            continue
        yield f"{p}_{v}_{w}_{ok}", place, value.replace("PLACE_READ", place), around, ok
    for (p, (place, values)), (w, around), ok in itertools.product(WHOLES.items(), AROUND.items(), (True, False)):
        for i, value in enumerate(values):
            if ok or "OK" in value:
                yield f"{p}_{i}_{w}_{ok}", place, value, around, ok


def slices():
    for (p, place), (v, value) in itertools.product(
        {"through": "through(mut l[0])", "last": "(l.last_mut() else { return })", "at": "(l.at_mut(1) else { return })", "first": "l.first_mut()?"}.items(),
        {"new": "text(9)", "reads": "longer(l[1])", "tried": "tries(60) catch { _ => text(3) }", "short": '"".to_string()'}.items(),
    ):
        name = f"slice_{p}_{v}"
        some = "?" in place
        yield name, f"""fn put_{name}(mut l: [String]) {'-> Option<()> ' if some else ''}needs Alloc {{
    {place} = {value}{chr(10) + '    Some(())' if some else ''}
}}
test "{name}" {{
    provide Alloc = Heap {{}}
    var l: Vec<String> = [text(1), text(2)]
    {'_ = ' if some else ''}put_{name}(mut l)
    {'_ = ' if some else ''}put_{name}(mut l)
    expect l.len == 2
}}
"""


def generic():
    for (p, place), (w, value), (t, a, b) in itertools.product(
        {"edit": "b.edit()", "me": "b.me().edit()", "field": "b.me().v", "slot": "b.slot()", "through": "through(mut b.v)"}.items(),
        {"moved": "move x", "cloned": "x.clone()"}.items(),
        [("text", "text(1)", "text(2)"), ("list", "[text(1), text(2)]", "[text(3), text(4)]"), ("number", "1", "2"), ("one", "one(1)", "one(3)"), ("maybe", "Some(text(1))", "None"), ("box", "Box.new(text(1))", "Box.new(text(2))")],
    ):
        if w == "cloned" and t == "one":
            continue
        name = f"generic_{p}_{w}_{t}"
        clone = ": Clone" if w == "cloned" else ""
        yield name, f"""fn put_{name}<T{clone}>(mut b: Pair<T>, {'' if w == 'cloned' else 'move '}x: T) needs Alloc {{ {place} = {value} }}
test "{name}" {{
    provide Alloc = Heap {{}}
    var b = Pair {{ v: {a}, w: {a} }}
    put_{name}(mut b, {b})
    put_{name}(mut b, {a})
}}
"""


def written(form):
    name, place, value, around, ok = form
    fill = lambda s: s.replace("OK_N", "1" if ok else "60").replace("OK", str(ok).lower())
    of = ": Vec<String>" if name.startswith("list_") else ""
    body = fill(f"{place} = {value}")
    named = fill(f"{{\n            let new{of} = {value}\n            let e = mut {place}\n            e = move new\n        }}")
    given = "    let given = text(30)\n" if value == "move given" else ""
    fails = "fails Bad "
    out = ""
    for which, what in (("a", body), ("b", named)):
        out += f"fn {which}_{name}(mut a: Row) {fails}needs Alloc {{\n{given}{around.replace('BODY', what)}\n}}\n"
    return out + f"""test "{name}" {{
    provide Alloc = Heap {{}}
    var a = row()
    var b = row()
    a_{name}(mut a) catch {{ _ => {{}} }}
    b_{name}(mut b) catch {{ _ => {{}} }}
    expect shown(a) == shown(b)
}}
"""


def run(at, parts, mode):
    path = KEEP / f"{at}.dream"
    path.write_text(PRELUDE + "".join(p for _, p in parts))
    r = subprocess.run([DREAM, "test", str(path), mode], capture_output=True, text=True, timeout=300)
    said = r.stdout + r.stderr
    if m := re.search(r"^(\d+) passed, (\d+) failed", said, re.M):
        return [(n, said.split(f"FAILED {n}\n", 1)[1].split("\nFAILED")[0].strip()) for n, _ in parts if f"FAILED {n}\n" in said], []
    if r.returncode == 0:
        return [], []
    if len(parts) == 1:
        return ([(parts[0][0], said.strip())], []) if "error E" not in said else ([], [(parts[0][0], said.strip())])
    half = len(parts) // 2
    a, b = run(f"{at}a", parts[:half], mode), run(f"{at}b", parts[half:], mode)
    return a[0] + b[0], a[1] + b[1]


def main():
    KEEP.mkdir(parents=True, exist_ok=True)
    parts = [(f[0], written(f)) for f in forms()] + list(slices()) + list(generic())
    parts = [p for p in parts if len(sys.argv) < 2 or re.search(sys.argv[1], p[0])]
    if (r := run("first", [("prelude", "")], MODES[0]))[1]:
        sys.exit(r[1][0][1][:1500])
    lots = [parts[i::max(1, len(parts) // IN_ONE)] for i in range(max(1, len(parts) // IN_ONE))]
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        found = list(pool.map(lambda x: run(f"{x[1][0]}{x[1][1]}", x[0][1], x[1][1]), [((i, lot), (i, mode)) for i, lot in enumerate(lots) for mode in MODES]))
    wrong, refused = [x for f in found for x in f[0]], sorted({x for f in found for x in f[1]})
    for name, said in wrong[:20]:
        print(f"WRONG {name}: {said[:300]}")
    for name, said in refused[:8]:
        print(f"refused {name}: {said[:300]}")
    print(f"{len(parts)} programs in {KEEP}, {len(MODES)} ways each: {len(wrong)} wrong, {len(refused)} refused")
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
