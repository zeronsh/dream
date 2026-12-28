import collections
import concurrent.futures as cf
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile
import time

import since
os.environ.setdefault('DREAM_VERIFY', '1')

KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or since.ROOT / "target/taken_out")
MODES = ["--debug", "-O", "--small", "--interp"]
HEAD = """trait Say { fn say(self) -> String needs Alloc }
struct Row { name: String, n: usize }
impl Say for Row { fn say(self) -> String needs Alloc { "{self.name}!" } }
struct Deep { b: Row, l: Vec<String>, a: [String; 2], o: Option<String>, x: Box<Row> }
struct Bag { all: Vec<Row>, by: Map<usize, String> }
fn long(s: str) -> String needs Alloc { var o = String.new(); o.push_str(s); o }
fn list(s: str) -> Vec<String> needs Alloc { [long(s), "z{s}".to_string()] }
fn two(s: str) -> [String; 2] needs Alloc { [long(s), "z{s}".to_string()] }
fn row(s: str) -> Row needs Alloc { Row { name: long(s), n: 1 } }
fn rows(s: str) -> Vec<Row> needs Alloc { [row(s), row("z{s}")] }
fn boxed(s: str) -> Box<Row> needs Alloc { Box.new(row(s)) }
fn boxes(s: str) -> Vec<Box<Row>> needs Alloc { [boxed(s), boxed("z{s}")] }
fn anys(s: str) -> Vec<any Say> needs Alloc { [row(s), row("z{s}")] }
fn deep(s: str) -> Deep needs Alloc { Deep { b: row(s), l: list(s), a: two(s), o: Some(long(s)), x: boxed(s) } }
fn lists(s: str) -> Vec<Vec<String>> needs Alloc { [list(s), list("y")] }
fn pairs(s: str) -> Vec<(String, usize)> needs Alloc { [(long(s), 1), ("z{s}".to_string(), 2)] }
fn opts(s: str) -> Vec<Option<String>> needs Alloc { [Some(long(s)), None] }
fn table(s: str) -> Map<usize, String> needs Alloc { var m = Map.new(); m.insert(1, long(s)); m }
fn bag(s: str) -> Bag needs Alloc { Bag { all: rows(s), by: table(s) } }
fn grid(s: str) -> Vec<[String; 2]> needs Alloc { [two(s), two("q")] }
fn may(s: str) -> Vec<String> needs Alloc fails Bad { if s.len > 90 { fail Gone }; list(s) }
fn maybe(s: str) -> Option<Vec<String>> needs Alloc { if s.len > 90 { return None }; Some(list(s)) }
fn runs(s: str) -> Vec<Fun> needs Alloc { let t = long(s); [move || t.clone()] }
type Fun = move fn() -> String
fn mk<T>(move t: T) -> Vec<T> needs Alloc { [move t] }
struct Shelf { all: Vec<String> }
impl Shelf { fn items(self) -> [String] { self.all } }
fn take(move v: Vec<String>) -> Vec<String> { v }
fn take2(s: str) -> Vec<String> needs Alloc { let v = list(s); v }
fn some(s: str) -> [String] needs Alloc { list(s).leak() }
impl Row { fn part(move self) -> String { self.name } }
fn maybe1(s: str) -> Option<String> needs Alloc { Some(long(s)) }
fn pair(s: str) -> (String, usize) needs Alloc { (long(s), 7) }
fn pairs2(s: str) -> [(String, usize); 2] needs Alloc { [pair(s), pair(s)] }
fn rows2(s: str) -> [Row; 2] needs Alloc { [row(s), row(s)] }
fn boxes2(s: str) -> [Box<Row>; 2] needs Alloc { [boxed(s), boxed(s)] }
fn maybes2(s: str) -> [Option<String>; 2] needs Alloc { [maybe1(s), maybe1(s)] }
fn calls<T>(f: fn() -> T) -> T { f() }
fn pick() -> usize { 0 }
fn says(s: str) -> any Say needs Alloc { row(s) }
fn run(s: str) -> Fun needs Alloc { let t = long(s); move || t.clone() }
struct Hold { s: String }
impl Hold { fn all(self) -> Vec<String> needs Alloc { list(self.s) } }
enum Bad { Gone }
fn same<T>(move t: T) -> T { move t }
fn wrap<T>(move t: T) -> Option<T> { Some(move t) }
fn gen3<T>(move t: T) -> T needs Alloc { mk(move t)[0] }
"""
ITEMS = [
    ('list(n)[1]', 'String'),
    ('list(n)[k]', 'String'),
    ('rows(n)[0]', 'Row'),
    ('rows(n)[0].name', 'String'),
    ('row(n).name', 'String'),
    ('two(n)[1]', 'String'),
    ('two(n)[k]', 'String'),
    ('[long(n), long("x")][0]', 'String'),
    ('[long(n), long("x")][k]', 'String'),
    ('deep(n).b.name', 'String'),
    ('deep(n).b', 'Row'),
    ('deep(n).l', 'Vec<String>'),
    ('deep(n).l[1]', 'String'),
    ('deep(n).a[1]', 'String'),
    ('deep(n).a[k]', 'String'),
    ('deep(n).x.name', 'String'),
    ('deep(n).x', 'Box<Row>'),
    ('deep(n).o', 'Option<String>'),
    ('boxed(n).name', 'String'),
    ('boxes(n)[0]', 'Box<Row>'),
    ('boxes(n)[0].name', 'String'),
    ('anys(n)[0]', 'any Say'),
    ('lists(n)[0]', 'Vec<String>'),
    ('lists(n)[0][1]', 'String'),
    ('pairs(n)[0]', '(String, usize)'),
    ('pairs(n)[0].0', 'String'),
    ('(long(n), 1).0', 'String'),
    ('(list(n), 1).0[1]', 'String'),
    ('(two(n), 1).0[1]', 'String'),
    ('opts(n)[0]', 'Option<String>'),
    ('bag(n).all[0].name', 'String'),
    ('bag(n).all[0]', 'Row'),
    ('grid(n)[0][1]', 'String'),
    ('grid(n)[0]', '[String; 2]'),
    ('(list(n).first() else { panic("no") })', 'String'),
    ('(list(n).last() else { panic("no") })', 'String'),
    ('list(n)[0..1][0]', 'String'),
    ('list(n)[..][k]', 'String'),
    ('two(n)[..][k]', 'String'),
    ('two(n)[0..1][0]', 'String'),
    ('{ list(n) }[1]', 'String'),
    ('(list(n))[1]', 'String'),
    ('(if k > 0 { list(n) } else { list("w") })[1]', 'String'),
    ('(match k { 0 => list("w"), _ => list(n) })[1]', 'String'),
    ('(may(n) else { panic("no") })[1]', 'String'),
    ('(maybe(n) else { panic("no") })[1]', 'String'),
    ('(may(n) else { list("w") })[1]', 'String'),
    ('(maybe(n) else { list("w") })[1]', 'String'),
    ('(may(n) catch { _ => list("w") })[1]', 'String'),
    ('same(list(n))[1]', 'String'),
    ('(wrap(list(n)) else { panic("no") })[1]', 'String'),
    ('Hold { s: long(n) }.s', 'String'),
    ('Hold { s: long(n) }.all()[0]', 'String'),
    ('move list(n)[1]', 'String'),
    ('(list(n).iter().next() else { panic("no") })', 'String'),
    ('(list(n)[..].iter().next() else { panic("no") })', 'String'),
    ('(list(n).pop() else { panic("no") })', 'String'),
    ('list(n).remove(0)', 'String'),
    ('list(n).swap_remove(0)', 'String'),
    ('(list(n).into_iter().next() else { panic("no") })', 'String'),
    ('runs(n)[0]', 'Fun'),
    ('[list(n), list(n)][1][0]', 'String'),
    ('[list(n)][0]', 'Vec<String>'),
    ('(list(n), list(n)).1[0]', 'String'),
    ('"{n}abc".to_string()', 'String'),
    ('boxed(n).unbox()', 'Row'),
    ('boxed(n).unbox().name', 'String'),
    ('boxes(n)[0].unbox()', 'Row'),
    ('boxed(n).contents().name', 'String'),
    ('boxed(n).contents_mut().name', 'String'),
    ('(table(n).get(1) else { panic("no") })', 'String'),
    ('(table(n).remove(1) else { panic("no") })', 'String'),
    ('(match list(n) { [a, ..] => a, _ => long("w") })', 'String'),
    ('(match list(n)[..] { [a, ..] => a, _ => long("w") })', 'String'),
    ('(match two(n) { [a, b] => a })', 'String'),
    ('(match two(n)[..] { [a, b] => a, _ => long("w") })', 'String'),
    ('(match rows(n)[0] { Row { name, .. } => name })', 'String'),
    ('(match row(n) { Row { name, .. } => name })', 'String'),
    ('(match opts(n)[0] { Some(q) => q, None => long("w") })', 'String'),
    ('(match Some(long(n)) { Some(q) => q, None => long("w") })', 'String'),
    ('(match lists(n) { [[a, ..], ..] => a, _ => long("w") })', 'String'),
    ('(match deep(n).l { [a, ..] => a, _ => long("w") })', 'String'),
    ('(if opts(n)[0] is Some(q) { q } else { long("w") })', 'String'),
    ('(if list(n) is [a, ..] { a } else { long("w") })', 'String'),
    ('(if list(n)[..] is [a, ..] { a } else { long("w") })', 'String'),
    ('(if rows(n) is [Row { name, .. }, ..] { name } else { long("w") })', 'String'),
    ('(if deep(n).o is Some(q) { q } else { long("w") })', 'String'),
    ('(opts(n)[0] else { long("w") })', 'String'),
    ('{ let Row { name, .. } = rows(n)[0]; name }', 'String'),
    ('{ let Row { name, .. } = row(n); name }', 'String'),
    ('{ let [a, b] = two(n); a }', 'String'),
    ('{ let (a, b) = pairs(n)[0]; a }', 'String'),
    ('{ let (a, b) = pairs(n)[0..1][0]; a }', 'String'),
    ('{ var r = long("w"); for x in list(n) { r = x; break }; r }', 'String'),
    ('{ var r = long("w"); for x in list(n)[..] { r = x; break }; r }', 'String'),
    ('{ var r = long("w"); for x in lists(n)[0] { r = x; break }; r }', 'String'),
    ('Shelf { all: list(n) }.items()[0]', 'String'),
    ('Shelf { all: list(n) }.all[0]', 'String'),
    ('take(list(n))[0]', 'String'),
    ('take2(n)[0]', 'String'),
    ('Row { ..rows(n)[0], n: 1 }', 'Row'),
    ('Row { ..row(n), n: 1 }', 'Row'),
    ('(move rows(n)[0]).name', 'String'),
    ('(rows(n)[0]).name', 'String'),
    ('(rows(n)[0], 1).0.name', 'String'),
    ('[rows(n)[0]][0].name', 'String'),
    ('replace(mut list(n)[0], long("w"))', 'String'),
    ('rows(n)[0].part()', 'String'),
    ('row(n).part()', 'String'),
    ('some(n)[0]', 'String'),
    ('(match list(n) { [move a, ..] => a, _ => long("w") })', 'String'),
    ('(match list(n)[..] { [move a, ..] => a, _ => long("w") })', 'String'),
    ('(match two(n) { [move a, move b] => a })', 'String'),
    ('(match two(n)[..] { [move a, move b] => a, _ => long("w") })', 'String'),
    ('(match rows(n)[0] { Row { move name, .. } => name })', 'String'),
    ('(match list(n)[0] { move q => q })', 'String'),
    ('(match opts(n)[0] { Some(move q) => q, None => long("w") })', 'String'),
    ('(match lists(n) { [[move a, ..], ..] => a, _ => long("w") })', 'String'),
    ('(match lists(n)[0] { [move a, ..] => a, _ => long("w") })', 'String'),
    ('(match deep(n).l { [move a, ..] => a, _ => long("w") })', 'String'),
    ('(match deep(n).a { [move a, move b] => a })', 'String'),
    ('(match lists(n) { [move a, ..] => a, _ => list("w") })', 'Vec<String>'),
    ('(if opts(n)[0] is Some(move q) { q } else { long("w") })', 'String'),
    ('(if list(n)[..] is [move a, ..] { a } else { long("w") })', 'String'),
    ('(match bag(n) { Bag { all: [Row { name, .. }, ..], .. } => name, _ => long("w") })', 'String'),
    ('(match bag(n).all { [Row { name, .. }, ..] => name, _ => long("w") })', 'String'),
    ('(match (move list(n)) { [a, ..] => a, _ => long("w") })', 'String'),
    ('(match (list(n), k) { ([a, ..], 1) => a, _ => long("w") })', 'String'),
    ('(match (list(n)[0], k) { (a, 1) => a, _ => long("w") })', 'String'),
    ('(match (move list(n)[0], k) { (a, 1) => a, _ => long("w") })', 'String'),
    ('(match Some(list(n)) { Some([a, ..]) => a, _ => long("w") })', 'String'),
    ('(match maybe(n) { Some([a, ..]) => a, _ => long("w") })', 'String'),
    ('(match list(n) { [first, ..] if first.len > 1 => first, _ => long("w") })', 'String'),
    ('(match boxed(n) { b => b })', 'Box<Row>'),
    ('(match anys(n) { [a, ..] => a, _ => anys("w").remove(0) })', 'any Say'),
    ('(match runs(n) { [a, ..] => a, _ => runs("w").remove(0) })', 'Fun'),
    ('{ let [a, ..] = list(n) else { panic("no") }; a }', 'String'),
    ('{ var r = long("w"); while maybe(n) is Some([a, ..]) { r = a; break }; r }', 'String'),
    ('(if [maybe1(n), maybe1(n)][1] is Some(t) { t } else { long("w") })', 'String'),
    ('(match [pair(n), pair(n)][1] { (t, _) => t })', 'String'),
    ('(match pairs2(n)[1] { (t, _) => t })', 'String'),
    ('(match pairs2(n)[k] { (t, _) => t })', 'String'),
    ('(match [pair(n), pair(n)][k] { (t, _) => t })', 'String'),
    ('(match rows2(n)[k] { Row { name, .. } => name })', 'String'),
    ('(match [row(n), row(n)][1] { r => r.name })', 'String'),
    ('(match [two(n), two(n)][1] { [a, _] => a })', 'String'),
    ('(match [two(n), two(n)][1][0] { a => a })', 'String'),
    ('(match (two(n), 1).0[0] { a => a })', 'String'),
    ('(match ([pair(n), pair(n)], 1).0[1] { (a, _) => a })', 'String'),
    ('(match [bag(n), bag(n)][1].all { [Row { name, .. }, ..] => name, _ => long("w") })', 'String'),
    ('{ let (a, _) = [pair(n), pair(n)][1]; a }', 'String'),
    ('{ let (a, _) = pairs2(n)[k]; a }', 'String'),
    ('{ let Some(a) = [maybe1(n), maybe1(n)][1] else { panic("no") }; a }', 'String'),
    ('([maybe1(n), maybe1(n)][1] else { long("w") })', 'String'),
    ('(maybes2(n)[k] else { long("w") })', 'String'),
    ('(match [deep(n), deep(n)][1].o { Some(q) => q, None => long("w") })', 'String'),
    ('(match [maybe1(n), None][0] { Some(q) if q.len > 1 => q, _ => long("w") })', 'String'),
    ('(match [pair(n), pair(n)][1].0 { q => q })', 'String'),
    ('(match [long(n), long(n)][1] { q => q })', 'String'),
    ('(match [lists(n), lists(n)][1] { [[a, ..], ..] => a, _ => long("w") })', 'String'),
    ('(match [lists(n), lists(n)][1][0] { [a, ..] => a, _ => long("w") })', 'String'),
    ('[list(n), list(n)][0][0]', 'String'),
    ('calls(|| deep(n)).l[0]', 'String'),
    ('list(n)[0..][0]', 'String'),
    ('list(n)[pick()]', 'String'),
    ('(match [pair(n), pair(n)] { [(a, _), _] => a })', 'String'),
    ('(match [Some(pair(n)), None][0] { Some((a, _)) => a, None => long("w") })', 'String'),
    ('(match boxes2(n)[k] { b => b.name.clone() })', 'String'),
    ('(match [anys(n), anys(n)][1] { [a, ..] => a, _ => anys("w").remove(0) })', 'any Say'),
    ('{ var r = long("w"); while [maybe1(n), None][0] is Some(q) { return q }; r }', 'String'),
    ('gen3(long(n))', 'String'),
]
WAYS = {
    'tail': '{item}',
    'ret': 'return {item}',
    'block': '{{ {item} }}',
    'blet': 'let a = {{ {item} }}\n    a',
    'if': 'if k > 0 {{ {item} }} else {{ {other} }}',
    'iflet': 'let a = if k > 0 {{ {item} }} else {{ {other} }}\n    a',
    'match': 'match k {{ 0 => {other}, _ => {item} }}',
    'mlet': 'let a = match k {{ 0 => {other}, _ => {item} }}\n    a',
    'some': 'let a = Some({item})\n    a else {{ panic("no") }}',
    'tup': 'let a = ({item}, 1)\n    a.0',
    'field': 'let a = One {{ v: {item} }}\n    a.v',
    'arr': 'let a = [{item}]\n    a[0]',
    'vec': 'var a: Vec<{type}> = []\n    a.push({item})\n    a.pop() else {{ panic("no") }}',
    'arg': 'same({item})',
    'clos': 'let g = |n: str| {{ {item} }}\n    g(n)',
    'clos1': 'let g = |n: str| {item}\n    g(n)',
    'closr': 'let g = |n: str| {{ if k > 0 {{ return {item} }}; {other} }}\n    g(n)',
    'map': 'var g: Vec<{type}> = []\n    for q in [n].iter().map(|n| {{ {item} }}) {{ g.push(move q) }}\n    g.pop() else {{ panic("no") }}',
    'var': 'var a = {other}\n    a = {item}\n    a',
    'else': 'let q: Option<{type}> = None\n    q else {{ {item} }}',
    'or': 'let q: Option<{type}> = None\n    let a = q else {{ {item} }}\n    a',
    'letv': 'let a = {item}\n    a',
    'typed': 'let a: {type} = {item}\n    a',
    'blk2': 'let a = {{ let z = 5; {item} }}\n    a',
}
WHOLE = {
    "yielded": """fn i(n: str, k: usize) -> Iter<{type}> needs Alloc {{ yield {item} }}
fn f(n: str, k: usize) -> {type} needs Alloc {{ i(n, k).next() else {{ panic("no") }} }}
""",
    "failing": """fn t(n: str, k: usize) -> {type} needs Alloc fails Bad {{ if k > 5 {{ fail Gone }}; {item} }}
fn f(n: str, k: usize) -> {type} needs Alloc {{ t(n, k) else {{ panic("no") }} }}
""",
    "maybe": """fn t(n: str, k: usize) -> Option<{type}> needs Alloc {{ if k > 5 {{ return None }}; Some({item}) }}
fn f(n: str, k: usize) -> {type} needs Alloc {{ t(n, k) else {{ panic("no") }} }}
""",
}
SHOWN = {
    "String": "{x}",
    "Row": "{x.name} {x.n}",
    "Vec<String>": "{x[0]} {x.len}",
    "Box<Row>": "{x.name} {x.n}",
    "Option<String>": "{x:?}",
    "any Say": "{x.say()}",
    "(String, usize)": "{x.0} {x.1}",
    "[String; 2]": "{x[0]} {x[1]}",
    "Fun": "{x()}",
}
OTHER = {
    "String": 'long("w")',
    "Row": 'row("w")',
    "Vec<String>": 'list("w")',
    "Box<Row>": 'boxed("w")',
    "Option<String>": 'Some(long("w"))',
    "any Say": 'says("w")',
    "(String, usize)": '(long("w"), 3)',
    "[String; 2]": 'two("w")',
    "Fun": 'run("w")',
}


def ran(compiler, mode, path):
    done = subprocess.run([compiler, "run", mode, path.name], cwd=path.parent, capture_output=True, timeout=since.LONGEST)
    if done.returncode and re.search(rb"^\S*: error|^error|internal compiler error", done.stderr, re.M):
        return "refuses", done.returncode, done.stderr
    return done.returncode, done.stdout, done.stderr


def program_of(item, kind, way, memory):
    parts = {"item": item, "type": kind, "other": OTHER[kind]}
    if way in WHOLE:
        body = WHOLE[way].format(**parts)
    else:
        body = f"fn f(n: str, k: usize) -> {kind} needs Alloc {{{{\n    {WAYS[way]}\n}}}}\n".format(**parts)
    show = [re.sub(r"\{x", "{" + name, SHOWN[kind]) for name in ["x", "z"]]
    return f"""{HEAD}struct One {{ v: {kind} }}
{body}fn main() needs Out {{
    provide Alloc = {memory}
    let x = f("abcd", 1)
    let y = long("CDEFG")
    let z = f("cdkl", 1)
    let w = long("PQRST")
    Out.println("{show[0]} {{y}} {show[1]} {{w}}")
}}
"""


def main():
    if len(sys.argv) < 2:
        sys.exit("usage: taken_out.py COMPILER [SECONDS] [SEED] [OLDER_COMPILER]")
    new = os.path.abspath(sys.argv[1])
    seconds = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else int(time.time())
    old = sys.argv[4] if len(sys.argv) > 4 else None
    KEEP.mkdir(parents=True, exist_ok=True)
    everything = [(move + item, kind, way) for item, kind in ITEMS for way in [*WAYS, *WHOLE] for move in ["", "move "] if not move or item[0] not in "({["]
    random.Random(seed).shuffle(everything)
    with tempfile.TemporaryDirectory(prefix="dream-taken-out-") as home:
        home = pathlib.Path(home)
        ends, counts, wrong = time.time() + seconds, collections.Counter(), []

        def work(at):
            if time.time() > ends:
                return
            item, kind, way = everything[at]
            path, twin = home / f"p{at}.dream", home / f"t{at}.dream"
            path.write_text(program_of(item, kind, way, "Heap {}"))
            twin.write_text(program_of(item, kind, way, "Arena.new(4096)"))
            told = ran(new, "--debug", path)
            before = ran(old, "--debug", path) if old else None
            if told[0] == "refuses":
                code = re.search(rb"error[ \[](E\d+)\]?", told[2])
                counts[f"refused {code[1].decode() if code else 'WITHOUT A CODE'}"] += 1
                if code and (not before or before[0] == "refuses"):
                    return
                asked = ran(old, "--debug", twin) if before else told
                if code and before[:2] != asked[:2]:
                    return
                wrong.append((path, "refused, and right in the older compiler" if code else "no message"))
            else:
                ways = [told] + [ran(new, mode, path) for mode in MODES[1:]]
                asked = ran(new, "--debug", twin)
                is_right = asked[0] == 0 and all(w[:2] == asked[:2] for w in ways)
                counts["right" if is_right else "WRONG"] += 1
                if is_right:
                    return
                wrong.append((path, "\n".join(str(w[:2]) for w in [asked, *ways])))
            kept = KEEP / f"{seed}_{at}.dream"
            kept.write_text(path.read_text())
            print(f"{kept}: {item} {way}\n{wrong[-1][1]}", flush=True)

        with cf.ThreadPoolExecutor(since.JOBS) as pool:
            list(pool.map(work, range(len(everything))))
        print(f"seed {seed}, {sum(counts.values())} of {len(everything)}:", dict(counts.most_common()))
        sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
