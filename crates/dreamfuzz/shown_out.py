import collections
import concurrent.futures as cf
import os
import pathlib
import random
import sys
import tempfile
import time

import since
from taken_out import ran

KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or since.ROOT / "target/shown_out")
MODES = ["--debug", "-O", "--small", "--interp"]
HEAD = """fn long(s: str) -> String needs Alloc { var o = String.new(); o.push_str(s); o }
fn same<T>(move t: T) -> T { move t }
fn made<T>(f: fn() -> T) -> T { f() }
fn maybe(s: str) -> String? needs Alloc { if s.len == 9 { None } else { Some(long(s)) } }
fn hard(s: str) -> String needs Alloc fails usize { if s.len == 9 { fail 3 }; long(s) }
fn pair(s: str) -> (String, usize) needs Alloc { (long(s), 1) }
fn list(s: str) -> Vec<String> needs Alloc { [long(s), "z{s}".to_string()] }
struct Box2 { t: String, n: usize }
impl Box2 {
    fn of(s: str) -> Box2 needs Alloc { Box2 { t: long(s), n: 1 } }
    fn text(self) -> String needs Alloc { "m{self.t}".to_string() }
    fn into(move self) -> String { move self.t }
}
@derive(Debug)
enum Way { Is(str), No, Two { t: str, n: usize } }
struct Named { t: str, n: usize }
fn size(n: str) -> usize fails usize { if n.len == 9 { fail 3 }; n.len }
fn some(n: str) -> usize? { if n.len == 9 { None } else { Some(n.len) } }
"""
SOURCES = {
    'ts': '"{n}!".to_string()',
    'own': 'long(n)',
    'method': 'Box2.of(n).text()',
    'into': 'Box2.of(n).into()',
    'field': 'Box2.of(n).t',
    'fieldvar': '{ let b = Box2.of(n); move b.t }',
    'tup': 'pair(n).0',
    'elem': '{ var v = list(n); v.pop() else { String.new() } }',
    'block': '{ let k = long(n); k }',
    'gen': 'same(long(n))',
    'genf': 'made(|| long(n))',
    'opt': '(maybe(n) else { String.new() })',
    'catch': '(hard(n) catch { _ => String.new() })',
    'up': 'n.to_upper()',
    'ifs': '(if n.len > 1 { long(n) } else { "{n}".to_string() })',
    'index': 'list(n)[1]',
    'as': 'long(n).as_str()',
    'trim': 'long(n).trim()',
    'slice': 'long(n)[..1]',
    'max': '(list(n).into_iter().max() else { String.new() })',
    'clone': 'long(n).clone()',
}
FORMS = {
    'tuple': ('("long", 5)', '({made}, 5)', '{x.0}'),
    'nested': ('(("long", 1), 5)', '(({made}, 1), 5)', '{x.0.0}'),
    'array': ('["long", "b"]', '["b", {made}]', '{x[1]}'),
    'some': ('Some("long")', 'Some({made})', '{x:?}'),
    'enum': ('Way.Is("long")', 'Way.Is({made})', '{x:?}'),
    'enum2': ('Way.Two { t: "long", n: 1 }', 'Way.Two { t: {made}, n: 2 }', '{x:?}'),
    'struct': ('Named { t: "long", n: 1 }', 'Named { t: {made}, n: 1 }', '{x.t}'),
    'plain': ('"long"', '{made}', '{x}'),
    'somepair': ('Some(("long", 1))', 'Some(({made}, 1))', '{x:?}'),
    'ok': ('{ if n.len > 50 { return Err(3usize) }; Ok("long") }', '{ if n.len > 50 { return Err(3usize) }; Ok({made}) }', '{x:?}'),
}
WAYS = {
    'if': 'if n.len > 5 {{ {constant} }} else {{ {made} }}',
    'ifb': '{{ if n.len > 5 {{ {constant} }} else {{ {made} }} }}',
    'ret': '{{ if n.len > 5 {{ return {constant} }}; {made} }}',
    'match': 'match n.len {{ 7 => {constant}, _ => {made} }}',
    'matchb': '{{ let k = n.len; match k {{ 7 => {constant}, _ => {made} }} }}',
    'brk': '{{ loop {{ if n.len > 5 {{ break {constant} }}; break {made} }} }}',
    'only': '{{ {made} }}',
    'let': '{{ let r = if n.len > 5 {{ {constant} }} else {{ {made} }}; r }}',
    'last': '{{ if n.len > 5 {{ return {made} }}; {constant} }}',
    'inner': '{{ {{ {{ {made} }} }} }}',
    'q': '{{ let k = some(n) else {{ return {constant} }}; if k > 9 {{ {constant} }} else {{ {made} }} }}',
}
USES = {
    'iter': 'for x in l.iter().map(|n| BODY) { Out.println("SHOW") }',
    'var': 'let f = |n: str| BODY\n    for n in l { let x = f(n); Out.println("SHOW") }',
    'join': 'Out.println(l.iter().map(|n| BODY).map(|x| "SHOW").join(","))',
    'fm': 'for x in l.iter().filter_map(|n| BODY) { Out.println("{x:?}") }',
    'any': 'Out.println("{l.iter().map(|n| BODY).any(|x| "SHOW".len > 4)}")',
    'last': 'if l.iter().map(|n| BODY).last() is Some(x) { Out.println("SHOW") }',
    'keep': 'var k = ""\n    let f = |n: str| BODY\n    let x = f(l[1])\n    let y = f(l[0])\n    Out.println("SHOW")',
    'coll': 'let v = l.iter().map(|n| BODY).collect()\n    for x in v { Out.println("SHOW") }',
}


def program_of(source, form, way, use):
    constant, made, show = FORMS[form]
    body = WAYS[way].format(constant=constant, made=made.replace("{made}", SOURCES[source]))
    return HEAD + "fn main() needs Out {\n    provide Alloc = Heap {}\n    let l = [\"ab\", \"abcdefg\", \"c\"]\n    " + USES[use].replace("BODY", body).replace("SHOW", show) + "\n}\n"


def twin_of(text):
    return text.replace('"long"', '"long".to_string()').replace("t: str", "t: String").replace("Is(str)", "Is(String)")


def main():
    if len(sys.argv) < 2:
        sys.exit("usage: shown_out.py COMPILER [SECONDS] [SEED]")
    new = os.path.abspath(sys.argv[1])
    seconds = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else int(time.time())
    KEEP.mkdir(parents=True, exist_ok=True)
    everything = [(s, f, w, u) for s in SOURCES for f in FORMS for w in WAYS for u in USES]
    random.Random(seed).shuffle(everything)
    with tempfile.TemporaryDirectory(prefix="dream-shown-out-") as home:
        home = pathlib.Path(home)
        ends, counts, wrong = time.time() + seconds, collections.Counter(), []

        def work(at):
            if time.time() > ends:
                return
            path, twin = home / f"p{at}.dream", home / f"t{at}.dream"
            text = program_of(*everything[at])
            path.write_text(text)
            twin.write_text(twin_of(text))
            told = ran(new, MODES[0], path)
            asked = ran(new, MODES[0], twin)
            is_broken = any(b"internal compiler error" in o[2] for o in [told, asked])
            if not is_broken and "refuses" in (told[0], asked[0]):
                counts["refused" if told[0] == "refuses" else "no twin"] += 1
                return
            ways = [told] + [ran(new, mode, path) for mode in MODES[1:]]
            is_right = not is_broken and all(w[:2] == asked[:2] for w in ways)
            counts["right" if is_right else "WRONG"] += 1
            if not is_right:
                wrong.append(at)
                kept = KEEP / f"{seed}_{at}.dream"
                kept.write_text(text)
                print(f"{kept}: {everything[at]}\n" + "\n".join(str(w[:2]) for w in [asked, *ways]), flush=True)

        with cf.ThreadPoolExecutor(since.JOBS) as pool:
            list(pool.map(work, range(len(everything))))
        print(f"seed {seed}, {sum(counts.values())} of {len(everything)}:", dict(counts.most_common()))
        sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
