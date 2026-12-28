import collections
import concurrent.futures
import itertools
import os
import pathlib
import re
import subprocess
import sys
import tempfile
os.environ.setdefault('DREAM_VERIFY', '1')

DREAM = os.environ.get("DREAM") or str(pathlib.Path(__file__).resolve().parents[2] / "target/fastrel/dream")
PRELUDE = """use std.str
struct Nums { n: Vec<u32>, a: [u32; 3] }
struct Both { s: str, n: Vec<u32>, t: String }
struct Looks { v: [u32], w: [String] }
struct Deep { l: Vec<Looks> }
enum E1 { A(str), B([u32]) }
struct Tri { a: [u32; 3] }
struct Hold { t: str }
struct Holds { t: Vec<str>, b: [u8], n: [u32] }
fn b(x: [u32]) -> str from x { str.from_utf8_prefix(x.as_bytes()) }
"""
GIVEN = {
    'Tri': ['b(x.a)', 'x.a[..]'],
    '(u32, [u32; 3])': ['b(x.1)', 'x.1[..]'],
    'mut [u32; 3]': ['b(x)', 'x[..]'],
    'mut Tri': ['b(x.a)', 'x.a[..]'],
    'mut String': ['x', 'x.bytes()'],
    'mut [str]': ['x[0]'],
    '[u32]': ['b(x)', 'x', 'x.as_bytes()', 'x[1..]', 'b(x[1..])'],
    'Vec<u32>': ['b(x)', 'x', 'x.as_bytes()'],
    '[u32; 3]': ['b(x)', 'x[..]'],
    'Nums': ['b(x.n)', 'b(x.a)', 'x.n', 'x.a[..]', 'x.n.as_bytes()'],
    'Both': ['x.s', 'b(x.n)', 'x.t', 'x.t.bytes()', 'x.n'],
    'Looks': ['b(x.v)', 'x.w[0]', 'x.v', 'x.w[0].bytes()'],
    'Deep': ['b(x.l[0].v)', 'x.l[0].w[0]', 'x.l[0].v'],
    '[Looks]': ['b(x[0].v)', 'x[0].w[0]', 'x[0].v'],
    '[Nums]': ['b(x[0].n)', 'x[0].n', 'b(x[0].a)'],
    '[[u32]]': ['b(x[0])', 'x[0]', 'x[0].as_bytes()'],
    '[str]': ['x[0]', 'x[0].bytes()'],
    '[String]': ['x[0]', 'x[0].bytes()'],
    'str': ['x', 'x.bytes()', 'x[..1]'],
    'String': ['x', 'x.bytes()'],
    'Option<str>': ['(x else { "" })'],
    '(u32, [u32])': ['b(x.1)', 'x.1'],
    '[(u32, [u32])]': ['b(x[0].1)', 'x[0].1'],
    'E1': ['(match x { E1.A(t) => t\n E1.B(q) => b(q) })'],
    'mut Vec<u32>': ['b(x)', 'x[..]'],
    'mut Nums': ['b(x.n)', 'x.n[..]'],
    'mut Looks': ['b(x.v)', 'x.v'],
    'mut [u32]': ['b(x)', 'x[..]'],
    '[f64]': ['str.from_utf8_prefix(x.as_bytes())'],
    '[u16]': ['str.from_utf8_prefix(x.as_bytes())'],
    'Map<str, [u32]>': ['b(x.get("a") else { [] })', '(x.get("a") else { [] })'],
}
RESULTS = {
    'str': '%s',
    '[u8]': '%s',
    '[u32]': '%s',
    'Option<str>': 'Some(%s)',
    'Vec<str>': '[%s]',
    'Hold': 'Hold { t: %s }',
    'Holds': 'Holds { t: [%s], b: [], n: [] }',
    'Option<[u32]>': 'Some(%s)',
    'Vec<[u8]>': '[%s]',
    'Iter<str>': 'yield %s',
    'Iter<[u32]>': 'yield %s',
    'Iter<Option<str>>': 'yield Some(%s)',
    'Box<str>': 'Box.new(%s)',
    'Map<str, u32>': '{ var m: Map<str, u32> = Map.new()\n m.insert(%s, 1)\n m }',
    '(u8, [u32])': '(1, %s)',
}
PLACES = {
    'Hold': 'out.t = %s',
    'Vec<str>': 'out.push(%s)',
    'Vec<[u32]>': 'out.push(%s)',
    'Vec<[u8]>': 'out.push(%s)',
    'Option<str>': 'out = Some(%s)',
    '[str]': 'out[0] = %s',
    'Holds': 'out.t.push(%s)',
    'Map<str, u32>': 'out.insert(%s, 1)',
    'str': 'out = %s',
}
ERRORS = [("Hold", "fail Hold { t: %s }"), ("E1", "fail E1.A(%s)"), ("E1", "fail E1.B(%s)")]
OF_SELF = [("str", "%s"), ("Vec<str>", "[%s]"), ("Iter<str>", "yield %s"), ("Iter<[u32]>", "yield %s")]
VIEWS = ("E0502", "E0504", "E0505")


def bodies():
    for given, shown in GIVEN.items():
        for x in shown:
            yield from ((given, "result", t, form % x) for t, form in RESULTS.items())
            yield from ((given, "place", t, form % x) for t, form in PLACES.items())
            yield from ((given, "error", t, form % x) for t, form in ERRORS)
            yield from ((given, "self", t, form % x) for t, form in OF_SELF)


def forms(given, way, t, body, says):
    mode, given = ("mut ", given[4:]) if given.startswith("mut ") else ("", given)
    if way == "self":
        head, takes, body = f"struct S {{ q: {given} }}\n", f"{mode}self", re.sub(r"\bx\b", "self.q", body)
        rest = f"-> {t}{' from self' if says else ''} needs Alloc"
        yield "function", f"{head}impl S {{ fn f({takes}) {rest} {{ {body} }} }}\n"
        yield "trait", f"{head}trait T {{ fn f({takes}) {rest} }}\nimpl T for S {{ fn f({takes}) {rest} {{ {body} }} }}\n"
        return
    takes, says = f"{mode}x: {given}", " from x" if says else ""
    if way == "result":
        rest = f"-> {t}{says} needs Alloc"
    elif way == "place":
        takes, rest = f"{takes}, mut out: {t}{says}", "needs Alloc"
    else:
        rest = f"fails {t}{says} needs Alloc"
    head = "struct S { k: u32 }\n"
    yield "function", f"fn f({takes}) {rest} {{ {body} }}\n"
    yield "trait", f"{head}trait T {{ fn f(self, {takes}) {rest} }}\nimpl T for S {{ fn f(self, {takes}) {rest} {{ {body} }} }}\n"
    yield "service", f"{head}service T {{ fn f({takes}) {rest} }}\nimpl T for S {{ fn f(self, {takes}) {rest} {{ {body} }} }}\n"


def judge(folder, number, case):
    said = {}
    for form, text in forms(*case):
        path = folder / f"{number}_{form}.dream"
        path.write_text(f"{PRELUDE}{text}fn main() {{}}\n")
        ran = subprocess.run([DREAM, "check", str(path)], capture_output=True, text=True)
        path.unlink()
        code = re.search(r"error (E\d+)", ran.stdout + ran.stderr)
        said[form] = code.group(1) if code else None
    return case, said


def is_looser(case, said):
    refused = said["function"] in VIEWS and None in said.values()
    told_by_the_trait = case[1] == "self" and not case[4]
    return refused and not told_by_the_trait


def main():
    if len(sys.argv) > 2:
        sys.exit("usage: contracts.py [JOBS]")
    jobs = int(sys.argv[1]) if len(sys.argv) > 1 else os.cpu_count()
    cases = [(*body, says) for body, says in itertools.product(dict.fromkeys(bodies()), (False, True))]
    with tempfile.TemporaryDirectory() as folder, concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        results = list(pool.map(lambda x: judge(pathlib.Path(folder), *x), enumerate(cases)))
    looser = [x for x in results if is_looser(*x)]
    stricter = [x for x in results if x[1]["function"] is None and any(x[1].values())]
    print(f"{len(results)} bodies: {sum(len(set(x[1].values())) == 1 for x in results)} judged alike, {sum(x[1]['function'] is None for x in results)} accepted, {len(looser)} looser behind a declaration, {len(stricter)} stricter")
    print(", ".join(f"{code or 'fine'} {n}" for code, n in collections.Counter(x[1]["function"] for x in results).most_common()))
    for case, said in (looser + stricter)[:20]:
        print(case, said)
    sys.exit(bool(looser or stricter))


if __name__ == "__main__":
    main()
