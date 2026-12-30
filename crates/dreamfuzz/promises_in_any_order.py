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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-promises-in-any-order-"))
JOBS = int(os.environ.get("JOBS") or 6)
PROGRAMS = int(os.environ.get("PROGRAMS") or 150)

NAN = float("nan")
ORDERS = {
    "a float": ("f32", "self.x == o.x", "if self.x < o.x { Less } else if self.x > o.x { Greater } else { Equal }", lambda x, y: x == y, lambda x, y: -1 if x < y else 1 if x > y else 0),
    "nearly": ("i32", "self.x <= o.x && o.x <= self.x + 1", "if self.x + 1 < o.x { Less } else if self.x > o.x + 1 { Greater } else { Equal }", lambda x, y: x <= y <= x + 1, lambda x, y: -1 if x + 1 < y else 1 if x > y + 1 else 0),
    "one way": ("i32", "self.x <= o.x", "if self.x <= o.x { Less } else { Greater }", lambda x, y: x <= y, lambda x, y: -1 if x <= y else 1),
    "by the sum": ("i32", "(self.x +% o.x) & 1 == 1", "if (self.x +% o.x) & 1 == 1 { Less } else { Greater }", lambda x, y: (x + y) % 2 == 1, lambda x, y: -1 if (x + y) % 2 == 1 else 1),
    "a number": ("i32", "self.x == o.x", "if self.x < o.x { Less } else if self.x > o.x { Greater } else { Equal }", lambda x, y: x == y, lambda x, y: (x > y) - (x < y)),
}
VALUES = {"f32": ["f32.NAN", "0.0", "-0.0", "1.0", "2.0", "f32.INFINITY"], "i32": ["0", "1", "2", "3", "4", "-1"]}
TRIED = {"f32": [NAN, 0.0, -0.0, 1.0, 2.0, 3.0, float("inf")], "i32": range(-3, 7)}
CLAIMS = {
    "a == b implies b == a": lambda e, c, x, y, z: not e(x, y) or e(y, x),
    "a == b && b == c implies a == c": lambda e, c, x, y, z: not (e(x, y) and e(y, z)) or e(x, z),
    "a == b implies a == a": lambda e, c, x, y, z: not e(x, y) or e(x, x),
    "a == b && a == c implies b == c": lambda e, c, x, y, z: not (e(x, y) and e(x, z)) or e(y, z),
    "a < b && b < c implies a < c": lambda e, c, x, y, z: not (c(x, y) < 0 and c(y, z) < 0) or c(x, z) < 0,
    "a < b implies !(b < a)": lambda e, c, x, y, z: not c(x, y) < 0 or not c(y, x) < 0,
    "a < b || b < a || a == b": lambda e, c, x, y, z: c(x, y) < 0 or c(y, x) < 0 or e(x, y),
    "a <= b || b <= a": lambda e, c, x, y, z: c(x, y) <= 0 or c(y, x) <= 0,
    "a <= b && b <= c implies a <= c": lambda e, c, x, y, z: not (c(x, y) <= 0 and c(y, z) <= 0) or c(x, z) <= 0,
    "a < b && b == c implies a < c": lambda e, c, x, y, z: not (c(x, y) < 0 and e(y, z)) or c(x, z) < 0,
    "!(a < a)": lambda e, c, x, y, z: not c(x, x) < 0,
}
NUMBER = "xs.len == 3 implies n <= 3"
WITHOUT_LAWS = ["(a == b) == (a == b)", "(a != b) == !(a == b)", NUMBER, NUMBER]
WAYS = ["alone", "calls", "calls twice", "a ghost", "a lemma", "a loop", "an invariant of a loop", "itself", "each other", "a method", "a default", "a trait", "a struct", "an open struct", "a closure", "assumed", "written out", "an iterator", "another type"]
AROUND = {
    "itself": "{}",
    "a pair": "({}, 1u8)",
    "an option": "Some({})",
    "a struct": "Wrap {{ t: {} }}",
    "an array": "[{}]",
}


def holds(order, claim):
    ty, _, _, equal, compared = ORDERS[order]
    return claim in WITHOUT_LAWS or all(CLAIMS[claim](equal, compared, *three) for three in itertools.product(TRIED[ty], repeat=3))


def program(seed):
    r = random.Random(seed)
    order, claim, way = r.choice(list(ORDERS)), r.choice(list(CLAIMS) + WITHOUT_LAWS * 2), r.choice(WAYS)
    bound = "Ord" if "<" in claim and claim != NUMBER else r.choice(["Eq", "Eq", "Ord", "Eq + Hash"])
    around = AROUND["itself"] if way in ("a default", "a struct") else r.choice([AROUND["itself"], *AROUND.values()])
    inline = "" if r.random() < 0.4 else "@noinline\n"
    ty, equal, compared = ORDERS[order][:3]
    now, of_values = claim, claim if claim != NUMBER else "a == a || !(a == a)"
    after = claim.replace("n <= 3", "result <= 3")
    params, given = "a: T, b: T, c: T, xs: [T]", "a, b, c, xs"
    head = f"{inline}fn sure<T: {bound}>({params}) -> usize\n    ensures {after}\n"
    text = f"""use std.alloc.Heap
use std.hash.{{Hash, Hasher}}
struct Row {{ x: {ty} }}
impl Eq for Row {{ fn eq(self, o: Row) -> bool {{ {equal} }} }}
impl Ord for Row {{ fn cmp(self, o: Row) -> Ordering {{ {compared} }} }}
impl Hash for Row {{ fn hash(self, mut h: Hasher) {{ 1u64.hash(mut h) }} }}
struct Wrap<T> {{ t: T }}
impl<T: Eq> Eq for Wrap<T> {{ fn eq(self, o: Wrap<T>) -> bool {{ self.t == o.t }} }}
impl<T: Ord> Ord for Wrap<T> {{ fn cmp(self, o: Wrap<T>) -> Ordering {{ self.t.cmp(o.t) }} }}
impl<T: Hash> Hash for Wrap<T> {{ fn hash(self, mut h: Hasher) {{ self.t.hash(mut h) }} }}
fn need(b: bool)
    requires b
{{}}
"""
    body = "if a == b { 1 } else { 2 }"
    call = f"let k = sure({given})"
    use = f"need({claim.replace('n <= 3', 'k <= 3')})"
    low = f"{inline}fn low<T: {bound}>({params}) -> usize\n    ensures {after}\n{{ if a == c {{ 1 }} else {{ 2 }} }}\n"
    if way == "calls":
        text += low
        body = f"let k = low({given})\nif k > 3 {{ 3 }} else {{ k }}"
    if way == "calls twice":
        text += low + f"fn mid<T: {bound}>({params}) -> usize\n    ensures {after}\n{{ low({given}) }}\n"
        body = f"mid({given})"
    if way == "a loop":
        body = "var n = 0usize\nfor x in xs { if n < 3 && x == a { n += 1 } }\nn"
    if way == "an invariant of a loop":
        body = f"var n = 0usize\nfor i in 0..xs.len\n    invariant n <= 3\n    invariant {now}\n{{ if n < 3 && xs[i] == a {{ n += 1 }} }}\nn"
    if way == "a closure":
        body = "let f = |p: T, q: T| p == q\nif f(a, b) { 1 } else { 2 }"
    if way == "an iterator":
        body = "var n = 0usize\nfor (i, x) in xs.iter().enumerate() { if i < 3 && x == b { n = i } }\nn"
    if way == "assumed":
        body = f"assume {of_values}\nif a == b {{ 1 }} else {{ 2 }}"
    if way == "itself":
        body = "if xs.len == 0 { return 1 }\nif xs[0] == a { return 2 }\nlet k = sure(a, b, c, xs[1..])\nif k > 3 { 3 } else { k }"
    if way == "each other":
        text += f"{inline}fn other<T: {bound}>({params}) -> usize\n    ensures {after}\n{{ let k = if xs.len == 0 {{ 1 }} else {{ sure(a, b, c, xs[1..]) }}\nif k > 3 {{ 3 }} else {{ k }} }}\n"
        body = "if xs.len == 0 { return 1 }\nif xs[0] == a { return 2 }\nlet k = other(a, b, c, xs[1..])\nif k > 3 { 3 } else { k }"
    if way == "a ghost":
        text += f"ghost fn told<T: {bound}>({params}) -> bool {{ {of_values} }}\n"
        head = head.replace(after, "told(a, b, c, xs)")
        use = f"assert told(a, b, c, xs)\nneed({of_values})"
    if way == "a lemma":
        text += f"ghost fn lemma<T: {bound}>({params})\n    ensures {of_values}\n{{}}\n"
        call, use = "", f"need(({of_values}) || true)\nshown(a, b, c, xs)"
        text += f"ghost fn shown(a: ROW, b: ROW, c: ROW, xs: [ROW])\n    ensures {of_values}\n{{ assert {of_values} by lemma(a, b, c, xs) }}\n"
        call, use = "", "assert shown_by(a, b, c, xs)"
        text += f"ghost fn shown_by(a: ROW, b: ROW, c: ROW, xs: [ROW]) -> bool {{ true }}\n"
    if way == "a method":
        head = f"struct Held<T> {{ n: T }}\nimpl<T: {bound}> Held<T> {{\n{inline}fn sure(self, {params}) -> usize\n    ensures {after}\n"
        call = f"let k = Held {{ n: a }}.sure({given})"
    if way == "a default":
        own = lambda t: re.sub(r"\ba\b", "self", t)
        head = f"trait Sure: {bound} {{\n{inline}fn sure(self, b: Self, c: Self, xs: [Self]) -> usize\n    ensures {own(after)}\n"
        body, call = own(body), "let k = a.sure(b, c, xs)"
    if way == "a trait":
        head = f"trait Sure<T> {{ fn sure(self, {params}) -> usize }}\nstruct Held<T> {{ n: T }}\nimpl<T: {bound}> Sure<T> for Held<T> {{\n{inline}fn sure(self, {params}) -> usize\n    ensures {after}\n"
        call = f"let k = Held {{ n: a }}.sure({given})"
    if way == "written out":
        head = f"{inline}fn sure<T: {bound}>({params}, mut out: usize)\n    ensures {claim.replace('n <= 3', 'out <= 3')}\n"
        body = f"out = {{ {body} }}"
        call = f"var k = 0usize\nsure({given}, mut k)"
    text += head + "{\n" + body + "\n}\n" + ("}\n" if way in ("a method", "a default", "a trait") else "")
    if way == "a default":
        text += "impl Sure for Row {}\n"
    if way == "another type":
        text += f"{inline}fn over<T: {bound}>({params}) -> usize\n    ensures {after}\n{{ let k = sure((1usize, 1u8), (1usize, 2u8), (1usize, 3u8), [])\nif k > 3 {{ 3 }} else if a == b {{ 1 }} else {{ 2 }} }}\n"
        call = f"let k = over({given})"
    if way == "a struct":
        text += f"struct Kept {{ a: Row, b: Row, c: Row, xs: Vec<Row>, n: usize\n    invariant {now} }}\n"
        made = "Kept { a: Row { x: p.x }, b: Row { x: q.x }, c: Row { x: s.x }, xs: [Row { x: p.x }, Row { x: q.x }, Row { x: s.x }], n: k }"
        use = f"provide Alloc = Heap {{}}\nlet kept = {made}\nneed(kept.n <= 100)" if claim == NUMBER else f"provide Alloc = Heap {{}}\nlet kept = {made}\nif kept.n > 100 {{ return 0 }}"
        use = use.replace("\nneed(kept.n <= 100)", "\nif kept.n > 100 { return 0 }")
    if way == "an open struct":
        inside = "n <= 3" if claim == NUMBER else claim
        three = "if xs.len != 3 { return None }\n" if claim == NUMBER else ""
        text += f"struct Kept<T: {bound}> {{ a: T, b: T, c: T, n: usize\n    invariant {inside} }}\n"
        text += f"@noinline\nfn kept<T: {bound}>(move a: T, move b: T, move c: T, xs: [T]) -> Kept<T>? {{\n{three}let n = sure({given})\nSome(Kept {{ a: move a, b: move b, c: move c, n }}) }}\n"
        call = "let Some(k) = kept(move a, move b, move c, xs) else { return 0 }"
        use = f"need({re.sub(r'\b([abcn])\b', r'k.\1', inside)})"
    each = [around.format(f"Row {{ x: {v}.x }}") for v in "pqs"]
    lets = f"let xs = [{', '.join(each)}]\n" + "\n".join(f"let {n} = {e}" for n, e in zip("abc", each))
    of_row = {"itself": "Row", "a pair": "(Row, u8)", "an option": "Option<Row>", "a struct": "Wrap<Row>", "an array": "[Row; 1]"}
    text = text.replace("ROW", next(of_row[k] for k, v in AROUND.items() if v == around))
    asked = "true" if way == "an open struct" else claim.replace(NUMBER, "true")
    text += f"@noinline\nfn far(p: Row, q: Row, s: Row) -> usize {{\n{lets}\n{call}\n{use}\nif {asked} {{ 1 }} else {{ 0 }}\n}}\n"
    some = VALUES[ty][:4]
    text += "fn main() needs Out {\n" + "".join(f"Out.println(\"{{far(Row {{ x: {x} }}, Row {{ x: {y} }}, Row {{ x: {z} }})}}\")\n" for x, y, z in itertools.product(some, repeat=3)) + "}\n"
    must_be_known = (order == "a number" or claim in WITHOUT_LAWS) and way not in ("an open struct", "assumed")
    return text, holds(order, claim), must_be_known, (order, claim, way, bound)


def look_at(seed):
    text, is_true, must_be_known, about = program(seed)
    path = KEEP / f"promise_{seed}.dream"
    path.write_text(text, encoding="utf-8")
    env = {**os.environ, "DREAM_VERIFY": "1", "DREAM_DIAGNOSTICS": "short", "NO_COLOR": "1"}
    flags = (["--check-proofs"] if seed % 4 == 0 else []) + (["--accept-assume"] if about[2] == "assumed" else [])
    kind = "ACCEPTED"
    for mode in ("--debug", "-O"):
        try:
            ran = subprocess.run([DREAM, "run", "--no-cache", mode, *flags, str(path)], capture_output=True, encoding="utf-8", errors="replace", timeout=100, env=env)
            code, out, said = ran.returncode, ran.stdout.split(), ran.stderr
        except subprocess.TimeoutExpired:
            code, out, said = -1, [], "no answer after 100 s"
        found = re.findall(r"error (E\d+)", said)
        if code == 0:
            kind = "ACCEPTED" if is_true and out == ["1"] * 64 else "FALSE ACCEPTED"
        elif code == 1 and found and set(found) <= {"E0700", "E0706", "E0710"}:
            kind = "TRUE REFUSED" if must_be_known else "REFUSED" if is_true or about[2] == "an open struct" or "is not known here" in said else "NOT SAID"
        else:
            kind = "BROKEN"
        if kind != "ACCEPTED":
            break
    if kind in ("ACCEPTED", "REFUSED"):
        path.unlink()
    return kind, seed, is_true, about, said[-500:]


def main():
    part = int((os.environ.get("PART") or "0/1").split("/")[0])
    KEEP.mkdir(parents=True, exist_ok=True)
    count = collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for kind, seed, is_true, about, said in pool.map(look_at, range(part * PROGRAMS, (part + 1) * PROGRAMS)):
            count[kind if kind != "REFUSED" else "true refused" if is_true else "false refused"] += 1
            if kind not in ("ACCEPTED", "REFUSED"):
                print(kind, seed, about, said, flush=True)
    print(PROGRAMS, "programs:", dict(count))
    are_seen = count["ACCEPTED"] and count["false refused"] or PROGRAMS < 100
    sys.exit(bool(count["FALSE ACCEPTED"] or count["TRUE REFUSED"] or count["NOT SAID"] or count["BROKEN"] or not are_seen))


main()
