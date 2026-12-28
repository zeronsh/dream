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
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-taken-apart-"))
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug --release --small --interp").split()
TESTS = 60

HEAD = """use std.alloc.Heap

enum Bad { Odd(String) }
struct Two { a: Vec<String>, b: String }
struct Part { name: String, n: u32 }

fn text(n: u32) -> String needs Alloc { "text number {n} is long enough" }
fn three(n: u32) -> Vec<String> needs Alloc { [text(n), text(n + 1), text(n + 2)] }
fn parts(n: u32) -> Vec<Part> needs Alloc { [Part { name: text(n), n }, Part { name: text(n + 1), n }, Part { name: text(n + 2), n }] }
fn lists(n: u32) -> Vec<Vec<String>> needs Alloc { [three(n), three(n + 1), three(n + 2)] }
fn two(n: u32) -> Two needs Alloc { Two { a: three(n), b: text(n) } }
fn maybe(n: u32) -> Option<Vec<String>> needs Alloc { if n < 90 { Some(three(n)) } else { None } }
fn tries(n: u32) -> Vec<String> needs Alloc fails Bad {
    if n > 90 { fail Odd(text(n)) }
    three(n)
}
fn pair(n: u32) -> (Vec<String>, String) needs Alloc { (three(n), text(n)) }
fn opts(n: u32) -> Vec<Option<String>> needs Alloc { [Some(text(n)), None, Some(text(n + 2))] }
fn same<T>(move x: T) -> T { x }
fn stir(n: u32) -> usize needs Alloc {
    let l = [text(n + 700), text(n + 701), text(n + 702), text(n + 703)]
    let m = [n; 18]
    l.len + m.len
}
fn see(s: str) -> u32 {
    var n = 0u32
    for b in s.bytes() { n = n *% 31 +% b as u32 }
    n
}
fn all(l: [String]) -> u32 {
    var n = 0u32
    for x in l { n = n *% 7 +% see(x) }
    n
}
fn eats(move s: String) -> u32 { see(s) }

"""

GIVERS = [
    ("three(1)", ""),
    ("same(three(1))", ""),
    ("move l", "let l = three(1)"),
    ("move v", "var v = three(4)\n    v = three(1)"),
    ("(if yes { three(1) } else { three(5) })", "let yes = text(1).len > 3"),
    ("(tries(1) else { three(3) })", ""),
    ("move w.a", "let w = two(1)"),
    ("move p.0", "let p = pair(1)"),
]
PATTERNS = [
    ("[a, ..]", [("a", 1)], True),
    ("[.., b]", [("b", 3)], True),
    ("[a, .., b]", [("a", 1), ("b", 3)], True),
    ("[a, _, b]", [("a", 1), ("b", 3)], True),
    ("[_, m, _]", [("m", 2)], True),
    ("[a, b, c]", [("a", 1), ("b", 2), ("c", 3)], True),
    ("[a, b]", [("a", 1), ("b", 2)], False),
    ("[a, b, ..]", [("a", 1), ("b", 2)], True),
    ("[a, b, c, d, ..]", [("a", 1), ("d", 1)], False),
    ("[a, .., _, _, _]", [("a", 1)], False),
    ('["text number 1 is long enough", b, ..]', [("b", 2)], True),
    ('["text", b, ..]', [("b", 2)], False),
    ("[_, ..]", [], True),
    ("[a, ..r]", [("a", 1), ("r[0]", 2), ("r[1]", 3)], True),
    ("[..r, b]", [("b", 3), ("r[0]", 1)], True),
    ("[a, ..r, b]", [("a", 1), ("b", 3), ("r[0]", 2)], True),
    ("[a] | [a, _, _]", [("a", 1)], True),
    ("[a, ..r] | [a, _, _, _, _, ..r]", [("a", 1), ("r[0]", 2)], True),
    ("[a, _, _, _, _, ..r] | [a, ..r]", [("a", 1), ("r[0]", 2)], True),
    ("[_, _, _, _, a, ..r] | [..r, a]", [("a", 3), ("r[1]", 2)], True),
    ("[_, _, _, _, ..r, a] | [_, ..r, a] | [a, ..r]", [("a", 3), ("r[0]", 2)], True),
    ('["text", ..r, a] | [_, a, ..r]', [("a", 2), ("r[0]", 3)], True),
    ("[a, _, _, _] | [a, _, _, _, ..]", [("a", 1)], False),
    ("[_, _, _, _, ..r] | [..r, _, _, _, _]", [("r[0]", 1)], False),
]
NESTED = [
    ("lists(1)", "[[a, ..], ..]", [("a", 1)]),
    ("lists(1)", "[.., [_, b, ..]]", [("b", 4)]),
    ("lists(1)", "[[a, ..], b, _]", [("a", 1), ("b[2]", 4)]),
    ("lists(1)", "[[a, ..r], ..s]", [("a", 1), ("r[0]", 2), ("s[0][0]", 2), ("s[1][2]", 5)]),
    ("lists(1)", "[_, ..s, [x, ..r]]", [("x", 3), ("s[0][0]", 2), ("r[1]", 5)]),
    ("parts(1)", "[Part { name, .. }, ..]", [("name", 1)]),
    ("parts(1)", "[Part { name: x, .. }, p, _]", [("x", 1), ("p.name", 2)]),
    ("two(1)", "Two { a: [x, ..], b }", [("x", 1), ("b", 1)]),
    ("two(1)", "Two { a: [x, ..], .. }", [("x", 1)]),
    ("two(1)", "Two { a: [x, _, y], b: _ }", [("x", 1), ("y", 3)]),
    ("two(1)", "Two { a: [x, ..r], b }", [("x", 1), ("b", 1), ("r[1]", 3)]),
    ("maybe(1)", "Some([x, ..])", [("x", 1)]),
    ("maybe(1)", "Some([.., x])", [("x", 3)]),
    ("maybe(1)", "Some([x, ..r])", [("x", 1), ("r[0]", 2)]),
    ("maybe(1)", "Some([_, ..r])", [("r[0]", 2)]),
    ("maybe(1)", "Some([x]) | Some([x, ..])", [("x", 1)]),
    ("maybe(1)", "Some([_, _, _, _, x, ..r]) | Some([x, ..r])", [("x", 1), ("r[1]", 3)]),
    ("two(1)", "Two { a: [x, _, _, _, ..r], b } | Two { a: [_, ..r, x], b }", [("x", 3), ("b", 1), ("r[0]", 2)]),
    ("lists(1)", "[[a, _, _, _, ..r], ..] | [_, [a, ..r], _]", [("a", 2), ("r[0]", 3)]),
    ("pair(1)", "([x, ..], b)", [("x", 1), ("b", 1)]),
    ("pair(1)", "([x, ..r], b)", [("x", 1), ("b", 1), ("r[1]", 3)]),
    ("opts(1)", "[Some(x), ..]", [("x", 1)]),
    ("opts(1)", "[Some(x), None, Some(y)]", [("x", 1), ("y", 3)]),
    ("(maybe(1), three(2))", "(Some([x, ..]), [y, ..])", [("x", 1), ("y", 2)]),
    ("(three(1), three(5))", "([a, ..r], [..s, b])", [("a", 1), ("b", 7), ("r[0]", 2), ("s[1]", 6)]),
]


def seen(names):
    return " +% ".join(f"see({x})" for x, _ in names) or "1"


def wanted(names):
    return " +% ".join(f"see(text({n}))" for _, n in names) or "1"


def uses(names):
    yield "look", "", seen(names), wanted(names)
    own = next((x for x in names if "[" not in x[0]), None)
    if own is None:
        return
    rest = [x for x in names if x != own]
    more, right = (f" +% {seen(rest)}", f" +% {wanted(rest)}") if rest else ("", "")
    yield "eat", "", f"eats(move {own[0]}){more}", f"see(text({own[1]})){right}"
    yield "keep", f"kept.push(move {own[0]})", seen(rest), wanted(rest)
    yield "keep on one way", f"if stir(1) > 900 {{ kept.push(move {own[0]}) }}", seen(rest), wanted(rest)
    yield "hold", f"let h = Part {{ name: move {own[0]}, n: 1 }}", f"see(h.name){more}", f"see(text({own[1]})){right}"


def forms(giver, pat, fits, before, value, want, nested):
    def body(*lines):
        inner = "\n        ".join(["assert stir(2) > 1", *filter(None, [before]), *lines])
        return f"{{\n        {inner}\n    }}"

    get = f"got = {value}"
    right = want if fits else "7"
    five = "5" if fits else "7"
    yield "if", f"if {giver} is {pat} {body(get)}", right
    yield "if value", f"got = if {giver} is {pat} {body(value)} else {{ 7 }}", right
    yield "match", f"got = match {giver} {{\n        {pat} => {body(value)}\n        _ => 7\n    }}", right
    yield "and", f"if {giver} is {pat} && stir(3) > 1 {body(get)}", right
    yield "and not", f"if {giver} is {pat} && stir(3) > 900 {body(get)}", "7"
    yield "or", f"if stir(1) > 900 || {giver} is {pat} {body('got = 5') if not before else '{ got = 5 }'}", five
    yield "not", f"if !({giver} is {pat}) {{ got = 7 }} else {{ got = 5 }}", five
    yield "value", f"let fits = {giver} is {pat} && stir(2) > 1\n    got = if fits {{ 5 }} else {{ 7 }}", five
    yield "let else", f"let {pat} = {giver} else {{ return }}\n    assert stir(2) > 1\n    {before}\n    {get}", want if fits else None
    if not nested:
        yield "match two", f"got = match {giver} {{\n        [z] => see(z)\n        {pat} => {body(value)}\n        [z, ..] => 7 +% see(z) *% 0\n        _ => 9\n    }}", right
        yield "guard", f"got = match {giver} {{\n        {pat} if stir(4) > 900 => {body(value)}\n        [z, ..] => 7 +% see(z) *% 0\n        _ => 7\n    }}", "7"
    if "move" in giver:
        return
    yield "assert", f"assert {'' if fits else '!'}({giver} is {pat})", "7"
    yield "while", f"while {giver} is {pat} {body(get, 'break')}", right
    yield "while more", f"var turns = 0u32\n    while turns < 3 && {giver} is {pat} {body(get, 'turns += 1', 'if turns == 2 { continue }')}", right
    yield "for", f"for t in 0..3u32 {{ if {giver} is {pat} {body(get, 'if t == 1 { continue }', 'if t == 2 { break }')} }}", right
    yield "two", f"if {giver} is {pat} && three(40) is [k, ..q] {body(get + ' +% see(k) +% see(q[1])')}", f"{want} +% see(text(40)) +% see(text(42))" if fits else "7"
    yield "two, one not", f"if {giver} is {pat} && three(40) is [k, _, ..q, _, _] {body(get + ' +% see(k) +% all(q)')}", "7"


def cases():
    plain = ((g, first, p, names, fits, False) for (g, first), (p, names, fits) in itertools.product(GIVERS, PATTERNS))
    inner = ((g, "", p, names, True, True) for g, p, names in NESTED)
    for giver, first, pat, names, fits, nested in itertools.chain(plain, inner):
        for use, before, value, want in uses(names):
            for form, code, right in forms(giver, pat, fits, before, value, want, nested):
                yield f"{giver} | {pat} | {use} | {form}", form, use, first, code, right


def tests():
    kept, got = "var kept: Vec<String> = []", "var got = 7u32"
    heap = "provide Alloc = Heap {}"
    for name, form, use, first, code, right in cases():
        check, end = f"assert got == {right or 7}", "let _ = kept.len"
        whole = [kept, got, first, code, check, end]
        yield f"{name} | plain", [heap, *whole], None
        yield f"{name} | function", whole, "needs Alloc"
        if "keep" not in use:
            yield f"{name} | below", [heap, first, got, "{", heap, code, "}", check], None
        if form in ("if", "match", "match two", "and"):
            early = code.replace("assert stir(2) > 1", "let more = tries(95)?\n        got = got +% more.len as u32")
            yield f"{name} | early", [kept, got, first, early, "if kept.len > 9 { fail Odd(text(3)) }", "got"], "-> u32 needs Alloc fails Bad"
        if "return" not in code:
            yield f"{name} | loop", [heap, kept, "for i in 0..3u32 {", got, first, code, check, "if i == 1 { continue }", "}", end], None
            yield f"{name} | closure", [heap, kept, got, "let run = || {", first, code, "}", "run()", check, end], None


def program(some):
    out = [HEAD]
    for i, (name, lines, signature) in enumerate(some):
        title = name.replace('"', "'").replace("{", "(").replace("}", ")")
        body = "".join(f"    {x}\n" for x in lines if x)
        if signature is None:
            out.append(f'test "{i} {title}" {{\n{body}}}\n')
            continue
        call = f"let r = run{i}() catch {{ Odd(t) => {{\n        assert t.len > 3\n        0\n    }} }}\n    assert r < 1 || r > 0" if "fails" in signature else f"run{i}()"
        out.append(f'fn run{i}() {signature} {{\n{body}}}\ntest "{i} {title}" {{\n    provide Alloc = Heap {{}}\n    {call}\n}}\n')
    return "".join(out)


def run(job):
    k, some, mode = job
    at = KEEP / f"{k}{mode}.dream"
    at.write_text(program(some))
    done = subprocess.run([DREAM, "test", "--no-cache", *([] if mode == "--debug" else [mode]), str(at)], capture_output=True, text=True, errors="replace", env={**os.environ, "NO_COLOR": "1"})
    said = done.stdout + done.stderr
    failed = re.findall(r"^FAILED \d+ (.*(?:\n  .*)*)", said, flags=re.M)
    if done.returncode == 0:
        at.unlink()
    elif not failed:
        failed = [f"{at} ended with {done.returncode}:\n{said[-1500:]}"]
    return mode, failed


def main():
    if len(sys.argv) < 3:
        sys.exit(f"usage: {pathlib.Path(sys.argv[0]).name} SEED COUNT [JOBS]")
    seed, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    every = list(tests())
    chosen = random.Random(seed).sample(every, min(count, len(every)))
    work = [(k, chosen[k : k + TESTS], mode) for k in range(0, len(chosen), TESTS) for mode in MODES]
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        done = list(pool.map(run, work))
    wrong = collections.Counter(x for _, failed in done for x in failed)
    for x, times in wrong.most_common(20):
        print(f"{times} times: {x}")
    print(f"{len(chosen)} of {len(every)} programs in {len(MODES)} modes, {sum(wrong.values())} failed")
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
