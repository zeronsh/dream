import collections
import concurrent.futures as cf
import itertools
import os
import pathlib
import re
import subprocess
import sys
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM", str(ROOT / "target/debug/dream"))
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP", ROOT / "target/in_one_place"))
MODES = [[], ["-O"], ["--small"], ["--interp"]]

HEAD = """use std.alloc.Heap
struct H<F> { f: F, k: usize }
struct S<T> { v: T, n: usize }
struct P { b: usize, w: Vec<usize> }
struct O { a: usize, i: P }
struct E { at: usize }
@noinline
fn go(mut f: fn() -> usize) -> usize { let a = f(); a + f() * 1000 }
fn seen(mut f: fn() -> usize) -> usize { let a = f(); a + f() * 1000 }
@noinline
fn down(n: usize, mut f: fn() -> usize) -> usize { if n == 0 { f() } else { down(n - 1, mut f) + f() * 1000 } }
@noinline
fn wrapped(mut f: fn() -> usize) -> usize { let a = one(mut || f()); a + one(mut || f()) * 1000 }
@noinline
fn one(mut f: fn() -> usize) -> usize { f() }
@noinline
fn once_only(f: once fn() -> usize) -> usize { f() }
@noinline
fn bad(mut f: fn() -> usize fails E) -> usize fails E { f()? }
@noinline
fn once_bad(f: once fn() -> usize fails E) -> usize fails E { f()? }
@noinline
fn grow(mut v: Vec<usize>) needs Alloc { for i in 0..9usize { v.push(i) } }
@noinline
fn deep(n: usize, mut f: fn()) { if n == 0 { f() } else { deep(n - 1, mut f) } }
fn times(n: usize, mut f: fn() -> usize) -> Iter<usize> { for _ in 0..n { yield f() } }
fn each<T: Copy>(all: [T], mut f: fn(T)) { for x in all { f(x) } }
fn same<T>(move f: T) -> T { f }
"""

KINDS = {
    "number": ("usize", "1usize", "@ += 5", "@", lambda k: 1 + 5 * k),
    "float": ("f64", "2.0", "@ += 1.0", "(@ as usize)", lambda k: 2 + k),
    "text": ("str", '"a"', '@ = if @.len == 1 { "bbb" } else { "a" }', "@.len", lambda k: 3 if k % 2 else 1),
    "nested": ("O", "O { a: 1, i: P { b: 2, w: [3usize] } }", "@.a += 5; grow(mut @.i.w)", "(@.a + @.i.w.len * 100 + @.i.w[0] * 7)", lambda k: 122 + 905 * k),
    "a field": ("O", "O { a: 1, i: P { b: 2, w: [3usize] } }", "@.i.b += 5", "@.i.b", lambda k: 2 + 5 * k),
    "other fields": ("O", "O { a: 1, i: P { b: 2, w: [3usize] } }", "@.i = P { b: @.i.b + 5, w: [1usize, 2] }", "(@.i.b * 10 + @.a)", lambda k: 21 + 50 * k),
    "list": ("Vec<usize>", "[7usize]", "grow(mut @)", "(@.len + @[0])", lambda k: 8 + 9 * k),
    "string": ("String", '"ab{0usize}"', '@.push_str("a text that makes it longer than it was")', "(@.len * 10 + @.bytes()[0] as usize)", lambda k: 127 + 390 * k),
    "map": ("Map<usize, usize>", "Map.new()", "@.insert(@.len(), 5); @.insert(@.len(), 6)", "(@.len() * 10 + (@.get(1) else { 9 }))", lambda k: 20 * k + (6 if k else 9)),
    "item": ("Vec<usize>", "[7usize, 1]", "@[1] += 5", "@[1]", lambda k: 1 + 5 * k),
    "array": ("[usize; 3]", "[7usize, 1, 4]", "@[1] += 5", "@[1]", lambda k: 1 + 5 * k),
    "tuple": ("(usize, u32)", "(7usize, 1u32)", "@.1 += 5; @.0 += 1", "(@.0 * 100 + @.1 as usize)", lambda k: 701 + 105 * k),
    "option": ("usize?", "Some(1)", "@ = Some((@ else { 0 }) + 5)", "(@ else { 0 })", lambda k: 1 + 5 * k),
}
PLACES = {
    "variable": ("var x: {t} = {i}", "x"),
    "parameter": (None, "x"),
    "field": ("var s: S<{t}> = S {{ v: {i}, n: 1 }}", "s.v"),
    "deep field": ("var s: S<S<{t}>> = S {{ v: S {{ v: {i}, n: 1 }}, n: 2 }}", "s.v.v"),
    "item": ("var s: Vec<{t}> = [{i}, {i}]", "s[1]"),
    "array": ("var s: [{t}; 2] = [{i}, {i}]", "s[1]"),
    "tuple": ("var s: ({t}, usize) = ({i}, 1usize)", "s.0"),
}
HELD = {
    "var": ("var f = || { <c> }", "f()"),
    "let": ("let f = || { <c> }", "f()"),
    "list": ("var f = [|| { <c> }]", "f[0]()"),
    "tuple": ("var f = (1usize, || { <c> })", "(f.1)()"),
    "struct": ("var f = H { f: || { <c> }, k: 1 }", "(f.f)()"),
    "nested": ("var f = H { f: (2usize, H { f: || { <c> }, k: 3 }), k: 1 }", "(f.f.1.f)()"),
    "option": ("var f = Some(|| { <c> })", "{ if f is Some(mut g) { g() } }"),
    "through one": ("var g = || { <c> }\n    var f = || g()", "f()"),
    "through a list": ("var g = || { <c> }\n    var f = [|| g()]", "f[0]()"),
    "through three": ("var g = [|| { <c> }]\n    var h = H { f: || g[0](), k: 1 }\n    var f = || (h.f)()", "f()"),
    "moved": ("var g = || { <c> }\n    var f = [move g]", "f[0]()"),
    "iterator": ("var f = times(99, mut || { <c>; 1usize })", "{ let _ = f.next() }"),
    "map": ("var f = (0..99usize).map(|i| { <c>; i })", "{ let _ = f.next() }"),
    "handed on": ("var f = || { <c> }", "deep(3, mut f)"),
    "handed on in one": ("var f = || { <c> }", "deep(3, mut || f())"),
    "given": ("var f = same(|| { <c> })", "f()"),
}
TWICE = lambda n, of: (2 * n, lambda s: of(s, 0) + of(s, n) * 1000)
AFTER = lambda n: TWICE(n, lambda s, k: s(k + n))
USES = {
    "read, call, read": ("let r = go(mut || { let k = <r>; <f>; k * 3 + <r> })", *TWICE(1, lambda s, k: s(k) * 3 + s(k + 1))),
    "call, read": ("let r = go(mut || { <f>; <r> })", *AFTER(1)),
    "seen": ("let r = seen(mut || { <f>; <r> })", *AFTER(1)),
    "down": ("let r = down(1, mut || { <f>; <r> })", *AFTER(1)),
    "wrapped": ("let r = wrapped(mut || { <f>; <r> })", *AFTER(1)),
    "change, call": ("let r = go(mut || { <c>; <f>; <r> })", *AFTER(2)),
    "call, change": ("let r = go(mut || { <f>; <c>; <r> })", *AFTER(2)),
    "in a loop": ("let r = go(mut || { var t = 0usize; for i in 0..2usize { <f>; t = <r> }; t })", *AFTER(2)),
    "one inside": ("let r = go(mut || { let h = || { <f>; <r> }; h() })", *AFTER(1)),
    "in a variable": ("var h = || { <f>; <r> }\n    let r = go(mut || h())", *AFTER(1)),
    "in a list": ("var h = [|| { <f>; <r> }]\n    let r = go(mut h[0])", *AFTER(1)),
    "in a struct": ("var h = H { f: || { <f>; <r> }, k: 1 }\n    let r = go(mut h.f)", *AFTER(1)),
    "iterator": ("var h = times(9, mut || { <f>; <r> })\n    let r = (h.next() else { 0 }) + (h.next() else { 0 }) * 1000", *AFTER(1)),
    "map": ("let r = [1usize, 1000].iter().map(|m| { <f>; <r> * m }).sum()", *AFTER(1)),
    "each": ("var r = 0usize\n    each([1usize, 1000], mut |m| { <f>; r += m * <r> })", *AFTER(1)),
    "loop around": ("var r = 0usize\n    for m in [1usize, 1000] { r += m * one(mut || { <f>; <r> }) }", *AFTER(1)),
    "error": ("let r = bad(mut || { <f>; if <r> > 0 { fail E { at: <r> } }; 0usize }) catch { e => e.at }", 1, lambda s: s(1)),
    "once": ("let r = once_only(|| { <f>; <r> })", 1, lambda s: s(1)),
    "once, two calls": ("let r = once_only(|| { <f>; <f>; <r> })", 2, lambda s: s(2)),
    "once, changed": ("let r = once_only(|| { <f>; <c>; <r> })", 2, lambda s: s(2)),
    "once, in a variable": ("let h = || { <f>; <r> }\n    let r = once_only(|| h() + 1)", 1, lambda s: s(1) + 1),
    "once, in a list": ("let h = [|| { <f>; <r> }]\n    let r = once_only(|| h[0]() + 1)", 1, lambda s: s(1) + 1),
    "once, error": ("let r = once_bad(|| { <f>; <c>; if <r> > 0 { fail E { at: <r> } }; 0usize }) catch { e => e.at }", 2, lambda s: s(2)),
    "called here": ("let h = || { <f>; <r> }\n    let r = h()", 1, lambda s: s(1)),
}


def program(kind, place, held, use):
    of, first, change, read, state = KINDS[kind]
    declared, name = PLACES[place]
    before, call = HELD[held]
    using, times, value = USES[use]
    change, read = change.replace("@", name), read.replace("@", name)
    lines = f"{before}\n    {using}".replace("<f>", call).replace("<c>", change).replace("<r>", read)
    shown = f'    Out.println("{{r}} {{{read}}}")\n}}\n'
    start = "fn main() needs Out {\n    provide Alloc = Heap {}\n"
    if declared is None:
        text = f"@noinline\nfn work(mut x: {of}) -> usize needs Alloc {{\n    {lines}\n    r\n}}\n{start}    var x: {of} = {first}\n    let r = work(mut x)\n{shown}"
    else:
        text = f"{start}    {declared.format(t=of, i=first)}\n    let r = {{\n    {lines}\n    r\n    }}\n{shown}"
    return HEAD + text, f"{value(state)} {state(times)}"


def judge(numbered):
    at, form = numbered
    text, right = program(*form)
    path = KEEP / f"{at}.dream"
    path.write_text(text)
    done = subprocess.run([DREAM, "check", "--no-cache", str(path)], capture_output=True, text=True, timeout=120)
    if done.returncode:
        path.unlink()
        said = re.search(r"error (E\d+): ([^\n]{0,90})", done.stdout + done.stderr)
        return form, "refused" if said and said[1].startswith("E05") else "no program", said.groups() if said else done.stderr[-200:]
    wrong = {}
    for mode in MODES:
        try:
            done = subprocess.run([DREAM, "run", *mode, "--no-cache", str(path)], capture_output=True, text=True, timeout=120)
            got = done.stdout.strip() if done.returncode == 0 else f"ends with {done.returncode}: {done.stderr[-100:]}"
        except subprocess.TimeoutExpired:
            got = "takes too long"
        if got != right:
            wrong[" ".join(mode) or "--debug"] = got
    if wrong:
        return form, "WRONG", (str(path), right, wrong)
    path.unlink()
    return form, "right", ""


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: in_one_place.py FIRST EVERY [JOBS]")
    first, every, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    KEEP.mkdir(parents=True, exist_ok=True)
    forms = list(enumerate(itertools.product(KINDS, PLACES, HELD, USES)))[first::every]
    with cf.ThreadPoolExecutor(jobs) as pool:
        results = list(pool.map(judge, forms))
    print(dict(collections.Counter(how for _, how, _ in results)))
    if os.environ.get("REFUSED"):
        for k, n in collections.Counter((form[2], *said) for form, how, said in results if how in ("refused", "no program")).most_common():
            print(n, *k)
    bad = [x for x in results if x[1] == "WRONG" or x[1] == "no program"]
    for form, how, said in bad[:12]:
        print(how, form, *said)
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
