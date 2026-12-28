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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-seen-while-changed-"))
JOBS = int(os.environ.get("JOBS") or 4)
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug --release --small --interp").split()
CASES = int(os.environ.get("CASES") or 60)

HEAD = """use std.task.TaskIo

struct Small { n: usize, m: usize }
struct Large { a: [usize; 6], n: usize, b: [usize; 6] }
struct Deep { s: Small, t: (usize, Small) }
enum Way { One(usize), Two(usize, usize) }

@noinline fn runs(f: fn() -> usize) -> usize { f() }
fn runs_here(f: fn() -> usize) -> usize { f() }
@noinline fn once_of(f: once fn() -> usize) -> usize { f() }
fn once_here(f: once fn() -> usize) -> usize { f() }
@noinline fn twice(f: fn()) { f() }
@noinline fn three(a: usize, b: usize, c: usize) -> usize { a * 10000 + b * 100 + c }
fn handed(f: fn() -> usize) -> usize { runs(|| f()) }
@noinline fn text(n: usize) -> String needs Alloc { "a text that needs a block of its own".to_string()[..n].to_string() }
@noinline fn five(mut n: usize) { n += 5 }
"""
TYPES = {
    "number": ("usize", "1usize", "c", "c += 5"),
    "narrow number": ("u8", "1u8", "(c as usize)", "c += 5"),
    "float": ("f64", "1.0", "(c as usize)", "c += 5.0"),
    "pair": ("(usize, usize)", "(1usize, 40usize)", "(c.0 + c.1 - 40)", "c.0 += 5"),
    "part of a pair": ("(usize, usize)", "(40usize, 1usize)", "c.1", "c.1 += 5"),
    "struct": ("Small", "Small { n: 1, m: 40 }", "(c.n + c.m - 40)", "c.n += 5"),
    "struct anew": ("Small", "Small { n: 1, m: 40 }", "(c.n + c.m - 40)", "c = Small { n: c.n + 5, m: 40 }"),
    "large struct": ("Large", "Large { a: [2; 6], n: 1, b: [3; 6] }", "(c.n + c.a[1] - 2 + c.b[k] - 3)", "c.n += 5"),
    "deep part": ("Deep", "Deep { s: Small { n: 7, m: 8 }, t: (9, Small { n: 40, m: 1 }) }", "c.t.1.m", "c.t.1.m += 5"),
    "array": ("[usize; 4]", "[7usize, 1, 7, 7]", "c[1]", "c[1] += 5"),
    "place of an array": ("[usize; 4]", "[7usize, 1, 7, 7]", "c[k + 1]", "c[k + 1] += 5"),
    "option": ("Option<usize>", "Some(1usize)", "(if c is Some(v) { v } else { 77 })", "c = if c is Some(v) { Some(v + 5) } else { None }"),
    "enum": ("Way", "Way.One(1)", "(match c { Way.One(a) => a, Way.Two(a, b) => a + b })", "c = match c { Way.One(a) => Way.Two(a, 5), Way.Two(a, b) => Way.One(a + b + 5) }"),
    "text": ("String", "text(1)", "c.len", "c = text(c.len + 5)"),
    "list": ("Vec<usize>", "[4usize]", "c.len", "for _ in 0..5usize { c.push(3) }"),
    "place of a list": ("Vec<usize>", "[7usize, 1]", "c[k + 1]", "c[k + 1] += 5"),
}
CHANGERS = {
    "iterator": ("var h = gen(mut c)", "_ = h.next()"),
    "iterator through another": ("var h = again(mut c)", "_ = h.next()"),
    "closure": ("let h = || { C }", "h()"),
    "closure within a closure": ("let h = || { let i = || { C }; i() }", "h()"),
    "closure handed on": ("let h = || { C }", "twice(h)"),
    "function": ("", "change(mut c)"),
    "callback here": ("", "twice(|| { C })"),
    "task": ("", "Io.scope(|mut ts| { ts.spawn(|| { C }) })"),
    "here": ("", "C"),
}
FORMS = {
    "lines": "let r0 = R\nT\nlet r1 = R\nT\nlet r2 = R\nthree(r0, r1, r2)",
    "sum": "R * 10000 + { T; R } * 100 + { T; R }",
    "arguments": "three(R, { T; R }, { T; R })",
    "loop": "var all = 0usize\nfor i in 0..3usize { if i > 0 { T }; all = all * 100 + R }\nall",
    "ways": "let r0 = R\nif k == 0 { T }\nlet r1 = R\nmatch k { 0 => { T }, _ => {} }\nr0 * 10000 + r1 * 100 + R",
    "read by a closure": "let r = || R\nlet r0 = r()\nT\nlet r1 = r()\nT\nr0 * 10000 + r1 * 100 + r()",
    "at the end": "T\nT\n10600 + R",
    "at the end of a sum": "{ T; 10000 } + { T; 600 } + R",
    "last argument": "three({ T; 1 }, { T; 6 }, R)",
    "end of a loop": "for _ in 0..2usize { T }\nlet all = R\n10600 + all",
    "end on one way": "if k == 0 { T; T; 10600 + R } else { R }",
    "end behind a closure": "T\nT\nlet r = || R\n10600 + r()",
    "anew": "let r0 = R\n{ N }\nlet r1 = R\n{ N }\nr0 * 10000 + r1 * 100 + R",
    "anew in a sum": "R * 10000 + { N; R } * 100 + { N; R }",
    "first change": "T\nlet r1 = R\nT\nlet r2 = R\n10000 + r1 * 100 + r2",
}
WRAPS = {
    "here": "BODY",
    "once": "once_of(|| {\nBODY\n})",
    "once in place": "once_here(|| {\nBODY\n})",
    "called": "runs(|| {\nBODY\n})",
    "called in place": "runs_here(|| {\nBODY\n})",
    "handed on": "handed(|| {\nBODY\n})",
    "named": "let g = || {\nBODY\n}\ng()",
    "named and handed": "let g = || {\nBODY\n}\nonce_of(g)",
    "two deep": "once_of(|| once_of(|| {\nBODY\n}))",
    "two deep and named": "let g = || {\nlet i = || {\nBODY\n}\ni()\n}\ng()",
    "beside a read": "once_of(|| { let early = R; let all = once_of(|| {\nBODY\n}); if early == 1 { all } else { 0 } })",
}
INSIDE = {"outside": False, "inside": True}


def cases():
    for i, x in enumerate(itertools.product(TYPES, CHANGERS, FORMS, WRAPS, INSIDE)):
        if x[4] == "inside" and (not CHANGERS[x[1]][0] or x[3] == "here"):
            continue
        yield (i, *x)


def function(case):
    i, kind, changer, form, wrap, inside = case
    ty, start, read, change = TYPES[kind]
    make, trigger = (t.replace("C", change) for t in CHANGERS[changer])
    make = make.replace("gen(", f"gen{i}(").replace("again(", f"again{i}(")
    trigger = trigger.replace("change(", f"change{i}(")
    anew = f"{make}; {trigger}" if make else trigger
    inner = re.sub(r"\b[RTN]\b", lambda m: {"R": read, "T": trigger, "N": anew}[m[0]], FORMS[form])
    if form.startswith("anew"):
        make = ""
    whole = WRAPS[wrap].replace("R;", read + ";").replace("BODY", (make + "\n" if INSIDE[inside] and make else "") + inner)
    text = f"fn change{i}(mut c: {ty}) needs Alloc {{ let k = 0usize; {change} }}\n" if changer == "function" else ""
    if changer.startswith("iterator"):
        text += f"fn gen{i}(mut c: {ty}) -> Iter<u8> needs Alloc {{ let k = 0usize; for _ in 0..4usize {{ {change}; yield 1 }} }}\n"
        if changer == "iterator through another":
            text += f"fn again{i}(mut c: {ty}) -> Iter<u8> needs Alloc {{ for x in gen{i}(mut c) {{ yield x }} }}\n"
    before = "" if INSIDE[inside] or not make else make + "\n"
    needs = "needs Alloc, Io" if changer == "task" else "needs Alloc"
    text += f"fn f{i}(k: usize) -> usize {needs} {{\nvar c: {ty} = {start}\n{before}{whole}\n}}\n"
    begin = "provide Io = TaskIo.new()\n" if changer == "task" else ""
    return text + f'test "c{i}" {{\nprovide Alloc = Heap {{}}\n{begin}expect f{i}(0) == 10611\n}}\n'


def run(command, path):
    got = subprocess.run([DREAM, *command, str(path)], capture_output=True, stdin=subprocess.DEVNULL, env={**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short", "DREAM_CLOSES": "always"})
    return got.returncode, (got.stdout + got.stderr).decode(errors="replace")


def places_of_errors(said):
    places = []
    for l in said.split("\n"):
        head, more = re.search(r":(\d+):\d+: error (E\d+): (.*)", l), re.match(r"\s+also at (.*)", l)
        if re.search(r": warning W\d+", l):
            places.append(None)
        if head:
            places.append(head.groups())
        elif more and places[-1]:
            places += [(at.split(":")[0], *places[-1][1:]) for at in more[1].split(", ") if at[:1].isdigit()]
    return [p for p in places if p]


def one(job):
    n, some = job
    path = KEEP / f"p{n}.dream"
    refused, wrong = {}, []
    while some:
        text = HEAD + "".join(function(c) for c in some)
        path.write_text(text)
        code, said = run(["check", "--no-cache"], path)
        found = places_of_errors(said)
        if not found:
            if code:
                return refused, [(n, "check", said[-600:], [])]
            break
        lines = text.split("\n")
        for line, number, why in found:
            i = next((int(m[1]) for l in reversed(lines[:int(line)]) if (m := re.match(r'(?:fn|test) "?[a-z]+(\d+)', l))), None)
            if i is None:
                return refused, [(n, "check", said[:600], [])]
            refused.setdefault(i, (number, why))
        some = [c for c in some if c[0] not in refused]
    for mode in MODES if some else []:
        code, said = run(["test", "--no-cache", mode], path)
        if code or "FAILED" in said:
            wrong.append((n, mode, said[said.index("FAILED"):][:900] if "FAILED" in said else said[-900:], [c for c in some if f"FAILED c{c[0]}\n" in said]))
    return refused, wrong


def main():
    KEEP.mkdir(parents=True, exist_ok=True)
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    about = os.environ.get("ABOUT") or ""
    all_of_them = [c for c in cases() if about in " | ".join(c[1:]) and c[0] % of == part]
    jobs = [(n, all_of_them[at:at + CASES]) for n, at in enumerate(range(0, len(all_of_them), CASES))]
    refused, wrong, by = {}, [], {c[0]: c for c in all_of_them}
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for r, w in pool.map(one, jobs):
            refused |= r
            wrong += w
    print(len(all_of_them), "cases,", len(all_of_them) - len(refused), "run,", len(refused), "refused,", len(wrong), "wrong")
    why = collections.defaultdict(list)
    for i, r in refused.items():
        why[r[0], re.sub(r"`[^`]*`", "..", r[1])[:100]].append(by[i])
    for key, some in sorted(why.items(), key=lambda x: -len(x[1]))[:int(os.environ.get("SHOW") or 12)]:
        print("   ", len(some), *key, "|", *some[0])
    for n, mode, said, which in wrong[:8]:
        print("WRONG", f"p{n}.dream", mode, which[:12], "\n" + said)
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
