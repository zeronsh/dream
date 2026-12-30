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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-items-of-an-open-type-"))
KEEP.mkdir(parents=True, exist_ok=True)
JOBS = int(os.environ.get("JOBS") or 6)

TYPES = {
    "number": ("i64", "self.n", "{t}", False),
    "text": ("str", "self.a", "{t}", True),
    "shown": ("Shown", "Shown { t: self.a, n: 2 }", "{t.t} {t.n}", True),
    "texts": ("Vec<str>", "[self.a, self.a]", "{t:?}", True),
    "own": ("String", "self.a.to_string()", "{t}", False),
    "owns": ("Vec<String>", '[self.a.to_string(), "b".to_string()]', "{t:?}", False),
}
GIVEN = {
    "items": ("-> Iter<T>", "yield VALUE", "for t in CALL() { DO }"),
    "pairs": ("-> Iter<(T, i64)>", "yield (VALUE, 1)", "for (t, _) in CALL() { DO }"),
    "options": ("-> Iter<Option<T>>", "yield Some(VALUE)", "for some in CALL() { if some is Some(move t) { DO } }"),
    "lists": ("-> Iter<Vec<T>>", "yield [VALUE]", "for some in CALL() {\n        var some = move some\n        if some.pop() is Some(move t) { DO }\n    }"),
    "option": ("-> Option<T>", "Some(VALUE)", "if CALL() is Some(move t) { DO }"),
}
WAYS = {
    "returned": ("-> Option<T>", "return Some(move t)", "None", "let r = G"),
    "put": ("-> Option<T>", "r = Some(move t)", "r", "let r = G"),
    "held": ("-> Held<T>", "h.v = Some(move t)", "h", "let r = (G).v"),
    "filled": ("", "o = Some(move t)", "", "var r: Option<TYPE> = None\n        G"),
    "listed": ("-> Vec<T>", "l.push(move t)", "l", "var l = G\n        let r = l.pop()"),
    "yielded": ("-> Iter<T>", "yield t", "", "var r: Option<TYPE> = None\n        for t in G { r = Some(move t) }"),
}
STARTS = {"put": "var r: Option<T> = None\n    ", "held": "var h: Held<T> = Held { v: None }\n    ", "listed": "var l: Vec<T> = []\n    "}
HEAD = """use std.alloc.{Arena, Heap}

struct Shown { t: str, n: i64 }
struct Held<T> { v: Option<T> }
"""


def program(source, given, says_from, type_, way, is_deep, place):
    ty, value, shown, _ = TYPES[type_]
    text = "str" if source == "service" else "String"
    ret, body, loop = GIVEN[given]
    gives, step, end, call = WAYS[way]
    has = f"fn all({'self' if source == 'trait' else ''}) {ret}{' from ' + says_from if says_from else ''}\n        needs Alloc"
    out = [HEAD + f"struct Holder {{ a: {text}, n: i64 }}", f"{source} Has<T> {{\n    {has}\n}}"]
    does = re.sub(r"\bT\b", ty, ret)
    out.append(f"impl Has<{ty}> for Holder {{\n    fn all(self) {does}\n        needs Alloc\n    {{\n        {body.replace('VALUE', value)}\n    }}\n}}")
    of, takes, needs, said = ("T", "", "Alloc, Has<T>", "Has<T>.all") if source == "service" else ("T, K: Has<T>", "k: K", "Alloc", "k.all")
    inside = STARTS.get(way, "") + loop.replace("CALL", said).replace("DO", step)
    takes = ", ".join(x for x in (takes, "mut o: Option<T>" if way == "filled" else "") if x)
    out.append(f"fn g<{of}>({takes}) {gives}\n    needs {needs}\n{{\n    {inside}\n    {end}\n}}")
    args = ", ".join(x for x in ("k" if source == "trait" else "", "mut o" if way == "filled" else "") if x)
    kinds = "T" if source == "service" else "T, K"
    if is_deep:
        again = f"for t in g<{kinds}>({args}) {{ yield t }}" if way == "yielded" else f"g<{kinds}>({args})"
        out.append(f"fn f<{of}>({takes}) {gives}\n    needs {needs}\n{{\n    {again}\n}}")
    args = args.replace("mut o", "mut r")
    asked = f"{'f' if is_deep else 'g'}<{ty}{', Holder' if source == 'trait' else ''}>({args})"
    make = 'let a = "a text of holder {n}".to_string()\n        '
    make += f"provide Has<{ty}> = Holder {{ a, n: 7 }}" if source == "service" else "let k = Holder { move a, n: 7 }"
    call = call.replace("TYPE", ty).replace("G", asked)
    show = f'let over = ["x".repeat(18), "y".repeat(18)]\n        if r is Some(t) {{ Out.println("{shown} {{over.len}}") }}'
    if place == "arena":
        make += "\n        provide Alloc = Arena {}"
    if place != "stays":
        out.append(f"fn told(n: usize) -> Option<{ty}>\n    needs Alloc\n{{\n        {make}\n        {call}\n        r\n}}")
        out.append(f"fn go(n: usize)\n    needs Alloc, Out\n{{\n        let r = told(n)\n        {show}\n}}")
    else:
        out.append(f"fn go(n: usize)\n    needs Alloc, Out\n{{\n        {make}\n        {call}\n        {show}\n}}")
    out.append("fn main()\n    needs Out\n{\n    provide Alloc = Heap {}\n    for n in 0..2usize { go(n) }\n}\n")
    return "\n\n".join(out)


def wanted(type_):
    a = "a text of holder {n}"
    line = {"number": "7", "text": a, "shown": a + " 2", "texts": f'["{a}", "{a}"]', "own": a, "owns": f'["{a}", "b"]'}[type_]
    return "".join(line.replace("{n}", str(n)) + " 2\n" for n in range(2))


def told(dream, path, *how, closes="never"):
    env = {**os.environ, "DREAM_VERIFY": "1", "DREAM_DIAGNOSTICS": "short", "NO_COLOR": "1", "DREAM_CLOSES": closes}
    return subprocess.run([dream, *how, "--no-cache", str(path)], capture_output=True, encoding="utf-8", errors="replace", timeout=100, env=env)


def look_at(job):
    at, case = job
    path = KEEP / f"items_{at}.dream"
    path.write_text(program(*case), encoding="utf-8")
    must_stay = case[6] == "leaves" and TYPES[case[3]][3] or case[6] == "arena" and case[3] != "number"
    said = told(DREAM, path, "check")
    errors = re.findall(r"error (E\d+): (.*)", said.stdout + said.stderr)
    if [e for e in errors if e[0] not in ("E0500", "E0502", "E0503", "E0504", "E0505", "E0506", "E0519", "E0520")]:
        return "BROKEN", case, path, errors[0]
    if said.returncode:
        path.unlink()
        if re.search("signature does not say|`from` does not list|would hand out what belongs", errors[0][1]):
            return "the method says too little", case, None, ""
        return "refused rightly" if must_stay else "refused though right", case, None, errors[0]
    if must_stay:
        return "ACCEPTED WRONGLY", case, path, ""
    for how, closes in ((("run", "--debug"), "always"), (("run", "-O"), "never")):
        ran = told(DREAM, path, *how, closes=closes)
        if ran.returncode or ran.stdout != wanted(case[3]):
            return "WRONG", case, path, f"{how} {ran.returncode} {ran.stdout!r} {ran.stderr[-300:]}"
    path.unlink()
    return "right", case, None, ""


def main():
    cases = list(itertools.product(("service", "trait"), GIVEN, ("", "self", "(self, Alloc)"), TYPES, WAYS, (False, True), ("stays", "leaves", "arena")))
    random.Random(7).shuffle(cases)
    part, parts = map(int, (os.environ.get("PART") or "0/1").split("/"))
    counts, refused = collections.Counter(), collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for verdict, case, path, why in pool.map(look_at, list(enumerate(cases))[part::parts]):
            counts[verdict] += 1
            if verdict == "refused though right":
                refused[(case[0], case[1], case[2], case[3], case[4], case[6], why)] += 1
            if verdict.isupper():
                print(verdict, case, path, why)
    if os.environ.get("SHOW"):
        for case, n in sorted(refused.items()):
            print(n, *case)
    print(f"{sum(counts.values())} programs: {dict(counts)}")
    sys.exit(any(v.isupper() for v in counts))


main()
