import collections
import concurrent.futures as cf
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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-filled-by-callbacks-"))
HEAD = """use std.alloc.{Arena, Heap}
struct Held { a: String, n: u32 }
service Words { fn word(n: usize) -> String needs Alloc }
struct Spoken { all: String }
impl Words for Spoken { fn word(self, n: usize) -> String needs Alloc { self.all.clone() } }
fn beside(n: u32) needs Out { provide Alloc = Arena(1.kib); let q = "qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq {n}"; Out.println(q) }
"""
TEXT = "and more than fits in place"
TYPES = {
    "a text": ("String", '"start".to_string()', "k = PUT", "{v}"),
    "a list": ("Vec<String>", "Vec<String>.new()", "k.push(PUT)", "{v[v.len - 1]}"),
    "a struct": ("Held", 'Held { a: "start".to_string(), n: 1 }', "k.a = PUT", "{v.a}"),
}
GIVES = {
    "a number": ("usize", "m: usize", "3", '"{m} TEXT".to_string()', True),
    "a view": ("str", "m: str", '"{n} TEXT"', "m.to_string()", False),
    "a view that is kept nowhere": ("str", "m: str", '"{n} TEXT"', '"{m.len - 26} TEXT".to_string()', False),
    "an owner": ("move String", "move m: String", '"{n} TEXT".to_string()', "move m", False),
    "an owner that is copied": ("move String", "move m: String", '"{n} TEXT".to_string()', "m.clone()", False),
}
WAYS = {
    "a call": ("c(mut s, GIVE)", ""),
    "a helper": ("once(c, mut s, 3)", "fn once<S>(c: fn(mut S, GOT), mut s: S, n: usize) needs Alloc { c(mut s, GIVE) }"),
    "a helper with a bound": ("once(c, mut s, 3)", "fn once<S: Clone>(c: fn(mut S, GOT), mut s: S, n: usize) needs Alloc { c(mut s, GIVE) }"),
    "two helpers": ("twice(c, mut s, 3)", "fn once<S>(c: fn(mut S, GOT), mut s: S, n: usize) needs Alloc { c(mut s, GIVE) }\nfn twice<S>(c: fn(mut S, GOT), mut s: S, n: usize) needs Alloc { once(c, mut s, n); once(c, mut s, n) }"),
    "beside another": ("both(c, |mut k, m| { }, mut s, 3)", "fn both<S>(c: fn(mut S, GOT), d: fn(mut S, usize), mut s: S, n: usize) needs Alloc { d(mut s, 1); c(mut s, GIVE) }"),
    "below its own": ("below(c, mut s, 3)", "fn below<S>(c: fn(mut S, GOT), mut s: S, n: usize) needs Alloc { provide Alloc = Arena(1.kib); once(c, mut s, n) }\nfn once<S>(c: fn(mut S, GOT), mut s: S, n: usize) needs Alloc { c(mut s, GIVE) }"),
    "a method": ("Runs { n: 1 }.once(c, mut s, 3)", "struct Runs { n: u32 }\nimpl Runs { fn once<S>(self, c: fn(mut S, GOT), mut s: S, n: usize) needs Alloc { c(mut s, GIVE) } }"),
    "a helper with a service": ("{ provide Words = Spoken { all: \"spoken TEXT\".to_string() }; once(c, mut s, 3) }", "fn once<S>(c: fn(mut S, GOT), mut s: S, n: usize) needs Alloc, Words { if Words.word(0).len > 0 { c(mut s, GIVE) } }"),
}
FROM = {
    "the caller's": True,
    "made before": True,
    "made below": False,
    "captures from below": False,
}
WHOSE = ("open", "known", "a local")


def every():
    for case in itertools.product(TYPES, GIVES, WAYS, FROM, WHOSE):
        if case[3] == "the caller's" and case[4] == "a local" or case[4] == "open" and case[3] != "the caller's":
            continue
        if "bound" in case[2] and case[0] == "a struct":
            continue
        yield case


def program(case):
    kind, gives, way, source, whose = case
    t, value, change, shown = TYPES[kind]
    got, name, give, put, _ = GIVES[gives]
    passed, helpers = WAYS[way]
    fill = lambda x: x.replace("GOT", got).replace("GIVE", give).replace("TEXT", TEXT)
    passed = fill(passed)
    if way == "a call":
        passed = passed.replace("{n}", "3")
    closure = lambda put: f"|mut k: {t}, {name}| {{ {change.replace('PUT', put)} }}"
    normal = fill(closure(put))
    below = "provide Alloc = Arena(1.kib)"
    if source == "captures from below":
        body = f'{below}; let own = "own {TEXT}".to_string(); let c = {closure("own.clone()")}; {passed}'
    elif source == "made below":
        body = f"{below}; let c = {normal}; {passed}"
    elif source == "made before":
        body = f"let c = {normal}; {below}; {passed}"
    else:
        body = f"{below}; {passed}"
    helpers = fill(helpers)
    if whose == "a local":
        shown = re.sub(r"\bv\b", "s", shown)
        run = f"var s = {value}; \n    if true {{ {body} }}\n    beside(n)"
        return HEAD + helpers + f'\nfn work(n: u32) needs Alloc, Out {{\n    {run}\n    Out.println("|{shown}|")\n}}\nfn main() needs Out {{ provide Alloc = Heap {{}}; work(3) }}\n'
    of = "S" if whose == "open" else t
    bound = "<S: Clone>" if "bound" in way else "<S>"
    own = f"c: fn(mut {of}, {got}), " if source == "the caller's" else ""
    given = normal + ", " if own else ""
    filler = f"fn filler{bound if whose == 'open' else ''}({own}mut s: {of}) needs Alloc {{ {body} }}"
    return HEAD + helpers + f'\n{filler}\nfn work(n: u32) needs Alloc, Out {{\n    var v = {value}\n    filler({given}mut v)\n    beside(n)\n    Out.println("|{shown}|")\n}}\nfn main() needs Out {{ provide Alloc = Heap {{}}; work(3) }}\n'


def is_right(case):
    return GIVES[case[1]][4] and FROM[case[3]] and "bound" not in case[2]


def is_wrong(case):
    return case[1] == "an owner" or not FROM[case[3]]


def one(job):
    i, case = job
    path = KEEP / f"{i}.dream"
    path.write_text(program(case))
    got = subprocess.run([DREAM, "run", "--interp", "--no-cache", str(path)], capture_output=True, stdin=subprocess.DEVNULL, env={**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short", "DREAM_CLOSES": "always"})
    said = (got.stdout + got.stderr).decode(errors="replace")
    codes = re.findall(r"\.dream:\d+:\d+: error (E\d+): (.*)", said)
    if codes:
        what = "refused" if all(c[0].startswith("E05") for c in codes) else "no program"
    else:
        what = "right" if re.search(rf"\|\w+ {TEXT}\|", said) else "WRONG"
    if what != "no program":
        path.unlink()
    return i, case, what, " ".join(next((c for c in codes if not c[0].startswith("E05")), codes[0])) if codes else re.sub(r"\s+", " ", said)[-90:]


def main():
    all_ = list(enumerate(every()))
    random.Random(1).shuffle(all_)
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    if len(sys.argv) > 2 and sys.argv[1] == "show":
        print(program(dict(all_)[int(sys.argv[2])]))
        return
    KEEP.mkdir(parents=True, exist_ok=True)
    about = os.environ.get("ABOUT") or ""
    with cf.ThreadPoolExecutor(int(os.environ.get("JOBS") or 6)) as pool:
        found = list(pool.map(one, [x for x in all_ if about in ", ".join(x[1])][part::of]))
    print(dict(collections.Counter(("right " if is_right(x[1]) else "wrong " if is_wrong(x[1]) else "open ") + x[2] for x in found)))
    faults = [x for x in found if x[2] == "WRONG" or is_wrong(x[1]) and x[2] == "right"]
    for name, those in (("ACCEPTED OR WRONG", faults), ("right refused", [x for x in found if is_right(x[1]) and x[2] == "refused"]), ("no program", [x for x in found if x[2] == "no program"])):
        print(name, len(those), dict(collections.Counter(x[1][3:] for x in those)))
        for what, n in collections.Counter(x[1][1:4] for x in those).most_common(int(os.environ.get("SHOW") or 12)):
            print("   ", n, what, [x[0] for x in those if x[1][1:4] == what][:3], next(x[3] for x in those if x[1][1:4] == what)[:160])
    sys.exit(bool(faults))


if __name__ == "__main__":
    main()
