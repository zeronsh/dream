import collections
import concurrent.futures
import itertools
import os
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-promises-"))
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug").split(",")
JOBS = int(os.environ.get("JOBS") or 6)
HEAD = """use std.alloc.{Alloc, Heap}
use std.box.Box
struct Seen { t: str }
struct Pair { a: str, n: usize }
trait Text: Copy { fn shown(self) -> str }
impl Text for str { fn shown(self) -> str { self } }
impl Text for Seen { fn shown(self) -> str { self.t } }
impl Text for Pair { fn shown(self) -> str { self.a } }
@noinline fn cut(s: str) -> String needs Alloc { "{s}!" }
fn str_of(s: str) -> str { s }
fn seen_of(s: str) -> Seen { Seen { t: s } }
fn pair_of(s: str) -> Pair { Pair { a: s, n: 1 } }
impl Text for usize { fn shown(self) -> str { "7" } }
fn size_of(s: str) -> usize { s.len }
fn set<T: Copy>(mut l: Option<T>, k: T) { l = Some(k) }
trait Puts { fn put<T: Copy>(self, mut l: Option<T>, k: T) }
struct Putter { n: usize }
impl Puts for Putter { fn put<T: Copy>(self, mut l: Option<T>, k: T) { l = Some(k) } }
"""
TYPES = {"str": "str_of", "Seen": "seen_of", "Pair": "pair_of", "usize": "size_of"}
BODIES = {
    "an option": ("mut Option<T>, T", "", "|mut l: Option<T>, k: T| { l = Some(k) }", "var l: Option<T> = None", "G(mut l, A)", 'if l is Some(x) { x.shown() } else { "none" }', True),
    "the place itself": ("mut T, T", "", "|mut l: T, k: T| { l = k }", 'var l: T = OF("start")', "G(mut l, A)", "l.shown()", True),
    "a list": ("mut Vec<T>, T", "", "|mut l: Vec<T>, k: T| { l.push(k) }", 'var l: Vec<T> = [OF("start")]', "G(mut l, A)", "l[1].shown()", True),
    "a pair": ("mut (T, usize), T", "", "|mut l: (T, usize), k: T| { l.0 = k }", 'var l: (T, usize) = (OF("start"), 1)', "G(mut l, A)", "l.0.shown()", True),
    "out of a list": ("mut Option<T>, [T]", "", "|mut l: Option<T>, k: [T]| { l = Some(k[0]) }", "var l: Option<T> = None", "G(mut l, [A])", 'if l is Some(x) { x.shown() } else { "none" }', True),
    "out of a `mut`": ("mut Option<T>, mut Option<T>", "", "|mut l: Option<T>, mut k: Option<T>| { l = k }", "var l: Option<T> = None", "{ var m: Option<T> = Some(A); G(mut l, mut m) }", 'if l is Some(x) { x.shown() } else { "none" }', True),
    "the other way": ("T, mut Option<T>", "", "|k: T, mut l: Option<T>| { l = Some(k) }", "var l: Option<T> = None", "G(A, mut l)", 'if l is Some(x) { x.shown() } else { "none" }', True),
    "by a function": ("mut Option<T>, T", "", "|mut l: Option<T>, k: T| { set(mut l, k) }", "var l: Option<T> = None", "G(mut l, A)", 'if l is Some(x) { x.shown() } else { "none" }', True),
    "by a method of a trait": ("mut Option<T>, T", "", "|mut l: Option<T>, k: T| { Putter { n: 1 }.put(mut l, k) }", "var l: Option<T> = None", "G(mut l, A)", 'if l is Some(x) { x.shown() } else { "none" }', True),
    "by a loop": ("mut Option<T>, T", "", "|mut l: Option<T>, k: T| { for x in [k] { l = Some(x) } }", "var l: Option<T> = None", "G(mut l, A)", 'if l is Some(x) { x.shown() } else { "none" }', True),
    "by a closure inside": ("mut Option<T>, T", "", "|mut l: Option<T>, k: T| { let f = || { l = Some(k) }; f() }", "var l: Option<T> = None", "G(mut l, A)", 'if l is Some(x) { x.shown() } else { "none" }', True),
    "through a pair": ("mut Option<T>, T", "", "|mut l: Option<T>, k: T| { let p = (k, 1usize); if p.1 == 1 { l = Some(p.0) } }", "var l: Option<T> = None", "G(mut l, A)", 'if l is Some(x) { x.shown() } else { "none" }', True),
    "by a match": ("mut Option<T>, T", "", "|mut l: Option<T>, k: T| { l = match l { Some(_) => l, None => Some(k) } }", "var l: Option<T> = None", "G(mut l, A)", 'if l is Some(x) { x.shown() } else { "none" }', True),
    "given back": ("T", " -> T", "|k: T| k", 'var l: T = OF("start")', "l = G(A)", "l.shown()", True),
    "the second given back": ("T, T", " -> T", "|k: T, m: T| m", 'var l: T = OF("start")', 'l = G(OF("start"), A)', "l.shown()", True),
    "the first given back": ("T, T", " -> T", "|k: T, m: T| k", 'var l: T = OF("start")', 'l = G(A, OF("start"))', "l.shown()", True),
    "given back in an option": ("T, usize", " -> Option<T>", "|k: T, n: usize| Some(k)", "var l: Option<T> = None", "l = G(A, 1)", 'if l is Some(x) { x.shown() } else { "none" }', True),
    "only looked at": ("mut Option<T>, T", "", "|mut l: Option<T>, k: T| { if k.shown().len == 0 { l = None } }", "var l: Option<T> = None", "G(mut l, A)", 'if l is Some(x) { x.shown() } else { "none" }', False),
    "a length": ("mut usize, T", "", "|mut l: usize, k: T| { l += k.shown().len }", "var l = 0usize", "G(mut l, A)", '"{l}"', False),
    "copied within": ("mut Vec<T>, T", "", "|mut l: Vec<T>, k: T| { let x = l[0]; l.push(x) }", 'var l: Vec<T> = [OF("start")]', "G(mut l, A)", "l[1].shown()", False),
    "what it took": ("mut Option<T>, usize", "", "|mut l: Option<T>, k: usize| { l = Some(took) }", "var l: Option<T> = None", "G(mut l, 1)", 'if l is Some(x) { x.shown() } else { "none" }', True),
    "what it took, given back": ("usize", " -> T", "|k: usize| took", 'var l: T = OF("start")', "l = G(1)", "l.shown()", True),
}
HOLDERS = {
    "itself": ("(move fn(ARGS)RET)", "CL", "(g)"),
    "a struct": ("Holds<T>", "Holds { c: CL }", "(g.c)"),
    "a struct in a struct": ("Two<T>", "Two { h: Holds { c: CL }, n: 1 }", "(g.h.c)"),
    "a tuple": ("(move fn(ARGS)RET, usize)", "(CL, 1)", "(g.0)"),
    "a list": ("Vec<move fn(ARGS)RET>", "{ var all: Vec<move fn(ARGS)RET> = []; all.push(CL); all }", "(g[0])"),
    "an option": ("Option<move fn(ARGS)RET>", "Some(CL)", "OPTION"),
    "an array": ("[move fn(ARGS)RET; 1]", "[CL]", "(g[0])"),
    "an object": ("any Does<T>", "Holds { c: CL }", "g.does"),
}
WAYS = {
    "given back": ("fn made<T: Text>(took: T) -> HOLDS needs Alloc { MADE }", "let g: HOLDS = made(TOOK); USE"),
    "given back by two": ("fn inner<T: Text>(took: T) -> HOLDS needs Alloc { MADE }\nfn made<T: Text>(took: T) -> HOLDS needs Alloc { inner(took) }", "let g: HOLDS = made(TOOK); USE"),
    "by a method": ("struct Me { n: usize }\nimpl Me { fn made<T: Text>(self, took: T) -> HOLDS needs Alloc { MADE } }", "let g: HOLDS = Me { n: 1 }.made(TOOK); USE"),
    "by a method of a trait": ("trait Makes<T> { fn made(self, took: T) -> HOLDS needs Alloc }\nstruct Me { n: usize }\nimpl<T: Text> Makes<T> for Me { fn made(self, took: T) -> HOLDS needs Alloc { MADE } }", "let g: HOLDS = Me { n: 1 }.made(TOOK); USE"),
    "by an object": ("trait Makes<T> { fn made(self, took: T) -> HOLDS needs Alloc }\nstruct Me { n: usize }\nimpl<T: Text> Makes<T> for Me { fn made(self, took: T) -> HOLDS needs Alloc { MADE } }", "let me: any Makes<TYPE> = Me { n: 1 }; let g: HOLDS = me.made(TOOK); USE"),
    "put into a `mut`": ("fn made<T: Text>(mut out: Vec<HOLDS>, took: T) needs Alloc { out.push(MADE) }", "var all: Vec<HOLDS> = []; made(mut all, TOOK); for g in all { USE }"),
    "to a callback": ("fn made<T: Text>(took: T, by: fn(HOLDS)) needs Alloc { by(MADE) }", "made(TOOK, |g: HOLDS| { USE })"),
    "to a method of a trait": ("trait By<T> { fn by(self, g: HOLDS) needs Alloc, Out }", None),
}


ADDRESSES = """struct Holds<T> { c: static fn(mut Option<T>, T) }
fn stores<T: Copy>(mut l: Option<T>, k: T) { l = Some(k) }
fn stores_far<T: Copy>(mut l: Option<T>, k: T) { set(mut l, k) }
fn stores_never<T: Copy>(mut l: Option<T>, k: T) { l = None }
"""
STORES = {"stores": True, "stores_far": True, "stores_never": False}
ITERATOR = "struct It<T> { n: usize, x: T }\nimpl<T: Copy> Iter<Holds<T>> for It<T> { fn next(mut self) -> Holds<T>? { if self.n == 0 { return None }; self.n -= 1; Some(Holds { c: SET }) } }"
DEFAULT = "impl<T: Copy> Default for Holds<T> { fn default() -> Holds<T> { Holds { c: SET } } }"
CONSTANT = "impl<T: Copy> Holds<T> { const X: Holds<T> = Holds { c: SET } }"
CALL = "(h.c)(mut l, OF(a))"
ROUTES = {
    "itself": ("", "let h: static fn(mut Option<T>, T) = SET; h(mut l, OF(a))"),
    "in a struct": ("", "let h: Holds<T> = Holds { c: SET }; " + CALL),
    "in a table": ("const TABLE: [static fn(mut Option<TYPE>, TYPE); 1] = [SET]", "TABLE[0](mut l, OF(a))"),
    "given back": ("fn made<T: Copy>(x: T) -> static fn(mut Option<T>, T) { SET }", "made(OF(\"\"))(mut l, OF(a))"),
    "given back by two": ("fn made<T: Copy>(x: T) -> static fn(mut Option<T>, T) { SET }\nfn again<T: Copy>(x: T) -> Holds<T> { Holds { c: made(x) } }", "let h = again(OF(\"\")); " + CALL),
    "in an enum": ("enum One<T> { A(static fn(mut Option<T>, T)), B }\nfn made<T: Copy>(x: T) -> One<T> { One.A(SET) }", "if made(OF(\"\")) is A(f) { f(mut l, OF(a)) }"),
    "in a list": ("fn made<T: Copy>(x: T) -> Vec<Holds<T>> needs Alloc { [1usize].iter().map(|i| Holds { c: SET }).collect() }", "let h = made(OF(\"\")); (h[0].c)(mut l, OF(a))"),
    "by a loop": (ITERATOR, "for h in (It { n: 1, x: OF(\"\") }) { " + CALL + " }"),
    "by a list of an iterator": (ITERATOR, "let h = (It { n: 1, x: OF(\"\") }).collect(); (h[0].c)(mut l, OF(a))"),
    "by what is skipped": (ITERATOR, "for h in (It { n: 1, x: OF(\"\") }).skip(0) { " + CALL + " }"),
    "by a loop in a function": (ITERATOR + "\nfn made<T: Copy>(x: T) -> Vec<Holds<T>> needs Alloc { var all: Vec<Holds<T>> = []; for h in (It { n: 1, x: x }) { all.push(h) }; all }", "let h = made(OF(\"\")); (h[0].c)(mut l, OF(a))"),
    "by a generator": ("fn made<T: Copy>(x: T) -> Iter<Holds<T>> { yield Holds { c: SET } }", "for h in made(OF(\"\")) { " + CALL + " }"),
    "by default": (DEFAULT, "let h: Holds<T> = Holds.default(); " + CALL),
    "by an option's default": (DEFAULT, "let o: Holds<T>? = None; let h = o.or_default(); " + CALL),
    "by default of a type": (DEFAULT + "\nfn made<X: Default>() -> X { X.default() }", "let h: Holds<T> = made(); " + CALL),
    "by an option's default in a function": (DEFAULT + "\nfn made<T: Copy>(x: T, o: Holds<T>?) -> Holds<T> { o.or_default() }", "let h = made(OF(\"\"), None); " + CALL),
    "by a copy": ("impl<T: Copy> Clone for Holds<T> { fn clone(self) -> Holds<T> { Holds { c: SET } } }", "let all: Vec<Holds<T>> = [Holds { c: stores_never }]; let h = all.clone(); (h[0].c)(mut l, OF(a))"),
    "a constant": (CONSTANT, "let h: Holds<T> = Holds<T>.X; " + CALL),
    "a constant in a function": (CONSTANT + "\nfn made<T: Copy>(x: T) -> Holds<T> { Holds<T>.X }", "let h = made(OF(\"\")); " + CALL),
    "a constant of a trait": ("trait Has<T> { const C: static fn(mut Option<T>, T) }\nstruct Me { n: usize }\nimpl<T: Copy> Has<T> for Me { const C: static fn(mut Option<T>, T) = SET }\nfn made<T: Copy>(x: T) -> static fn(mut Option<T>, T) { Me.C }", "made(OF(\"\"))(mut l, OF(a))"),
    "what a field has": ("struct Field<T: Copy> { c: static fn(mut Option<T>, T) = SET, x: T }", "let h: Field<T> = Field { x: OF(\"\") }; " + CALL),
    "what a field has in a function": ("struct Field<T: Copy> { c: static fn(mut Option<T>, T) = SET, x: T }\nfn made<T: Copy>(x: T) -> Field<T> { Field { x: x } }", "let h = made(OF(\"\")); " + CALL),
    "by an index": ("struct Row<T> { h: Holds<T> }\nimpl<T: Copy> Index<usize> for Row<T> { type Item = Holds<T>\n fn index(self, key: usize) -> view Holds<T> { self.h } }\nfn made<T: Copy>(x: T) -> Row<T> { Row { h: Holds { c: SET } } }", "let h = made(OF(\"\")); (h[0].c)(mut l, OF(a))"),
    "by an operator": ("struct Sum<T> { x: T }\nimpl<T: Copy> Add for Sum<T> { type Output = Holds<T>\n fn add(self, o: Sum<T>) -> Holds<T> { Holds { c: SET } } }", "let h = (Sum { x: OF(\"\") }) + Sum { x: OF(\"\") }; " + CALL),
    "by a trait without a value": ("trait Has<T> { fn made() -> Holds<T> }\nstruct Me { n: usize }\nimpl<T: Copy> Has<T> for Me { fn made() -> Holds<T> { Holds { c: SET } } }\nfn made<T: Copy, X: Has<T>>(x: X, y: T) -> Holds<T> { X.made() }", "let h = made(Me { n: 1 }, OF(\"\")); " + CALL),
    "to a method that knows the type": ("trait Runs { fn runs(self, mut l: Option<TYPE>, a: TYPE) }\nimpl Runs for Holds<TYPE> { fn runs(self, mut l: Option<TYPE>, a: TYPE) { (self.c)(mut l, a) } }\nfn made<T: Copy>(y: T, mut l: Option<TYPE>, a: TYPE) where Holds<T>: Runs { let h: Holds<T> = Holds { c: SET }; h.runs(mut l, a) }", "made(OF(\"\"), mut l, OF(a))"),
    "by a service": ("service Gives<T> { fn give() -> Holds<T> }\nstruct Me { n: usize }\nimpl<T: Copy> Gives<T> for Me { fn give(self) -> Holds<T> { Holds { c: SET } } }", "provide Gives<T> = Me { n: 1 }; let h: Holds<T> = Gives.give(); " + CALL),
}
SAID = ("not said", "said, but used wrongly", "said, and used rightly")


def said_in(args):
    parts = re.split(r", (?![^(\[]*[)\]])", args)
    into = next((i for i, a in enumerate(parts) if a.startswith("mut ")), None)
    if into is None or len(parts) < 2 or not re.search(r"\bT\b", parts[into]):
        return None
    named = lambda i, a: ("mut " if a.startswith("mut ") else "") + f"p{i}: " + a.removeprefix("mut ") + (f" from p{1 - into}" if i == into else "")
    return ", ".join(named(i, a) for i, a in enumerate(parts))


def cases():
    all_ = itertools.product(TYPES, BODIES, HOLDERS, WAYS, SAID)
    by_address = [(t, f, "an address", way, SAID[0]) for t, way, f in itertools.product(TYPES, ROUTES, STORES)]
    return by_address + [c for c in all_ if c[4] == SAID[0] or said_in(BODIES[c[1]][0]) and not c[1].startswith("what") and c[2] != "an object" and (c[4] != SAID[2] or "USE" in (WAYS[c[3]][1] or "") and WAYS[c[3]][1].endswith("; USE"))]


def program(case, k=""):
    of, body, holder, way, said = case
    if holder == "an address":
        helper, use = ROUTES[way]
        turn = re.sub(r"\bT\b", of, use).replace("SET", body).replace("OF(", TYPES[of] + "(")
        ends = 'let q = cut("qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq")\n    let result = if l is Some(x) { x.shown() } else { "none" }\n    Out.println("|{result.len + q.len - q.len} {result}|")'
        return HEAD + ADDRESSES + helper.replace("SET", body).replace("TYPE", of) + f"\nfn main() needs Out {{\n    provide Alloc = Heap {{}}\n    var l: Option<{of}> = None\n    for i in 0..1usize {{ let a = cut(\"abc and more\"); {turn} }}\n    {ends}\n}}\n"
    args, ret, closure, begin, call, seen, is_wrong = BODIES[body]
    holds, made, callee = HOLDERS[holder]
    helper, use = WAYS[way]
    closure = "move " + closure
    fill = lambda x: x.replace("HOLDS", holds).replace("MADE", made).replace("CL", closure).replace("ARGS", said_in(args) if said != SAID[0] else args).replace("RET", ret)
    at = lambda x: re.sub(r"\bT\b", of, x.replace("TYPE", of))
    named = call.replace("G(", "CALLEE(")
    if holder == "an option":
        inner = "if g is Some(f) { " + named.replace("CALLEE", "f") + " }"
    else:
        inner = named.replace("CALLEE", callee)
    inner = inner.replace("A", "OF(a)", 1) if re.search(r"\bA\b", inner) else inner
    turn = f"let a = cut(\"abc and more\"); {inner}"
    types = f"struct Holds<T> {{ c: move fn(ARGS)RET }}\nstruct Two<T> {{ h: Holds<T>, n: usize }}\n"
    objects = f"trait Does<T> {{ fn does(self, PARAMS){ret} }}\nimpl<T: Text> Does<T> for Holds<T> {{ fn does(self, PARAMS){ret} {{ (self.c)(NAMES) }} }}\n"
    split = re.split(r", (?![^(\[]*[)\]])", args)
    params = ", ".join(("mut " if a.startswith("mut ") else "") + f"p{i}: " + a.removeprefix("mut ") for i, a in enumerate(split))
    names = ", ".join(("mut " if a.startswith("mut ") else "") + f"p{i}" for i, a in enumerate(split))
    types += objects if holder == "an object" else ""
    types = fill(types)
    types = types.replace("PARAMS", params).replace("NAMES", names)
    is_inside = use is None
    if is_inside:
        use = "USE"
        helper += f"\nstruct Me {{ n: usize }}\nimpl By<TYPE> for Me {{ fn by(self, g: HOLDS) needs Alloc, Out {{ BEGIN }} }}\nfn made<T: Text, B: By<T>>(took: T, b: B) needs Alloc, Out {{ b.by(MADE) }}"
    took = 'OF("took")' if not body.startswith("what it took") else "OF(t)"
    if body.startswith("what it took"):
        use = use if is_inside else "let t = cut(\"abc and more\"); " + use
        turn = inner
    main = f"{begin}; for i in 0..1usize {{ {use.replace('USE', turn).replace('TOOK', took)} }}; let q = cut(\"qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq\"); let r = cut(\"rrrrrrrrrrrr\"); Out.println(\"|{{RESULT.len + q.len + r.len - q.len - r.len}} {{RESULT}}|\")"
    main = main.replace("; for i", "\n    for i").replace("; let q", "\n    let q").replace("; let r", "\n    let r").replace("; Out.", "\n    let result = SEEN\n    Out.").replace("RESULT", "result").replace("SEEN", seen)
    if said == SAID[2]:
        first = 'let a = cut("abc and more")'
        around = use.replace("USE", "").replace("TOOK", took)
        main = first + "; " + around + "\n    " + main.replace(first + "; ", "").replace(around, "")
    if is_inside:
        inside, main = at(fill(main)).replace("OF(", TYPES[of] + "("), f"let t = cut(\"abc and more\")\n    made({took}, Me {{{{ n: 1 }}}})".replace("{{", "{").replace("}}", "}")
        at_first, by, others = fill(helper).partition("impl By<")
        by, more, others = others.partition("\n")
        helper = at_first + "impl By<" + at(by).replace("BEGIN", inside.replace("\n    ", "; ")) + more + others
    main = at(fill(main)).replace("OF(", TYPES[of] + "(")
    return HEAD + types + fill(helper) + f"\nfn main() needs Out {{\n    provide Alloc = Heap {{}}\n    {main}\n}}\n".replace("{{", "{").replace("}}", "}")


def one(job):
    i, case = job
    text = program(case)
    path = KEEP / f"{i}.dream"
    path.write_text(text)
    env = {**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "text", "DREAM_CLOSES": "always", "DREAM_VERIFY": "1"}
    is_wrong = case[0] != "usize" and STORES[case[1]] if case[2] == "an address" else case[1] == "what it took" or case[0] != "usize" and case[4] != SAID[2] and (case[4] == SAID[1] or BODIES[case[1]][6]) and not (case[1] == "what it took, given back" and case[3] == "to a method of a trait")
    said = ""
    for mode in MODES:
        got = subprocess.run([DREAM, "run", mode, "--no-cache", str(path)], capture_output=True, text=True, errors="replace", env=env, timeout=120)
        said = got.stdout + got.stderr
        if re.search(r"error(\[|: | )?E05|error\[E05", said):
            return i, case, "wrong refused" if is_wrong else "RIGHT REFUSED", said
        if "error" in said:
            return i, case, "NO PROGRAM", said
        if is_wrong:
            return i, case, "WRONG ACCEPTED", said
        if got.returncode or not re.match(r"\|\d+ (none|start|\d+|abc and more!|took)\|", said):
            return i, case, "WRONG RESULT", said
    path.unlink()
    return i, case, "right right", said


def main():
    all_ = list(enumerate(cases()))
    if len(sys.argv) > 2 and sys.argv[1] == "show":
        print(program(all_[int(sys.argv[2])][1]))
        return
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    about = os.environ.get("ABOUT") or ""
    all_ = [x for x in all_ if x[0] % of == part and about in ", ".join(x[1])]
    KEEP.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        found = list(pool.map(one, all_))
    count = collections.Counter(x[2] for x in found)
    print(len(found), "programs:", dict(count))
    for kind in ("WRONG ACCEPTED", "WRONG RESULT", "RIGHT REFUSED", "NO PROGRAM"):
        those = [x for x in found if x[2] == kind]
        for k in range(5):
            if those:
                print(kind, dict(collections.Counter(x[1][k] for x in those)))
        texts = collections.defaultdict(list)
        for x in those:
            texts[(re.findall(r"error[^\n]*", x[3]) or [x[3][:60]])[0]].append(x[0])
        for text, ids in sorted(texts.items(), key=lambda x: -len(x[1]))[:int(os.environ.get("SHOW") or 6)]:
            print("   ", len(ids), ids[:4], repr(text[:170]))
    sys.exit(any(count[k] for k in ("WRONG ACCEPTED", "WRONG RESULT", "NO PROGRAM")))


main()
