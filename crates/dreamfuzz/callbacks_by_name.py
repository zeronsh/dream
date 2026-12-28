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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-callbacks-by-name-"))
HEAD = """use std.alloc.{Arena, Heap}
use std.refs.Ref
trait Dup { fn dup(self) -> Self needs Alloc }
impl Dup for str { fn dup(self) -> str needs Alloc { "{self}!" } }
impl Dup for String { fn dup(self) -> String needs Alloc { "{self}!".to_string() } }
struct Pair<T> { a: T, n: u32 }
fn beside(n: u32) needs Out { provide Alloc = Arena(1.kib); let q = "qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq {n}"; Out.println(q) }
"""
CALL = "fn call[](c: FN, e: TY) { c(E) }"
RUNS = "struct Runs { n: u32 }\nimpl Runs {\n    fn run[](self, c: FN, e: TY) { c(E) }\n    fn run_later[](self, e: TY, c: FN) { self.run(c, E) }\n}"
HOLDS = "struct Holds[] { c: FN, n: u32 }\nimpl[] Holds<> { fn go(self, e: TY) { (self.c)(E) } }"
WAY = "enum Way[] { One(FN), None }"
DOES = "trait Does { fn does[](self, c: FN, e: TY) }\nimpl Does for Runs { fn does[](self, c: FN, e: TY) { c(E) } }"
PASS = {
    "call": ("c(D)",),
    "a helper": ("call(c, D)", CALL),
    "a helper that says it": ("call_from(c, D)", "fn call_from[](c: FN from e, e: TY) { c(E) }"),
    "two helpers": ("call_twice(c, D)", CALL, "fn call_twice[](c: FN, e: TY) { call(c, E) }"),
    "an open helper": ("call_any(c, D)", "fn call_any<G, F: move fn(TY)>(c: F, e: TY) { c(E) }"),
    "the other way round": ("call_first(D, c)", "fn call_first[](e: TY, c: FN) { c(E) }"),
    "a generator": ("for _ in call_turns(c, D) { }", "fn call_turns[](c: FN, e: TY) -> Iter<u32> { c(E); yield 1 }"),
    "on one way": ("call_when(c, D, true)", "fn call_when[](c: FN, e: TY, w: bool) { if w { c(E) } }"),
    "a pair of it": ("call_pair(c, (D, 1))", "fn call_pair[](c: FN, e: (TY, u32)) { c(e.0) }"),
    "one of a list": ("call_list(c, [D])", "fn call_list[](c: FN, e: [TY]) { for x in e { c(x) } }"),
    "what a callback gives": ("call_made(c, || D)", "fn call_made[](c: FN, e: fn() -> TY) { c(e()) }"),
    "what a callback gives with a name": ("{ let v = D; call_made(c, || v) }", "fn call_made[](c: FN, e: fn() -> TY) { c(e()) }"),
    "gives and calls": ("_ = told(c, D)", "fn told[](c: FN, e: TY) -> u32 { c(E); 1 }"),
    "a method": ("Runs { n: 1 }.run(c, D)", RUNS),
    "a method twice": ("Runs { n: 1 }.run_later(D, c)", RUNS),
    "a method of a trait": ("Runs { n: 1 }.does(c, D)", RUNS, DOES),
    "a method of any": ("does_any(Runs { n: 1 }, c, D)", RUNS, DOES, "fn does_any<G, R: Does>(r: R, c: FN, e: TY) { r.does(c, E) }"),
    "an object": ("{ let o: any DoesT<> = Runs { n: 1 }; o.does(c, D) }", RUNS, "trait DoesT[] { fn does(self, c: FN, e: TY) }\nimpl[] DoesT<> for Runs { fn does(self, c: FN, e: TY) { c(E) } }"),
    "a method of the value": ("(D).to(c)", "trait To { fn to(MODEself, c: fn(BYSelf)) }\nimpl[] To for TY { fn to(MODEself, c: fn(BYSelf)) { c(BYself) } }"),
    "a closure": ("call(|k| c(K), D)", "fn call[](c: PLAIN, e: TY) { c(E) }"),
    "a closure with a name": ("{ let g = |PARAM| c(K); g(D) }",),
    "a name": ("{ let g = c; g(D) }",),
    "a name for a helper": ("{ let g = c; call(g, D) }", CALL),
    "a field": ("{ let h = Holds { MOVEc, n: 1 }; (h.c)(D) }", HOLDS),
    "a field for a helper": ("{ let h = Holds { MOVEc, n: 1 }; call(h.c, D) }", HOLDS, CALL),
    "a method of its owner": ("{ let h = Holds { MOVEc, n: 1 }; h.go(D) }", HOLDS),
    "a closure that takes its owner": ("{ let g = |h: Holds<>| (h.c)(D); g(Holds { MOVEc, n: 1 }) }", HOLDS),
    "a closure that takes its owner and the value": ("{ let g = |h: Holds<>, e: TY| (h.c)(E); g(Holds { MOVEc, n: 1 }, D) }", HOLDS),
    "a callback that takes its owner and the value": ("lend(Holds { MOVEc, n: 1 }, D, |h, e| (h.c)(E))", HOLDS, "fn lend[](h: Holds<>, e: TY, by: fn(Holds<>, TY)) { by(h, e) }"),
    "an object of its owner": ("{ let h: any Sink<> = Holds { MOVEc, n: 1 }; h.go(D) }", HOLDS, "trait Sink[] { fn go(self, e: TY) }\nimpl[] Sink<> for Holds<> { fn go(self, e: TY) { (self.c)(E) } }"),
    "a method that makes one": ("Runs { n: 1 }.run_made(c, s)", "struct Runs { n: u32 }\nimpl Runs { fn run_made<T: Dup + Copy>(self, c: fn(T), s: T) needs Alloc { c(s.dup()) } }"),
    "its owner makes one": ("{ let h = Holds { MOVEc, n: 1 }; h.go_made(s) }", "struct Holds<T: Dup + Copy> { c: move fn(T), n: u32 }\nimpl<T: Dup + Copy> Holds<T> { fn go_made(self, s: T) needs Alloc { (self.c)(s.dup()) } }"),
    "a list": ("{ let l = [MOVEc]; l[0](D) }",),
    "a list for a helper": ("{ let l = [MOVEc]; call(l[0], D) }", CALL),
    "a loop": ("for g in [MOVEc] { call(g, D) }", CALL),
    "a tuple": ("{ let l = (MOVEc, 1); call(l.0, D) }", CALL),
    "a variant": ("{ let w: Way<> = Way.One(MOVEc); if w is One(g) { call(g, D) } }", WAY, CALL),
    "an option": ("{ let w = Some(MOVEc); if w is Some(g) { call(g, D) } }", CALL),
    "given back": ("call(same(MOVEc), D)", CALL, "fn same[](MOVEc: FN) -> FN { c }"),
    "a branch": ("if s_is { call(c, D) } else { call(c, D) }", CALL),
    "in a closure": ("{ let g = || call(c, D); g() }", CALL),
    "in an owned closure": ("{ let g = move || call(c, D); g() }", CALL),
    "a service": ("{ provide Serves = Plain {}; Serves.serve(c, D) }", "service Serves { fn serve(c: FN, e: TY) }\nstruct Plain {}\nimpl Serves for Plain { fn serve(self, c: FN, e: TY) { c(E) } }"),
    "each": ("[D].iter().each(c)",),
    "each with a closure": ("[D].iter().each(|k| c(K))",),
}
KINDS = {"fn": ("fn(P)", ""), "move fn": ("move fn(P)", "move "), "once": ("once fn(P)", "")}
FORMS = {
    "open": ("T", "T", "Dup + Copy", "", "PUSH(k)", '"abc and more {n}"', "str"),
    "open, not copied": ("T", "T", "Dup", "move ", "PUSH(move k)", '"abc and more {n}".to_string()', "String"),
    "open and lent": ("view T", "view T", "Dup", "", "PUSH(k)", '"abc and more {n}"', "view str"),
    "a text": ("str", "str", "", "", "PUSH(k)", '"abc and more {n}"', "str"),
    "an owned text": ("move String", "String", "", "move ", "PUSH(move k)", '"abc and more {n}".to_string()', "String"),
    "a pair": ("Pair<T>", "Pair<T>", "Dup + Copy", "", "PUSH(k.a)", '"abc and more {n}"', "str"),
    "a list": ("[T]", "[T]", "Dup + Copy", "", "PUSH(k[0])", '"abc and more {n}"', "str"),
}
WHEN = {
    "too short": "provide Alloc = Arena(1.kib); PASS",
    "too short, with a name": "provide Alloc = Arena(1.kib); let d = MADE; PASSD",
    "too short in a block": "{ provide Alloc = Arena(1.kib); PASS }",
    "long enough": "PASS",
    "long enough, with a name": "let d = MADE; provide Alloc = Arena(1.kib); PASSD",
    "long enough, given": "provide Alloc = Arena(1.kib); PASSS",
}


def every():
    borrowed = {"an object of its owner", "its owner makes one", "a field", "a field for a helper", "a method of its owner", "a list", "a list for a helper", "a loop", "a tuple", "a variant", "an option", "given back", "in an owned closure"}
    is_made = lambda f, k, p: not (k != "move fn" and p in borrowed or k == "move fn" and FORMS[f][-1] == "String" or p == "a service" and FORMS[f][2] or p in ("a method that makes one", "its owner makes one") and f != "open")
    return [(f, k, p, w) for f in FORMS for k in KINDS for p in PASS for w in WHEN if is_made(f, k, p) and not ("makes one" in p and ("with a name" in w or "given" in w))]


def program(case):
    form, kind, way, when = case
    param, t, bounds, by, back, value, got = FORMS[form]
    is_open = bool(bounds)
    taken = "move T" if form == "open, not copied" else param
    fn = KINDS[kind][0].replace("P", taken)
    moves = KINDS[kind][1]
    way, *helpers = PASS[way]
    plain = bounds.replace("Dup + ", "")
    generics = "T" + (": Copy" if "Copy" in plain else "") if is_open else ""

    def filled(x):
        x = x.replace("<G, ", f"<{generics}, " if is_open else "<").replace("[](", f"<{generics}>(" if is_open else "(").replace("[] ", f"<{generics}> " if is_open else " ").replace("<>", "<T>" if is_open else "")
        x = re.sub(r"(\W)e: TY", rf"\1{by}e: TY", x).replace("TY", t)
        x = re.sub(r"\bE\b", by + "e", x)
        x = x.replace("PLAIN", f"fn({taken})").replace("view FN", f"view {fn}").replace("PARAM", ("move k: " if by else "k: ") + t).replace("MODEself", by + "self").replace("BYSelf", by + "Self").replace("BYself", by + "self")
        x = re.sub(r"\bFN\b", fn, x)
        x = re.sub(r"\bK\b", by + "k", x)
        x = x.replace("MOVEc", moves + "c")
        return x.replace("|k|", "|move k|") if by else x
    way = filled(way)
    made = {"Pair<T>": "Pair { a: s.a.dup(), n: 2 }", "[T]": "[s[0].dup()]"}.get(t, "s.dup()")
    given = lambda d: re.sub(r"\bD\b", lambda _: d, way)
    text = WHEN[when].replace("PASSD", given(by + "d")).replace("PASSS", given(by + "s")).replace("PASS", given(made)).replace("MADE", made).replace("s_is", "w")
    own = f"<T: {bounds}>" if is_open else ""
    s = (by if "given" in when else "") + "s: " + t
    value = {"Pair<T>": f"Pair {{ a: {value}, n: 1 }}", "[T]": f"[{value}]"}.get(t, value)
    got = got.removeprefix("view ")
    if kind == "move fn":
        keep, take, show = f'let h: Ref<{got}> = Ref.new("start")', "move |K| h.set(ITEM)", "Out.println(\"|{h.get()}| {z.len}\")"
    else:
        keep, take, show = f"var h: Vec<{got}> = []", "|K| h.push(ITEM)", "Out.println(\"|{h[0]}| {z.len}\")"
    take = take.replace("K", "move k" if by else "k").replace("ITEM", back[5:-1])
    helpers = "\n".join(filled(h) for h in helpers)
    return HEAD + helpers + f"\nfn t{own}({moves}c: {fn}, {s}, w: bool) needs Alloc {{ {text} }}\nfn work(n: u32) needs Alloc, Out  {{\n    let x = {value}\n    {keep}\n    t({take}, {'move x' if s.startswith('move') else 'x'}, true)\n    beside(n)\n    let z = \"zzzzzzzzzzzzzzzzz {{n}}\".to_string()\n    {show}\n}}\nfn main() needs Out {{ provide Alloc = Heap {{}}; work(3) }}\n"


def one(job):
    i, case = job
    path = KEEP / f"{i}.dream"
    path.write_text(program(case))
    got = subprocess.run([DREAM, "run", "--interp", "--no-cache", str(path)], capture_output=True, stdin=subprocess.DEVNULL, env={**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short", "DREAM_CLOSES": "always"})
    said = (got.stdout + got.stderr).decode(errors="replace")
    codes = re.findall(r"\.dream:\d+:\d+: error (E\d+): (.*)", said)
    right = "|abc and more 3" in said
    if codes:
        what = "refused" if all(c[0].startswith("E05") for c in codes) else "no program"
    else:
        what = "right" if right else "WRONG"
    if what != "no program":
        path.unlink()
    return i, case, what, " ".join(next((c for c in codes if not c[0].startswith("E05")), codes[0])) if codes else re.sub(r"\s+", " ", said)[-70:]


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
    is_short = lambda x: x[1][3].startswith("too short")
    print(dict(collections.Counter((("too short " if is_short(x) else "long enough ") + x[2]) for x in found)))
    show = int(os.environ.get("SHOW") or 6)
    faults = [x for x in found if x[2] == "WRONG" or is_short(x) and x[2] == "right"]
    for name, those in (("ACCEPTED OR WRONG", faults), ("right refused", [x for x in found if not is_short(x) and x[2] == "refused"]), ("no program", [x for x in found if x[2] == "no program"])):
        print(name, len(those), dict(collections.Counter(x[1][:2] for x in those)))
        for what, n in collections.Counter(x[1][2] for x in those).most_common(40):
            print("   ", n, what, sorted({x[1][3] for x in those if x[1][2] == what})[:3], [x[0] for x in those if x[1][2] == what][:3], next(x[3] for x in those if x[1][2] == what)[:show * 25])
    if os.environ.get("KEEP_ALL"):
        pathlib.Path(os.environ["KEEP_ALL"]).write_text("\n".join(f"{x[0]} {x[1]} {x[2]}" for x in found))
    sys.exit(bool(faults))


if __name__ == "__main__":
    main()
