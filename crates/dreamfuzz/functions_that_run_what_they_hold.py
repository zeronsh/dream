import os
import pathlib
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

DREAM = os.environ.get("DREAM", "dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-functions-that-run-"))
HEAD = 'use std.alloc.Arena\nstruct Holds<F> { f: F, n: usize }\n@noinline fn over(k: u64) -> u64 needs Alloc { let a = [k; 40]; let b: Vec<u64> = [k, k]; var s = b[1]; for x in a { s += x }; s }\n'
BODY = 'move |_: usize| BODY'
WAYS = {
    'plain': ('fn way<U, F: move fn(usize) -> U>(move h: Holds<F>) -> U { (h.f)(1) }', f'way(Holds {{ f: {BODY}, n: 1 }})'),
    'a trait method': ('struct R0 {}\ntrait Runs { fn go<U, F: move fn(usize) -> U>(self, move h: Holds<F>) -> U }\nimpl Runs for R0 { fn go<U, F: move fn(usize) -> U>(self, move h: Holds<F>) -> U { (h.f)(1) } }', f'R0 {{}}.go(Holds {{ f: {BODY}, n: 1 }})'),
    'a trait method, open': ('struct R0 {}\ntrait Runs { fn go<U, F: move fn(usize) -> U>(self, move h: Holds<F>) -> U }\nimpl Runs for R0 { fn go<U, F: move fn(usize) -> U>(self, move h: Holds<F>) -> U { (h.f)(1) } }\nfn by<T: Runs, U, F: move fn(usize) -> U>(t: T, move h: Holds<F>) -> U { t.go(move h) }', f'by(R0 {{}}, Holds {{ f: {BODY}, n: 1 }})'),
    'a method': ('struct R0 {}\nimpl R0 { fn go<U, F: move fn(usize) -> U>(self, move h: Holds<F>) -> U { (h.f)(1) } }', f'R0 {{}}.go(Holds {{ f: {BODY}, n: 1 }})'),
    'a method of an open type': ('struct R1<T> { t: T }\nimpl<T> R1<T> { fn go<U, F: move fn(T) -> U>(move self, move h: Holds<F>) -> U { (h.f)(self.t) } }', f'R1 {{ t: 1usize }}.go(Holds {{ f: {BODY}, n: 1 }})'),
    'an any that is generic': ('trait Runs { fn go<U, F: move fn(usize) -> U>(self, move h: Holds<F>) -> U }\nstruct R0 {}\nimpl Runs for R0 { fn go<U, F: move fn(usize) -> U>(self, move h: Holds<F>) -> U { (h.f)(1) } }\nfn by<U, T: Runs, F: move fn(usize) -> U>(t: T, move h: (F, usize)) -> U { let (f, n) = move h; t.go(Holds { f: move f, n }) }', f'by(R0 {{}}, ({BODY}, 1))'),
    'through two': ('fn in2<U, F: move fn(usize) -> U>(move h: Holds<F>) -> U { (h.f)(1) }\nfn way<U, F: move fn(usize) -> U>(move h: (Holds<F>, usize)) -> U { let (a, n) = move h; in2(move a) }', f'way((Holds {{ f: {BODY}, n: 1 }}, 1))'),
    'by an opened type': ('fn way<T, U, F: move fn(T) -> U>(move h: Holds<F>, move t: T) -> U { (h.f)(t) }', f'way(Holds {{ f: {BODY}, n: 1 }}, 1usize)'),
    'a fn of a fn, written': ('fn way<U, G: move fn(usize) -> U, F: move fn(usize) -> G>(move h: Holds<F>) -> U { let g = (h.f)(1); g(1) }', f'way(Holds {{ f: move |_: usize| {BODY}, n: 1 }})'),
    'lent by itself': ('fn way<U, F: move fn(usize) -> U>(f: F) -> U { f(1) }', f'{{ let l = {BODY}; way(l) }}'),
    'lent struct': ('fn way<U, F: move fn(usize) -> U>(h: Holds<F>) -> U { (h.f)(1) }', f'{{ let l = Holds {{ f: {BODY}, n: 1 }}; way(l) }}'),
    'lent option': ('fn way<U, F: move fn(usize) -> U>(h: Option<F>) -> U { if h is Some(f) { return f(1) }; panic("") }', f'{{ let l = Some({BODY}); way(l) }}'),
    'a Vec in place': ('fn way<U, F: move fn(usize) -> U>(h: Vec<F>) -> U { (h[0])(1) }', f'{{ let l: Vec<_> = [{BODY}]; way(l) }}'),
    'a view of a struct': ('fn way<U, F: move fn(usize) -> U>(h: view Holds<F>) -> U { (h.f)(1) }', f'{{ let l = Holds {{ f: {BODY}, n: 1 }}; way(l) }}'),
    'three fns deep': ('fn way<U, I: move fn(usize) -> U, G: move fn(usize) -> I, F: move fn(usize) -> G>(move h: Holds<F>) -> U { let g = (h.f)(1); let i = g(1); i(1) }', f'{{ let a = {BODY}; let b = move |_: usize| a; way(Holds {{ f: move |_: usize| b, n: 1 }}) }}'),
    'a fn of a fn, outside': ('fn way<U, G: move fn(usize) -> U, F: move fn(usize) -> G>(move h: Holds<F>) -> U { let g = (h.f)(1); g(1) }', f'{{ let a = {BODY}; way(Holds {{ f: move |_: usize| a, n: 1 }}) }}'),
    'a Box': ('fn way<U, F: move fn(usize) -> U>(move h: Box<F>) -> U { (h.contents())(1) }', f'way(Box.new({BODY}))'),
    'a Vec': ('fn way<U, F: move fn(usize) -> U>(move h: Vec<F>) -> U { (h[0])(1) }', f'way([{BODY}])'),
    'a Vec, in turns': ('fn way<U, F: move fn(usize) -> U>(move h: Vec<F>) -> U { for f in h { return f(1) }; panic("") }', f'way([{BODY}])'),
    'a Vec, lent': ('fn way<U, F: move fn(usize) -> U>(h: [F]) -> U { (h[0])(1) }', f'{{ let l = [{BODY}]; way(l) }}'),
    'a Vec, mapped': ('fn way<U, F: move fn(usize) -> U>(h: [F]) -> Vec<U> needs Alloc { var out: Vec<U> = []; for f in h { out.push(f(1)) }; out }', f'{{ let l = [{BODY}]; var r = way(l); r.pop() else {{ panic("") }} }}'),
    'a pair of two': ('fn way<U, F: move fn(usize) -> U, G: move fn(usize) -> U>(move h: (F, G), a: bool) -> U { if a { (h.0)(1) } else { (h.1)(1) } }', f'way(({BODY}, {BODY}), q[0] == 7)'),
    'an enum': ('enum One<F> { No, Yes(F) }\nfn way<U, F: move fn(usize) -> U>(move h: One<F>) -> U { match h { Yes(f) => f(1), No => panic("") } }', f'way(One.Yes({BODY}))'),
    'a fn of a fn': ('fn way<U, G: move fn(usize) -> U, F: move fn(usize) -> G>(move h: Holds<F>) -> U { let g = (h.f)(1); g(1) }', f'way(Holds {{ f: {{ let g = {BODY}; move |_: usize| g }}, n: 1 }})'),
    'gives a closure': ('fn way<U, F: move fn(usize) -> U>(move h: Holds<F>) -> (move fn(usize) -> U) needs Alloc { move |i| (h.f)(i) }', f'{{ let g = way(Holds {{ f: {BODY}, n: 1 }}); g(1) }}'),
    'a pair out': ('fn way<U, F: move fn(usize) -> U>(move h: Holds<F>) -> (U, usize) { ((h.f)(1), 1) }', f'way(Holds {{ f: {BODY}, n: 1 }}).0'),
    'an option out': ('fn way<U, F: move fn(usize) -> U>(move h: Holds<F>) -> U? { Some((h.f)(1)) }', f'(way(Holds {{ f: {BODY}, n: 1 }}) else {{ panic("") }})'),
    'gives an option': ('fn way<U, F: move fn(usize) -> U?>(move h: Holds<F>) -> U { (h.f)(1) else { panic("") } }', f'way(Holds {{ f: move |_: usize| Some(BODY), n: 1 }})'),
    'by a callback': ('fn way<U, R, F: move fn(usize) -> U>(move h: Holds<F>, turn: fn(move U) -> R) -> R { turn((h.f)(1)) }', f'way(Holds {{ f: {BODY}, n: 1 }}, |x| x)'),
    'fails': ('struct Bad<U> { u: U }\nfn we<U, F: move fn(usize) -> U>(move h: Holds<F>) fails Bad<U> { fail Bad { u: (h.f)(1) } }', f'{{ let r = try we(Holds {{ f: {BODY}, n: 1 }}); match r {{ Err(move e) => e.u, Ok(_) => panic("") }} }}'),
    'a service, fn': ('service Runs { fn go<U, F: move fn(usize) -> U>(move h: Holds<F>) -> U from h }\nstruct R0 {}\nimpl Runs for R0 { fn go<U, F: move fn(usize) -> U>(self, move h: Holds<F>) -> U from h { (h.f)(1) } }', f'{{ provide Runs = R0 {{}}; Runs.go(Holds {{ f: {BODY}, n: 1 }}) }}'),
    'out of a once fn, a struct': ('fn way<U, F: move fn(usize) -> U>(g: once fn() -> Holds<F>) -> U { let h = g(); (h.f)(1) }', f'{{ let a = {BODY}; way(move || Holds {{ f: move a, n: 1 }}) }}'),
    'out of a once fn that lends': ('fn way<U, F: move fn(usize) -> U>(g: once fn() -> Holds<F>) -> U { let h = g(); (h.f)(1) }', f'{{ let a = {BODY}; way(|| Holds {{ f: move a, n: 1 }}) }}'),
    'out of a once fn, a name': ('fn way<U, F: move fn(usize) -> U>(g: once fn() -> Holds<F>) -> U { let h = g(); (h.f)(1) }', f'{{ let a = {BODY}; let g = move || Holds {{ f: move a, n: 1 }}; way(g) }}'),
    'out of a once fn, an option': ('fn way<U, F: move fn(usize) -> U>(g: once fn() -> Option<F>) -> U { let h = g(); if h is Some(f) { return f(1) }; panic("") }', f'{{ let a = {BODY}; way(move || Some(move a)) }}'),
    'out of a once fn, itself': ('fn way<U, F: move fn(usize) -> U>(g: once fn() -> F) -> U { let h = g(); h(1) }', f'{{ let a = {BODY}; way(move || move a) }}'),
    'out of a once fn, at once': ('fn way<U, F: move fn(usize) -> U>(g: once fn() -> F) -> U { (g())(1) }', f'{{ let a = {BODY}; way(move || move a) }}'),
    'out of a once fn, handed on in a list': ('fn runs<U, F: move fn(usize) -> U>(l: [F]) -> U { (l[0])(1) }\nfn way<U, F: move fn(usize) -> U>(g: once fn() -> F) -> U { let l = [g()]; runs(l) }', f'{{ let a = {BODY}; way(move || move a) }}'),
    'out of a once fn, a fn that gives it': ('fn way<U, F: move fn(usize) -> U, G: move fn(usize) -> F>(g: once fn() -> G) -> U { let h = g(); let f = h(1); f(1) }', f'way(move || move |_: usize| {BODY})'),
    'out of a once fn, a method': ('struct R0 {}\nimpl R0 { fn go<U, F: move fn(usize) -> U>(self, g: once fn() -> Holds<F>) -> U { (g().f)(1) } }', f'{{ let a = {BODY}; R0 {{}}.go(move || Holds {{ f: move a, n: 1 }}) }}'),
    'out of a once fn, a trait': ('struct R0 {}\ntrait Runs { fn go<U, F: move fn(usize) -> U>(self, g: once fn() -> F) -> U }\nimpl Runs for R0 { fn go<U, F: move fn(usize) -> U>(self, g: once fn() -> F) -> U { let h = g(); h(1) } }', f'{{ let a = {BODY}; R0 {{}}.go(move || move a) }}'),
    'taken out of an option': ('fn way<U, F: move fn(usize) -> U>(mut l: Option<F>) -> U { let f = l.take() else { panic("") }; f(1) }', f'{{ let a = {BODY}; var k = Some(move a); way(mut k) }}'),
    'by a macro': ('macro shut(input: Tokens) -> Code { quote { move |_: usize| $input } }\nfn way<U, F: move fn(usize) -> U>(move h: Holds<F>) -> U { (h.f)(1) }', f'way(Holds {{ f: shut! {{ BODY }}, n: 1 }})'),
    'by a macro, out of a once fn': ('macro held(input: Tokens) -> Code { quote { move || Holds { f: move $input, n: 1 } } }\nfn way<U, F: move fn(usize) -> U>(g: once fn() -> Holds<F>) -> U { let h = g(); (h.f)(1) }', f'{{ let a = {BODY}; way(held! {{ a }}) }}'),
}
GIVES = {
    "a view of its own": ("p[..]", "[u64]", "let p = [q[0], q[1]]; ", "v[0]", False),
    "a view of what stays": ("part", "[u64]", "let part = q[..]; ", "v[0]", True),
    "a number": ("p[0]", "u64", "let p = [q[0], q[1]]; ", "v", True),
    "a view of its list": ("p[..]", "[u64]", "let p: Vec<u64> = [q[0], q[1]]; ", "v[0]", False),
    "a view in its lists": ("p[0][..]", "[u64]", "let p: Vec<Vec<u64>> = [[q[0], q[1]].to_vec()]; ", "v[0]", False),
    "a number of its list": ("p[0]", "u64", "let p: Vec<u64> = [q[0], q[1]]; ", "v", True),
}
MEMORY = {"gives a closure": ("a view of what stays",), "a pair of two": ("a number of its list",)}

MADE = {
    "a list it makes": ("[p[0], p[1]].to_vec()", "Vec<u64>", "v[0]"),
    "a text it makes": ("\"{p[0]}\".to_string()", "String", "if v == \"7\" { 7u64 } else { 0 }"),
}
SERVICE = 'service Makes<U> { fn make(p: [u64; 2]) -> U }\nstruct R0 {}\nimpl Makes<RET> for R0 { fn make(self, p: [u64; 2]) -> RET needs Alloc { BODY } }\n'
ONE = SERVICE + "fn way<U>(p: [u64; 2]) -> U needs Makes<U> { Makes<U>.make(p) }"
BESIDE = SERVICE + "fn way<U>(p: [u64; 2], f: fn() -> U, a: bool) -> U needs Makes<U> { if a { Makes<U>.make(p) } else { f() } }"
BY_SERVICES = {
    "a service with a type": (ONE, "way<RET>(p)"),
    "a service with a type, beside a fn": (BESIDE, 'way<RET>(p, || panic(""), p[1] == 8)'),
    "a service with a type that ends": (ONE, "{ provide Makes<RET> = R0 {}; way<RET>(p) }"),
    "a service with a type that ends, beside a fn": (BESIDE, '{ provide Makes<RET> = R0 {}; way<RET>(p, || panic(""), p[1] == 8) }'),
}
LEAVES = {
    "a for, by return": ("RET", "for x in q { let p = [x, q[1]]; return CALL }; panic(\"\")", True),
    "a for, named": ("RET", "for x in q { let p = [x, q[1]]; let r = CALL; return r }; panic(\"\")", True),
    "a for, by break": ("RET", "var r: RET = NONE; for x in q { let p = [x, q[1]]; r = CALL; break }; r", True),
    "a while": ("RET", "var i = 0; while i < 2 { let p = [q[i], q[1]]; i += 1; return CALL }; panic(\"\")", True),
    "a loop in a for": ("RET", "for x in q { let p = [x, q[1]]; loop { if p[0] > 0 { return CALL } } }; panic(\"\")", True),
    "a match in a for": ("RET", "for x in q { let p = [x, q[1]]; match x { 0 => {}, _ => return CALL } }; panic(\"\")", True),
    "a ? in a for": ("RET?", "for x in q { let p = [x, q[1]]; let r = Some(CALL)?; return Some(move r) }; None", True),
    "a closure": ("RET", "let go = |k: u64| { for x in q { let p = [x, k]; if x > 0 { return CALL } }; panic(\"\") }; go(q[1])", True),
    "a list outside": ("RET", "var out: Vec<RET> = []; for x in q { let p = [x, q[1]]; out.push(CALL); break }; out.pop() else { panic(\"\") }", True),
    "a provide": ("RET", "let p = [q[0], q[1]]; provide Alloc = Arena.new(4096); CALL", False),
    "a provide, named": ("RET", "let p = [q[0], q[1]]; let r = { provide Alloc = Heap {}; CALL }; r", False),
}

TAKERS = {
    "by itself": ("move b: B", "b(t)", "way(C, L)"),
    "a name": ("move b: B", "b(t)", "{ let c = C; way(move c, L) }"),
    "a pair": ("move b: (B, usize)", "(b.0)(t)", "way((C, 1), L)"),
    "a struct": ("move b: Holds<B>", "(b.f)(t)", "way(Holds { f: C, n: 1 }, L)"),
    "an option": ("move b: Option<B>", "{ if b is Some(f) { return f(t) }; panic(\"\") }", "way(Some(C), L)"),
    "a struct that is lent": ("b: Holds<B>", "(b.f)(t)", "{ let c = Holds { f: C, n: 1 }; way(c, L) }"),
    "a list that is lent": ("b: [B]", "b[0](t)", "{ let c = [C]; way(c, L) }"),
    "a view": ("b: view Holds<B>", "(b.f)(t)", "{ let c = Holds { f: C, n: 1 }; way(c, L) }"),
    "a struct in a struct": ("move b: Holds<Holds<B>>", "(b.f.f)(t)", "way(Holds { f: Holds { f: C, n: 1 }, n: 1 }, L)"),
    "a struct with a number": ("move b: Holds<B>", "{ if b.n > 5 { panic(\"\") }; (b.f)(t) }", "way(Holds { f: C, n: 1 }, L)"),
    "a struct, in a closure": ("move b: Holds<B>", "{ let r = || (b.f)(t); r() }", "way(Holds { f: C, n: 1 }, L)"),
    "a struct, named": ("move b: Holds<B>", "{ let g = b.f; g(t) }", "way(Holds { f: C, n: 1 }, L)"),
    "a fn that gives it": ("move b: G", "{ let g = b(); g(t) }", "way(move || C, L)"),
    "a fn in a pair that gives it": ("move b: (G, usize)", "{ let g = (b.0)(); g(t) }", "way((move || C, 1), L)"),
}
SAYS_TOO_LITTLE = ("by itself", "an option", "a struct that is lent", "a list that is lent", "a view", "a struct, named", "a fn that gives it", "a fn in a pair that gives it")
TAKES = {
    "what it is given": ("T", "move |v: [u64]| v[0..2]", "l[..]", True),
    "a view of it": ("view T", "move |v: view Vec<u64>| v[..]", "l", False),
    "a number of it": ("view T", "move |v: view Vec<u64>| v[0]", "l", True),
}
STAYS = {
    "ends before": ("{ let l: Vec<u64> = [q[0], q[1]]; CALL }", False),
    "stays": ("CALL", True),
    "is its own": ("CALL", False),
}


def showing(way, takes, stays):
    (param, run, call), (taken, closure, given, _), (block, _) = TAKERS[way], TAKES[takes], STAYS[stays]
    see = "s" if takes == "a number of it" else "s[0]"
    call = call.replace("L)", given + ")").replace("C", closure)
    gives = ", G: move fn() -> B" if ": G" in param or ": (G" in param else ""
    handed, own = "t: T", ""
    if stays == "is its own":
        handed, own, taken = "t: usize", "let t: Vec<u64> = [7, t as u64]; ", taken.replace("T", "[u64]" if taken == "T" else "Vec<u64>")
        call = call.replace(f"{given})", "8)")
        run = run.replace("(t)", "(t[..])" if taken == "[u64]" else "(t)")
    generics = "U" if stays == "is its own" else "T, U"
    return f'''{HEAD}fn way<{generics}, B: move fn({taken}) -> U{gives}>({param}, {handed}) -> U needs Alloc {{ {own}{run} }}
@noinline fn shown(q: [u64; 2]) -> u64 needs Alloc {{ let l: Vec<u64> = [q[0], q[1]]; let s = {block.replace("CALL", call)}; let o = over(3); {see} + o * 0 }}
fn main() needs Out {{ provide Alloc = Heap {{}}; Out.println("{{shown([7, 8])}}") }}
'''


def is_shown_right(way, takes, stays):
    if takes == "a number of it":
        return True
    return STAYS[stays][1]


def leaving(way, gives, leaves):
    (function, call), (body, ret, see), (shape, block, _) = {**WAYS, **BY_SERVICES}[way], MADE[gives], LEAVES[leaves]
    of = lambda text: text.replace("CALL", call).replace("BODY", body).replace("RET", ret).replace("NONE", "[]" if ret != "String" else "\"\".to_string()")
    needs, provides = (of(", Makes<RET>"), of("provide Makes<RET> = R0 {}; ")) if way in BY_SERVICES and "provide" not in call else ("", "")
    open_it = " else { panic(\"\") }" if shape == "RET?" else ""
    return f'''{HEAD}{of(function)}
@noinline fn shown(q: [u64; 2]) -> {of(shape)} needs Alloc{needs} {{ {of(block)} }}
fn main() needs Out {{ provide Alloc = Arena.new(4096); {provides}let a = [7u64, 8]; let v = shown(a){open_it}; let o = over(3); let n = {see}; Out.println("{{n + o * 0}}") }}
'''


def program(way, gives, leaves):
    if way in TAKERS:
        return showing(way, gives, leaves)
    if leaves:
        return leaving(way, gives, leaves)
    (function, call), (body, ret, before, see, _) = WAYS[way], GIVES[gives]
    shows = " from q" if ret == "[u64]" else ""
    call = call.replace("BODY", body).replace("RET", ret)
    return f'''{HEAD}{function}
@noinline fn shown(q: [u64; 2]) -> {ret}{shows} needs Alloc {{ {before}{call} }}
fn main() needs Out {{ provide Alloc = Arena.new(4096); let a = [7u64, 8]; let v = shown(a); let o = over(3); Out.println("{{{see} + o * 0}}") }}
'''


def is_right_one(way, gives, leaves):
    if way in BY_SERVICES:
        return "that ends" not in way
    if way in TAKERS:
        return is_shown_right(way, gives, leaves)
    return LEAVES[leaves][2] if leaves else GIVES[gives][4] and gives not in MEMORY.get(way, ())


def one(case):
    at, (way, gives, leaves) = case
    file, is_right = KEEP / f"runs_{at}.dream", is_right_one(way, gives, leaves)
    file.write_text(program(way, gives, leaves))
    told = {**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short", "DREAM_VERIFY": "1"}
    seen = []
    for how in ("-O", "--debug", "--interp"):
        done = subprocess.run([DREAM, "run", "--no-cache", how, file], capture_output=True, text=True, env=told)
        refused = re.search(r"error (E\d{4})", done.stdout + done.stderr)
        seen.append(refused[1] if refused else done.stdout.strip() if done.returncode == 0 else "failed")
        if refused:
            break
    is_refused = seen[0] in ("E0500", "E0502", "E0503", "E0504", "E0505")
    is_said_too_little = is_refused and leaves == "stays" and gives == "a view of it" and way in SAYS_TOO_LITTLE
    fine = seen == ["7"] * 3 or is_said_too_little if is_right else is_refused
    return (way, gives, leaves), fine, seen, file


def main():
    KEEP.mkdir(parents=True, exist_ok=True)
    part, parts = map(int, os.environ.get("PART", "0/1").split("/"))
    every = [(way, gives, None) for way in WAYS for gives in GIVES] + [(way, gives, leaves) for way in [*WAYS, *BY_SERVICES] for gives in MADE for leaves in LEAVES] + [(way, takes, stays) for way in TAKERS for takes in TAKES for stays in STAYS]
    every = every[part::parts]
    with ThreadPoolExecutor(int(os.environ.get("JOBS") or os.cpu_count() or 4)) as pool:
        found = list(pool.map(one, enumerate(every)))
    wrong = [x for x in found if not x[1]]
    for case, _, seen, file in wrong:
        print("WRONG", " | ".join(filter(None, case)), "|", seen, file)
    print(f"{len(found)} programs, {sum(is_right_one(*x[0]) for x in found)} right ones, {len(wrong)} not as they should be")
    sys.exit(bool(wrong) or not found)


if __name__ == "__main__":
    main()
