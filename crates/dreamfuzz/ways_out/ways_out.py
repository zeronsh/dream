import re, itertools
import closures as a
a.HEAD += """@noinline
fn bad(x: usize) -> usize fails u8 { if n(x) == 1 { fail 1u8 }
 x }
fn twice(f: fn() -> usize) -> usize { f() + f() }
fn thrice(f: once fn(usize) -> usize, x: usize) -> usize { f(x) }
fn oncef<E>(f: once fn() -> usize fails E, b: bool) -> usize fails E { if b { f()? } else { 7 } }
"""
W = {
 "an argument leaves": "Q(bad(1)?)", "an argument stays": "Q(bad(2)?)", "an argument returns": "Q(if n(1) == 1 { return 5 } else { 2 })", "an argument returns if": "Q(if n(1) == 0 { return 5 } else { 2 })",
 "a break as argument": "{ var s = 0usize; loop { s += Q(if n(1) == 1 { break } else { 2 }) }; s }", "a continue as argument": "{ var s = 0usize; for i in 0..1usize { s += Q(if n(i) == 0 { continue } else { 2 }) }; s }",
 "the call fails": "R()?", "the call may fail": "S()?", "the call fails, caught": "(R() else { 9 })", "the call may fail, caught": "(S() else { 9 })", "the call fails, tried": "(match try R() { Ok(x) => x, Err(_) => 9 })",
 "fails before": "plus(bad(1)?, T())", "fails after": "plus(T(), bad(1)?)", "returned": "{ return T() }", "returned if": "{ if n(1) == 1 { return T() }; 3 }", "returned if not": "{ if n(1) == 0 { return T() }; 3 }", "returned out of an argument": "plus(1, return T())",
 "a loop calls it": "{ let f = P; var s = 0usize; for _ in 0..2usize { s += f() }; s }", "a loop that may not call it": "{ let f = P; var s = 0usize; for _ in 0..n(0) { s += f() }; s }", "a loop breaks before it": "{ let f = P; var s = 0usize; loop { if n(1) == 1 { break }; s += f() }; s }", "a loop makes and breaks": "{ var s = 0usize; loop { s += T(); if n(1) == 1 { break } }; s }", "broken out of a loop": "loop { break T() }",
 "twice": "twice(P)", "a field called at once": "(Hold { f: P }.f)()", "a field, fails after": "plus((Hold { f: P }.f)(), bad(1)?)", "a field, an argument leaves": "(Hold { f: Q0 }.f)(bad(1)?)", "once, an argument leaves": "thrice(Q0, bad(1)?)", "once, an argument stays": "thrice(Q0, bad(2)?)", "once fails": "oncef(R0, n(1) == 1)?", "once may fail": "oncef(S0, n(1) == 1)?", "once not called may fail": "oncef(S0, n(1) == 0)?",
 "named, leaves before": "{ let f = P; let x = bad(1)?; f() + x }", "named, leaves after": "{ let f = P; let y = f(); bad(1)? + y }", "named, leaves in the call": "{ let f = Q0; f(bad(1)?) }", "in an if": "(if T() > 100 { 1 } else { 2 })", "in a match": "(match T() { 0 => 1, x => x })", "in a guard": "(match 1usize { _ if T() > 100 => 1, x => x })", "and": "(if n(1) == 0 && T() > 1 { 1 } else { 2 })", "or": "(if n(1) == 1 || T() > 1 { 1 } else { 2 })",
}
SH = {"same": "same(X)", "plain": "(X)", "kept": "kept(X)", "field": "(hold(X).f)", "twice same": "same(same(X))"}
WH = {"here": "MAKE; r += BODY", "inner heap": "MAKE; { provide Alloc = Heap {}; r += BODY }", "a function": "MAKE; r += CALL", "turns": "for _ in 0..2usize { MAKE; r += CALL }", "a closure": "MAKE; let whole = || BODY; r += (whole() else { 1000 })", "own inner": "MAKE; var b2 = [0usize; 3]; { provide Alloc = guard(mut b2); r += BODY }; r += b2[0] * 100000"}
B = {k: v for k, v in a.BODIES.items() if v and not k.startswith("a closure inside, no")}
B["a closure inside, no name"] = a.BODIES["a closure inside, no name"]
def cases():
    for c in itertools.product(a.TYPES, B, a.CAPS, [x + " / " + y for x in W for y in SH], ["a function", "turns", "inner heap", "own inner", "a closure"]): yield c
def text(i, case):
    ty, body, cap, handed, where = case
    way, sh = handed.split(" / ")
    T, make = a.TYPES[ty]; b = B[body].replace("_K", "_" + ty)
    second = "q" in re.findall(r"\bq3?\b", b) or "q3" in b
    make2 = f'; var q: String = "a second text of its own {{n(2)}}"; let q3 = Two {{ a: {a.S}, b: {a.S} }}; var keep: Vec<String> = []' if second else ""
    cx = cap.replace("||", "|x: usize|")
    F = {"P": f"{cap} {b}", "Q0": f"{cx} x + {b}", "R0": f"{cap} {{ if n(1) == 1 {{ fail 1u8 }}; {b} }}", "S0": f"{cap} {{ if n(1) == 0 {{ fail 1u8 }}; {b} }}"}
    if b.startswith(("if ", "loop", "{")): F["Q0"] = f"{cx} {{ let y = {b}; y + x }}"
    F["T"], F["Q"], F["R"], F["S"] = (SH[sh].replace("X", F[k]) for k in ("P", "Q0", "R0", "S0"))
    use = re.sub(r"\b(P|Q0|R0|S0|T|Q|R|S)\b", lambda m: F[m[1]] if m[1] in ("T","Q","R","S") else (F[m[1]] if sh == "plain" else SH[sh].replace("X", F[m[1]])), W[way])
    out = ""
    inner = {"inner heap": f"provide Alloc = Heap {{}}; {use}", "own inner": f"var b2 = [0usize; 3]; let z = {{ provide Alloc = guard(mut b2); {use} }}; z + b2[0] * 100000 + b2[1] * 10000000", "a closure": f"let whole = || {{ {use} }}; whole()?" if "?" in use or "fail" in use else f"let whole = || {{ {use} }}; whole()"}.get(where, use)
    out = f"fn with{i}(move t: {T}) -> usize needs Alloc fails u8 {{ if n(5) == 6 {{ fail 2u8 }}; {make2[2:]}{';' if second else ''} {inner} }}\n"
    call = f"r += (with{i}(move t) else {{ 1000 }})"
    w = f"for _ in 0..2usize {{ {make}; {call} }}" if where == "turns" else f"{make}; {call}"
    return out + f"fn c{i}() needs Out, Alloc {{ var b = [0usize; 3]; var r = 0usize; {{ provide Alloc = guard(mut b); {w} }}; Out.println(\"{i} {{r}} {{b:?}}\") }}\n"
a.cases = cases; a.text = text; a.BODIES = B
if __name__ == "__main__":
    import os, sys
    if len(sys.argv) > 1:
        table = dict(enumerate(cases()))
        wanted = [int(x) for x in sys.argv[1:]] if sys.argv[1] != "left_over" else [int(l.split(" ")[0]) for l in open(a.HERE / "left_over.txt")]
        kept = {i: table[i] for i in wanted}
        a.chosen = kept
    a.main()
