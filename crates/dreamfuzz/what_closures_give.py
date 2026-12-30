import itertools
import os
import pathlib
import re

import what_tasks_show as base

HEAD = base.HEAD + """fn lent<T>(f: fn() -> T) -> T { f() }
fn boxed<T>(f: move fn() -> T) -> T { f() }
fn popt<T>(move l: Vec<move fn() -> T>) -> T { var l = move l; if l.pop() is Some(f) { f() } else { panic("none") } }
fn first<T>(l: [move fn() -> T]) -> T { l[0]() }
fn if_some<T>(o: Option<move fn() -> T>) -> T { if o is Some(f) { f() } else { panic("none") } }
fn of_pair<T>(o: (usize, move fn() -> T)) -> T { (o.1)() }
fn of_a_giver<T>(f: once fn() -> move fn() -> T) -> T { f()() }
fn all_given<T>(move l: Vec<move fn() -> T>) -> Vec<T> needs Alloc { var out: Vec<T> = []; for f in move l { out.push(f()) }; out }
impl<T> Sure<T> { fn give(self) -> T { (self.f)() } }
fn of_a_struct<T>(j: Sure<T>) -> T { j.give() }
"""
KINDS = {
    "with no type": ("let f = F", "f()"),
    "a move fn": ("let f: move fn() -> T = F", "f()"),
    "a move fn, twice": ("let f: move fn() -> T = F", "{ f(); f() }"),
    "a move fn of another": ("let g: move fn() -> move fn() -> T = move || { let h: move fn() -> T = F; h }", "g()()"),
    "a function that gives it": ("", "of_a_giver(|| { let h: move fn() -> T = F; h })"),
    "lent as fn": ("", "lent(F)"),
    "lent as move fn": ("", "boxed(F)"),
    "lent as fn by its name": ("let f = F", "lent(f)"),
    "taken as move fn": ("", "owned(F)"),
    "taken as fn": ("", "taken(F)"),
    "once": ("", "once_in(F)"),
    "a type parameter": ("", "(same(F))()"),
    "in a struct": ("let j: Sure<T> = Sure { f: F }", "(j.f)()"),
    "in a struct by a function": ("let j = sure(F)", "(j.f)()"),
    "in a list": ("let l: Vec<move fn() -> T> = [F]", "l[0]()"),
    "in a list, lent": ("let l: Vec<move fn() -> T> = [F]", "first(l)"),
    "in a list, by a view": ("let l: Vec<move fn() -> T> = [F]; let of = l[..]", "first(of)"),
    "in a list, by a loop": ("let l: Vec<move fn() -> T> = [F]", "{ var one: Option<T> = None; for f in l { one = Some(f()) }; match move one { Some(x) => x, None => panic(\"none\") } }"),
    "in an option, by a view": ("let o: Option<move fn() -> T> = Some(F); let of: view Option<move fn() -> T> = o", "if_some(of)"),
    "in a struct, lent": ("let j: Sure<T> = Sure { f: F }; let of: view Sure<T> = j", "(of.f)()"),
    "in a list, taken": ("", "popt([F])"),
    "in a list, all": ("", "{ var all = all_given([F]); all.remove(0) }"),
    "in an option": ("", "if_some(Some(F))"),
    "in a pair": ("", "of_pair((1usize, F))"),
    "by a method": ("let j: Sure<T> = Sure { f: F }", "j.give()"),
    "by a method, lent": ("let j: Sure<T> = Sure { f: F }", "of_a_struct(j)"),
    "its type written, a function": ("let f: move fn() -> T = F", "called_W(f)"),
    "its type written, in a list": ("let l: Vec<move fn() -> T> = [F]", "first_W(l)"),
    "its type written, in a list by a view": ("let l: Vec<move fn() -> T> = [F]; let of: view Vec<move fn() -> T> = l", "first_seen_W(of)"),
    "its type written, in a list taken": ("", "popt_W([F])"),
    "its type written, in a list, all": ("let l: Vec<move fn() -> T> = [F]", "{ var all = all_given_W(l); all.remove(0) }"),
    "its type written, in an option": ("let o: Option<move fn() -> T> = Some(F)", "if_some_W(o)"),
    "its type written, in an option by a view": ("let o: Option<move fn() -> T> = Some(F); let of: view Option<move fn() -> T> = o", "if_some_seen_W(of)"),
    "its type written, in a pair": ("let o: (usize, move fn() -> T) = (1usize, F)", "of_pair_W(o)"),
    "its type written, in a struct": ("let j: Sure<T> = Sure { f: F }", "of_a_struct_W(j)"),
    "its type written, in a struct in a list": ("let j: Vec<Sure<T>> = [Sure { f: F }]", "of_structs_W(j)"),
}
SAYS = base.SAYS
TEXT = "R == \"" + SAYS + "\""
WORDS = "used(3) != 0 && R[1] == 7"
GIVES = {
    "a number": ("t.len", "usize", f"r == {len(SAYS)}"),
    "a new text": ("text(7)", "String", TEXT.replace("R", "r")),
    "a copy": ("t.to_string()", "String", TEXT.replace("R", "r")),
    "a new list": ("[6u64, 7].to_vec()", "Vec<u64>", WORDS.replace("R", "r")),
    "new texts": ("{ let l: Vec<String> = [text(7)]; l }", "Vec<String>", TEXT.replace("R", "r[0]")),
    "a new text in an option": ("Some(text(7))", "Option<String>", f'r is Some(x) && x == "{SAYS}"'),
    "a new text in a pair": ("(1usize, text(7))", "(usize, String)", TEXT.replace("R", "r.1")),
    "a new text in a struct": ("Whole { name: text(7), more: [1usize] }", "Whole", TEXT.replace("R", "r.name")),
    "a view of a text": ("t[..]", "str", TEXT.replace("R", "r")),
    "a view of an array": ("p[..]", "[u64]", WORDS.replace("R", "r")),
    "a view of a list": ("q[..]", "[u64]", WORDS.replace("R", "r")),
    "a view in an option": ("Some(t[..])", "Option<str>", f'r is Some(x) && x == "{SAYS}"'),
    "a view in a struct": ("Of { t: t[..], n: 1 }", "Of", TEXT.replace("R", "r.t")),
    "a view in a list": ("[t[..]].to_vec()", "Vec<str>", TEXT.replace("R", "r[0]")),
    "a view and an owner": ("Two { own: text(8), t: t[..] }", "Two", TEXT.replace("R", "r.t")),
    "a view from outside": ("v", "str", TEXT.replace("R", "r")),
    "a view from outside in a pair": ("(text(8), v)", "(String, str)", TEXT.replace("R", "r.1")),
    "a closure that makes": ("{ let g: move fn() -> String = move || text(7); g }", "move fn() -> String", TEXT.replace("R", "r()")),
    "a closure that shows": ("{ let u = t.to_string(); let g: move fn() -> str = move || u[..]; g }", "move fn() -> str", TEXT.replace("R", "r()")),
    "a closure over a view": ("{ let g: move fn() -> str = move || v; g }", "move fn() -> str", TEXT.replace("R", "r()")),
}
WRITTEN = """fn called_W(f: move fn() -> T) -> T { f() }
fn first_W(l: [move fn() -> T]) -> T { l[0]() }
fn first_seen_W(l: view Vec<move fn() -> T>) -> T { l[0]() }
fn popt_W(move l: Vec<move fn() -> T>) -> T { var l = move l; if l.pop() is Some(f) { f() } else { panic("none") } }
fn all_given_W(l: [move fn() -> T]) -> Vec<T> needs Alloc { var out: Vec<T> = []; for f in l { out.push(f()) }; out }
fn if_some_W(o: Option<move fn() -> T>) -> T { if o is Some(f) { f() } else { panic("none") } }
fn if_some_seen_W(o: view Option<move fn() -> T>) -> T { if o is Some(f) { f() } else { panic("none") } }
fn of_pair_W(o: (usize, move fn() -> T)) -> T { (o.1)() }
fn of_a_struct_W(j: Sure<T>) -> T { (j.f)() }
fn of_structs_W(j: [Sure<T>]) -> T { (j[0].f)() }
"""
TYPES = sorted({t for _, t, _ in GIVES.values()})


def written(text, t):
    return re.sub(r"\bT\b", lambda _: t, re.sub(r"_W\b", f"_{TYPES.index(t)}", text))


HEAD += "".join(written(WRITTEN, t) for t in TYPES)
WHERE = {
    "here": "SETUP; let r = USE",
    "in a block": "let r = { SETUP; USE }",
    "in an arena": "let r = { provide Alloc = Arena {}; SETUP; USE }",
    "in a heap": "let r = { provide Alloc = Heap {}; SETUP; USE }",
    "made before the arena": "SETUP; let r = { provide Alloc = Arena {}; USE }",
    "in an arena and used there": "let ok = { provide Alloc = Arena {}; SETUP; let r = USE; noise(); LOOK }",
    "in a turn": "let r = loop { SETUP; break USE }",
    "in each turn": "var last: Option<T> = None; for _ in 0..2usize { SETUP; last = Some(USE) }; let r = match move last { Some(x) => x, None => panic(\"none\") }",
    "made before the turns": "SETUP; var last: Option<T> = None; for _ in 0..2usize { last = Some(USE) }; let r = match move last { Some(x) => x, None => panic(\"none\") }",
    "in a branch": "let r = if used(1) != 0 { SETUP; USE } else { panic(\"none\") }",
    "in a task": "let r = Io.wait(Io.spawn(move || { SETUP; USE }))",
    "in a task with an arena": "let r = Io.wait(Io.spawn(move || { provide Alloc = Arena {}; SETUP; USE }))",
}
NEW = {"a number", "a new text", "a copy", "a new list", "new texts", "a new text in an option", "a new text in a pair", "a new text in a struct"}


def cases():
    only = os.environ.get("CASES_WITH") or ""
    for under, where, gives, kind in itertools.product(base.UNDER, WHERE, GIVES, KINDS):
        case = (kind, gives, where, under)
        if (under == "TaskIo" or "task" in where) and re.search(only, " | ".join(case)):
            yield case


def body(case):
    kind, gives, where, _ = case
    setup, use = KINDS[kind]
    inner, t, seen = GIVES[gives]
    closure = "move || " + inner
    setup, use = [written(re.sub(r"\bF\b", lambda _: closure, x), t) for x in (setup, use)]
    text = WHERE[where]
    text = re.sub(r"\bT\b", lambda _: t, text)
    text = text.replace("SETUP; ", setup + "; " if setup else "").replace("USE", use).replace("LOOK", seen)
    own = "let t = text(7); let q: Vec<u64> = [6, 7]; let p = [6u64, 7]; let v = s[..]; "
    after = "" if "let ok" in text else f"; noise(); let ok = {seen}"
    return "let s = text(7); " + own + text + after


def is_fine(case):
    kind, gives, where, _ = case
    moves_an_owner = GIVES[gives][0].startswith("t.")
    if moves_an_owner and (where in ("in each turn", "made before the turns") or kind in ("in a list, all", "its type written, in a list, all", "a move fn of another")):
        return False
    if kind == "its type written, in a list, all" and where == "made before the arena":
        return gives == "a number"
    if where in ("in an arena", "in a heap", "in a task with an arena"):
        return gives == "a number"
    if where == "made before the arena" and not KINDS[kind][0]:
        return gives == "a number"
    return gives in NEW


SILENT = set(pathlib.Path(__file__).with_suffix(".silent").read_text().split("\n"))
base.HEAD, base.cases, base.body, base.is_fine, base.SILENT = HEAD, cases, body, is_fine, SILENT
if __name__ == "__main__":
    base.main()
