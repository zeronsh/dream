import itertools
import os
import re

import what_tasks_show as base

HEAD = base.HEAD.replace("use std.task", "use std.refs.Ref\nuse std.task") + """fn put<T>(mut l: Vec<T>, move x: T) needs Alloc { l.push(move x) }
service Counts { fn count() -> usize }
struct Last { x: str, seen: Ref<usize> }
impl Counts for Last { fn count(self) -> usize { self.x.len } }
impl Release for Last { fn release(mut self) { if self.x == "a text of its own: 7" { self.seen.set(self.seen.get() + 1) } } }
fn boxed<T>(f: move fn() -> T) -> T { f() }
@noinline fn eaten(move s: String) -> usize { s.len }
fn lent<T>(f: fn() -> T) -> T { f() }
fn given<T>(move f: fn() -> T) -> T { f() }
fn opened<T, F: move fn() -> T>(move f: F) -> T { f() }
fn inside<T>(move f: move fn() -> T) -> T { f() }
fn left<T>(move f: move fn() -> T) -> usize { 13 }
fn renamed<T>(move f: move fn() -> T) -> usize { let g = move f; 13 }
fn called<T>(move f: move fn() -> T) -> usize { let r = f(); 13 }
fn together<T>(move f: move fn() -> T, x: str) -> T needs Alloc { let own: String = "{x} and more of it"; let r = f(); if own.len > 3 { r } else { f() } }
"""
TEXT = f'(R == "{base.SAYS}")'
TOOK = {
    "a text": ("let t = text(7)", "", "t[..]"),
    "a list": ("let t: Vec<String> = [text(7), text(8)]", "", "t[0][..]"),
    "an array": ("let t = [text(7), text(8)]", "", "t[0][..]"),
    "a pair": ("let t = (text(7), text(8))", "", "t.0[..]"),
    "a closure": ("let t = text(7)", "let g = move || t[..]", "g()"),
    "a closure in a struct": ("let t = text(7)", "let g = sure(move || t[..])", "(g.f)()"),
    "a closure and a text": ("let t = text(7); let q = text(8)", "let g = move || t[..]", "(if q.len > 3 { g() } else { q[..] })"),
    "a closure that looks": ("let t = text(7)", "let g = || t[..]", "g()"),
    "a text beside one that is used up": ("let t = text(7); let q = text(8)", "", "{ _ = eaten(move q); t[..] }"),
    "a text beside one that is used up on a way": ("let t = text(7); let q = text(8)", "", "{ if used(1) != 0 { _ = eaten(move q) }; t[..] }"),
    "a text beside a field that is used up": ("let t = (text(7), text(8))", "", "{ _ = eaten(move t.1); t.0[..] }"),
    "a text beside one that a closure takes": ("let t = text(7); let q = text(8)", "", "{ let h = move || q.len; _ = h(); t[..] }"),
}
GIVES = {
    "a view": ("V", "str", TEXT, "z"),
    "a view in an option": ("Some(V)", "Option<str>", f'(R is Some(x) && x == "{base.SAYS}")', '(z else { "none" })'),
    "a view in a struct": ("Of { t: V, n: 1 }", "Of", TEXT.replace("R", "R.t"), "z.t"),
    "a closure": ("{ let v = V; move || v }", "", TEXT.replace("R", "R()"), "z()"),
    "a closure in a pair": ("{ let v = V; (move || v, 1) }", "", TEXT.replace("R", "(R.0)()"), "(z.0)()"),
}
MADE = {
    "a name": ("let f = F", "f()", "f", "f"),
    "a name with a type": ("let f: move fn() -> T = F", "f()", "f", "f"),
    "through a call": ("let j = sure(F)", "(j.f)()", "j.f", "j"),
    "in a struct": ("let j = Sure { f: F }", "(j.f)()", "j.f", "j"),
    "in a list": ("var l: Vec<move fn() -> T> = [F]", "l[0]()", "l.remove(0)", "l"),
    "straight into a call": ("", "given(F)", "", ""),
    "straight into an open call": ("", "opened(F)", "", ""),
    "straight into a call that boxes it": ("", 'together(F, "x")', "", ""),
    "in a pair": ("let p: (move fn() -> T, usize) = (F, 1)", "(p.0)()", "p.0", "p"),
}
AFTER = {
    "nothing": "",
    "is called twice": "let a = CALL; let b = CALL",
    "is called in turns": "for _ in 0..2usize { let a = CALL; assert LOOK(a) }",
    "is lent": "let a = lent(ONE)",
    "is lent as a move fn": "let a = boxed(ONE)",
    "is handed on": "_ = owned(move ONE)",
    "is handed on, on a way": "if used(1) != 0 { _ = owned(move ONE) }",
    "is handed on, on no way": "if used(1) == 0 { _ = owned(move ONE) }",
    "is given": "let a = given(move ONE)",
    "is given to an open one": "let a = opened(move ONE)",
    "is given in a box": "let a = inside(move ONE); assert LOOK(a)",
    "is given on a way": "if used(1) != 0 { let a = inside(move ONE); assert LOOK(a) }",
    "is given, and the view goes on": "var on: Vec<T> = []; if used(1) != 0 { on.push(together(move ONE, \"x\")) }; for a in on { assert LOOK(a) }",
    "is given and left": "let n = left(move ONE); assert n == 13",
    "is given and left on a way": "if used(1) != 0 { let n = left(move ONE); assert n == 13 }",
    "is given, renamed and left": "let n = renamed(move ONE); assert n == 13",
    "is given and called there": "let n = called(move ONE); assert n == 13",
    "is given in a heap and left": "{ provide Alloc = Heap {}; let n = left(move ONE); noise(); assert n == 13 }",
    "is given in a heap": "{ provide Alloc = Heap {}; let a = inside(move ONE); noise(); assert LOOK(a) }",
    "is given in a heap on a way": "if used(1) != 0 { provide Alloc = Heap {}; noise(); { let a = together(move ONE, \"x\"); noise(); assert LOOK(a) } }",
    "is given, and a heap comes": "let a = inside(move ONE); { provide Alloc = Heap {}; noise() }; assert LOOK(a)",
    "gets another name": "let h = move ONE; let a = h()",
    "gets a type": "let h: move fn() -> T = move ONE; let a = h()",
    "ends in a block": "{ let h: move fn() -> T = move ONE }",
    "goes into an option": "let o = Some(move ONE)",
    "goes into a list": "let m = [move ONE]",
    "goes through a function": "let h = same(move ONE)",
    "its holder moves": "let h = move ALL",
    "its holder moves into a list": "let h = [move ALL]",
    "its holder ends in a block": "{ let h = move ALL }",
    "in another closure": "let h = || CALL; let a = h()",
    "in another that takes it": "let h = move || CALL; let a = h()",
    "in another that is handed on": "_ = owned(move || CALL)",
    "in another in a struct": "let h = sure(move || CALL); let a = (h.f)()",
    "in a task": "let n = Io.wait(Io.spawn(move || { let a = CALL; if LOOK(a) { 1usize } else { 0 } })); assert n == 1",
}
WHERE = {
    "here": "TOOK; MADE; SEEN; noise(); let ok = LOOK(z)",
    "read in a block": "TOOK; let ok = { MADE; SEEN; noise(); LOOK(z) }",
    "out of a block": "TOOK; let r = { MADE; SEEN; z }; noise(); let ok = LOOK(r)",
    "out of a branch": "TOOK; let r = if used(1) != 0 { MADE; SEEN; z } else { panic(\"none\") }; noise(); let ok = LOOK(r)",
    "in turns": "var ok = true; for _ in 0..2usize { TOOK; MADE; SEEN; noise(); ok = ok && LOOK(z) }",
    "out of a turn": "TOOK; let r = loop { MADE; SEEN; break z }; noise(); let ok = LOOK(r)",
    "in a heap": "TOOK; let ok = { provide Alloc = Heap {}; MADE; SEEN; noise(); LOOK(z) }",
    "in a block of a block": "OWN; let ok = { MORE; let r = { MADE; SEEN; z }; noise(); LOOK(r) }",
    "in a heap of a heap": "OWN; let ok = { provide Alloc = Heap {}; MORE; let n = { MADE; SEEN; noise(); LOOK(z) }; n }; noise()",
    "out by a var": "TOOK; var kept: Option<T> = None; { MADE; SEEN; kept = Some(z) }; noise(); let r = match move kept { Some(x) => x, None => panic(\"none\") }; let ok = LOOK(r)",
    "out by another name": "TOOK; var kept: Option<T> = None; { MADE; SEEN; let y = z; if used(1) != 0 { let (x, _) = (y, 1); kept = Some(x) } }; noise(); let r = match move kept { Some(x) => x, None => panic(\"none\") }; let ok = LOOK(r)",
    "out by a list": "TOOK; var kept: Vec<T> = []; { MADE; SEEN; kept.push(z) }; noise(); let r = kept[0]; let ok = LOOK(r)",
    "out by a function": "TOOK; var kept: Vec<T> = []; { MADE; SEEN; put(mut kept, z) }; noise(); let r = kept[0]; let ok = LOOK(r)",
    "out by a closure": "TOOK; var kept: Vec<T> = []; { let put_in = |x: T| kept.push(x); MADE; SEEN; put_in(z) }; noise(); let r = kept[0]; let ok = LOOK(r)",
    "out by a cell": "TOOK; let kept: Ref<Option<T>> = Ref.new(None); { MADE; SEEN; kept.set(Some(z)) }; noise(); let ok = match kept.get() { Some(r) => LOOK(r), None => false }",
    "out by a return": "TOOK; let go = || { MADE; SEEN; if used(1) != 0 { return z }; panic(\"none\") }; let r = go(); noise(); let ok = LOOK(r)",
    "out of a loop": "TOOK; let r = loop { if used(1) != 0 { MADE; SEEN; break z } }; noise(); let ok = LOOK(r)",
    "in a list before it": "TOOK; let ok = { var kept: Vec<T> = []; MADE; SEEN; kept.push(z); noise(); let r = kept[0]; LOOK(r) }",
    "in what looks when it ends": "TOOK; let seen: Ref<usize> = Ref.new(0); { MADE; SEEN; provide Counts = Last { x: TEXT(z), seen }; noise() }; let ok = seen.get() == 1",
    "all in a block": "let ok = { TOOK; MADE; SEEN; noise(); LOOK(z) }",
}
SEEN = {
    "before": "let z = CALL; AFTER",
    "behind": "AFTER; let z = CALL",
    "given": "AFTER; let z = given(move ONE)",
    "opened": "AFTER; let z = opened(move ONE)",
    "taken": "AFTER; let z = inside(move ONE)",
    "unseen": "AFTER",
    "taken on a way": "AFTER; let z = if used(1) != 0 { together(move ONE, \"x\") } else { panic(\"none\") }",
}
UNSEEN = ("nothing", "is lent", "is lent as a move fn", "is handed on", "is handed on, on a way", "is given to an open one", "is given and left", "is given and left on a way", "is given, renamed and left", "is given and called there", "is given in a heap and left")
STILL_THERE = ("nothing", "is called twice", "is called in turns", "is lent", "in another closure", "in another that takes it")


def cases():
    only = os.environ.get("CASES_WITH") or ""
    for under, seen, where, after, made, gives, took in itertools.product(("TaskIo",), SEEN, WHERE, AFTER, MADE, GIVES, TOOK):
        case = (made, after, took, where, seen, gives, under)
        if made == "in a list" and "ONE" in AFTER[after] and seen != "before":
            continue
        if seen not in ("before", "behind", "unseen") and after not in STILL_THERE:
            continue
        if seen == "unseen" and (after not in UNSEEN or re.search(r"\bz\b", WHERE[where].replace("LOOK(z)", ""))):
            continue
        if seen != "unseen" and "left" in after or seen != "unseen" and after == "is given and called there":
            continue
        if not MADE[made][2] and re.search("ONE|ALL", SEEN[seen] + AFTER[after]):
            continue
        if not GIVES[gives][1] and re.search(r"\bT\b|TEXT", MADE[made][0] + AFTER[after] + WHERE[where]):
            continue
        if re.search(only, " | ".join(case)):
            yield case


def body(case):
    made, after, took, where, seen, gives, _ = case
    make, call, one, whole = MADE[made]
    own, more, view = TOOK[took]
    seen_so = SEEN[seen] if after != "nothing" else re.sub("AFTER; |; AFTER", "", SEEN[seen])
    whole_of_it = own + "; " + more if more else own
    inner, t, look, as_text = GIVES[gives]
    closure = "move || " + inner.replace("V", view)
    text = WHERE[where].replace("TOOK", whole_of_it).replace("OWN", own).replace("MORE; ", more + "; " if more else "").replace("MADE; ", make + "; " if make else "").replace("SEEN", seen_so).replace("AFTER", AFTER[after])
    text = text.replace("LOOK(z)", "true") if seen == "unseen" else text
    text = text.replace("TEXT(z)", as_text).replace("CALL", call).replace("ONE", one).replace("ALL", whole)
    text = re.sub(r"\bF\b", lambda _: closure, text)
    text = re.sub(r"\bT\b", lambda _: t, text)
    return re.sub(r"LOOK\((\w+)\)", lambda m: look.replace("R", m[1]), text)


base.HEAD, base.cases, base.body, base.is_fine, base.SILENT = HEAD, cases, body, lambda case: False, frozenset()
if __name__ == "__main__":
    base.main()
