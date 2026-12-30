import itertools
import os
import pathlib
import re
import zlib

import every_flow as flow
import what_tasks_show as base

GENERIC = """fn on<T>(h: T, act: fn(T)) { act(h) }
@noinline fn on_far<T>(h: T, act: fn(T)) { act(h) }
fn on_in_turn<T>(h: T, act: fn(T)) { on(h, |o| act(o)) }
fn on_with<T, U>(h: T, move u: U, act: once fn(T, move U)) { act(h, move u) }
fn on_all<T>(l: [T], act: fn(T)) { for x in l { act(x) } }
fn on_pair<T, U>(h: (T, U), act: fn(T)) { act(h.0) }
fn on_perhaps<T>(h: Option<T>, act: fn(T)) { if h is Some(x) { act(x) } }
fn on_mut<T>(mut h: T, act: fn(mut T)) { act(mut h) }
@noinline fn on_mut_far<T>(mut h: T, act: fn(mut T)) { act(mut h) }
fn on_mut_in_turn<T>(mut h: T, act: fn(mut T)) { on_mut(mut h, |mut o| act(mut o)) }
fn on_mut_with<T, U>(mut h: T, move u: U, act: once fn(mut T, move U)) { act(mut h, move u) }
fn seen<T>(h: T) -> view T { h }
fn shown_once<T>(h: T) -> Iter<view T> { yield h }
struct Runs<T> { act: move fn(T) }
fn run_on<T>(r: Runs<T>, h: T) { (r.act)(h) }
trait Lends<T> { fn lend(self, act: fn(T)); fn lend_mut(mut self, act: fn(mut T)) }
impl<T> Lends<T> for Hold<T> { fn lend(self, act: fn(T)) { act(self.x) } fn lend_mut(mut self, act: fn(mut T)) { act(mut self.x) } }
fn by_a_lender<T, L: Lends<T>>(l: L, act: fn(T)) { l.lend(act) }
fn by_any_lender<T>(l: any Lends<T>, act: fn(T)) { l.lend(act) }
fn by_a_lender_mut<T, L: Lends<T>>(mut l: L, act: fn(mut T)) { l.lend_mut(act) }
fn by_any_lender_mut<T>(mut l: any Lends<T>, act: fn(mut T)) { l.lend_mut(act) }
trait Lent { type Item; fn lend_item(self, act: fn(Self.Item)); fn lend_item_mut(mut self, act: fn(mut Self.Item)) }
impl<T> Lent for Hold<T> { type Item = T
fn lend_item(self, act: fn(T)) { act(self.x) } fn lend_item_mut(mut self, act: fn(mut T)) { act(mut self.x) } }
fn by_item<L: Lent>(l: L, act: fn(L.Item)) { l.lend_item(act) }
fn by_item_mut<L: Lent>(mut l: L, act: fn(mut L.Item)) { l.lend_item_mut(act) }
trait Passes<T> { fn pass(self, h: T, act: fn(T)); fn pass_mut(self, mut h: T, act: fn(mut T)) }
impl<T> Passes<T> for Plain { fn pass(self, h: T, act: fn(T)) { act(h) } fn pass_mut(self, mut h: T, act: fn(mut T)) { act(mut h) } }
trait OnSelf { fn on_self(self, act: fn(Self)); fn on_self_mut(mut self, act: fn(mut Self)) }
impl<T> OnSelf for Hold<T> { fn on_self(self, act: fn(Hold<T>)) { act(self) } fn on_self_mut(mut self, act: fn(mut Hold<T>)) { act(mut self) } }
fn by_self<S: OnSelf>(s: S, act: fn(S)) { s.on_self(act) }
fn by_self_mut<S: OnSelf>(mut s: S, act: fn(mut S)) { s.on_self_mut(act) }
struct Kept<T: Owned> { lock: Lock<Option<T>>, n: usize }
"""
SERVICES = {
    "a service that is given it": "service Passer_Q { fn pass(h: H, act: fn(H)) } impl Passer_Q for Plain { fn pass(self, h: H, act: fn(H)) { act(h) } } ",
    "a service that has it": "service Lender_Q { fn lend(act: fn(H)); fn lend_mut(act: fn(mut H)) } impl Lender_Q for Hold<H> { fn lend(self, act: fn(H)) { act(self.x) } fn lend_mut(mut self, act: fn(mut H)) { act(mut self.x) } } ",
}
LOCKED = "q is Some(r) && LOOK(r)"
SHARED = {
    "a lock": ("Lock<Option<T>>", "Lock.new(None)", "P.change(|mut q| { q = Some(X) })", f"P.read(|q| {LOCKED})"),
    "a lock in a struct": ("Kept<T>", "Kept { lock: Lock.new(None), n: 1 }", "P.lock.change(|mut q| { q = Some(X) })", f"P.lock.read(|q| {LOCKED})"),
    "a lock in a list": ("Vec<Lock<Option<T>>>", "[Lock.new(None)]", "P[0].change(|mut q| { q = Some(X) })", f"P[0].read(|q| {LOCKED})"),
    "a lock in a pair": ("(usize, Lock<Option<T>>)", "(1usize, Lock.new(None))", "P.1.change(|mut q| { q = Some(X) })", f"P.1.read(|q| {LOCKED})"),
    "a channel": ("Channel<T>", "Channel.new(2)", "try P.send(X)", "((P.receive() else { None }) is Some(r) && LOOK(r))"),
    "a cell": ("Ref<Option<T>>", "Ref.new(None)", "P.set(Some(X))", "(P.get() is Some(r) && LOOK(r))"),
}
OPEN = {
    "an option": ("Option<T>", "None", "P = Some(X)", "(P is Some(r) && LOOK(r))"),
    "a list": ("Vec<T>", "[]", "P.push(X)", "(P.len == 1 && LOOK(P[0]))"),
    "a struct": ("Hold<Option<T>>", "Hold { x: None }", "P.x = Some(X)", "(P.x is Some(r) && LOOK(r))"),
    "a map": ("Map<usize, T>", "Map.new()", "P.insert(1, X)", "(P.get(1) is Some(r) && LOOK(r))"),
}
ALONE, HELD = ("let out: H = MADE", "out"), ("let out: Hold<H> = Hold { x: { let h: H = MADE; h } }", "out.x")
ROADS = {
    "as it is": (ALONE, "FILL(out)"),
    "a generic function": (ALONE, "on(out, |o| { FILL(o) })"),
    "a generic function far away": (ALONE, "on_far(out, |o| { FILL(o) })"),
    "two generic functions": (ALONE, "on_in_turn(out, |o| { FILL(o) })"),
    "a generic function with a named closure": (ALONE, "let act = |o: H| { FILL(o) }; on(out, act)"),
    "a closure with a type": (ALONE, "let act = |o: H| { FILL(o) }; act(out)"),
    "a closure in a struct": (ALONE, "let r: Runs<H> = Runs { act: move |o| { FILL(o) } }; (r.act)(out)"),
    "a closure in a struct, by a function": (ALONE, "let r: Runs<H> = Runs { act: move |o| { FILL(o) } }; run_on(r, out)"),
    "a generic function that shows it": (ALONE, "let o = seen(out); FILL(o)"),
    "an iterator that shows it": (ALONE, "for o in shown_once(out) { FILL(o) }"),
    "a method of a trait": (ALONE, "Plain {}.pass(out, |o| { FILL(o) })"),
    "a service that is given it": (ALONE, "Passer_Q.pass(out, |o| { FILL(o) })"),
    "a task": (ALONE, "Io.both(|| on(out, |o| { FILL(o) }), || {})"),
    "a slice of T": (("let out: Vec<H> = [{ let h: H = MADE; h }]", "out[0]"), "on_all(out, |o| { FILL(o) })"),
    "each": (("let out: Vec<H> = [{ let h: H = MADE; h }]", "out[0]"), "out.iter().each(|o| { FILL(o) })"),
    "a pair with T": (("let out: (H, usize) = ({ let h: H = MADE; h }, 1)", "out.0"), "on_pair(out, |o| { FILL(o) })"),
    "an option of T": (("let out: Option<H> = Some({ let h: H = MADE; h })", None), "on_perhaps(out, |o| { FILL(o) })"),
    "self of a trait": (HELD, "out.on_self(|o| { FILL(o.x) })"),
    "self of a trait, open": (HELD, "by_self(out, |o| { FILL(o.x) })"),
    "a field by a trait": (HELD, "out.lend(|o| { FILL(o) })"),
    "a field by a trait, open": (HELD, "by_a_lender(out, |o: H| { FILL(o) })"),
    "a field by any": (("let out: any Lends<H> = Hold { x: { let h: H = MADE; h } }", None), "out.lend(|o| { FILL(o) })"),
    "a field by any, open": (("let out: any Lends<H> = Hold { x: { let h: H = MADE; h } }", None), "by_any_lender(out, |o| { FILL(o) })"),
    "an associated type": (HELD, "out.lend_item(|o| { FILL(o) })"),
    "an associated type, open": (HELD, "by_item(out, |o| { FILL(o) })"),
    "a service that has it": (("provide Lender_Q = Hold { x: { let h: H = MADE; h } }", None), "Lender_Q.lend(|o| { FILL(o) })"),
}
LOOKS = {
    "an option of T": "on_perhaps(out, |o| { ok = SEEN })",
    "a field by any": "out.lend(|o| { ok = SEEN })",
    "a field by any, open": "out.lend(|o| { ok = SEEN })",
    "a service that has it": "Lender_Q.lend(|o| { ok = SEEN })",
}
M_ALONE, M_HELD = ("var out: H = MADE", "out"), ("var out: Hold<H> = Hold { x: { let h: H = MADE; h } }", "out.x")
MUT_ROADS = {
    "as it is": (M_ALONE, "FILL(out)"),
    "a generic function": (M_ALONE, "on_mut(mut out, |mut o| { FILL(o) })"),
    "a generic function far away": (M_ALONE, "on_mut_far(mut out, |mut o| { FILL(o) })"),
    "two generic functions": (M_ALONE, "on_mut_in_turn(mut out, |mut o| { FILL(o) })"),
    "a closure with a type": (M_ALONE, "let act = |mut o: H| { FILL(o) }; act(mut out)"),
    "a method of a trait": (M_ALONE, "Plain {}.pass_mut(mut out, |mut o| { FILL(o) })"),
    "self of a trait": (M_HELD, "out.on_self_mut(|mut o| { FILL(o.x) })"),
    "self of a trait, open": (M_HELD, "by_self_mut(mut out, |mut o| { FILL(o.x) })"),
    "a field by a trait": (M_HELD, "out.lend_mut(|mut o| { FILL(o) })"),
    "a field by a trait, open": (M_HELD, "by_a_lender_mut(mut out, |mut o: H| { FILL(o) })"),
    "a field by any": (("var out: any Lends<H> = Hold { x: { let h: H = MADE; h } }", None), "out.lend_mut(|mut o| { FILL(o) })"),
    "a field by any, open": (("var out: any Lends<H> = Hold { x: { let h: H = MADE; h } }", None), "by_any_lender_mut(mut out, |mut o| { FILL(o) })"),
    "an associated type": (M_HELD, "out.lend_item_mut(|mut o| { FILL(o) })"),
    "an associated type, open": (M_HELD, "by_item_mut(mut out, |mut o| { FILL(o) })"),
    "a service that has it": (("provide Lender_Q = Hold { x: { let h: H = MADE; h } }", None), "Lender_Q.lend_mut(|mut o| { FILL(o) })"),
}
VALUES = {"made there": ("", None), "taken by the closure": ("let a = V", "a"), "a function that gives it": ("", "same(V)")}
ENDS = {**flow.ENDS, "all in an arena": ("ALL", "provide Alloc = Arena {}; "), "all in a block": ("ALL", "")}
HOLDERS = {**{k: (v, ROADS) for k, v in SHARED.items()}, **{k: (v, MUT_ROADS) for k, v in OPEN.items()}}
KINDS = [(h, c) for h in HOLDERS for c in flow.CONTENTS if not ("lock" in h and c not in flow.NEW - {"a new cell", "a closure that owns"} or h == "a cell" and c not in flow.COPIED)]


def of_type(text, holder, content, name=""):
    t = flow.CONTENTS[content][2]
    h = re.sub(r"\bT\b", lambda _: t, HOLDERS[holder][0][0])
    text = re.sub(r"\bH\b", lambda _: h, re.sub(r"_Q\b", f"_q{name}", text))
    return re.sub(r"\bT\b", lambda _: t, text)


HEAD = flow.HEAD + GENERIC


def cases():
    only = os.environ.get("CASES_WITH") or ""
    for (holder, content), end, value in itertools.product(KINDS, ENDS, VALUES):
        if not flow.CONTENTS[content][0] and "after the owner" in end:
            continue
        for road in HOLDERS[holder][1]:
            for under in flow.UNDER:
                case = (road, holder, content, end, value, under)
                if re.search(only, " | ".join(case)):
                    yield case


def parts(case):
    road, holder, content, end, value, under = case
    (_, made, fill, seen), roads = HOLDERS[holder]
    (decl, name), text = roads[road]
    owner, v, _, look = flow.CONTENTS[content]
    before, x = VALUES[value]
    if value == "taken by the closure" and content not in flow.COPIED:
        before, x = "var a = Some(V)", '(a.take() else { panic("taken twice") })'
    before, x = before.replace("V", v), (x or "V").replace("V", v)
    kept, provide = ENDS[end]
    if under == "Marked":
        provide = re.sub(r"(Arena|Heap) \{\}", "Marked { heap: Heap {}, id: 2 }", provide)
    seen = re.sub(r"LOOK\((.*?)\)(?=$|\)| )", lambda m: look.replace("R", m[1], 1), seen)
    text = re.sub(r"FILL\((.*?)\)(?= \}|$|\))", lambda m: fill.replace("P", m[1]).replace("X", x), text)
    look = f"let ok = {seen.replace('P', name)}" if name else "var ok = false; " + LOOKS[road].replace("SEEN", seen.replace("P", "o"))
    decl = decl.replace("MADE", made)
    if "Passer_Q" in text:
        decl += "; provide Passer_Q = Plain {}"
    inner = [y for y in (owner, before) if y]
    if end.startswith("all"):
        parts = [provide.rstrip("; "), *inner, decl, text, "noise()", look, "ok"]
        out = "let ok = { " + "; ".join(p for p in parts if p) + " }"
    else:
        first, inner = (inner, []) if kept == "ALL" else (inner[:1], inner[1:]) if kept else ([], inner)
        inside = "; ".join(p for p in [provide.rstrip("; "), *inner, text] if p)
        out = "; ".join([*first, decl, "{ " + inside + " }", "noise()", look])
    name = f"{zlib.crc32(repr(case).encode()):x}"
    return [of_type(x, holder, content, name) for x in (SERVICES.get(road, ""), out)]


def body(case):
    return parts(case)[1]


def line(i, case):
    fn, text = parts(case)
    return f'{fn}test "m{i}" {{ {flow.UNDER[case[-1]]}; {text}; expect ok }}'


def is_expected(case):
    road, holder, content, end, value, _ = case
    if end.startswith("all"):
        return True
    if holder in ("a list", "a map") and "arena" in end:
        return False
    is_made_there = end == "an arena after all" and value == "taken by the closure"
    if content in flow.NEW:
        return end == "a block" or is_made_there
    if content in ("a list of views", "a view and an owner", "a closure over a view", "a view behind any"):
        return end == "a block after the owner" or is_made_there
    return "after" in end


REFUSED = set(pathlib.Path(__file__).with_suffix(".refused").read_text().split("\n"))


def is_fine(case):
    return is_expected(case) and " | ".join(case[:3]) not in REFUSED


if __name__ == "__main__":
    base.UNDER, base.HEAD, base.cases, base.body, base.is_fine, base.is_expected = flow.UNDER, HEAD, cases, body, is_fine, is_expected
    base.line = line
    base.SILENT = None
    base.KEEP.mkdir(parents=True, exist_ok=True)
    (base.KEEP / "marked.dream").write_text(flow.OWN)
    base.main()
