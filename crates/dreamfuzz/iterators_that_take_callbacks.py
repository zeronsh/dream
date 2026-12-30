import itertools
import os
import re

import what_tasks_show as base

HEAD = """use std.alloc.{Heap, SharedHeap}
use std.cores.Cores
use std.task.{Io, TaskIo}

struct Named { name: String, all: Vec<u64>, n: u64 }
struct Kept<I> { it: I, n: usize }
@noinline fn one() -> usize { 1 }
@noinline fn made(n: u64) -> Vec<u64> needs Alloc { [n, n + 1, n + 2, n + 3] }
@noinline fn text(n: u64) -> String needs Alloc { "a text with {n} in it, long enough to need a block" }
@noinline fn named(n: u64) -> Named needs Alloc { Named { name: text(n), all: made(n), n } }
@noinline fn maybe(n: u64) -> Option<Vec<u64>> needs Alloc { if n == 0 { None } else { Some(made(n)) } }
@noinline fn over(n: u64) -> bool needs Alloc { let (a, b, c) = (made(n), text(n), named(n)); a.len + b.len + c.all.len > 9 }
@noinline fn sum(a: [u64]) -> u64 { a.iter().sum() }
@noinline fn kept<I: Iter<u64>>(move it: I) -> Kept<I> { Kept { it: move it, n: 1 } }
"""
TAKES = {
    "a callback": ("", "move body: fn(usize) -> u64", "move "),
    "a lent callback": ("", "body: fn(usize) -> u64", ""),
    "a callback of an open type": ("<F: move fn(usize) -> u64>", "move body: F", "move "),
    "an owned callback": ("", "move body: move fn(usize) -> u64", "move "),
    "a list before the callback": ("", "move l: Vec<u64>, move body: fn(usize) -> u64", "move "),
    "a list after the callback": ("", "move body: fn(usize) -> u64, move l: Vec<u64>", "move "),
    "two callbacks": ("", "move body: fn(usize) -> u64, move other: fn(usize) -> u64", "move "),
    "a callback beside a lent one": ("", "move body: fn(usize) -> u64, other: fn(usize) -> u64", "move "),
}
YIELDS = {
    "in turns": "for i in 0..3usize { yield body(i) }",
    "one": "yield body(1)",
    "on a way": "for i in 0..3usize { if i != one() { yield body(i) } }",
    "none": "for i in 0..0usize { yield body(i) }",
    "without a call": "for i in 0..3usize { yield i as u64 }",
    "after a return": "if one() == 2 { return }; for i in 0..3usize { yield body(i) }",
    "by a closure": "let g = |i: usize| body(i) + 1; for i in 0..3usize { yield g(i) }",
    "by a map": "for x in (0..3usize).iter().map(|i| body(i)) { yield x }",
    "by another": "for x in deeperN(MV body) { yield x }",
}
TOOK = {
    "a list": ("let p = made(3)", "p[i]"),
    "a text": ("let p = text(3)", "p.len as u64 + i as u64"),
    "a struct": ("let p = named(3)", "p.all[i] + p.name.len as u64"),
    "a part of a struct": ("let p = named(3)", "p.all[i]"),
    "an option": ("let p = maybe(3)", "(match p { Some(a) => a[i], None => 0 })"),
    "a pair": ("let p = (made(3), text(4))", "p.0[i] + p.1.len as u64"),
    "two": ("let p = made(3); let q = text(4)", "p[i] + q.len as u64"),
    "a list and a number": ("let p = made(3); let n = one()", "p[i] + n as u64"),
    "a var": ("var p = made(3); p.push(9)", "p[i] + p.len as u64"),
    "a closure": ("let q = made(3); let p = move |i: usize| q[i]", "p(i)"),
    "a boxed closure": ("let q = made(3); let p: move fn(usize) -> u64 = move |i| q[i]", "p(i)"),
    "a view": ("let q = made(3); let p = q[..]", "p[i]"),
    "a number": ("let p = one()", "(p + i) as u64"),
    "nothing": ("let p = 0", "i as u64"),
    "a copy that it makes": ("let p = made(3)", "sum(p.clone()) + i as u64"),
}
MADE = {
    "here": ("", "move |i: usize| INNER"),
    "here, looking": ("", "|i: usize| INNER"),
    "by a name": ("let f = move |i: usize| INNER", "MV f"),
    "by a name that looks": ("let f = |i: usize| INNER", "MV f"),
    "in a branch": ("", "move |i: usize| if i == one() { INNER } else { 0 }"),
    "in a block": ("", "{ let k = one(); move |i: usize| INNER + k as u64 }"),
    "around another": ("let f = move |i: usize| INNER", "move |i: usize| f(i) + 1"),
}
ENDS = {
    "one of it": "var k = RUN; let r = k.next(); seen += r else { 0 }",
    "two of it": "var k = RUN; seen += k.next() else { 0 }; seen += k.next() else { 0 }",
    "never begun": "var k = RUN; seen += 1",
    "never begun, a let": "let k = RUN; seen += 1",
    "without a name": "let _ = RUN; seen += 1",
    "to its end": "for x in RUN { seen += x }",
    "to its end, by a name": "let k = RUN; for x in k { seen += x }",
    "to its end, moved": "let k = RUN; for x in move k { seen += x }",
    "left early": "for x in RUN { seen += x; if x != 0 { break } }",
    "left early, by a name": "let k = RUN; for x in k { seen += x; if x != 0 { break } }",
    "returned out of": "for x in RUN { if x == 1000 { return false }; seen += x }",
    "summed": "seen += RUN.sum()",
    "summed, by a name": "let k = RUN; seen += k.sum()",
    "collected": "let l: Vec<u64> = RUN.collect(); seen += l.len as u64",
    "mapped": "for x in RUN.map(|x| x + 1) { seen += x }",
    "mapped, moved": "for x in RUN.map(move |x| x + 1) { seen += x }",
    "mapped, by a name": "let k = RUN; for x in k.map(|x| x + 1) { seen += x }",
    "mapped, one of it": "var k = RUN.map(|x| x + 1); seen += k.next() else { 0 }",
    "a part of it": "for x in RUN.take(1) { seen += x }",
    "the first of it": "seen += RUN.next() else { 0 }",
    "beside another": "for (x, y) in RUN.zip(0..9usize) { seen += x + y as u64 }",
    "kept in a struct": "var k = kept(RUN); seen += k.it.next() else { 0 }",
    "kept in a struct, never begun": "let k = kept(RUN); seen += k.n as u64",
    "in an option": "var k = Some(RUN); if k is Some(mut it) { seen += it.next() else { 0 } }",
    "in turns": "for n in 0..3usize { var k = RUN; seen += k.next() else { 0 } }",
    "on a way": "if one() == 1 { var k = RUN; seen += k.next() else { 0 } }",
    "handed back": "var k = giveN(); seen += k.next() else { 0 }",
    "handed back, to its end": "for x in giveN() { seen += x }",
}


def cases():
    only = os.environ.get("CASES_WITH") or ""
    for case in itertools.product(TAKES, YIELDS, TOOK, MADE, ENDS):
        case = (*case, "TaskIo")
        if case[0] == "an owned callback" and case[3] in ("here, looking", "by a name that looks"):
            continue
        if re.search(only, " | ".join(case)):
            yield case


def line(i, case):
    takes, yields, took, made, ends, _ = case
    of, params, mv = TAKES[takes]
    make, inner = TOOK[took]
    before, closure = MADE[made]
    before, closure = [t.replace("INNER", inner).replace("MV ", mv) for t in (before, closure)]
    beside = {"a list before the callback": "made(8), CL", "a list after the callback": "CL, made(8)", "two callbacks": "CL, {}|i| i as u64".format("move "), "a callback beside a lent one": "CL, |i| i as u64"}.get(takes, "CL")
    run = f"way{i}({beside.replace('CL', closure)})"
    text = YIELDS[yields].replace("deeperN", f"deeper{i}").replace("MV ", mv)
    head = f"@noinline fn way{i}{of}({params}) -> Iter<u64> {{ {text} }} "
    if "deeper" in text:
        of, params, _ = TAKES[takes if takes in ("a callback", "a lent callback", "a callback of an open type", "an owned callback") else "a callback"]
        head = f"@noinline fn deeper{i}{of}({params}) -> Iter<u64> {{ for i in 0..3usize {{ yield body(i) }} }} " + head
    before = f"{make}; {before}" if before else make
    if "giveN" in ENDS[ends]:
        head += f"@noinline fn give{i}() -> Iter<u64> needs Alloc {{ {before}; {run} }} "
        before = "let z = 0"
    return head + f'fn p{i}() -> bool needs Io, Alloc {{ var seen = 0u64; {before}; {ENDS[ends].replace("RUN", run).replace("giveN", f"give{i}")}; over(3) && seen < 100000 }} test "m{i}" {{ {base.UNDER["TaskIo"]}; expect p{i}() }}'


base.HEAD, base.cases, base.line, base.body = HEAD, cases, line, lambda case: line(0, case)
base.is_fine = lambda c: False
if __name__ == "__main__":
    base.main()
