import itertools
import os
import re

import taken_over as base

HEAD = """
use std.task.{Io, TaskIo}

struct Few { a: usize, b: u8, c: usize }
impl Copy for Few {}
struct Held { f: move fn() -> usize, n: usize }
struct Loose<F> { f: F, n: usize }
struct Eats { f: move fn(move Vec<usize>) -> usize }

@noinline fn got(move f: move fn() -> usize) -> usize { f() }
@noinline fn fed(e: Eats) -> usize
    needs Alloc
{
    (e.f)([1, 2, 3])
}
@noinline fn eaten(move f: move fn(move Vec<usize>) -> usize) -> usize
    needs Alloc
{
    f([1, 2, 3])
}
@noinline fn asked(f: fn() -> usize) -> usize { f() }
@noinline fn given(move f: fn() -> usize) -> usize { f() }
@noinline fn once(move f: once fn() -> usize) -> usize { f() }
@noinline fn shown(move f: move fn() -> [usize]) -> usize { let r = f(); r[0] + r[r.len - 1] }
@noinline fn shown_long(move f: move fn() -> [usize]) -> usize {
    let r = f()
    let n = around(r[0])
    r[0] + r[r.len - 1] + n - around(r[0])
}
@noinline fn looked_at(f: fn() -> [usize]) -> usize { let r = f(); r[0] + r[r.len - 1] }
@noinline fn opened<F: move fn() -> usize>(move f: F) -> usize { f() }
@noinline fn first_run(move l: Vec<move fn() -> usize>) -> usize { l[0]() }
@noinline fn held(move h: Held) -> usize { (h.f)() + h.n - h.n }
@noinline fn boxed<F: move fn() -> usize>(move f: F) -> move fn() -> usize
    needs Alloc
{
    let g: move fn() -> usize = move || f()
    g
}
@noinline fn made_of(n: usize) -> move fn() -> usize
    needs Alloc
{
    let p = n
    let q = n + 1
    let f = move || p + q
    f
}
@noinline fn same(move f: move fn() -> usize) -> move fn() -> usize { f }
@noinline fn sent(c: Channel<move fn() -> usize> from f, move f: move fn() -> usize) -> usize
    needs Io
{
    c.send(move f) catch { _ => return 1 }
    0
}
@noinline fn set(mut into: move fn() -> usize, move f: move fn() -> usize) { into = move f }
@noinline fn swapped(mut into: Held, move f: move fn() -> usize) -> Held { let old = replace(mut into, Held { f: move f, n: 2 }); move old }
@noinline fn added<F: move fn() -> usize>(mut l: Vec<move fn() -> usize>, move f: F)
    needs Alloc
{
    l.push(move || f())
}
@noinline fn run_with<T>(f: fn() -> T) -> T { f() }
trait Runs { fn run(self) -> usize }
struct Runner { f: move fn() -> usize }
impl Runs for Runner { fn run(self) -> usize { (self.f)() } }
service Keeps { fn keep(move f: move fn() -> usize); fn run() -> usize }
struct Keeper { l: Option<move fn() -> usize> }
impl Keeps for Keeper {
    fn keep(mut self, move f: move fn() -> usize) { self.l = Some(move f) }
    fn run(self) -> usize { match self.l { Some(f) => f(), None => 0 } }
}
@noinline fn text() -> String
    needs Alloc
{
    "a text of its own {1usize}"
}
@noinline fn around(seed: usize) -> usize {
    provide Alloc = Heap {}
    var all: Vec<Vec<usize>> = []
    for n in 0..60usize { var l: Vec<usize> = Vec.with_capacity(n % 9 + 1); for _ in 0..n % 9 + 1 { l.push(seed + 77) }; all.push(move l) }
    var sum = 0usize
    for l in all { sum += l[0] }
    sum
}
fn beside(n: usize) -> Vec<Vec<usize>>
    needs Alloc
{
    var all: Vec<Vec<usize>> = []
    for k in 0..n { var l: Vec<usize> = Vec.with_capacity(k % 7 + 1); for _ in 0..k % 7 + 1 { l.push(k * 5 + n) }; all.push(move l) }
    all
}
fn harmed(all: Vec<Vec<usize>>) -> usize {
    var wrong = 0usize
    for (k, l) in all.iter().enumerate() { wrong += (l.len != k % 7 + 1) as usize; for x in l { wrong += (x != k * 5 + all.len) as usize } }
    wrong
}
"""
TAKES = {
    "nothing": ("", "11usize", 11),
    "one number": ("let p = one + 4", "p", 5),
    "two numbers": ("let p = one + 4; let q = one + 5", "p + q", 11),
    "three numbers": ("let p = one + 4; let q = one + 5; let r = one", "p + q + r", 12),
    "nine numbers": ("let p = one; let q = one + 1; let r = one + 2; let s = one + 3; let t = one + 4; let u = one + 5; let v = one + 6; let w = one + 7; let x = one + 8", "p + q + r + s + t + u + v + w + x", 45),
    "small numbers": ("let p = one as u8; let q = one as u32; let r = one as f64", "p as usize + q as usize + r as usize", 3),
    "a text of the program": ('let p = "a literal"', "p.len", 9),
    "two texts of the program": ('let p = "a literal"; let q = "another"', "p.len + q.len", 16),
    "three bytes": ("let p = Three { a: one as u8, b: 2, c: 3 }", "p.a as usize + p.c as usize", 4),
    "a small struct": ("let p = Few { a: one, b: 2, c: 3 }", "p.a + p.b as usize + p.c", 6),
    "a pair": ("let p = (one, 2usize)", "p.0 + p.1", 3),
    "an array": ("let p = [one, 2, 3, 4]", "p[0] + p[3]", 5),
    "an option": ("let p = if one > 0 { Some(one + 1) } else { None }", "(p else { 0 })", 2),
    "a closure of numbers": ("let p = one; let q = one + 1; let r = one + 2; let g = move || p + q + r", "g() + 1", 7),
    "a closure that took nothing": ("let g = move || 5usize", "g() + 1", 6),
    "a boxed closure of numbers": ("let p = one; let q = one + 1; let g: move fn() -> usize = move || p + q", "g() + 1", 4),
    "a view": ("let own = text(); let p = own[..]", "p.len", 19),
    "a slice": ("let own = [one, 2, 3].to_vec(); let p = own[..]", "p[1] + p.len", 5),
    "a text": ("let p = text()", "p.len", 19),
    "a list": ("let p = [one, 2, 3].to_vec()", "p[2] + p.len", 6),
    "a text and a number": ("let p = text(); let q = one", "p.len + q", 20),
}
MADE = {
    "far outside": ("TOOK; let f = F", "", ""),
    "beside the inner": ("", "TOOK; let f = F", ""),
    "inside": ("", "", "TOOK; let f = F"),
    "taken outside, made inside": ("TOOK", "", "let f = F"),
}
BOXED = {
    "given": "bad += (got(move f) != E) as usize",
    "given in a block": "{ bad += (got(move f) != E) as usize }",
    "given on a way": "if one == 1 { bad += (got(move f) != E) as usize }",
    "given in turns": "var left = 3usize; while left > 0 { left -= 1; TOOK; let g = F; { provide Alloc = Heap {}; bad += (got(move g) != E) as usize } }",
    "lent": "bad += (asked(f) != E) as usize",
    "given to any": "bad += (given(move f) != E) as usize",
    "given to run once": "bad += (once(move f) != E) as usize",
    "given open": "bad += (opened(move f) != E) as usize",
    "gets a type": "let g: move fn() -> usize = move f; bad += (g() != E) as usize",
    "gets a type, and goes on": "let g: move fn() -> usize = move f; let h = move g; bad += (got(move h) != E) as usize",
    "in a list": "let l: Vec<move fn() -> usize> = [move f]; bad += (l[0]() != E) as usize",
    "in a list that is given": "bad += (first_run([move f]) != E) as usize",
    "in a list that grows": "var l: Vec<move fn() -> usize> = []; for _ in 0..5usize { l.push(move || 1usize) }; l.push(move f); bad += (l[5]() != E) as usize",
    "out of a list": "var l: Vec<move fn() -> usize> = [move f]; let g = l.remove(0); bad += (g() != E) as usize",
    "in a struct": "let h = Held { f: move f, n: 1 }; bad += ((h.f)() != E) as usize",
    "in a struct that is given": "bad += (held(Held { f: move f, n: 1 }) != E) as usize",
    "in an open struct": "let h = Loose { f: move f, n: 1 }; bad += ((h.f)() != E) as usize",
    "in an option": "let h: Option<move fn() -> usize> = Some(move f); match h { Some(g) => bad += (g() != E) as usize, None => bad += 1 }",
    "in a pair": "let h: (move fn() -> usize, usize) = (move f, 1); bad += ((h.0)() != E) as usize",
    "in an array": "let h: [move fn() -> usize; 1] = [move f]; bad += (h[0]() != E) as usize",
    "in a var": "var g: move fn() -> usize = move || one + 1; bad += (g() != 2) as usize; g = move f; bad += (g() != E) as usize",
    "in a var of outside": "outer_fn = move f; bad += (outer_fn() != E) as usize",
    "in a list of outside": "outer_list.push(move f); bad += (outer_list[0]() != E) as usize",
    "out of an if": "let k = one + 2; let m = one + 3; let g: move fn() -> usize = if one == 1 { move f } else { move || k + m }; bad += (g() != E) as usize",
    "out of an if, the other": "let k = one + 2; let m = one + 3; let g: move fn() -> usize = if one != 1 { move f } else { move || k + m }; bad += (g() != 7) as usize",
    "out of a match": "let g: move fn() -> usize = match one { 1 => move f, _ => move || one }; bad += (got(move g) != E) as usize",
    "out of a block": "let g: move fn() -> usize = { noise += 1; move f }; bad += (g() != E) as usize",
    "by a function": "let g = boxed(move f); bad += (g() != E) as usize",
    "by a function, given": "bad += (got(boxed(move f)) != E) as usize",
    "beside one made by a function": "let g = made_of(one); bad += (g() + got(move f) != E + 3) as usize",
    "through a function": "let g = same(move f); bad += (g() != E) as usize",
    "in a closure": "let g: move fn() -> usize = move || f(); bad += (g() != E) as usize",
    "in a closure that is given": "bad += (got(move || f() + one) != E + 1) as usize",
    "in a boxed one in a closure": "let g: move fn() -> usize = move f; bad += (got(move || g() + one) != E + 1) as usize",
    "in a box": "let g: Box<Held> = Box.new(Held { f: move f, n: 1 }); bad += ((g.f)() != E) as usize",
    "through a channel": "provide Io = TaskIo {}; let c: Channel<move fn() -> usize> = Channel.new(2); c.send(move f) catch { _ => bad += 1 }; match c.receive_now() { Some(g) => bad += (g() != E) as usize, None => bad += 1 }",
    "through a channel, by a function": "provide Io = TaskIo {}; let c: Channel<move fn() -> usize> = Channel.new(2); bad += sent(c, move f); match c.receive_now() { Some(g) => bad += (got(move g) != E) as usize, None => bad += 1 }",
    "through a channel, in a struct": "provide Io = TaskIo {}; let c: Channel<Held> = Channel.new(2); c.send(Held { f: move f, n: 1 }) catch { _ => bad += 1 }; match c.receive_now() { Some(g) => bad += (held(move g) != E) as usize, None => bad += 1 }",
    "through a channel, by a closure": "provide Io = TaskIo {}; let c: Channel<move fn() -> usize> = Channel.new(2); let send = || c.send(move f) catch { _ => () }; send(); match c.receive_now() { Some(g) => bad += (g() != E) as usize, None => bad += 1 }",
    "through a channel, in a list": "provide Io = TaskIo {}; let c: Channel<move fn() -> usize> = Channel.new(2); c.send(move f) catch { _ => bad += 1 }; var l: Vec<move fn() -> usize> = []; match c.receive_now() { Some(g) => l.push(move g), None => bad += 1 }; bad += (l[0]() != E) as usize",
    "left in a channel": "provide Io = TaskIo {}; let c: Channel<move fn() -> usize> = Channel.new(2); c.send(move f) catch { _ => bad += 1 }; bad += (c.len != 1) as usize",
    "through a channel of outside": "outer_channel.send(move f) catch { _ => bad += 1 }; match outer_channel.receive_now() { Some(g) => bad += (g() != E) as usize, None => bad += 1 }",
    "through a channel of outside, by a function": "bad += sent(outer_channel, move f); match outer_channel.receive_now() { Some(g) => bad += (g() != E) as usize, None => bad += 1 }",
    "set by a function": "var g: move fn() -> usize = move || one; set(mut g, move f); bad += (g() != E) as usize",
    "set by a function, outside": "set(mut outer_fn, move f); bad += (outer_fn() != E) as usize",
    "swapped into a struct": "var h = Held { f: move || one + 1, n: 1 }; let old = swapped(mut h, move f); bad += ((h.f)() != E) as usize + ((old.f)() != 2) as usize",
    "swapped into a struct, outside": "let old = swapped(mut outer_held, move f); bad += ((outer_held.f)() != E) as usize + ((old.f)() != 1) as usize",
    "added by an open function": "var l: Vec<move fn() -> usize> = []; added(mut l, move f); bad += (l[0]() != E) as usize",
    "in a map": "var l: Map<usize, move fn() -> usize> = Map.new(); l.insert(3, move f); match l.remove(3) { Some(g) => bad += (g() != E) as usize, None => bad += 1 }",
    "in a handler": "{ provide Keeps = Keeper { l: None }; Keeps.keep(move f); bad += (Keeps.run() != E) as usize }",
    "in a handler of outside": "Keeps.keep(move f); bad += (Keeps.run() != E) as usize",
    "out of a callback": "let g = run_with(|| { let h: move fn() -> usize = move || one + 1; h }); bad += (g() + got(move f) != E + 2) as usize",
    "in an any": "let g: any Runs = Runner { f: move f }; bad += (g.run() != E) as usize",
    "in what ends by hand": "let g: move fn() -> usize = move f; bad += (g() != E) as usize; _ = move g",
    "in a task": "provide Io = TaskIo {}; bad += (Io.wait(Io.spawn(f)) != E) as usize",
    "in a task, boxed": "provide Io = TaskIo {}; let g: move fn() -> usize = move f; bad += (Io.wait(Io.spawn(move || g())) != E) as usize",
    "eats a list, took nothing": "let k = Eats { f: move |l| l.len + 1 }; bad += ((k.f)([one, 2, 3]) != 4) as usize + (fed(k) != 4) as usize + (f() != E) as usize",
    "eats a list": "let k = Eats { f: move |l| l.len + one }; bad += ((k.f)([one, 2, 3]) != 4) as usize + (fed(k) != 4) as usize + (f() != E) as usize",
    "eats a list, by a name, took nothing": "let e = move |move l: Vec<usize>| l.len + 1; let k = Eats { f: move e }; bad += ((k.f)([one, 2, 3]) != 4) as usize + (fed(k) != 4) as usize + (f() != E) as usize",
    "eats a list, by a name": "let e = move |move l: Vec<usize>| l.len + one; let k = Eats { f: move e }; bad += ((k.f)([one, 2, 3]) != 4) as usize + (fed(k) != 4) as usize + (f() != E) as usize",
    "eats a list, given": "bad += (eaten(move |l| l.len + one) != 4) as usize + (eaten(move |l| l.len + 1) != 4) as usize + (f() != E) as usize",
    "eats a list, name of further out": "let k = Eats { f: move eats }; bad += ((k.f)([one, 2, 3]) != 4) as usize + (fed(k) != 4) as usize + (f() != E) as usize",
    "shows an array": "bad += (shown(move s) != 5) as usize + (f() != E) as usize",
    "shows an array in a block": "{ let own = beside(9); bad += (shown_long(move s) != 5) as usize + harmed(own) }; bad += (f() != E) as usize",
    "shows an array on a way": "if one == 1 { bad += (shown_long(move s) != 5) as usize } else { noise += 1 }; bad += (f() != E) as usize",
    "shows an array twice": "bad += (looked_at(s) != 5) as usize; { let r = s(); bad += (r[3] != 4) as usize }; bad += (shown(move s) != 5) as usize + (f() != E) as usize",
    "shows an array, written there": "bad += (shown(move || many[..]) != 5) as usize; { let r = s(); bad += (r[3] != 4) as usize }; bad += (f() != E) as usize",
    "shows an array, one heap further in": "{ provide Alloc = Heap {}; let own = beside(9); bad += (shown_long(move s) != 5) as usize + harmed(own) }; bad += (f() != E) as usize",
    "never called": "let g: move fn() -> usize = move f; noise += 1",
}
SHOWS = "; let many = [one, 2, 3, 4]; let s = move || many[..]"
OUTSIDE = {
    "eats a list, name of further out": "let eats = move |move l: Vec<usize>| l.len + one",
    "in a var of outside": "var outer_fn: move fn() -> usize = move || 1usize",
    "set by a function, outside": "var outer_fn: move fn() -> usize = move || one",
    "swapped into a struct, outside": "var outer_held = Held { f: move || one, n: 1 }",
    "in a list of outside": "var outer_list: Vec<move fn() -> usize> = []",
    "through a channel of outside": "provide Io = TaskIo {}; let outer_channel: Channel<move fn() -> usize> = Channel.new(2)",
    "through a channel of outside, by a function": "provide Io = TaskIo {}; let outer_channel: Channel<move fn() -> usize> = Channel.new(2)",
    "in a handler of outside": "provide Keeps = Keeper { l: None }",
}


def cases():
    return itertools.product(base.ALLOCS, base.ALLOCS, TAKES, MADE, BOXED)


def body(i, case):
    outer, inner, takes, where, how = case
    took, gives, says = TAKES[takes]
    closure = "move || " + gives

    def said(text):
        text = text.replace("TOOK; ", took + "; " if took else "").replace("TOOK", took)
        return re.sub(r"\bE\b", f"{says}usize", re.sub(r"\bF\b", lambda _: closure, text))

    shows = SHOWS if how.startswith("shows") else ""
    far, near, inside = (said(x.replace("let f = F", "let f = F" + shows)) for x in MADE[where])
    use = said(BOXED[how])
    outside = OUTSIDE.get(how, "")
    return f"""
fn c{i}(second: ptr<u8>, one: usize) -> usize
    needs Alloc
{{
    var bad = 0usize
    var noise = 0usize
    let before = beside(20)
    {outside}
    {far}
    {{
        {near}
        provide Alloc = {base.ALLOCS[inner].replace('ROOM_HERE', 'second')}
        let first = beside(15)
        {inside}
        {use}
        let then = beside(30)
        noise += around(3)
        bad += harmed(first) + harmed(then)
    }}
    let after = beside(40)
    noise += around(4)
    let last = beside(25)
    bad += harmed(before) + harmed(after) + harmed(last)
    if noise == 0 {{ bad + 1 }} else {{ bad }}
}}

fn m{i}() -> usize {{
    provide Alloc = Heap {{}}
    let (first, second) = (Alloc.alloc(ROOM, 16), Alloc.alloc(ROOM, 16))
    var wrong = 0usize
    {{
        provide Alloc = {base.ALLOCS[outer].replace('ROOM_HERE', 'first')}
        wrong = c{i}(second, 1) + c{i}(second, 1)
    }}
    Alloc.free(first, ROOM, 16)
    Alloc.free(second, ROOM, 16)
    wrong
}}
test "m{i}" {{ expect m{i}() == 0 }}
"""


base.PRELUDE = re.sub(r"use std\.mem\.swap\n", lambda _: "use std.mem.{replace, swap}\n" + "\n".join(l for l in HEAD.split("\n") if l.startswith("use ")) + "\n", base.PRELUDE) + "\n".join(l for l in HEAD.split("\n") if not l.startswith("use "))
base.cases, base.body = cases, body
if __name__ == "__main__":
    base.main()
