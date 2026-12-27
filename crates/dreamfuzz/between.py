import os
import pathlib
import tempfile

import facts
import ignored
import kept
import unnamed

KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or pathlib.Path(tempfile.gettempdir()) / "dreamfuzz-between")
TESTS = 10
KINDS = ["S", "Vec<u64>", "String", "Wide", "S?", "Way", "Fault", "Bad", "(Vec<u64>, S)", "(String, Wide)"]
PRELUDE = """use std.collections.Deque
use std.map.{Map, Set}
use std.task.TaskIo
use std.thread.threads
""" + ignored.PRELUDE + """
trait Taker<T> { fn take(self, move x: T) -> usize }
struct Loses { n: usize }
impl<T> Taker<T> for Loses { fn take(self, move x: T) -> usize { self.n +% lost(move x) } }
struct Kept<T> { take: move fn(move T) -> usize }
struct Plain<T> { take: static fn(move T) -> usize }
struct Beside<T> { x: T, n: usize }
fn each<T>(move all: Vec<T>) -> Iter<T> { for x in move all { yield move x } }
fn each_of<T>(move all: Vec<T>) -> Iter<T> { for x in all.into_iter() { yield move x } }
fn both_of<T>(move a: Vec<T>, move b: Vec<T>) -> Iter<T> { for x in move a { yield move x }; for x in move b { yield move x } }
fn alone<T>(move x: T) -> Iter<T> { yield move x }
fn passed<T>(move it: Iter<T>) -> Iter<T> { for x in it { yield move x } }
fn counted<T>(move it: Iter<T>) -> usize { var n = 0usize; for x in it { n +%= 1 }; n }
@noinline
fn counted_apart<T>(move it: Iter<T>) -> usize { var n = 0usize; for x in it { n +%= 1 }; n }
fn first_of<T>(move it: Iter<T>) -> usize { var i = move it; if i.next() is Some(x) { lost(move x) } else { 1 } }
@noinline
fn lost_apart<T>(move x: T) -> usize { 3 }
@noinline
fn run_apart(f: once fn() -> usize) -> usize { f() }
fn here(f: once fn() -> usize) -> usize { f() }
fn on_thread(f: once fn() -> usize) -> usize { var n = 0usize; threads(|mut t| t.start(|| { n = f() })); n }
fn put_in<T>(mut to: Vec<T>, move x: T) needs Alloc { to.push(move x) }
"""


class Gen(ignored.Gen):
    def make(self, kind, n):
        return self.r.choice([m for m in ignored.MADE[kind] if "?" not in m]).format(n)

    def filled(self, c, kind, how):
        n, made = self.r.choice(["k", "3", "k +% 1", "40"]), self.make(kind, "(i +% k)")
        if how == "list":
            return f"var {c}: Vec<{kind}> = []\nfor i in 0..{n} {{ {c}.push({made}) }}\n"
        if how == "numbers":
            return f"var {c}: Vec<usize> = []\nfor i in 0..{n} {{ {c}.push(i) }}\n"
        if how == "deque":
            return f"var {c}: Deque<{kind}> = Deque.new()\nfor i in 0..{n} {{ {c}.push_back({made}) }}\n"
        if how == "map":
            return f"var {c}: Map<usize, {kind}> = Map.new()\nfor i in 0..{n} {{ {c}.insert(i, {made}) }}\n"
        if how == "set":
            return f"var {c}: Set<usize> = Set.new()\nfor i in 0..{n} {{ {c}.insert(i) }}\n"
        if how == "names":
            return f"var {c}: Set<String> = Set.new()\nfor i in 0..{n} {{ {c}.insert(name(i)) }}\n"
        return f"let {c}: [{kind}; 3] = [{', '.join(self.make(kind, f'(k +% {i})') for i in range(3))}]\n"

    def over(self, kind):
        r, c = self.r, self.fresh("c")
        how = r.choice(["list", "list", "numbers", "deque", "map", "set", "names", "array"])
        made = self.filled(c, kind, how)
        it = f"{c}.into_iter()"
        if how in ("list", "numbers"):
            it = r.choice([it, f"each(move {c})", f"each(move {c})", f"each_of(move {c})", f"alone(move {c})"])
            if r.random() < 0.2:
                d = self.fresh("d")
                made += self.filled(d, kind, how)
                it = f"both_of(move {c}, move {d})"
        it = r.choice([it, it, it, f"passed({it})", f"{it}.map(|x| lost(move x))", f"{it}.map(|x| 2)", f"{it}.take(2)", f"{it}.filter(|_| k > 1)"])
        x = self.fresh("x")
        out = r.choice(["", "", "", "if sum % 5 == 0 { break }\n", "if k == 3 { return sum }\n"])
        i = self.fresh("i")
        use = r.choice([
            f"for {x} in {it} {{ sum +%= lost(move {x})\n{out}}}\n",
            f"for {x} in {it} {{ sum +%= lost(move {x})\n{out}}}\n",
            f"for _ in {it} {{ sum +%= 1\n{out}}}\n",
            f"sum +%= counted({it})\n",
            f"sum +%= counted_apart({it})\n",
            f"sum +%= first_of({it})\n",
            f"sum +%= {it}.count()\n",
            f"var {i} = {it}\nif {i}.next() is Some({x}) {{ sum +%= lost(move {x}) }}\n",
            f"var {i} = {it}\nif k > 1 {{ for {x} in {i} {{ sum +%= lost(move {x}) }} }}\n",
            f"let {x}: Vec<_> = {it}.collect()\nsum +%= {x}.len\n",
        ])
        return made, use

    def taken(self, kind):
        r, v = self.r, self.fresh("v")
        made = f"let {v} = {self.make(kind, 'k')}\n"
        how, f = r.choice([*range(19), 5, 5, 5, 5]), self.fresh("f")
        body = r.choice([f"lost(move {v})", f"lost_apart(move {v})", f"{{ let a = move {v}\n4 }}", f"if k > 2 {{ lost(move {v}) }} else {{ 5 }}"])
        shut = r.choice(["||", "move ||"])
        if how == 0:
            return made, f"sum +%= {body}\n"
        if how in (1, 2):
            return made, f"sum +%= {r.choice(['run_apart', 'here'])}({shut} {body})\n"
        if how in (3, 4):
            return made, f"sum +%= on_thread({shut} {body})\n"
        if how == 5:
            return made, f"let {f} = {shut} {body}\nsum +%= {r.choice(['', 'if k == 2 { 3 } else { ', 'if k < 4 { 3 } else { ', 'run_apart('])}"
        if how == 6:
            return made, f"let {f}: any Taker<{kind}> = Loses {{ n: k }}\nsum +%= {f}.take(move {v})\n"
        if how == 7:
            return made, f"let {f} = Kept<{kind}> {{ take: move |x| lost(move x) +% 1 }}\nsum +%= ({f}.take)(move {v})\n"
        if how == 8:
            return made, f"let {f} = Plain<{kind}> {{ take: lost }}\nsum +%= ({f}.take)(move {v})\n"
        if how == 9:
            return made, f"let {f} = Beside {{ x: move {v}, n: k }}\nsum +%= {f}.n\n"
        if how == 10:
            return made, f"let {f} = [move {v}]\nsum +%= {f}.len\n"
        if how == 11:
            w = self.fresh("w")
            return made.replace("let", "var", 1), f"let {w} = {self.make(kind, '(k +% 1)')}\nsum +%= lost(move {v})\n{v} = move {w}\n"
        if how == 12:
            c = self.fresh("c")
            return made + f"var {c}: Vec<{kind}> = [{self.make(kind, 'k')}]\n", f"{c}.pop()\nsum +%= {c}.len\n"
        if how == 13:
            c = self.fresh("c")
            return made + f"var {c}: Vec<{kind}> = [{self.make(kind, 'k')}, {self.make(kind, '3')}]\n", f"{c}.clear()\nsum +%= {c}.len\nsum +%= lost(move {v})\n"
        if how == 14:
            c = self.fresh("c")
            return made + f"var {c}: Vec<{kind}> = [{self.make(kind, 'k')}, {self.make(kind, '3')}]\n", f"for x in move {c} {{ sum +%= lost(move x) }}\nsum +%= lost(move {v})\n"
        if how == 15:
            return made, f"let {f} = {self.make(kind, chr(107))}\nfor x in [move {v}, move {f}] {{ sum +%= lost(x.clone()) }}\n" if kind in ("String", "Vec<u64>") else f"let {f} = Beside {{ x: move {v}, n: 2 }}\nsum +%= lost(move {f}.x)\n"
        if how == 16:
            return made, f"if Some(move {v}) is Some(x) {{ sum +%= lost(move x) }}\n"
        if how == 17:
            c, d = self.fresh("c"), self.fresh("d")
            tasks = f"var {d} = 0usize\n{{\nprovide Io = TaskIo.with_fake_time()\nIo.both(|| {{ {d} +%= {body} }}, || {{}})\n}}\nsum +%= {d}\n"
            return made, tasks
        return made, f"let {f} = same(move {v})\nsum +%= lost(move {f})\n"

    def named(self):
        r, v, f = self.r, self.fresh("v"), self.fresh("f")
        kind = r.choice(["S", "S", "Wide", "(Vec<u64>, S)", "Vec<u64>", "String"])
        ways = {"S": ["", ".all", ".inner", ".inner.looks", ".two", ".two.0", ".two.1"], "Wide": ["", ".s", ".s.all", ".s.inner.looks", ".s.two.1"], "(Vec<u64>, S)": ["", ".0", ".1", ".1.all", ".1.inner.other", ".1.two.0"]}.get(kind, [""])
        way, other = r.choice(ways), r.choice(ways)
        is_apart = not other.startswith(way) and not way.startswith(other)
        takes = f"{r.choice(['lost', 'lost_apart'])}(move {v}{way})"
        if is_apart and r.random() < 0.4:
            takes = r.choice([f"{takes} +% lost(move {v}{other})", f"if k > 1 {{ {takes} }} else {{ lost(move {v}{other}) }}"])
            is_apart = False
        shut = r.choice(["||", "||", "||", "move ||"])
        body = r.choice([takes, takes, f"{{ let n = {takes}\nn +% 1 }}", f"if k > 2 {{ {takes} }} else {{ 5 }}"])
        made = f"var {v} = {self.make(kind, 'k')}\n"
        after = r.choice(["", "", "", f"if k == 3 {{ return sum }}\n", f"if k == 1 {{ return sum +% {f}() }}\n"])
        later = r.choice(["", "", "beside", "written"]) if shut == "||" else ""
        call = r.choice(["", "", f"sum +%= {f}()\n", f"sum +%= if k == 2 {{ 3 }} else {{ {f}() }}\n", f"if k > 2 {{ sum +%= {f}() }}\n", f"if k < 2 {{ sum +%= run_apart({f}) }}\n"])
        rest = ""
        if later == "beside" and is_apart:
            rest = r.choice([f"sum +%= lost(move {v}{other})\n", f"if k > 1 {{ sum +%= lost(move {v}{other}) }}\n"])
        if later == "written" and kind == "S" and way in ("", ".all"):
            value = self.make("S" if way == "" else "Vec<u64>", "(k +% 2)")
            rest = r.choice([f"{v}{way} = {value}\n", f"if k > 1 {{ {v}{way} = {value} }}\n"])
        return made, f"let {f} = {shut} {body}\n{after}{call}{rest}"

    def one(self):
        r = self.r
        kind = r.choice(KINDS)
        if r.random() < 0.3:
            return self.named()
        if r.random() < 0.5:
            return self.over(kind)
        while True:
            made, use = self.taken(kind)
            if not use.endswith("\n"):
                f = use.split(" ", 2)[1]
                use = use + (f"{f})\n" if use[-1] == "(" else f"{f}() }}\n" if use.endswith("else { ") else f"{f}()\n")
            if "?" not in use.replace("S?", ""):
                return made, use

    def program(self):
        r, parts = self.r, []
        for k in range(TESTS):
            self.loops, outer, inner = 0, [], []
            for _ in range(r.choice([1, 1, 2, 3])):
                made, use = self.one()
                outer.append(self.line(made))
                inner.append(self.line(use))
            own = f"let own{k} = name(k)\nsum +%= own{k}.len\n"
            within = r.choice(["Heap", "Heap", "Heap", "Guard", "Guard", "Arena"])
            if r.random() < 0.25:
                deeper = r.choice(["Heap", "Guard", "Arena"])
                made, use = self.one()
                inner += [self.line(made), f"provide Alloc = {deeper} {{}}\nlet deep{k} = ones(k)\nsum +%= deep{k}.len\n", self.line(use)]
            lines = [*outer, "{\n" if r.random() < 0.6 else "", f"provide Alloc = {within} {{}}\n" if r.random() < 0.8 else "", own, *inner]
            if lines[len(outer)]:
                lines.append(f"}}\nlet late{k} = name(k +% 1)\nsum +%= late{k}.len\n")
            if r.random() < 0.5:
                if r.random() < 0.5:
                    lines.insert(r.randrange(len(lines) - len(inner), len(lines)), f"if turn == {r.randrange(3)} {{ {r.choice(['continue', 'break'])} }}\n")
                lines = ["for turn in 0..3 {\nsum +%= turn\n", *lines, "}\n"]
            if r.random() < 0.6:
                lines.insert(0, "provide Alloc = Heap {}\n")
            parts.append(kept.cat(f"\nfn made{k}(k: usize) -> usize\n    needs Alloc\n{{\nvar sum = k\n", *lines, "sum\n}\n"))
            parts.append(unnamed.test_of(k, f"made{k}(i)"))
        return facts.cat(PRELUDE, *parts)


if __name__ == "__main__":
    unnamed.main(Gen, KEEP, TESTS)
