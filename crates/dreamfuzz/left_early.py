import os
import pathlib
import tempfile

import facts
import ignored
import kept
import unnamed

KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or pathlib.Path(tempfile.gettempdir()) / "dreamfuzz-left-early")
TESTS = 8
KINDS = ["S", "Vec<u64>", "String", "Wide", "S?", "Way", "Fault", "Bad", "(Vec<u64>, S)", "(String, Wide)"]
PRELUDE = """use std.collections.Deque
use std.map.{Map, Set}
""" + ignored.PRELUDE + """
fn few<T>(move it: Iter<T>, n: usize) -> usize { var (k, j) = (n, 0usize); if n == 0 { return 7 }; for x in it { k +%= lost(move x); j += 1; if j == n { break } }; k }
@noinline
fn few_apart<T>(move it: Iter<T>, n: usize) -> usize { var (k, j) = (n, 0usize); if n == 0 { return 7 }; for x in it { k +%= lost(move x); j += 1; if j == n { return k *% 3 } }; k }
fn one_of<T>(move it: Iter<T>) -> usize { var i = move it; if i.next() is Some(x) { lost(move x) } else { 1 } }
@noinline
fn one_apart<T>(move it: Iter<T>) -> usize { var i = move it; if i.next() is Some(x) { lost(move x) } else { 1 } }
@noinline
fn none_of<T>(move it: Iter<T>) -> usize { 5 }
@noinline
fn first_of<T>(move it: Iter<T>) -> T? { var i = move it; i.next() }
fn passed<T>(move it: Iter<T>, n: usize) -> Iter<T> { var j = 0usize; for x in it { if j == n { return }; j += 1; yield move x } }
struct Beside<I> { it: I, n: usize }
"""


class Gen(ignored.Gen):
    def make(self, kind, n):
        return self.r.choice([m for m in ignored.MADE[kind] if "?" not in m]).format(n)

    def few(self):
        return self.r.choice(["k", "k % 3", "0", "1", "2", "9", "k % 2 +% 1"])

    def holder(self, kind):
        r, c = self.r, self.fresh("c")
        how, n = "list" if self.collects else r.choice(["list", "list", "deque", "deque", "map", "named", "set", "array", "array", "whole"]), r.choice(["k", "k % 4", "k +% 2", "k *% 3"])
        made = self.make(kind, "(i +% k)")
        if how in ("list", "whole"):
            return c, f"var {c}: Vec<{kind}> = []\nfor i in 0..{n} {{ {c}.push({made}) }}\n", kind
        if how == "deque":
            turned = r.choice(["", f"for i in 0..{n} {{ {c}.push_front({made}) }}\n", f"for i in 0..3usize {{ {c}.push_back({made}) }}\n{c}.pop_front()\n{c}.pop_front()\n"])
            return c, f"var {c}: Deque<{kind}> = Deque.new()\n{turned}for i in 0..{n} {{ {c}.push_back({made}) }}\n", kind
        if how == "map":
            gone = r.choice(["", f"{c}.remove(1)\n"])
            return c, f"var {c}: Map<usize, {kind}> = Map.new()\nfor i in 0..{n} {{ {c}.insert(i, {made}) }}\n{gone}", f"(usize, {kind})"
        if how == "named":
            return c, f"var {c}: Map<String, {kind}> = Map.new()\nfor i in 0..{n} {{ {c}.insert(name(i), {made}) }}\n", f"(String, {kind})"
        if how == "set":
            return c, f"var {c}: Set<String> = Set.new()\nfor i in 0..{n} {{ {c}.insert(name(i)) }}\n", "String"
        count = r.choice([1, 2, 3, 5])
        return c, f"let {c}: [{kind}; {count}] = [{', '.join(self.make(kind, f'(k +% {i})') for i in range(count))}]\n", kind

    def seen(self, kind, v):
        if kind in ignored.SEEN and self.r.random() < 0.5:
            return ignored.SEEN[kind].format(v).replace("sum(", "summed(")
        return f"lost(move {v})"

    def through(self, it, kind):
        r = self.r
        how = r.randrange(9)
        if how == 0:
            return f"{it}.take({self.few()})", kind
        if how == 1:
            return f"{it}.skip({self.few()})", kind
        if how == 2:
            return f"passed({it}, {self.few()})", kind
        if how == 3:
            return f"{it}.filter(|_| k % 2 == 0)", kind
        if how == 4:
            return f"{it}.map(|x| {self.seen(kind, 'x')})", "usize"
        if how == 5:
            return f"{it}.take_while(|_| k > 1)", kind
        return it, kind

    def leaves(self, it, kind):
        r, x = self.r, self.fresh("x")
        how = 10 if self.collects else r.randrange(17)
        if how < 3:
            out = r.choice(["break", "break", "return sum", "continue"])
            when = r.choice(["k % 2 == 0", "sum % 3 == 0", "k > 2", "j == 1", "j == 2", "j == k"])
            body = r.choice([f"sum +%= {self.seen(kind, x)}\nif {when} {{ {out} }}", f"if {when} {{ {out} }}\nsum +%= {self.seen(kind, x)}", f"if {when} {{ {out} }}"])
            return f"var j = 0usize\nfor {x} in {it} {{\nj += 1\n{body}\n}}\n"
        if how == 3:
            i = self.fresh("i")
            return f"var {i} = {it}\nif {r.choice(['k > 1', 'k % 2 == 0', 'k < 100'])} {{ if {i}.next() is Some({x}) {{ sum +%= {self.seen(kind, x)} }} }}\n"
        if how == 4:
            i = self.fresh("i")
            return f"var {i} = {it}\nfor _ in 0..{self.few()} {{ if {i}.next() is Some({x}) {{ sum +%= {self.seen(kind, x)} }} else {{ break }} }}\n"
        if how == 5:
            i = self.fresh("i")
            return f"let {i} = {it}\n{r.choice(['', f'sum +%= {i}.count()', f'sum +%= few({i}, 2)'])}\n"
        if how == 6:
            i = self.fresh("i")
            return f"var {i} = {it}\nlet {x} = {i}.next()\nfor y in {i} {{ sum +%= {self.seen(kind, 'y')}\nif {r.choice(['k > 2', 'sum % 2 == 0'])} {{ break }} }}\nif {x} is Some(z) {{ sum +%= {self.seen(kind, 'z')} }}\n"
        if how == 7:
            b = self.fresh("b")
            return f"var {b} = Beside {{ it: {it}, n: k }}\nif {r.choice(['k > 1', 'k < 100'])} {{ if {b}.it.next() is Some({x}) {{ sum +%= {self.seen(kind, x)} }} }}\n"
        if how == 8:
            return f"for ({x}, j) in {it}.zip(0..{self.few()}) {{ sum +%= j\nsum +%= {self.seen(kind, x)} }}\n"
        if how == 9:
            return f"if {it}.find(|_| sum % 2 == 0) is Some({x}) {{ sum +%= {self.seen(kind, x)} }}\n"
        if how == 10:
            i, between = self.fresh("i"), self.fresh("later")
            named = r.choice(["", "", f"var {i} = {it}\n", f"var {i} = {it}\nif k % 2 == 0 {{ {i}.next() }}\n"])
            read = r.choice([f"for y in {x} {{ sum +%= {self.seen(kind, 'y')} }}\n", f"for y in move {x} {{ sum +%= {self.seen(kind, 'y')} }}\n", f"sum +%= few_apart({x}.into_iter(), 9)\n"])
            return f"{named}let {x}: Vec<{kind}> = {i if named else it}.collect()\nlet {between} = [name(k), name(k +% 1), name(k +% 2)]\nsum +%= {x}.len +% {between}[k % 3].len\n{read}"
        if how == 11:
            return f"let {x} = first_of({it})\nif {x} is Some(y) {{ sum +%= {self.seen(kind, 'y')} }}\n"
        if how == 12:
            return f"let run = move || few_apart({it}, 2)\nsum +%= run()\n"
        call = r.choice(["few({}, {})", "few_apart({}, {})", "few_apart({}, {})", "one_of({})", "one_apart({})", "none_of({})"])
        return f"sum +%= {call.format(it, self.few())}\n"

    def program(self):
        r, parts = self.r, []
        for k in range(TESTS):
            self.loops, lines = 0, []
            for _ in range(r.choice([1, 1, 2])):
                self.collects = r.random() < 0.25
                c, made, kind = self.holder(r.choice(KINDS))
                inside = r.choice(["Heap", "Arena", "Arena", "Guard"] if self.collects else ["", "", "", "", "Heap", "Arena", "Guard"])
                it = f"{c}.into_iter()"
                for _ in range(r.choice([0, 0, 0, 1, 1, 2])):
                    it, kind = self.through(it, kind)
                left = self.leaves(it, kind)
                if inside:
                    left = f"{{\nprovide Alloc = {inside} {{}}\nlet inner = name(k)\nsum +%= inner.len\n{left}}}\n"
                if r.random() < 0.2:
                    made, left = "", f"for i in 0..3usize {{\n{made}{left}sum +%= i\n}}\n"
                lines += [self.line(made), self.line(left)]
            parts.append(kept.cat(f"\nfn made{k}(k: usize) -> usize\n    needs Alloc\n{{\nvar sum = k\n", *lines, "sum\n}\n"))
            parts.append(unnamed.test_of(k, f"made{k}(i)"))
        return facts.cat(PRELUDE, "fn summed(a: Vec<u64>) -> usize { sum(a) }\n", *parts)


if __name__ == "__main__":
    unnamed.main(Gen, KEEP, TESTS)
