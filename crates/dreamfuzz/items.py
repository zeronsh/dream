import pathlib
import random
import tempfile

import facts
import unnamed

KEEP = pathlib.Path(tempfile.gettempdir()) / "dreamfuzz-items"
TESTS = 8
PRELUDE = unnamed.PRELUDE + """
fn size(n: usize) -> usize { n % 7 }
fn told(n: usize) -> Iter<String> needs Alloc { for i in 0..n { yield "t{i % 3}" } }
fn odd<T>(move it: Iter<T>) -> Iter<T> { var k = false; for t in move it { k = !k; if k { yield t } } }
fn behind<T>(move it: Iter<T>, n: usize) -> Iter<T> { var left = n; for t in move it { if left > 0 { left -= 1; continue }; yield t } }
fn counted<T>(move it: Iter<T>) -> usize { var n = 0usize; for _ in move it { n += 1 }; n }
fn lengths(move it: Iter<String>, most: usize) -> usize { var n = 0usize; for t in move it { if t.len > most { return n +% 1000 }; n = n *% 3 +% t.len }; n }
fn two(n: usize) -> Vec<String> needs Alloc { ["l{n}", "m"] }
fn shown(t: str) -> str from t { t.trim() }
fn first_byte(t: str) -> usize { if t.len > 0 { t[0] as usize } else { 0 } }
"""


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.n = 0

    def fresh(self, stem):
        self.n += 1
        return f"{stem}{self.n}"

    def number(self):
        return self.r.choice(["k", "k + 1", "2", "3", "5", "size(k)", "size(k + 3)"])

    def text(self, n):
        r = self.r
        made = [f'"<{{{n}}}>"', f'"{{{n}}}{{k}}"', f'"a{{{n} % 4}}"', f'"{{{n}}} "', f'{{ let m = {n} *% 7; "{{m}}" }}']
        if r.random() < 0.3:
            return f"if {n} % 2 == {r.randrange(2)} {{ {r.choice(made)} }} else {{ {r.choice(made)} }}"
        if r.random() < 0.08:
            return f'if {n} > 2 {{ {r.choice(made)} }} else {{ "none" }}'
        return r.choice(made)

    def make(self, kind, n):
        if kind == "T":
            return self.text(n)
        if kind == "S":
            return self.r.choice([f'"s{{{n}}}".to_string()', f'({self.text(n)}).to_string()'])
        if kind == "L":
            return f'two({n})'
        if kind == "P":
            return f"({n}, {self.r.choice([f'"p{{{n}}}"', f'"<{{{n} % 3}}>"'])})"
        if kind == "Q":
            return f'("q{{{n}}}", "r{{k}}")'
        return n

    def count(self, kind, x):
        r = self.r
        if kind == "T":
            return r.choice([f"{x}.len", f"{x}.len", f"first_byte({x})", f"{x}.trim().len", f"shown({x}).len", f"{x}.bytes().iter().filter(|b| b > 50).count()", f'(if {x} == "<3>" {{ 1usize }} else {{ 2 }})', f'({x} < "a2") as usize', f"{x}.chars().count()"])
        if kind == "S":
            return r.choice([f"{x}.len", f"first_byte({x})", f"shown({x}).len"])
        if kind == "L":
            return r.choice([f"{x}.len", f"{x}[0].len"])
        if kind == "P":
            return r.choice([f"{x}.0", f"{x}.1.len", f"({x}.0 +% {x}.1.len)"])
        if kind == "Q":
            return r.choice([f"{x}.0.len", f"{x}.1.len"])
        return x

    def test(self, kind, x):
        r = self.r
        return f"{self.count(kind, x)} {r.choice(['>', '<', '!='])} {r.randrange(1, 5)}" if r.random() < 0.7 else f"{self.count(kind, x)} % 2 == {r.randrange(2)}"

    def source(self):
        r = self.r
        k = r.randrange(6)
        n, x = self.number(), self.fresh("x")
        if k == 0:
            return f"told({n})", "S"
        kind = r.choice("TTTTSLPQ")
        over = r.choice([f"(0..{n}).iter()", f"[1, 2, 3, {n}].iter()", "xs.iter()"])
        if k == 1:
            return f"{over}.filter_map(|{x}| if {x} % 3 == 1 {{ None }} else {{ Some({self.make(kind, x)}) }})", kind
        return f"{over}.map(|{x}| {self.make(kind, x)})", kind

    def step(self, chain, kind):
        r = self.r
        k, x = r.randrange(16), self.fresh("x")
        if k in (0, 1):
            return f"{chain}.filter(|{x}| {self.test(kind, x)})", kind
        if k == 2:
            return f"{chain}.skip({self.number()})", kind
        if k == 3:
            return f"{chain}.take({self.number()})", kind
        if k == 4:
            return f"{chain}.take_while(|{x}| {self.test(kind, x)})", kind
        if k == 5:
            return f"{chain}.skip_while(|{x}| {self.test(kind, x)})", kind
        if k == 6:
            return f"{chain}.step_by({r.randrange(1, 4)})", kind
        if k in (7, 8):
            to = r.choice("TTSLNP")
            return f"{chain}.map(|{x}| {self.make(to, self.count(kind, x))})", to
        if k == 9:
            return f"{chain}.inspect(|{x}| seen = seen *% 3 +% {self.count(kind, x)})", kind
        if k == 10:
            other, of = self.source()
            return f"{chain}.zip({other}).map(|({x}, y{x})| {self.count(kind, x)} +% {self.count(of, 'y' + x)})", "N"
        if k == 11:
            return f"odd({chain})", kind
        if k == 12:
            return f"behind({chain}, {self.number()})", kind
        if k == 13:
            to = r.choice("TSN")
            return f"{chain}.filter_map(|{x}| if {self.test(kind, x)} {{ Some({self.make(to, self.count(kind, x))}) }} else {{ None }})", to
        if k == 14:
            return f"{chain}.enumerate().map(|({x}, y{x})| {x} +% {self.count(kind, 'y' + x)})", "N"
        return f"{chain}.scan(0usize, |mut a, {x}| {{ a = a *% 3 +% {self.count(kind, x)}; Some(a) }})", "N"

    def chain(self):
        chain, kind = self.source()
        for _ in range(self.r.randrange(4)):
            chain, kind = self.step(chain, kind)
        return chain, kind

    def end(self):
        r = self.r
        chain, kind = self.chain()
        x, y, n = self.fresh("x"), self.fresh("y"), self.fresh("n")
        self.result = n
        ways = ["count", "counted", "any", "all", "position", "fold", "each", "for", "for", "left", "sum"]
        ways += ["min_by_key", "max_by_key", "find", "last", "first", "nth", "is", "match", "if", "lost", "min_by"]
        if kind in "TSN":
            ways += ["join", "join", "join", "sorted", "min", "max", "text"]
        if kind == "T":
            ways += ["kept", "kept_by", "folded", "reduced"]
        if kind == "S":
            ways += ["lengths", "set", "set", "map", "extend", "collect", "collect"]
        if kind == "L":
            ways += ["collect", "extend"]
        way = r.choice(ways)
        if way == "count":
            return f"let {n} = {chain}.count()"
        if way == "counted":
            return f"let {n} = counted({chain})"
        if way in ("any", "all"):
            return f"let {n} = {chain}.{way}(|{x}| {self.test(kind, x)}) as usize"
        if way == "position":
            return f"let {n} = {chain}.position(|{x}| {self.test(kind, x)}) else {{ 77 }}"
        if way == "fold":
            return f"let {n} = {chain}.fold(1usize, |a, {x}| a *% 5 +% {self.count(kind, x)})"
        if way == "each":
            return f"var {n} = 1usize\n{chain}.each(|{x}| {n} = {n} *% 5 +% {self.count(kind, x)})"
        if way == "for":
            return f"var {n} = 1usize\nfor {x} in {chain} {{ {n} = {n} *% 5 +% {self.count(kind, x)} }}"
        if way == "left":
            out = r.choice(["break", "continue", "return sum"])
            return f"var {n} = 1usize\nfor {x} in {chain} {{\nif {self.test(kind, x)} {{ {out} }}\n{n} = {n} *% 5 +% {self.count(kind, x)}\n}}"
        if way == "sum":
            return f"let {n} = {chain}.map(|{x}| {self.count(kind, x)}).fold(0usize, |a, b| a *% 3 +% b)"
        if way in ("min_by_key", "max_by_key"):
            got = f"{chain}.{way}(|{x}| {self.count(kind, x)})"
        elif way == "min_by":
            got = f"{chain}.{r.choice(['min_by', 'max_by'])}(|{x}, {y}| ({self.count(kind, x)}).cmp({self.count(kind, y)}))"
        elif way == "find":
            got = f"{chain}.find(|{x}| {self.test(kind, x)})"
        elif way == "nth":
            got = f"{chain}.nth({r.randrange(3)})"
        elif way in ("min", "max", "last", "first"):
            got = f"{chain}.{way}()"
        elif way == "is":
            got = f"{chain}.last()"
        elif way in ("match", "if", "lost"):
            got = f"{chain}.{r.choice(['last()', 'first()'])}"
        elif way == "join":
            return f'let {n} = {chain}.join("{r.choice(["", ",", ", "])}").len'
        elif way == "sorted":
            return f"let {n} = {chain}.is_sorted() as usize"
        elif way == "text":
            return f'let {n} = "{{{chain}.join("-")}}!".len'
        elif way == "kept":
            return f'var {y} = ""\nfor {x} in {chain} {{ if {x} > {y} {{ {y} = {x} }} }}\nlet {n} = {y}.len +% first_byte({y})'
        elif way == "kept_by":
            return f'var {y} = ""\nlet m{n} = {chain}.any(|{x}| {{ {y} = {x}; {self.test(kind, x)} }})\nlet {n} = {y}.len +% first_byte({y}) +% m{n} as usize'
        elif way == "folded":
            return f'let {n} = {chain}.fold("", |a, {x}| if {x} > a {{ {x} }} else {{ a }}).len'
        elif way == "reduced":
            return f'let {n} = ({chain}.reduce(|a, {x}| {r.choice([f"if {x} > a {{ {x} }} else {{ a }}", f""""{{a}}{{{x}}}" """])}) else {{ "" }}).len'
        elif way == "lengths":
            return f"let {n} = lengths({chain}, {r.randrange(1, 6)})"
        elif way == "set":
            return f"let {n} = Set.from_iter({chain}).len"
        elif way == "map":
            return f"let {n} = Map.from_iter({chain}.map(|{x}| (move {x}, {self.number()}))).len"
        elif way == "extend":
            of = "String" if kind == "S" else "Vec<String>"
            return f"var {y}: Vec<{of}> = []\n{y}.extend_iter({chain})\nlet {n} = {y}.len"
        else:
            return f"let {y} = {chain}.collect()\nlet {n} = if {y}.len > 0 {{ {self.count(kind, y + '[0]')} }} else {{ 9 }}"
        how = r.choice(["is", "match", "else", "?"])
        if how == "is":
            return f"let {n} = if {got} is Some({x}) {{ {self.count(kind, x)} }} else {{ 11 }}"
        if how == "match":
            return f"let {n} = match {got} {{\nSome({x}) => {self.count(kind, x)}\nNone => 12\n}}"
        if how == "else":
            return f"let {y} = {got} else {{ return sum }}\nlet {n} = {self.count(kind, y)}"
        name = f"maybe{self.k}_{len(self.asides)}"
        self.asides.append(f"\nfn {name}(k: usize, xs: [usize]) -> usize?\n    needs Alloc\n{{\nvar seen = 0usize\nlet {y} = {got}?\nSome({self.count(kind, y)} +% seen)\n}}\n")
        return f"let {n} = {name}(k, xs) else {{ 13 }}"

    def program(self):
        parts = []
        for self.k in range(TESTS):
            self.asides, lines = [], []
            for _ in range(self.r.randrange(1, 4)):
                made = self.end()
                lines.append(facts.cat(f"{made}\nsum = sum *% 31 +% {self.result}\n"))
            if self.r.random() < 0.3:
                lines = [facts.cat("for k in 0..3usize {\n", *lines, "}\n")]
            parts.extend(facts.cat(x) for x in self.asides)
            parts.append(facts.cat(f"\nfn made{self.k}(k: usize) -> usize\n    needs Alloc\n{{\nvar sum = k\nvar seen = 0usize\nlet xs = [k, 4usize, 1, k + 2]\n", *lines, "sum +% seen\n}\n"))
            parts.append(unnamed.test_of(self.k, f"made{self.k}(i)"))
        return facts.cat(PRELUDE, *parts)


if __name__ == "__main__":
    unnamed.main(Gen, KEEP, TESTS)
