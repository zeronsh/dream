import pathlib
import random
import re
import tempfile

import facts
import unnamed

KEEP = pathlib.Path(tempfile.gettempdir()) / "dreamfuzz-items"
TESTS = 8
EARLY = 0.35
PRELUDE = "use std.iter.unzip\n" + unnamed.PRELUDE + """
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

    def early(self, ask, other, body, *before):
        first = "; ".join(before)
        if self.r.random() > EARLY:
            return f"{{ {first}; {body} }}" if before else body
        return "\1".join(["\2", first, ask, other, body, "\3"])

    def made(self, kind, n):
        ask = self.r.choice([f"{n} > {self.r.randrange(1, 5)}", f"{n} % 3 == {self.r.randrange(3)}"])
        other = self.literal() if kind == "T" and self.r.random() < 0.5 else self.make(kind, n)
        return self.early(ask, other, self.make(kind, n))

    def asked(self, kind, x):
        return self.early(self.test(kind, x), self.r.choice(["true", "false"]), self.test(kind, x))

    def counted(self, kind, x):
        return self.early(self.test(kind, x), self.r.choice(["7usize", self.count(kind, x)]), self.count(kind, x))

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
            return f"{over}.filter_map(|{x}| if {x} % 3 == 1 {{ None }} else {{ Some({self.make(kind, x)}) }})" if r.random() > EARLY else f"{over}.filter_map(|{x}| {{ if {x} % 3 == 1 {{ return {r.choice(['None', f'Some({self.make(kind, x)})'])} }}; if {x} == 2 {{ None }} else {{ Some({self.make(kind, x)}) }} }})", kind
        return f"{over}.map(|{x}| {self.made(kind, x)})", kind

    def step(self, chain, kind):
        r = self.r
        k, x = r.randrange(18), self.fresh("x")
        if k in (0, 1):
            return f"{chain}.filter(|{x}| {self.asked(kind, x)})", kind
        if k == 2:
            return f"{chain}.skip({self.number()})", kind
        if k == 3:
            return f"{chain}.take({self.number()})", kind
        if k == 4:
            return f"{chain}.take_while(|{x}| {self.asked(kind, x)})", kind
        if k == 5:
            return f"{chain}.skip_while(|{x}| {self.asked(kind, x)})", kind
        if k == 6:
            return f"{chain}.step_by({r.randrange(1, 4)})", kind
        if k in (7, 8):
            to = r.choice("TTSLNP")
            return f"{chain}.map(|{x}| {self.early(self.test(kind, x), self.literal() if to == 'T' else self.make(to, self.count(kind, x)), self.make(to, self.count(kind, x)))})", to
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
            return f"{chain}.filter_map(|{x}| {self.early(self.test(kind, x), r.choice(['None', f'Some({self.make(to, self.count(kind, x))})']), f'if {self.test(kind, x)} {{ Some({self.make(to, self.count(kind, x))}) }} else {{ None }}')})", to
        if k == 14:
            return f"{chain}.enumerate().map(|({x}, y{x})| {x} +% {self.count(kind, 'y' + x)})", "N"
        if k > 15:
            to, y = r.choice("TTSPN"), self.fresh("y")
            inner = f"(0..{self.count(kind, x)} % 4).iter()"
            if r.random() < 0.4:
                inner += r.choice([f".filter(|{y}| {y} != 1)", f".skip({r.randrange(2)})", f".take({r.randrange(1, 4)})"])
            inner += f".map(|{y}| {self.made(to, y)})"
            return f"{chain}.flat_map(|{x}| {r.choice([inner, f'{{ {inner} }}'])})", to
        return f"{chain}.scan(0usize, |mut a, {x}| {self.early(self.test(kind, x), r.choice(['None', 'Some(a)']), 'Some(a)', f'a = a *% 3 +% {self.count(kind, x)}')})", "N"

    def chain(self):
        chain, kind = self.source()
        for _ in range(self.r.randrange(4)):
            chain, kind = self.step(chain, kind)
        return chain, kind

    def literal(self):
        return f'"{self.r.choice(["", "<0>", "<1>", "<2>", "<3>", "a1", "a2", "s1", "1 ", "none", "t0"])}"'

    def arms(self, kind, x, some):
        r = self.r
        wrap = (lambda p: f"Some({p})") if some else (lambda p: p)
        lits = [r.choice([self.literal(), f"{self.literal()} | {self.literal()}"]) for _ in range(r.randrange(1, 3))]
        if kind == "P":
            lits = [f"({r.choice(['_', '1', '2'])}, {t})" for t in lits]
        guard = [f"{wrap(x)} if {self.test(kind, x)} => 40"] if r.random() < 0.3 else []
        rest = f"{wrap(x)} => {self.count(kind, x)}" if r.random() < 0.8 else f"{wrap('_')} => 6"
        return [*(f"{wrap(f'({t})' if '|' in t and some else t)} => {20 + i}usize" for i, t in enumerate(lits)), *guard, rest, *(["None => 12"] if some else [])]

    def listed(self, kind, v, n):
        r = self.r
        x, y = self.fresh("x"), self.fresh("y")
        ways = ["len", "for", "iter", "index", "first", "last", "move", "pop", "shown", "reverse", "retain", "clear"]
        if kind in "TS":
            ways += ["join", "join", "join", "sort", "contains", "dedup", "best", "equal"]
        lines = []
        for _ in range(r.randrange(1, 4)):
            way = r.choice(ways)
            if way == "len":
                lines.append(f"{n} = {n} *% 3 +% {v}.len")
            elif way == "for":
                lines.append(f"for {x} in {v} {{ {n} = {n} *% 3 +% {self.count(kind, x)} }}")
            elif way == "iter":
                lines.append(f"{n} = {n} *% 3 +% {v}.iter().{r.choice([f'filter(|{x}| {self.test(kind, x)}).count()', f'map(|{x}| {self.count(kind, x)}).fold(0usize, |a, b| a *% 3 +% b)', f'any(|{x}| {self.test(kind, x)}) as usize'])}")
            elif way == "index":
                lines.append(f"if {v}.len > 1 {{ {n} = {n} *% 3 +% {self.count(kind, f'{v}[1]')} }}")
            elif way in ("first", "last"):
                lines.append(f"if {v}.{way}() is Some({x}) {{ {n} = {n} *% 3 +% {self.count(kind, x)} }}")
            elif way == "pop":
                lines.append(f"if {v}.pop() is Some({x}) {{ {n} = {n} *% 3 +% {self.count(kind, x)} }}")
            elif way == "shown":
                lines.append(f'{n} = {n} *% 3 +% "{{{v}:?}}".len')
            elif way == "retain":
                lines.append(f"{v}.retain(|{x}| {self.test(kind, x)})")
            elif way in ("reverse", "sort", "dedup", "clear"):
                lines.append(f"{v}.{way}()")
            elif way == "join":
                lines.append(f'{n} = {n} *% 3 +% {v}.join("{r.choice(["", ","])}").len')
            elif way == "contains":
                lines.append(f"{n} = {n} *% 3 +% {v}.contains({self.literal() if kind == 'T' else self.literal() + '.to_string()'}) as usize")
            elif way == "equal" and kind == "T":
                lines.append(f"{n} = {n} *% 3 +% ({v} == [{self.literal()}, {self.literal()}]) as usize")
            elif way == "best" and kind == "T":
                lines.append(f'var {y} = ""\nfor {x} in {v} {{ if {x} > {y} {{ {y} = {x} }} }}\n{n} +%= {y}.len')
        if r.random() < 0.3:
            lines.append(f"for {x} in move {v} {{ {n} = {n} *% 3 +% {self.count(kind, x)} }}")
        return "\n".join(lines)

    def looked(self, chain, kind, n):
        r = self.r
        p, x, y = self.fresh("p"), self.fresh("x"), self.fresh("y")
        look = f"if {p}.peek() is Some({y}) {{ {n} = {n} *% 3 +% {self.count(kind, y)} }}"
        after = f"if {p}.peek() is Some({y}) {{ {p}.next(); {n} = {n} *% 3 +% {self.count(kind, y)} }}" if kind == "T" else look
        given = f"if {p}.next_if(|{x}| {self.test(kind, x)}) is Some({y}) {{ {n} = {n} *% 3 +% {self.count(kind, y)} }}"
        rest = r.choice([f"while {p}.next() is Some({x}) {{ {n} = {n} *% 3 +% {self.count(kind, x)}\n{r.choice([look, given])} }}", f"for {x} in move {p} {{ {n} = {n} *% 3 +% {self.count(kind, x)} }}", ""])
        return f"var {p} = {chain}.peekable()\nvar {n} = 1usize\n{r.choice([look, given, after])}\n{rest}"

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
        ways += ["listed"] * 4 + ["partition"] * 2 + ["peek"] * 3
        if kind in "PQ":
            ways += ["unzip"] * 6
        if kind == "P":
            ways += ["literals"] * 3
        if kind == "T":
            ways += ["literals"] * 3 + ["literal"]
        way = r.choice(ways)
        if way == "listed":
            return f"var {y} = {chain}.collect()\nvar {n} = 1usize\n{self.listed(kind, y, n)}"
        if way == "partition":
            z = self.fresh("z")
            both = r.random() < 0.7
            return f"var ({y}, {z if both else '_'}) = {chain}.partition(|{x}| {self.asked(kind, x)})\nvar {n} = 1usize\n{self.listed(kind, y, n)}\n{self.listed(kind, z, n) if both else ''}"
        if way == "unzip":
            z = self.fresh("z")
            return f"var ({y}, {z}) = unzip({chain})\nvar {n} = 1usize\n{self.listed('N' if kind == 'P' else 'T', y, n)}\n{self.listed('T', z, n)}"
        if way == "peek":
            return self.looked(chain, kind, n)
        if way == "literals":
            some = r.random() < 0.6
            made = "\n".join(self.arms(kind, x, some))
            if some:
                return f"let {n} = match {chain}.{r.choice(['last()', 'first()', 'nth(1)'])} {{\n{made}\n}}"
            return f"var {n} = 1usize\nfor {y} in {chain} {{ {n} = {n} *% 5 +% match {y} {{\n{made}\n}} }}"
        if way == "literal":
            made = "\n".join(self.arms("T", x, False))
            return f"let {n} = match {self.text('k')} {{\n{made}\n}} +% ({chain}.last() is Some({self.literal()})) as usize"
        if way == "count":
            return f"let {n} = {chain}.count()"
        if way == "counted":
            return f"let {n} = counted({chain})"
        if way in ("any", "all"):
            return f"let {n} = {chain}.{way}(|{x}| {self.asked(kind, x)}) as usize"
        if way == "position":
            return f"let {n} = {chain}.position(|{x}| {self.asked(kind, x)}) else {{ 77 }}"
        if way == "fold":
            return f"let {n} = {chain}.fold(1usize, |a, {x}| {self.early(self.test(kind, x), 'a', f'a *% 5 +% {self.count(kind, x)}')})"
        if way == "each":
            return f"var {n} = 1usize\n{chain}.each(|{x}| {self.early(self.test(kind, x), '', f'{n} = {n} *% 5 +% {self.count(kind, x)}')})"
        if way == "for":
            return f"var {n} = 1usize\nfor {x} in {chain} {{ {n} = {n} *% 5 +% {self.count(kind, x)} }}"
        if way == "left":
            out = r.choice(["break", "continue", "return sum"])
            return f"var {n} = 1usize\nfor {x} in {chain} {{\nif {self.test(kind, x)} {{ {out} }}\n{n} = {n} *% 5 +% {self.count(kind, x)}\n}}"
        if way == "sum":
            return f"let {n} = {chain}.map(|{x}| {self.counted(kind, x)}).fold(0usize, |a, b| a *% 3 +% b)"
        if way in ("min_by_key", "max_by_key"):
            got = f"{chain}.{way}(|{x}| {self.counted(kind, x)})"
        elif way == "min_by":
            got = f"{chain}.{r.choice(['min_by', 'max_by'])}(|{x}, {y}| ({self.count(kind, x)}).cmp({self.count(kind, y)}))"
        elif way == "find":
            got = f"{chain}.find(|{x}| {self.asked(kind, x)})"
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
            return f'var {y} = ""\nlet m{n} = {chain}.any(|{x}| {self.early(self.test(kind, x), r.choice(['true', 'false']), self.test(kind, x), f'{y} = {x}')})\nlet {n} = {y}.len +% first_byte({y}) +% m{n} as usize'
        elif way == "folded":
            return f'let {n} = {chain}.fold("", |a, {x}| {self.early(self.test(kind, x), r.choice(['a', x, self.literal()]), f'if {x} > a {{ {x} }} else {{ a }}')}).len'
        elif way == "reduced":
            return f'let {n} = ({chain}.reduce(|a, {x}| {self.early(self.test(kind, x), r.choice(['a', x, self.literal()]), r.choice([f"if {x} > a {{ {x} }} else {{ a }}", f""""{{a}}{{{x}}}" """]))}) else {{ "" }}).len'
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
                lines.append(f"{made}\nsum = sum *% 31 +% {self.result}\n")
            if self.r.random() < 0.3:
                lines = ["for k in 0..3usize {\n", *lines, "}\n"]
            whole = "".join([*self.asides, f"\nfn made{self.k}(k: usize) -> usize\n    needs Alloc\n{{\nvar sum = k\nvar seen = 0usize\nlet xs = [k, 4usize, 1, k + 2]\n", *lines, "sum +% seen\n}\n"])
            twin = written(whole, False).replace(f"fn made{self.k}(", f"fn twin{self.k}(").replace(f"maybe{self.k}_", f"twins{self.k}_")
            parts += [facts.cat(written(whole, True)), facts.cat(twin), unnamed.test_of(self.k, f"made{self.k}(i)")]
            parts.append(f'test "twins {self.k}"\n{{\nprovide Alloc = Arena {{}}\nfor i in 0..5usize {{ expect made{self.k}(i) == twin{self.k}(i) }}\n}}\n')
        return facts.cat(PRELUDE, *parts)


def written(text, leaves_early):
    def one(found):
        _, first, ask, other, body, _ = found[0].split("\1")
        if leaves_early:
            return f"{{ {first + '; ' if first else ''}if {ask} {{ return {other} }}; {body} }}"
        return f"{{ {first + '; ' if first else ''}if {ask} {{ {other} }} else {{ {body} }} }}"

    while "\2" in text:
        text = re.sub("\2[^\2\3]*\3", one, text)
    return text


if __name__ == "__main__":
    unnamed.REPAIRS = 1
    unnamed.main(Gen, KEEP, TESTS)
