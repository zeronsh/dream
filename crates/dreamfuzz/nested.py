import pathlib
import random
import tempfile

import facts
import kept
import unnamed

KEEP = pathlib.Path(tempfile.gettempdir()) / "dreamfuzz-nested"
TESTS = 8
PRELUDE = unnamed.PRELUDE.replace("use guard.Guard\n", "use guard.Guard\nuse std.lock.Lock\nuse std.refs.Ref\n") + """
service Notes {
    fn note(n: usize)
    fn noted() -> usize
}
struct Kept { all: Vec<S> = [], last: usize = 0 }
impl Notes for Kept {
    fn note(mut self, n: usize) { self.last = self.last *% 3 +% n }
    fn noted(self) -> usize { self.last +% self.all.len }
}
struct Shut { all: Vec<S> = [], name: String = "" }

fn list(n: usize) -> Vec<S> needs Alloc { [S.new(n), S.new(n + 2)] }
fn weights(all: [S]) -> usize { var sum = all.len; for s in all { sum = sum *% 5 +% weight(s) }; sum }
fn shut(n: usize) -> Shut needs Alloc { Shut { all: list(n), name: name(n) } }
fn weigh_way(w: Way) -> usize { match w { Left(v) => sum(v), Both { v, s } => sum(v) +% weight(s), Gone => 3 } }
fn weigh_wide(w: Wide) -> usize { weight(w.s) +% w.more.len +% (if w.may is Some(s) { weight(s) } else { 1 }) }
fn taken(move all: Vec<S>, n: usize) -> usize
    needs Alloc
{
    if n % 4 == 1 { return all.len }
    provide Alloc = Heap {}
    let more = list(n)
    if n % 4 == 2 { return more.len }
    weights(all) +% weights(more)
}
fn apart<T>(run: once fn() -> T) -> T { run() }
fn at_most(n: usize, most: usize) -> usize fails usize { if n > most { fail n }; n }
"""
KINDS = {
    "S": ("S.new({})", "weight({})"),
    "Vec<S>": ("list({})", "weights({})"),
    "Vec<u64>": ("ones({})", "sum({})"),
    "String": ("name({})", "{}.len"),
    "Way": ("way({})", "weigh_way({})"),
    "Wide": ("wide({})", "weigh_wide({})"),
    "Shut": ("shut({})", "weights({}.all)"),
    "S?": ("maybe({})", "(if {} is Some(s) {{ weight(s) }} else {{ 2 }})"),
}
PARTS = {"S": [("all", "Vec<u64>"), ("inner.other", "String")], "Wide": [("s", "S"), ("more", "String")], "Shut": [("all", "Vec<S>"), ("name", "String")]}


class Gen(kept.Gen):
    def number(self):
        return self.r.choice(["k", "k", "sum % 7", *self.numbers, str(self.r.randrange(9))])

    def test(self):
        return self.r.choice([f"({self.number()} +% {self.r.randrange(5)}) % {self.r.randrange(2, 6)} == {self.r.randrange(2)}", f"{self.number()} > {self.r.randrange(1, 5)}"])

    def made(self, kind):
        if self.r.random() < 0.1:
            return f"(if {self.test()} {{ {self.made(kind)} }} else {{ {self.made(kind)} }})"
        return KINDS[kind][0].format(self.number())

    def seen(self, v, kind):
        return KINDS[kind][1].format(v)

    def named(self, v, kind, apart=False):
        self.live.append((v, kind, self.allocs, self.loops))

    def out(self):
        ways = ["return sum", "return sum +% 1", "fail sum", f"sum +%= at_most({self.number()}, {self.r.randrange(4)})?"]
        return self.r.choice(ways + ["break", "break", "continue", "continue"] * (self.loops > 0))

    def leaving(self):
        if self.live and self.r.random() < 0.4:
            v, kind, *_ = self.r.choice(self.live)
            u = self.fresh("u")
            return self.line(f"if {self.test()} {{\nlet {u} = move {v}\nsum +%= {self.seen(u, kind)}\n{self.out()}\n}}")
        return self.line(f"if {self.test()} {{ {self.out()} }}")

    def body(self, count, deep, loop=False):
        saved = [*self.live], [*self.numbers], self.allocs, self.loops
        self.loops += loop
        inner = [self.statement(deep - 1) for _ in range(count)]
        inner += [self.line(f"sum = sum *% 3 +% {self.seen(v, kind)}") for v, kind, *_ in self.live[len(saved[0]):] if self.r.random() < 0.6]
        gone = {x[0] for x in saved[0]} - {x[0] for x in self.live}
        self.live, self.numbers, self.allocs, self.loops = saved
        self.live = [x for x in self.live if x[0] not in gone]
        return inner

    def take(self):
        found = self.r.choice(self.live)
        self.live.remove(found)
        return found

    def beside(self):
        return [x for x in self.live if x[2] == self.allocs and self.r.random() < 0.95] or self.live

    def closed(self, v):
        old, kind, *_ = self.take()
        return self.line(f"let {v} = {self.r.choice(['move ', ''])}|| {self.seen(old, kind)}\nsum +%= {v}()")

    def nameless(self):
        old, kind, *_ = self.r.choice(self.beside() if self.r.random() < 0.4 else self.live)
        lead = self.r.choice(["let _ = ", ""])
        if kind.startswith("Vec"):
            return self.line(f"{lead}{old}.pop()")
        if kind == "S?":
            return self.line(f"{lead}take(mut {old})")
        if kind in PARTS:
            part, of = self.r.choice(PARTS[kind])
            return self.line(f"{lead}take(mut {old}.{part})" if of != "S" else f"{lead}take(mut {old}.s.all)")
        self.live = [x for x in self.live if x[0] != old]
        return self.line(f"let _ = same(move {old})")

    def alloc(self):
        self.allocs += 1
        return self.line(f"provide Alloc = {self.r.choice(['Guard {}', 'Guard {}', 'Heap {}', 'Arena {}', 'Arena(200)'])}")

    def statement(self, deep):
        r = self.r
        how = r.random()
        v, u, kind = self.fresh("v"), self.fresh("u"), r.choice(list(KINDS))
        if how < 0.2 or not self.live:
            node = self.line(f"{r.choice(['let', 'var'])} {v} = {self.made(kind)}")
            self.named(v, kind)
            return node
        if how < 0.24:
            return self.closed(v)
        if how < 0.36 and self.allocs < 4:
            return self.alloc()
        if how < 0.46:
            return self.leaving()
        if how < 0.52:
            old, kind, *_ = self.take()
            node = self.line(f"{r.choice(['let', 'var'])} {v} = {r.choice([f'move {old}', f'same(move {old})', f'run(|| move {old})', f'apart(|| move {old})'])}")
            self.named(v, kind)
            return node
        if how < 0.55:
            old, kind, *_ = self.take()
            if kind == "Vec<S>":
                return self.line(f"sum +%= taken(move {old}, {self.number()})")
            return self.line(f"sum +%= lost(move {old})")
        if how < 0.59:
            old, kind, *_ = self.take()
            if kind not in PARTS:
                return self.line(f"let {v} = [move {old}]\nsum +%= {v}.len")
            part, of = r.choice(PARTS[kind])
            node = self.line(f"let {v} = move {old}.{part}")
            self.named(v, of)
            return node
        if how < 0.62:
            old, kind, *_ = r.choice(self.beside())
            return self.line(f"{old} = {self.made(kind)}")
        if how < 0.63:
            old, kind, *_ = r.choice(self.beside())
            return self.line(f"run(|| {{ {old} = {self.made(kind)} }})" if r.random() < 0.5 else f"var {u} = {r.choice(['move ', ''])}|| {{ {old} = {self.made(kind)}\nsum +%= {self.seen(old, kind)} }}\n{u}()\n{u}()")
        if how < 0.65:
            old, kind, *_ = r.choice(self.live)
            return self.line(f"defer sum = sum *% 7 +% {self.seen(old, kind)}")
        if how < 0.66:
            return self.closed(v)
        if how < 0.68:
            return self.nameless()
        if how < 0.7:
            return self.line(f"let {v} = Lock.new({self.made('Vec<S>')})\nsum +%= {v}.read(|x| x.len)")
        if how < 0.72:
            return self.line(f"{{\nprovide Alloc = Arena {{}}\nlet {v} = Ref.new({self.number()})\nsum +%= {v}.get()\n}}")
        if how < 0.75:
            return self.line(f"provide Notes = Kept {{ all: {self.made('Vec<S>')} }}\nNotes.note(sum % 9)\nsum +%= Notes.noted()")
        if how < 0.78:
            return self.line(f"sum = sum *% 3 +% (made{r.randrange(self.k)}({self.number()} % 5) catch {{ e => e }})" if self.k else f"sum +%= taken({self.made('Vec<S>')}, {self.number()})")
        if deep <= 0:
            old, kind, *_ = r.choice(self.live)
            return self.line(f"sum = sum *% 3 +% {self.seen(old, kind)}")
        how, n = r.randrange(7), self.fresh("n")
        loop = how in (2, 3, 4)
        if loop:
            self.numbers.append(n)
        lead = [self.alloc()] if r.random() < 0.6 and self.allocs < 4 else []
        inner = lead + self.body(r.randrange(1, 5), deep, loop)
        self.allocs -= len(lead)
        if loop:
            self.numbers.remove(n)
        if how == 0:
            return self.line(f"if {self.test()} {{\n", *inner, "}")
        if how == 1:
            return self.line(f"if {self.test()} {{\n", *inner, "} else {\n", *self.body(r.randrange(1, 3), deep), "}")
        if how == 2:
            return self.line(f"for {n} in 0..{r.randrange(2, 5)}usize {{\n", *inner, "}")
        if how == 3:
            return self.line(f"var {n} = 0usize\nloop {{\n{n} += 1\nif {n} > {r.randrange(1, 5)} {{ break }}\n", *inner, "}")
        if how == 4:
            return self.line(f"var {n} = 0usize\nfor {u} in {self.made('Vec<S>')} {{\n{n} += {u}.id\n", *inner, "}")
        if how == 5:
            return self.line(f"match maybe({self.number()}) {{\nSome({u}) => {{\nsum +%= {u}.id\n", *inner, "}\nNone => {}\n}")
        return self.line("{\n", *inner, "}")

    def a_turn(self):
        n, held = self.fresh("n"), self.live
        self.live, self.numbers, self.loops = [], [n], 1
        made = [self.line(f"let {v} = {self.made(kind)}") for v, kind in [(self.fresh("v"), self.r.choice(list(KINDS))) for _ in range(self.r.randrange(1, 3))] if not self.named(v, kind)]
        inner = [*made, self.alloc(), *[self.statement(self.r.randrange(2)) for _ in range(self.r.randrange(1, 4))]]
        self.live, self.numbers, self.allocs, self.loops = held, [], 0, 0
        return [self.line(f"for {n} in 0..{self.r.randrange(1, 5)}usize {{\n", *inner, "}"), *self.body(self.r.randrange(2), 1)]

    def program(self):
        parts = []
        for self.k in range(TESTS):
            r = self.r
            self.live, self.numbers, self.allocs, self.loops = [("given", "Vec<S>", 0, 0)], [], 0, 0
            body = self.a_turn() if r.random() < 0.4 else self.body(r.randrange(4, 9), 3)
            head = f"\nfn whole{self.k}(k: usize, move given: Vec<S>) -> usize\n    needs Alloc\n    fails usize\n{{\nvar sum = k\n"
            parts.append(facts.cat(head, *body, f"sum\n}}\nfn made{self.k}(k: usize) -> usize needs Alloc fails usize {{ whole{self.k}(k, list(k))? }}\n"))
            parts.append(unnamed.test_of(self.k, f"(made{self.k}(i) catch {{ e => e +% 1 }})"))
        return facts.cat(PRELUDE, *parts)


if __name__ == "__main__":
    unnamed.main(Gen, KEEP, TESTS)
