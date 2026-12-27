import os
import pathlib
import tempfile

import facts
import ignored
import kept
import unnamed

KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or pathlib.Path(tempfile.gettempdir()) / "dreamfuzz-fed")
TESTS = 8
KINDS = ["S", "Vec<u64>", "String", "Wide", "S?", "Way", "Fault", "Bad", "(Vec<u64>, S)", "(String, Wide)"]
PRELUDE = ignored.PRELUDE + """
fn summed(a: Vec<u64>) -> usize { sum(a) }
fn once_run<T>(f: once fn() -> T) -> usize { let _a = f(); 1 }
fn dropped<T>(f: fn(usize) -> T, n: usize) -> usize { for i in 0..n { let _ = f(i) }; n }
fn asked<T>(f: fn(usize) -> T, n: usize) -> T { let _ = f(n +% 1); f(n) }
fn last<T>(f: fn(usize) -> T, n: usize) -> T { var a = f(0); for i in 1..n { a = f(i) }; a }
fn taken<T>(f: fn(usize) -> T, g: fn(move T) -> usize, n: usize) -> usize { let a = f(n); g(move a) }
"""


class Gen(ignored.Gen):
    def seen_of(self, kind, value):
        return ignored.SEEN[kind].format(value).replace("sum(", "summed(") if kind in ignored.SEEN else f"lost({value if not value.isidentifier() else f'move {value}'})"

    def ask(self, f):
        return f"{self.how[f][0]}({self.r.choice(['n', 'sum % 9', '(n +% 1)', str(self.r.randrange(9))])})"

    def step(self, deep):
        r, v = self.r, self.fresh("v")
        f = r.choice(list(self.how))
        call, kind = self.ask(f), self.how[f][1]
        seen = self.seen_of(kind, v)
        if self.taker == kind and r.random() < 0.6:
            if r.random() < 0.3:
                return self.line(f"let {v} = {call}\nif sum % 3 > 0 {{ sum +%= {self.take}(move {v}) }}")
            return self.line(f"sum = sum *% 3 +% {r.choice([f'{self.take}({call})', f'given_on{self.k}({self.at}{call})'])}")
        how = r.randrange(16 if deep else 12)
        if how == 0:
            return self.line(f"let {v} = {call}\nsum = sum *% 7 +% {seen}")
        if how == 1:
            return self.line(f"sum = sum *% 5 +% {self.seen_of(kind, call)}")
        if how == 2:
            return self.line(f"let _ = {call}")
        if how == 3:
            return self.line(f"var {v} = {call}\nif sum % 3 > 0 {{ {v} = {self.ask(f)} }}\nsum +%= {seen}")
        if how == 4:
            return self.line(f"let {v} = {call}\nif sum % 2 == 0 {{ sum +%= lost(move {v}) }}")
        if how == 5:
            names = []
            p = self.pattern(kind, names) if kind not in ignored.ENUMS else self.fresh("w")
            return self.line(f"let {p} = {call}\nsum = sum *% 5 +% {self.seen(names)}")
        if how == 6 and kind in ignored.ENUMS:
            return self.line(f"sum +%= match {call} {{\n{self.arms(kind, self.seen)}\n}}")
        if how == 7:
            return self.line(f"sum +%= dropped({self.passed(f)}, n % 4)")
        if how == 8:
            u = r.choice(["asked", "last"])
            return self.line(f"let {v} = {u}({self.passed(f)}, n % 5)\nsum +%= {seen}")
        if how == 9:
            return self.line(f"sum +%= taken({self.passed(f)}, |x| {r.choice(['4', self.seen_of(kind, 'x')])}, n)")
        if how == 10:
            return self.line(f"let {v} = [{call}, {call}]\nsum +%= {v}.len")
        if how == 11:
            return self.line(f"let {v} = {call}\nif sum % 5 == 1 {{ {self.out('return sum')} }}\nsum +%= {seen}")
        self.loops += how < 14
        inner = [self.step(deep - 1) for _ in range(r.randrange(1, 3))]
        self.loops -= how < 14
        return self.line(f"for n in 0..{r.randrange(1, 4)}usize {{\n" if how < 14 else "if sum % 4 > 0 {\n", *inner, "}")

    def passed(self, f):
        name = self.how[f][0]
        return name if name.isidentifier() and self.r.random() < 0.7 else f"|i| {name}(i)"

    def maker(self, kind, outer):
        r = self.r
        same = [name for name, k in outer if k == kind]
        if same and r.random() < 0.6:
            return r.choice([same[0], f"|i| {same[0]}(i)", f"|i| {{ let _ = {same[0]}(i +% 1); {same[0]}(i) }}"])
        made = r.choice([m for m in ignored.MADE[kind] if "?" not in m]).format(r.choice(["i", "(i +% k)"]))
        return r.choice([f"|i| {made}", f"|i| {{ let a = {made}; a }}", f"|i| if i % 2 == 0 {{ {made} }} else {{ {made.replace('i', 'i', 1)} }}"])

    def keeper(self, kind):
        r, names = self.r, []
        body = r.choice(["4", self.seen_of(kind, "x"), "lost(move x)", "apart", "makes"])
        if body == "apart":
            p = self.pattern(kind, names) if kind not in ignored.ENUMS else "_"
            body = f"{{ let {p} = move x\n{self.seen(names)} }}"
        if body == "makes":
            body = f"{{ let own = name(k)\n{self.seen_of(kind, 'x')} +% own.len }}"
        return f"move |x| {body}" + (" +% k" if body[0] != "{" and r.random() < 0.3 else "")

    def takes_over(self, k, kind, is_alone):
        r, names = self.r, []
        body = r.choice(["4", self.seen_of(kind, "x"), "lost(move x)", "self.n", "apart", *(["stays"] * 2 if self.way == "any" and is_alone else [])])
        if body == "apart":
            p = self.pattern(kind, names) if kind not in ignored.ENUMS else "_"
            body = f"{{ let {p} = move x\n{self.seen(names)} }}"
        stays = body == "stays"
        if stays:
            body = "{ let had = self.last is Some(_)\nself.last = Some(move x)\nif had { 1 } else { self.n } }"
        me = "mut self" if stays else "self"
        fields = "n: usize" + (f", last: Option<{kind}>" if stays else "")
        made = f"TookBy{k} {{ n: k" + (", last: None" if stays else "") + " }"
        self.is_changed = stays
        return made, f"\nstruct TookBy{k} {{ {fields} }}\nimpl Took{k} for TookBy{k} {{ fn take({me}, move x: {kind}) -> usize {{ {body} }} }}\n"

    def program(self):
        r, parts = self.r, []
        for k in range(TESTS):
            self.loops = 0
            kinds = [r.choice(KINDS) for _ in range(r.choice([1, 1, 2]))]
            names = ["f", "g"][: len(kinds)]
            held = r.random() < 0.3
            self.k, self.taker = k, r.choice([*kinds, None])
            self.way, self.take, self.at = r.choice(["field", "any", "service"]), "(t.take)", "t, "
            made_by, written, self.is_changed = "", "", False
            if self.taker and self.way != "field":
                made_by, written = self.takes_over(k, self.taker, held or len(names) == 1)
                self.take, self.at = ("t.take", "mut t, " if self.is_changed else "t, ") if self.way == "any" else (f"Took{k}.take", "")
            self.how = {f: (f"(h.{f})" if held else f, kind) for f, kind in zip(names, kinds)}
            body = [self.step(2) for _ in range(r.choice([1, 2, 3, 4]))]
            fields = ", ".join(f"{f}: {'move ' if held else ''}fn(usize) -> {kind}" for f, kind in zip(names, kinds))
            if held:
                parts.append(f"\nstruct Held{k} {{ {fields} }}\n")
            of = {"field": f"t: Took{k}, ", "any": f"{'mut ' if written and self.is_changed else ''}t: any Took{k}, ", "service": ""}[self.way]
            taker = ", " + of.removesuffix(", ") if self.taker and of else ""
            if taker and self.is_changed:
                taker += " from " + ("h" if held else names[0])
            asks = f"\n    needs Took{k}" if self.taker and self.way == "service" else ""
            if written:
                me = "mut self, " if self.is_changed else "self, "
                head = f"trait Took{k} {{ fn take({me}" if self.way == "any" else f"service Took{k} {{ fn take("
                parts.append(f"\n{head}move x: {self.taker}) -> usize }}\n{written}fn given_on{k}({of}move x: {self.taker}) -> usize{asks}\n{{ {self.take}(move x) }}\n")
            elif taker:
                parts.append(f"\nstruct Took{k} {{ take: move fn(move {self.taker}) -> usize }}\nfn given_on{k}(t: Took{k}, move x: {self.taker}) -> usize {{ (t.take)(move x) }}\n")
            parts.append(kept.cat(f"\nfn fed{k}({f'h: Held{k}' if held else fields}{taker}, n: usize) -> usize{asks}\n{{\nvar sum = n\n", *body, "sum\n}\n"))
            outer = [(f"c{i}", kind) for i, kind in enumerate(kinds) if r.random() < 0.5 and not held and not self.taker]
            lets = "".join(f"let {c} = {self.maker(kind, [])}\n" for c, kind in outer)
            lets = lets.replace("= |i|", "= |i: usize|")
            makers = [self.maker(kind, outer) for kind in kinds]
            if held:
                given = f"Held{k} {{ {', '.join(f'{f}: move {m}' for f, m in zip(names, makers))} }}"
            else:
                given = ", ".join(makers)
            if self.taker and self.way == "field":
                given += f", Took{k} {{ take: {self.keeper(self.taker)} }}"
            if self.taker and self.way == "any":
                given += f", {'mut t' if self.is_changed else made_by}"
            call = f"fed{k}({given}, k)"
            inside = r.choice(["", "", "Heap", "Arena", "Guard"])
            if written and self.way == "service":
                call = f"{{\nprovide Took{k} = {made_by}\n{call}\n}}"
            if inside:
                call = f"{{\nprovide Alloc = {inside} {{}}\n{r.choice(['', 'let _own = name(k)'])}\n{call}\n}}"
            if written and self.way == "any":
                call = f"{{\nvar t: any Took{k} = {made_by}\n{call}\n}}"
            twice = f"{call} +% {call}" if r.random() < 0.2 else call
            parts.append(self.line(f"\nfn made{k}(k: usize) -> usize\n    needs Alloc\n{{\n{lets}{twice}\n}}\n"))
            parts.append(unnamed.test_of(k, f"made{k}(i)"))
        return facts.cat(PRELUDE, *parts)


if __name__ == "__main__":
    unnamed.main(Gen, KEEP, TESTS)
