import os
import pathlib
import re
import tempfile

import facts
import ignored
import kept
import unnamed

KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or pathlib.Path(tempfile.gettempdir()) / "dreamfuzz-boxed-ways")
TESTS = 8
KINDS = ["S", "Vec<u64>", "String", "Wide"]
PRELUDE = ignored.PRELUDE + """
struct Holds { f: move fn(usize) -> usize, n: usize }
trait Counts { fn count(self, n: usize) -> usize }
impl Counts for Holds { fn count(self, n: usize) -> usize { (self.f)(n) +% self.n } }
struct Handlers { all: Vec<move fn(usize) -> usize> }
impl Handlers {
    fn add(mut self, move f: move fn(usize) -> usize, n: usize) -> usize needs Alloc { self.all.push(move f); n }
    fn run(self, n: usize) -> usize { self.all.iter().fold(n, |s, f| s *% 3 +% f(n)) }
}
fn summed(a: Vec<u64>) -> usize { sum(a) }
fn call(move f: move fn(usize) -> usize, n: usize) -> usize { f(n) }
fn call_last(n: usize, move f: move fn(usize) -> usize) -> usize { f(n) }
fn call_both(move f: move fn(usize) -> usize, n: usize, move g: move fn(usize) -> usize) -> usize { f(n) *% 3 +% g(n) }
fn wrapped(move f: move fn(usize) -> usize) -> (move fn(usize) -> usize)
    needs Alloc
{
    move |n| f(n) +% 1
}
fn once(f: once fn(usize) -> usize, n: usize) -> usize { f(n) }
fn perhaps(f: once fn(usize) -> usize, n: usize) -> usize { if n % 2 == 0 { f(n) } else { n } }
fn numbered(n: usize) -> usize? { if n % 3 == 1 { None } else { Some(n + 1) } }
fn risky(n: usize) -> usize fails usize { if n % 4 == 1 { fail n }; n }
"""


class Gen(ignored.Gen):
    def cond(self):
        return self.r.choice(["k % 2 == 0", "k % 3 == 1", "sum % 2 == 0", "k > 2", "sum % 5 < 2", "k > 100", "k < 100"])

    def reads(self, taken, n):
        return " +% ".join([ignored.SEEN[kind].format(v) for v, kind in taken] + [n])

    def inside(self, taken, n, deep):
        r = self.r
        how = r.randrange(8) if deep else 0
        y, g = self.fresh("y"), self.fresh("g")
        if how == 1:
            return f"{{ let {g} = |{y}: usize| {self.inside(taken, y, deep - 1)}\n{g}({n}) }}"
        if how == 2:
            return f"{{ let own = {n} +% 1\n{self.reads(taken, 'own')} }}"
        if how == 3:
            return f"if {n} % 2 == 0 {{ {self.reads(taken, n)} }} else {{ {n} }}"
        return self.reads(taken, n)

    def boxed(self, taken, deep=2):
        r, n = self.r, self.fresh("n")
        return f"move |{n}| {self.inside(taken, n, deep)}"

    def once_body(self, taken, n, deep=2):
        r = self.r
        how = r.randrange(7) if deep else 0
        g, y = self.fresh("g"), self.fresh("y")
        if how == 1:
            return f"{{ let {g}: move fn(usize) -> usize = {self.boxed(taken, 1)}\n{g}({n}) }}"
        if how == 2:
            return f"{{ let {g} = move |{y}: usize| {self.reads(taken, y)}\n{g}({n}) }}"
        if how == 3:
            return f"call({self.boxed(taken, 1)}, {n})"
        if how == 4:
            return f"{{ if {n} % 2 == 0 {{ return {n} }}\n{self.once_body(taken, n, deep - 1)} }}"
        if how == 5:
            return f"numbered({n}).map(move |{y}| {self.once_body(taken, y, deep - 1)}) else {{ {n} }}"
        return self.reads(taken, n)

    def leaves(self, looped):
        return self.r.choice(["return sum", "return sum", *["continue", "break"] * looped])

    def argument(self, looped):
        r = self.r
        return r.choice(["k", "k", "sum % 7", f"if {self.cond()} {{ {self.leaves(looped)} }} else {{ k }}", f"numbered(k) else {{ {self.leaves(looped)} }}", f"risky(k) else {{ {self.leaves(looped)} }}", f"match k % 3 {{ 0 => {self.leaves(looped)}, 1 => 2, _ => k }}"])

    def pick(self, owned):
        r = self.r
        n = min(len(owned), r.choice([1, 1, 1, 2, 3]))
        taken = r.sample(owned, n)
        return taken, [o for o in owned if o not in taken]

    def takes(self, owned, looped, deep):
        r = self.r
        taken, rest = self.pick(owned)
        how = r.randrange(16)
        add = "sum = sum *% 5 +% "
        g = self.fresh("g")
        if how < 3:
            return [f"{add}call({self.boxed(taken)}, {self.argument(looped)})\n"], rest
        if how == 3:
            return [f"let {g}: move fn(usize) -> usize = {self.boxed(taken)}\n", *self.exit(looped), f"{add}{g}({self.argument(looped)})\n"], rest
        if how == 4:
            return [f"all.push({self.boxed(taken)})\n"], rest
        if how == 5:
            return [f"{add}held.add({self.boxed(taken)}, {self.argument(looped)})\n"], rest
        if how == 6 and rest:
            more, rest = self.pick(rest)
            return [f"{add}call_both({self.boxed(taken)}, {self.argument(looped)}, {self.boxed(more)})\n"], rest
        if how == 7:
            return [f"let {g} = Holds {{ f: {self.boxed(taken)}, n: {self.argument(looped)} }}\n", *self.exit(looped), f"{add}{r.choice([f'{g}.count(k)', f'({g}.f)(k)'])}\n"], rest
        if how == 8:
            return [f"let {g} = wrapped({self.boxed(taken)})\n", *self.exit(looped), f"{add}{g}(k)\n"], rest
        if how == 9:
            n = self.fresh("n")
            return [f"{add}{r.choice(['once', 'perhaps'])}({r.choice(['move ', 'move ', ''])}|{n}| {self.once_body(taken, n)}, k)\n"], rest
        if how == 10:
            n = self.fresh("n")
            return [f"{add}(numbered(k).map(move |{n}| {self.once_body(taken, n)}) else {{ 3 }})\n"], rest
        if how == 11:
            return [f"let {g}: move fn(usize) -> usize = if {self.cond()} {{ {self.boxed(taken)} }} else {{ {self.boxed(r.choice([taken, []]))} }}\n", f"{add}{g}(k)\n"], rest
        if how == 12:
            n = self.fresh("n")
            return [f"let {g} = move |{n}: usize| {self.inside(taken, n, 2)}\n", *self.exit(looped), f"{add}{r.choice([f'{g}(k)', f'call(move {g}, k)'])}\n"], rest
        if how == 13:
            return [f"let {g}: Vec<move fn(usize) -> usize> = [{self.boxed(taken)}, {self.boxed([])}]\n", *self.exit(looped), f"{add}{g}[0](k)\n"], rest
        if how == 14 and self.r.random() < 0.7:
            return [f"let {g}: any Counts = Holds {{ f: {self.boxed(taken)}, n: 2 }}\n", *self.exit(looped), f"{add}{g}.count(k)\n"], rest
        return [f"{add}call_last({self.argument(looped)}, {self.boxed(taken)})\n"], rest

    def exit(self, looped):
        r = self.r
        if r.random() < 0.5:
            return []
        return [r.choice([f"if {self.cond()} {{ {self.leaves(looped)} }}\n", f"let {self.fresh('q')} = numbered(k) else {{ {self.leaves(looped)} }}\n", f"let {self.fresh('q')} = risky(k) else {{ {self.leaves(looped)} }}\n"])]

    def made(self):
        r = self.r
        v, kind = self.fresh("x"), r.choice(KINDS)
        how = r.choice(["let", "let", "var"])
        return v, kind, f"{how} {v} = {ignored.MADE[kind][0].format('k')}\n"

    def body(self, owned, looped, deep):
        r, lines = self.r, []
        owned = list(owned)
        for _ in range(r.choice([1, 2, 3, 4])):
            how = r.randrange(12)
            if how < 2 or not owned:
                v, kind, line = self.made()
                owned.append((v, kind))
                lines.append(line)
            elif how < 4:
                lines += self.exit(looped)
            elif how < 8:
                more, owned = self.takes(owned, looped, deep)
                lines += more
            elif how == 8 and deep:
                a, b = self.body(owned, looped, deep - 1), self.body(owned, looped, deep - 1)
                lines += [f"if {self.cond()} {{\n", *a[0], "} else {\n" if r.random() < 0.5 else "}\n"]
                left = [a[1]]
                if lines[-1] == "} else {\n":
                    lines += [*b[0], "}\n"]
                    left.append(b[1])
                owned = [o for o in owned if all(o in x for x in left)]
            elif how == 9 and deep:
                arms = [self.body(owned, looped, deep - 1) for _ in range(3)]
                lines.append("match k % 3 {\n")
                for p, (inner, _) in zip("01_", arms):
                    lines += [f"{p} => {{\n", *inner, "}\n"]
                lines.append("}\n")
                owned = [o for o in owned if all(o in x for _, x in arms)]
            elif how == 10 and deep:
                lines += [f"for {self.fresh('i')} in 0..k {{\n", *self.body([], True, deep - 1)[0], "}\n"]
            else:
                v, kind = r.choice(owned)
                lines.append(f"sum = sum *% 3 +% {ignored.SEEN[kind].format(v)}\n")
        return lines, owned

    def program(self):
        r, parts = self.r, []
        for k in range(TESTS):
            lines = ["var all: Vec<move fn(usize) -> usize> = []\n", "var held = Handlers { all: [] }\n"]
            owned = []
            for _ in range(r.choice([1, 1, 2, 3])):
                v, kind, line = self.made()
                owned.append((v, kind))
                lines.append(line)
            for _ in range(r.choice([1, 2])):
                more, owned = self.body(owned, False, 2)
                lines += more
            lines.append("sum = all.iter().fold(sum, |s, f| s *% 7 +% f(k)) +% held.run(k)\n")
            text = "".join(re.sub(r"\bsum\(", "summed(", line) for line in lines)
            parts.append(kept.cat(f"\nfn made{k}(k: usize) -> usize\n    needs Alloc\n{{\nvar sum = k\n", text, "sum\n}\n"))
            parts.append(unnamed.test_of(k, f"made{k}(i)"))
        return facts.cat(PRELUDE, *parts)


if __name__ == "__main__":
    unnamed.main(Gen, KEEP, TESTS)
