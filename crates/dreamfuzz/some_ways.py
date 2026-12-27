import os
import pathlib
import re
import tempfile

import facts
import ignored
import kept
import unnamed

KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or pathlib.Path(tempfile.gettempdir()) / "dreamfuzz-some-ways")
TESTS = 8
KINDS = ["S", "Vec<u64>", "String", "Wide", "S?", "Way", "Fault", "Bad", "(Vec<u64>, S)", "(String, Wide)"]
PRELUDE = "use std.thread.threads\n" + ignored.PRELUDE + """
@noinline
fn run_apart<T>(f: once fn() -> T) -> T { f() }
fn summed(a: Vec<u64>) -> usize { sum(a) }
fn here<T>(f: once fn() -> T) -> T { f() }
fn through<T>(f: once fn() -> T) -> T { run_apart(|| f()) }
@noinline
fn perhaps(f: once fn() -> usize, n: usize) -> usize { if n % 2 == 0 { f() } else { n } }
fn perhaps_here(f: once fn() -> usize, n: usize) -> usize { if n % 3 == 0 { return 1 }; f() }
fn either(f: once fn() -> usize, g: once fn() -> usize, n: usize) -> usize { if n % 2 == 0 { f() } else { g() } }
fn both_ways(f: once fn() -> usize, g: once fn() -> usize) -> usize { f() *% 3 +% g() }
fn on_thread(f: once fn() -> usize) -> usize { var n = 0usize; threads(|mut t| t.start(|| { n = f() })); n }
fn on_threads(f: once fn() -> usize, g: once fn() -> usize) -> usize { var (n, m) = (0usize, 0usize); threads(|mut t| { t.start(|| { n = f() }); t.start(|| { m = g() }) }); n *% 3 +% m }
"""


class Gen(ignored.Gen):
    def cond(self):
        return self.r.choice(["k % 2 == 0", "k % 3 == 1", "sum % 2 == 0", "k > 2", "sum % 5 < 2", "k > 100", "k < 100"])

    def threads(self, how):
        return [] if self.has_alloc else [how, how]

    def takes(self, v, kind):
        r = self.r
        how = r.randrange(8)
        if how == 0 and kind in ignored.ENUMS:
            return f"match move {v} {{\n{self.arms(kind, self.seen)}\n}}"
        if how == 1 and kind in ignored.STRUCTS:
            field, k = r.choice(ignored.STRUCTS[kind][1])
            if k in KINDS:
                return f"lost(move {v}.{field})"
        if how == 2 and kind not in ignored.ENUMS:
            names = []
            p = self.pattern(kind, names)
            return f"{{ let {p} = move {v}\n{self.seen(names)} }}"
        if how == 3:
            w = self.fresh("w")
            return f"{{ let {w} = move {v}\n{ignored.SEEN[kind].format(w) if kind in ignored.SEEN else '3'} }}"
        if how == 4:
            return f"{{ let {self.fresh('w')} = [move {v}]\n2 }}"
        return f"lost(move {v})"

    def body(self, owned, deep=2):
        r = self.r
        if not owned:
            return str(r.randrange(9))
        v, kind = r.choice(owned)
        rest = [o for o in owned if o[0] != v]
        how = r.randrange(9 if deep else 3)
        if how < 2:
            return f"{{ let a = {self.takes(v, kind)}\na +% {self.body(rest, deep - 1) if deep else '1'} }}"
        if how == 2:
            return ignored.SEEN[kind].format(v) if kind in ignored.SEEN else "5"
        if how < 5:
            return f"if {self.cond()} {{ {self.body(owned, deep - 1)} }} else {{ {self.body(owned, deep - 1)} }}"
        if how == 5:
            return f"{{ if {self.cond()} {{ return {r.randrange(9)} }}\n{self.body(owned, deep - 1)} }}"
        if how == 6:
            return f"match k % 3 {{ 0 => {self.body(owned, deep - 1)}, 1 => {self.body(owned, deep - 1)}, _ => {self.body(owned, deep - 1)} }}"
        if how == 7 and self.has_alloc:
            return f"{{ let own = name(k)\n{self.body(owned, deep - 1)} +% own.len }}"
        return f"{r.choice(['run_apart', 'here', 'through'])}(|| {self.body(owned, deep - 1)})"

    def program(self):
        r, parts = self.r, []
        for k in range(TESTS):
            self.loops = 0
            owned, lines = [], []
            for _ in range(r.choice([1, 1, 2, 3])):
                v, kind = self.fresh("x"), r.choice(KINDS)
                lines.append(self.line(f"let {v} = {r.choice([m for m in ignored.MADE[kind] if '?' not in m]).format('k')}"))
                owned.append((v, kind))
            inside = r.choice(["", "", "", "Heap", "Arena", "Guard"])
            if inside:
                lines.append(f"provide Alloc = {inside} {{}}\nlet inner = name(k)\nsum +%= inner.len\n")
            how = r.randrange(9)
            self.has_alloc = r.random() < 0.7
            if how < 4:
                call = f"{r.choice(['run_apart', 'here', 'through', *self.threads('on_thread')])}(|| {self.body(owned)})"
            elif how == 4:
                call = f"{r.choice(['perhaps', 'perhaps_here'])}(|| {self.body(owned)}, k)"
            elif how == 5:
                cut = r.randrange(len(owned) + 1)
                call = f"either(|| {self.body(owned[:cut])}, || {self.body(owned[cut:])}, k)"
            elif how == 6:
                cut = r.randrange(len(owned) + 1)
                call = f"{r.choice(['both_ways', *self.threads('on_threads')])}(|| {self.body(owned[:cut])}, || {self.body(owned[cut:])})"
            else:
                lines.append(f"let f = || {{ let a: usize = {self.body(owned)}\na }}\n")
                call = r.choice(["f()", "run_apart(f)", *self.threads("on_thread(f)"), "run_apart(|| f())", f"if {self.cond()} {{ f() }} else {{ 8 }}"])
            lines.append(f"sum = sum *% 5 +% {call}\n")
            lines = [re.sub(r"\bsum\(", "summed(", line) if isinstance(line, str) else line for line in lines]
            parts.append(kept.cat(f"\nfn made{k}(k: usize) -> usize\n    needs Alloc\n{{\nvar sum = k\n", *lines, "sum\n}\n"))
            parts.append(unnamed.test_of(k, f"made{k}(i)"))
        return facts.cat(PRELUDE, *parts)


if __name__ == "__main__":
    unnamed.main(Gen, KEEP, TESTS)
