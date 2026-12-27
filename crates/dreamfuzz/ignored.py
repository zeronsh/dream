import os
import pathlib
import tempfile

import facts
import kept
import unnamed

KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or pathlib.Path(tempfile.gettempdir()) / "dreamfuzz-ignored")
TESTS = 8
PRELUDE = unnamed.PRELUDE + """
struct Bad { why: String, at: S, n: usize }
enum Fault { Text(String), Two { a: Vec<u64>, b: S }, Code(usize), Of(Bad) }

fn bad(n: usize) -> Bad needs Alloc { Bad { why: name(n), at: S.new(n), n } }
fn fault(n: usize) -> Fault needs Alloc { match n % 4 { 0 => Text(name(n)), 1 => Two { a: ones(n), b: S.new(n) }, 2 => Code(n), _ => Of(bad(n)) } }
fn one(n: usize) -> S needs Alloc fails Bad { if n % 3 == 0 { fail bad(n) }; S.new(n) }
fn other(n: usize) -> Vec<u64> needs Alloc fails Fault { if n % 2 == 0 { fail fault(n / 2) }; ones(n) }
fn text(n: usize) -> String needs Alloc fails String { if n % 2 == 0 { fail name(n) }; name(n + 1) }
fn several(n: usize) -> S needs Alloc fails Bad, Fault, String { if n % 5 == 0 { return S.new(other(n)?.len) }; if n % 5 == 1 { return S.new(text(n)?.len) }; one(n)? }
fn plain(n: usize) -> usize needs Alloc fails Bad, Fault { if n % 2 == 0 { one(n)?.id } else { other(n / 2)?.len } }
fn result(n: usize) -> Result<S, Bad> needs Alloc { if n % 2 == 0 { Ok(S.new(n)) } else { Err(bad(n)) } }
fn results(n: usize) -> Iter<Result<S, Bad>> needs Alloc { for i in 0..n % 5 { yield result(i) } }
fn pairs(n: usize) -> Iter<(Vec<u64>, S)> needs Alloc { for i in 0..n % 4 { yield pair(i) } }
fn options(n: usize) -> Iter<S?> needs Alloc { for i in 0..n % 5 { yield maybe(i) } }
fn faults(n: usize) -> Iter<Fault> needs Alloc { for i in 0..n % 6 { yield fault(i) } }
fn wides(n: usize) -> Iter<Wide> needs Alloc { let first = wide(n); for i in 0..n % 3 { yield wide(i) }; yield move first }
"""
STRUCTS = {
    "S": ("S", [("inner", "In"), ("all", "Vec<u64>"), ("two", "(Vec<u64>, String)"), ("id", "usize")]),
    "In": ("In", [("looks", "Vec<u64>"), ("other", "String")]),
    "Wide": ("Wide", [("s", "S"), ("more", "String"), ("may", "S?"), ("id", "usize")]),
    "Bad": ("Bad", [("why", "String"), ("at", "S"), ("n", "usize")]),
}
TUPLES = {"(Vec<u64>, String)": ["Vec<u64>", "String"], "(Vec<u64>, S)": ["Vec<u64>", "S"], "(String, Wide)": ["String", "Wide"]}
ENUMS = {
    "S?": [("Some", ["S"]), ("None", [])],
    "Result<S, Bad>": [("Ok", ["S"]), ("Err", ["Bad"])],
    "Way": [("Left", ["Vec<u64>"]), ("Both", [("v", "Vec<u64>"), ("s", "S")]), ("Gone", [])],
    "Fault": [("Text", ["String"]), ("Two", [("a", "Vec<u64>"), ("b", "S")]), ("Code", ["usize"]), ("Of", ["Bad"])],
}
MADE = {
    "S": ["S.new({})", "wide({}).s", "one({})?"],
    "In": ["S.new({}).inner"],
    "Vec<u64>": ["ones({})", "S.new({}).all"],
    "String": ["name({})"],
    "Wide": ["wide({})"],
    "Bad": ["bad({})"],
    "Way": ["way({})"],
    "Fault": ["fault({})"],
    "S?": ["maybe({})", "wide({}).may"],
    "Result<S, Bad>": ["result({})"],
    "(Vec<u64>, String)": ["S.new({}).two"],
    "(Vec<u64>, S)": ["pair({})"],
    "(String, Wide)": ["beside_it({})"],
}
SEEN = {"S": "weight({})", "In": "{}.looks.len", "Vec<u64>": "sum({})", "String": "{}.len", "Wide": "{}.more.len", "Bad": "weight({}.at)", "usize": "{}"}
CALLS = {"one": ("S", ["Bad"]), "other": ("Vec<u64>", ["Fault"]), "text": ("String", ["String"]), "several": ("S", ["Bad", "Fault", "String"]), "plain": ("usize", ["Bad", "Fault"]), "failing": ("S", ["usize"])}
ITEMS = {"many": "S", "results": "Result<S, Bad>", "pairs": "(Vec<u64>, S)", "options": "S?", "faults": "Fault", "wides": "Wide"}


class Gen(unnamed.Gen):
    def pattern(self, kind, names, depth=2):
        r = self.r
        if r.random() < 0.35 or depth == 0 or kind in ENUMS:
            if r.random() < 0.5:
                return "_"
            v = self.fresh("v")
            names.append((v, kind))
            return v if r.random() < 0.8 else self.unseen(names)
        if kind in STRUCTS:
            name, fields = STRUCTS[kind]
            shown = [(f, k) for f, k in fields if r.random() < 0.6]
            r.shuffle(shown)
            rest = [".."] if len(shown) < len(fields) or r.random() < 0.2 else []
            return f"{name} {{ {', '.join([f'{f}: {self.pattern(k, names, depth - 1)}' for f, k in shown] + rest)} }}"
        if kind in TUPLES:
            return f"({', '.join(self.pattern(k, names, depth - 1) for k in TUPLES[kind])})"
        return "_"

    def unseen(self, names):
        v, _ = names.pop()
        return "_" + v

    def variant(self, of, names):
        name, parts = of
        if not parts:
            return name
        if isinstance(parts[0], tuple):
            shown = [p for p in parts if self.r.random() < 0.6]
            rest = [".."] if len(shown) < len(parts) else []
            return f"{name} {{ {', '.join([f'{f}: {self.pattern(k, names)}' for f, k in shown] + rest)} }}"
        return f"{name}({', '.join(self.pattern(k, names) for k in parts)})"

    def seen(self, names):
        found = [SEEN[k].format(v) if k in SEEN else f"lost(move {v})" for v, k in names]
        return " +% ".join([*found, str(self.r.randrange(9))])

    def out(self, value):
        return self.r.choice([value, value, value, "return sum", *["break", "continue"][: 2 * (self.loops > 0)]])

    def arms(self, kind, value):
        r, arms, all_of = self.r, [], ENUMS[kind][:]
        r.shuffle(all_of)
        for of in all_of[: r.randrange(len(all_of) + 1)]:
            names = []
            arms.append((self.variant(of, names), names))
        if len(arms) < len(all_of) or r.random() < 0.1 and not arms:
            arms.append(("_", []))
        return "\n".join(f"{p} => {value(n)}" for p, n in arms)

    def caught(self, kinds, value):
        r, kinds = self.r, kinds[:]
        r.shuffle(kinds)
        if len(kinds) == 1 and kinds[0] in ENUMS and r.random() < 0.6:
            return self.arms(kinds[0], value)
        if len(kinds) == 1:
            names = []
            p = self.pattern(kinds[0], names) if kinds[0] in STRUCTS else r.choice(["_", "_e"])
            return f"{p} => {value(names)}" + ("" if p[0] in "_v" or ".." in p or True else "")
        arms = []
        for k in kinds[: r.randrange(len(kinds))]:
            names = []
            if k == "Bad" and r.random() < 0.6:
                arms.append(f"{self.whole(k, names)} => {value(names)}")
            else:
                v = self.fresh("v")
                arms.append(f"{k}({r.choice(['_', v])}) => {value([])}" if k == "Fault" and r.random() < 0.5 else f"{self.of_type(k, names)} => {value(names)}")
        return "\n".join([*arms, f"{r.choice(['_', '_e'])} => {value([])}"])

    def whole(self, kind, names):
        name, fields = STRUCTS[kind]
        shown = [(f, k) for f, k in fields if self.r.random() < 0.6]
        return f"{name} {{ {', '.join([f'{f}: {self.pattern(k, names)}' for f, k in shown] + ['..'])} }}"

    def of_type(self, kind, names):
        if kind == "Fault":
            return self.variant(self.r.choice(ENUMS["Fault"]), names)
        if kind == "Bad":
            return self.whole(kind, names)
        return "_e"

    def source(self, kind):
        n = self.r.choice(["k", "sum % 9", str(self.r.randrange(9))])
        return self.r.choice(MADE[kind]).format(n)

    def statement(self, deep):
        r = self.r
        v, n = self.fresh("v"), self.r.choice(["k", "sum % 9", "(k +% 1)", str(self.r.randrange(9))])
        how = r.randrange(13 if deep > 0 else 8)
        if how < 3:
            call = r.choice(list(CALLS))
            kind, errors = CALLS[call]
            value = lambda names: self.out(self.instead(kind, names))
            if r.random() < 0.2:
                return self.line(f"let {v} = {call}({n}) else {{ {value([])} }}\nsum = sum *% 7 +% {SEEN[kind].format(v)}")
            lead = r.choice([f"let {v} = ", f"let {v} = ", "let _ = ", "sum +%= "])
            whole = f"{call}({n}) catch {{\n{self.caught(errors, value)}\n}}"
            if lead == "sum +%= ":
                return self.line(f"let {v} = [{whole}]\nsum +%= {v}.len")
            return self.line(f"{lead}{whole}" + (f"\nsum = sum *% 7 +% {SEEN[kind].format(v)}" if v in lead else ""))
        if how == 3:
            names = []
            kind = r.choice([*STRUCTS, *TUPLES])
            p = self.pattern(kind, names)
            placed = r.random() < 0.4
            lead = f"let {v} = {self.source(kind)}\n" if placed else ""
            return self.line(f"{lead}let {p} = {f'move {v}' if placed else self.source(kind)}\nsum = sum *% 5 +% {self.seen(names)}")
        if how == 4:
            kind = r.choice(list(ENUMS))
            placed = r.random() < 0.4
            lead = f"let {v} = {self.source(kind)}\n" if placed else ""
            return self.line(f"{lead}sum +%= match {f'move {v}' if placed else self.source(kind)} {{\n{self.arms(kind, self.seen)}\n}}")
        if how == 5:
            names, kind = [], r.choice(list(ENUMS))
            p = self.variant(r.choice([x for x in ENUMS[kind] if x[1]]), names)
            if r.random() < 0.5:
                return self.line(f"let {p} = {self.source(kind)} else {{ {self.out('return sum +% 1')} }}\nsum = sum *% 5 +% {self.seen(names)}")
            return self.line(f"if {self.source(kind)} is {p} {{ sum = sum *% 5 +% {self.seen(names)} }}")
        if how == 6:
            placed = r.random() < 0.5
            lead = f"let {v} = result({n})\n" if placed else ""
            u = self.fresh("u")
            end = f"else {{ {self.out('S.new(3)')} }}" if r.random() < 0.3 else "catch {\n" + self.caught(["Bad"], lambda names: self.out(self.instead("S", names))) + "\n}"
            return self.line(f"{lead}let {u} = {f'move {v}' if placed else f'result({n})'} {end}\nsum +%= weight({u})")
        if how == 7:
            kind = r.choice([k for k in MADE if k not in ("Vec<u64>",)])
            return self.line(f"let _ = {self.source(kind)}")
        self.loops += how != 12
        inner = [self.statement(deep - 1) for _ in range(r.randrange(1, 3))]
        self.loops -= how != 12
        if how < 11:
            names = []
            if r.random() < 0.7:
                of = r.choice(list(ITEMS))
                kind, given = ITEMS[of], f"{of}({n})"
            else:
                kind = r.choice(["S", "Wide", "Bad", "(Vec<u64>, S)", "S?"])
                given = f"[{self.source(kind)}, {self.source(kind)}]"
            p = self.pattern(kind, names)
            return self.line(f"for {p} in {given} {{\nsum = sum *% 3 +% {self.seen(names)}\n", *inner, "}")
        if how == 11:
            m = self.fresh("n")
            return self.line(f"var {m} = 0\nwhile {m} < 3 && maybe({n} +% {m}) is Some(_) {{\n{m} += 1\n", *inner, "}")
        return self.line(f"if {n} > 2 {{\n", *inner, "}")

    def instead(self, kind, names):
        if kind == "usize":
            return self.seen(names)
        same = [v for v, k in names if k == kind]
        return f"move {same[0]}" if same and self.r.random() < 0.6 else MADE[kind][0].format(f"({self.seen(names)}) % 9")

    def program(self):
        parts = []
        for k in range(TESTS):
            self.loops = 0
            body = [self.statement(2) for _ in range(self.r.choice([1, 2, 3, 4]))]
            parts.append(kept.cat(f"\nfn made{k}(k: usize) -> usize\n    needs Alloc\n    fails Bad\n{{\nvar sum = k\n", *body, "sum\n}\n"))
            parts.append(unnamed.test_of(k, f"(made{k}(i) catch {{ _ => 7 }})"))
        return facts.cat(PRELUDE, *parts)


if __name__ == "__main__":
    unnamed.main(Gen, KEEP, TESTS)
