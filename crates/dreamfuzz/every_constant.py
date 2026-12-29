import collections
import concurrent.futures
import os
import pathlib
import random
import re
import subprocess
import sys

DREAM = os.environ.get("DREAM") or "dream"
WAS = [x for x in (os.environ.get("WAS") or "").split(":") if x]
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or "every_constant")
JOBS = int(os.environ.get("JOBS") or os.cpu_count())
ALL = int(os.environ.get("ALL") or 40000)
MODES = ["--interp", "-O"]
MAY_BE_UNCLEAR = 0.15
TYPES = {"b": "bool", "n": "usize", "h": "Holds<T>"}
HEAD = """struct Holds<T> { c: static fn(mut Option<T>, T) }
fn set<T: Copy>(mut l: Option<T>, k: T) { l = Some(k) }
fn quiet<T: Copy>(mut l: Option<T>, k: T) { l = None }
fn no<T: Copy>() -> Option<T> { None }
struct Seen { t: str }
"""
SHAPES = {"Leaf": 0, "Word": 0, "Only": 1, "Pair": 2}
VIEWS = {"i32": ("7", "x == 7"), "str": ("word[..]", "x == \"a word\""), "Seen": ("Seen { t: word[..] }", "x.t == \"a word\"")}


class World:
    def __init__(self, seed):
        r = self.r = random.Random(seed)
        self.stores = r.random() < 0.7
        self.members = []
        for t in range(r.randint(1, 3)):
            for _ in range(r.randint(1, 3)):
                self.members.append((t, r.choice("bbnhh"), r.random() < 0.7))
        r.shuffle(self.members)
        self.traits = sorted({m[0] for m in self.members})
        self.defaults = {i: self.expr(m[1], [("Self", self.of(m[0], i))], 2) for i, m in enumerate(self.members) if r.random() < 0.3}
        self.given = {}
        for shape, parts in SHAPES.items():
            for i, m in enumerate(self.members):
                if i in self.defaults and r.random() < 0.5:
                    continue
                names = ["A", "B"][:parts]
                around = [(p, list(range(len(self.members)))) for p in names] * 2 + [("Self", list(range(i)))]
                self.given[shape, i] = self.expr(m[1], around, 2)
        self.tree = self.type_of_parts(r.randint(1, 4))
        self.of_what = r.choice(list(VIEWS))

    def of(self, trait, before):
        return [i for i in range(before) if self.members[i][0] == trait]

    def expr(self, kind, around, depth):
        r = self.r
        known = [(p, i) for p, those in around for i in those if self.members[i][1] == kind]
        if known and r.random() < 0.65:
            return ("of", *r.choice(known))
        if depth and r.random() < 0.6:
            if kind == "b":
                op = r.choice(["||", "&&", "!", ">"])
                if op == "!":
                    return ("!", self.expr("b", around, depth - 1))
                of = "n" if op == ">" else "b"
                return (op, self.expr(of, around, depth - 1), self.expr(of, around, depth - 1))
            if kind == "n" and r.random() < 0.6:
                return ("+", self.expr("n", around, depth - 1), self.expr("n", around, depth - 1))
            return ("if", self.expr("b", around, depth - 1), self.expr(kind, around, depth - 1), self.expr(kind, around, depth - 1))
        return ("is", r.choice([True, False]) if kind == "b" else r.randint(0, 9) if kind == "n" else "set" if self.stores and r.random() < 0.4 else "quiet")

    def type_of_parts(self, depth):
        shape = self.r.choice(list(SHAPES)) if depth else self.r.choice(["Leaf", "Word"])
        return (shape, *[self.type_of_parts(depth - 1) for _ in range(SHAPES[shape])])

    def name(self, i):
        return f"C{i}" if self.members[i][2] else f"f{i}"

    def text(self, x):
        k = x[0]
        if k == "of":
            return f"{x[1]}.{self.name(x[2])}" + ("" if self.members[x[2]][2] else "(no<T>())")
        if k == "is":
            return f"Holds {{ c: {x[1]} }}" if isinstance(x[1], str) else str(x[1]).lower()
        if k == "!":
            return f"!({self.text(x[1])})"
        if k == "if":
            return f"if {self.text(x[1])} {{ {self.text(x[2])} }} else {{ {self.text(x[3])} }}"
        return f"(({self.text(x[1])}) {k} ({self.text(x[2])}))"

    def value(self, tree, i):
        x = self.given.get((tree[0], i)) or self.defaults[i]
        return self.value_of(x, tree)

    def value_of(self, x, tree):
        k = x[0]
        if k == "of":
            return self.value(tree if x[1] == "Self" else tree[1 + "AB".index(x[1])], x[2])
        if k == "is":
            return x[1]
        if k == "!":
            return not self.value_of(x[1], tree)
        if k == "if":
            return self.value_of(x[2 if self.value_of(x[1], tree) else 3], tree)
        a, b = self.value_of(x[1], tree), self.value_of(x[2], tree)
        return {"||": a or b, "&&": a and b, ">": a > b, "+": a + b}[k]

    def member(self, i, x):
        _, kind, is_constant = self.members[i]
        ty = TYPES[kind]
        if is_constant:
            return f"    const C{i}: {ty}" + (f" = {self.text(x)}" if x else "")
        return f"    fn f{i}(of: Option<T>) -> {ty}" + (f" {{ {self.text(x)} }}" if x else "")

    def program(self):
        out = [HEAD]
        for t in self.traits:
            out.append(f"trait T{t}<T: Copy> {{\n" + "\n".join(self.member(i, self.defaults.get(i)) for i, m in enumerate(self.members) if m[0] == t) + "\n}")
        out.append("struct Leaf {}\nstruct Word { text: str }\nstruct Only<A> { a: A }\nstruct Pair<A, B> { a: A, b: B }")
        whole = " + ".join(f"T{t}<T>" for t in self.traits)
        for shape, parts in SHAPES.items():
            names = ["A", "B"][:parts]
            generics = ", ".join(["T: Copy"] + [f"{p}: {whole}" for p in names])
            ty = shape + (f"<{', '.join(names)}>" if names else "")
            for t in self.traits:
                body = "\n".join(self.member(i, self.given[shape, i]) for i, m in enumerate(self.members) if m[0] == t and (shape, i) in self.given)
                out.append(f"impl<{generics}> T{t}<T> for {ty} {{\n{body}\n}}")
        main = ["    let word: String = \"a word\".to_string()"]
        for i, (t, kind, _) in enumerate(self.members):
            out.append(f"fn says{i}<T: Copy, X: {whole}>(x: X, of: Option<T>) -> {TYPES[kind]} {{ {self.text(('of', 'X', i))} }}")
            value, seen = VIEWS[self.of_what]
            made = self.made(self.tree)
            main.append(f"    let none{i}: Option<{self.of_what}> = None")
            main.append(f"    let r{i} = says{i}({made}, none{i})")
            if kind == "h":
                main.append(f"    var l{i}: Option<{self.of_what}> = None\n    (r{i}.c)(mut l{i}, {value})")
                main.append(f"    Out.println(\"{i} {{if l{i} is Some(x) {{ {seen} }} else {{ false }}}}\")")
            else:
                main.append(f"    Out.println(\"{i} {{r{i}}}\")")
        return "\n".join(out) + "\nfn main()\n    needs Out\n{\n    provide Alloc = Heap {}\n" + "\n".join(main) + "\n}\n"

    def made(self, tree):
        if tree[0] == "Leaf":
            return "Leaf {}"
        if tree[0] == "Word":
            return "Word { text: \"a\" }"
        return f"{tree[0]} {{ " + ", ".join(f"{n}: {self.made(t)}" for n, t in zip("ab", tree[1:])) + " }"

    def says(self):
        values = [self.value(self.tree, i) for i in range(len(self.members))]
        shown = [v == "set" if isinstance(v, str) else v for v in values]
        return "".join(f"{i} {str(v).lower() if isinstance(v, bool) else v}\n" for i, v in enumerate(shown))

    def kind(self):
        holds = [i for i, m in enumerate(self.members) if m[1] == "h"]
        if not holds or "c: set" not in self.program():
            return "right"
        if self.of_what == "i32":
            return "right for numbers"
        return "wrong" if any(self.value(self.tree, i) == "set" for i in holds) else "either"


def run(dream, path, mode, env):
    got = subprocess.run([dream, "run", mode, "--no-cache", str(path)], capture_output=True, text=True, errors="replace", env=env, timeout=60)
    return got.returncode, got.stdout, got.stderr


def one(seed):
    w = World(seed)
    path = KEEP / f"{seed}.dream"
    path.write_text(w.program())
    env = {**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "text", "DREAM_CLOSES": os.environ.get("DREAM_CLOSES") or "always", "DREAM_VERIFY": os.environ.get("DREAM_VERIFY") or "1"}
    kind, wanted = w.kind(), w.says()
    was = ["took" if (g := run(d, path, "-O", env))[0] == 0 and g[1] == wanted else "refused" for d in WAS]
    found = f"{kind} accepted"
    said = ""
    for mode in MODES:
        code, out, err = run(DREAM, path, mode, env)
        said = out + err
        if "error[E0201]" in err:
            found = f"{kind} unclear"
            break
        if "error[E0505]" in err:
            found = f"{kind} refused" if kind != "right" else "RIGHT REFUSED"
            break
        if code or out != wanted:
            found = "WRONG RESULT" if out and not "error[E" in err else "NO PROGRAM"
            break
        if kind == "wrong":
            found = "WRONG ACCEPTED"
            break
    if found[1].islower():
        path.unlink()
    if "took" in was and not found.endswith("accepted"):
        found += ", but not before"
    return seed, found, said, wanted


def main():
    if len(sys.argv) > 2 and sys.argv[1] == "show":
        print(World(int(sys.argv[2])).program())
        return
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    KEEP.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        found = list(pool.map(one, range(part, ALL, of)))
    count = collections.Counter(x[1] for x in found)
    print(len(found), "programs:", dict(count))
    bad = [x for x in found if x[1][1].isupper()]
    texts = collections.defaultdict(list)
    for seed, kind, said, wanted in bad:
        texts[kind, (re.findall(r"(?:error|panicked|overflow)[^\n]*", said) or [said[:80]])[0]].append(seed)
    for (kind, text), ids in sorted(texts.items(), key=lambda x: -len(x[1]))[:int(os.environ.get("SHOW") or 8)]:
        print(kind, len(ids), ids[:4], repr(text[:200]))
    are_too_many = sum(n for what, n in count.items() if "unclear" in what) > MAY_BE_UNCLEAR * len(found)
    if are_too_many:
        print("TOO MANY CONSTANTS ARE UNCLEAR")
    sys.exit(bool(bad) or are_too_many)


main()
