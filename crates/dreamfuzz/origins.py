import collections
import concurrent.futures
import os
import pathlib
import random
import re
import subprocess
import sys

from facts import BATCH, KEEP, REPAIRS, Node, ask, cat, repaired, shown
os.environ.setdefault("DREAM_VERIFY", "1")

DREAM = os.environ.get("DREAM", str(pathlib.Path(__file__).resolve().parents[2] / "target/debug/dream"))

PRELUDE = """use std.alloc.Arena
use std.mem.swap
use std.collections.Deque

struct Row { cells: Vec<str>, last: str, text: String }

trait Sum {
    fn sum(self) -> i64
}
impl Sum for str {
    fn sum(self) -> i64 {
        var n = self.len as i64
        for b in self.bytes() { n = n *% 31 +% b as i64 }
        n
    }
}
impl Sum for String {
    fn sum(self) -> i64 { self.as_str().sum() }
}
impl<S: Sum> Sum for Vec<S> {
    fn sum(self) -> i64 { self.iter().map(|p| p.sum()).fold(7, |a, b| a *% 31 +% b) }
}
impl<S: Sum> Sum for S? {
    fn sum(self) -> i64 {
        match self {
            Some(a) => a.sum()
            None => 3
        }
    }
}
impl Sum for Deque<str> {
    fn sum(self) -> i64 { self.iter().map(|p| p.sum()).fold(9, |a, b| a *% 31 +% b) }
}
impl Sum for Map<str, str> {
    fn sum(self) -> i64 {
        var n = 5i64
        for (k, v) in self { n = n +% k.sum() *% v.sum() }
        n
    }
}
impl Sum for Row {
    fn sum(self) -> i64 { self.cells.sum() *% 31 +% self.last.sum() *% 7 +% self.text.sum() }
}

fn row(text: str) -> Row
    needs Alloc
{
    Row { cells: [text], last: "last", text: "text of {text}".to_string() }
}
fn some(xs: [str]) -> str from xs { if xs.len > 0 { xs[xs.len / 2] } else { "" } }
fn last(r: Row) -> str from r { r.last }
fn whole(s: String) -> str from s { s }
fn part(text: str) -> str from text { text[text.len / 3..] }
fn each(xs: [str], f: fn(str)) { for x in xs { f(x) } }
fn lend<T>(mut t: T, f: fn(mut T)) { f(mut t) }
fn put<T>(move x: T, mut out: Vec<T>)
    needs Alloc
{
    out.push(move x)
}
fn stays(before: i64, after: i64) { if before != after { panic("a view shows something else") } }
fn made(n: i64) -> String
    needs Alloc
{
    "made for {n}, long enough to stand in memory of its own"
}
"""

HOLDERS = {"Vec<str>": "[]", "Row": 'row("new")', "Option<str>": "None", "Vec<Vec<str>>": "[]", "Map<str, str>": "Map.new()", "Deque<str>": "Deque.new()", "str": '"start"'}
SOURCES = ["str", "str", "str", "String", "[str]", "Row", "mut String"]
RESULTS = ["", "", "str", "str", "Vec<str>", "Option<str>", "Iter<str>"]


def clause(names):
    return "" if not names else f" from {names[0]}" if len(names) == 1 else f" from ({', '.join(names)})"


class Made:
    def __init__(self, name, sources, holders, result):
        self.name, self.sources, self.holders, self.result = name, sources, holders, result
        self.froms, self.how, self.start = {}, "free", ""

    def parameters(self, types_only=False):
        out = [f"{n}: {t}" if not t.startswith("mut ") else f"mut {n}: {t[4:]}" for n, t in self.sources]
        return out + [f"mut {n}: {t}{clause(self.froms.get(n))}" for n, t in self.holders]

    def gives(self):
        return f" -> {self.result}{clause(self.froms.get('result'))}" if self.result else ""


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.names = 0
        self.functions = []
        self.needs = "Alloc"
        self.handlers = []

    def fresh(self, stem):
        self.names += 1
        return f"{stem}{self.names}"

    def line(self, *parts):
        return Node(*parts, "\n", removable=True)

    def view_of(self, name, kind):
        r = self.r
        if kind == "str":
            return r.choice([name, name, f"part({name})", f"{name}.trim()"])
        if kind == "String":
            return r.choice([f"{name}[..]", f"{name}.as_str()", f"part({name})"])
        if kind in ("[str]", "Vec<str>"):
            return f"some({name})"
        if kind == "Row":
            return r.choice([f"{name}.last", f"some({name}.cells)", f"{name}.text.as_str()"])
        if kind == "Option<str>":
            return f"({name} else {{ \"none\" }})"
        return '"a literal"'

    def text(self):
        r = self.r
        if r.random() < 0.08 or not self.known:
            return '"a literal"'
        if r.random() < 0.2:
            return self.choice() or self.text()
        return self.view_of(*r.choice(self.known))

    def choice(self):
        r = self.r
        use, kind = r.choice([("part", "String"), ("whole", "String"), ("some", "Vec<str>"), ("last", "Row"), ("some", "Row")])
        places = [n if use != "some" or t != "Row" else f"{n}.cells" for n, t in self.known if t == kind]
        if kind == "String" and self.known:
            places += [f"{n}.text" for n, t in self.known if t == "Row"]
        if len(places) < 2:
            return None
        a, b, c = (r.choice(places) for _ in range(3))
        return f"{use}(" + r.choice([
            f"if n % 2 == 0 {{ {a} }} else {{ {b} }}",
            f"if n % 3 == 0 {{ {a} }} else if n % 3 == 1 {{ {b} }} else {{ {c} }}",
            f"match n % 3 {{ 0 => {a}, 1 if n > 9 => {{ {b} }}, _ => {c} }}",
        ]) + ")"

    def list_of(self):
        lists = [n if t != "Row" else f"{n}.cells" for n, t in self.known if t in ("[str]", "Vec<str>", "Row")]
        return self.r.choice(lists) if lists and self.r.random() < 0.7 else f"[{self.text()}, {self.text()}]"

    def value(self, kind):
        r = self.r
        if kind == "str":
            return self.text()
        if kind == "Vec<str>":
            return r.choice([f"[{self.text()}]", f"[{self.text()}, {self.text()}]", "[]"])
        if kind == "Option<str>":
            return r.choice([f"Some({self.text()})", f"Some({self.text()})", "None"])
        if kind == "Row":
            return f"Row {{ cells: [{self.text()}], last: {self.text()}, text: {self.text()}.to_string() }}"
        if kind == "Vec<Vec<str>>":
            return f"[[{self.text()}], []]"
        return HOLDERS[kind]

    def store(self, name, kind):
        r = self.r
        t = self.text()
        if r.random() < 0.12:
            return f"lend(mut {name}, |mut q| {{ {self.store('q', kind)} }})"
        if r.random() < 0.1:
            return f"{name} = {self.value(kind)}"
        if kind == "str":
            return f"{name} = {t}"
        if kind == "Option<str>":
            return r.choice([f"{name} = Some({t})", f"{name} = Some({t})", f"{name} = None"])
        if kind == "Map<str, str>":
            return r.choice([f"{name}.insert({t}, {self.text()})", f"{name}.insert({t}, \"v\")", f"{name}.clear()"])
        if kind == "Deque<str>":
            return r.choice([f"{name}.push_back({t})", f"{name}.push_front({t})", f"{name}.clear()"])
        if kind == "Vec<Vec<str>>":
            return r.choice([f"{name}.push([{t}])", f"if {name}.len > 0 {{ {name}[0].push({t}) }}", f"for mut x in mut {name} {{ x.push({t}) }}"])
        if kind == "Row":
            return r.choice([f"{name}.last = {t}", self.store(f"{name}.cells", "Vec<str>"), self.store(f"{name}.cells", "Vec<str>"), f"{name}.text.push_str({t})"])
        k = r.randrange(9)
        if k < 3:
            return f"{name}.push({t})"
        if k == 3:
            return f"put({t}, mut {name})"
        if k == 4:
            return f"for x in {self.list_of()} {{ {name}.push(x) }}"
        if k == 5:
            return f"each({self.list_of()}, |x| {{ {name}.push(x) }})"
        if k == 6:
            return f"if {name}.len > 0 {{ {name}[0] = {t} }}"
        if k == 7:
            return f"let _ = {name}.pop()"
        return f"{name}.clear()"

    def place(self, kind):
        r = self.r
        fits = [n for n, t in self.holding if t == kind]
        if kind == "Vec<str>":
            fits += [f"{n}.cells" for n, t in self.holding if t == "Row"]
        if kind == "str":
            fits += [f"{n}.last" for n, t in self.holding if t == "Row"]
        return r.choice(fits) if fits else None

    def argument(self, kind):
        r = self.r
        fits = [n for n, t in self.known if t == kind]
        if kind == "mut String":
            return f"mut {r.choice(self.changing)}" if self.changing else None
        if kind == "str":
            return self.text()
        if kind == "[str]":
            return self.list_of()
        if kind == "String":
            return r.choice(fits) if fits else None
        return r.choice(fits) if fits else None

    def call(self, f):
        args = [self.argument(t) for _, t in f.sources]
        holders = [self.place(t) for _, t in f.holders]
        if None in args or None in holders or len(set(holders)) < len(holders):
            return None
        return f"{f.start}({', '.join([*args, *(f'mut {h}' for h in holders)])})", args, holders

    def use(self, f):
        made = self.call(f)
        if made is None:
            return None
        text = made[0]
        if f.result == "Iter<str>":
            h = self.place("Vec<str>")
            return f"for x in {text} {{ {f'{h}.push(x)' if h else 'n = n +% x.sum()'} }}"
        if f.result:
            into = self.place(f.result)
            return f"{into} = {text}" if into and self.r.random() < 0.7 else f"n = n +% {text}.sum()"
        return text

    def scoped(self, make):
        saved = [*self.known], [*self.holding], [*self.changing]
        inside = [make() for _ in range(self.r.randrange(1, 4))]
        self.known, self.holding, self.changing = saved
        return inside

    def statement(self, depth):
        r = self.r
        k = r.random()
        if k < 0.52 and self.holding:
            return self.line(self.store(*r.choice(self.holding)))
        if k < 0.66 and self.functions:
            text = self.use(r.choice(self.functions))
            if text:
                return self.line(text)
        if k < 0.72:
            v, kind = self.fresh("v"), r.choice(["str", "str", "Vec<str>", "Option<str>"])
            made = f"var {v}: {kind} = {self.value(kind)}"
            self.known.append((v, kind))
            self.holding.append((v, kind))
            return self.line(made)
        if k < 0.76:
            v = self.fresh("own")
            made = f"var {v} = {self.text()}.to_string()"
            self.known.append((v, "String"))
            self.changing.append(v)
            return self.line(made)
        if k < 0.80 and self.changing:
            v = r.choice(self.changing)
            return self.line(r.choice([f"{v}.clear()", f'{v}.push_str(", and more than fits in what it had until now")']))
        if k < 0.84:
            pairs = [(a, b) for a, t in self.holding for b, u in self.holding if t == u and a != b]
            if pairs:
                a, b = r.choice(pairs)
                return self.line(r.choice([f"swap(mut {a}, mut {b})", f"{a} = {b}.clone()"]))
        if depth > 0 and k < 0.96:
            head = r.choice(["if n % 3 != 1", "for _ in 0..2", "if true", "while n % 5 != 0"])
            inside = self.scoped(lambda: self.statement(depth - 1))
            tail = "break\n" if head.startswith("while") else ""
            start = "provide Alloc = Arena(16.kib)\n" if r.random() < 0.12 else ""
            return Node(head, " {\n", start, *inside, tail, "}\n", removable=True)
        return self.line(f"n = n +% {self.text()}.sum()")

    def body(self, f, extra=()):
        r = self.r
        self.known = [(n, t[4:] if t.startswith("mut ") else t) for n, t in f.sources]
        self.holding = [*f.holders]
        self.changing = [n for n, t in f.sources if t == "mut String"]
        out = ["var n = 1i64\n", *(self.statement(2) for _ in range(r.randrange(1, 6)))]
        for n in self.changing:
            if n in (x for x, _ in f.sources) and f.holders and r.random() < 0.4:
                known, self.known = self.known, [(n, "String")]
                out.append(self.line(self.store(*r.choice(f.holders))))
                self.known = known
                out.append(self.line(f'{n}.push_str(", and so much more that the text has to move to another place, whatever it was")'))
        if f.result == "Iter<str>":
            out += [self.line(f"yield {self.text()}") for _ in range(r.randrange(1, 4))]
            out.append(self.line(f"for x in {self.list_of()} {{ yield x }}"))
            out.append('yield "end"\n')
        elif f.result:
            out += [self.line(f"if n % {r.randrange(2, 5)} == 0 {{ return {self.value(f.result)} }}") for _ in range(r.randrange(1, 4))]
            fits = [n for n, t in self.known if t == f.result and n.startswith("v")]
            out.append(self.line(f"return {r.choice(fits)}") if fits and r.random() < 0.5 else "")
            out.append({"str": '"end"', "Vec<str>": "[]", "Option<str>": "None"}[f.result] + "\n")
        return out

    def declared(self):
        r = self.r
        f = Made(self.fresh("f"), [(self.fresh("a"), r.choice(SOURCES)) for _ in range(r.randrange(1, 4))], [(self.fresh("o"), r.choice(list(HOLDERS))) for _ in range(r.randrange(0, 3))], r.choice(RESULTS))
        if not f.holders and not f.result:
            f.result = "str"
        names = [n for n, _ in [*f.sources, *f.holders]]
        for n in [*(n for n, _ in f.holders), *(["result"] if f.result else [])]:
            others = [x for x in names if x != n]
            if others and r.random() < 0.8:
                f.froms[n] = r.sample(others, r.randrange(1, min(4, len(others) + 1)))
        f.start = f.name
        return f

    def function(self):
        r = self.r
        f = self.declared()
        head = f"({', '.join(f.parameters())}){f.gives()}\n    needs {self.needs}\n"
        k = r.random()
        kinds = [t for _, t in f.sources + f.holders]
        given = ", ".join([*(f"mut {n}" if t.startswith("mut ") else n for n, t in f.sources), *(f"mut {n}" for n, _ in f.holders)])
        if k < 0.45 or "Iter<str>" == f.result:
            f.plain = True
            text = cat(f"\nfn {f.name}", head, "{\n", *self.body(f), "}\n")
        elif k < 0.6:
            f.how = "trait"
            t, self_name = f"T{f.name}", self.fresh("S")
            head = head.replace("(", "(self, ", 1)
            text = cat(f"\ntrait {t} {{\nfn go", head, f"}}\nstruct {self_name} {{ held: str }}\nstruct Other{self_name} {{}}\nimpl {t} for {self_name} {{\nfn go", head, "{\n", *self.body(f), f"}}\n}}\nimpl {t} for Other{self_name} {{\nfn go", head, "{\n", *self.body(f), "}\n}\n",
                       f"fn {f.name}<X: {t}>(x: X, ", head[len("(self, "):], f"{{\nx.go({given})\n}}\n")
            f.start = f"{f.name}"
            f.first = [f'{self_name} {{ held: "held" }}', f"Other{self_name} {{}}"]
        elif k < 0.75:
            f.how = "service"
            t, h = f"Service{f.name}", self.fresh("Handler")
            text = cat(f"\nservice {t} {{\nfn go", head, f"}}\nstruct {h} {{ turns: usize = 0 }}\nimpl {t} for {h} {{\nfn go", head.replace("(", "(mut self, ", 1), "{\nself.turns += 1\n", *self.body(f), "}\n}\n",
                       f"fn {f.name}", head.replace("needs ", f"needs {t}, "), f"{{\n{t}.go({given})\n}}\n")
            self.needs += f", {t}"
            self.handlers.append(f"provide {t} = {h} {{}}\n")
        else:
            f.how = "callback"
            inner = head.split("\n")[0]
            run = self.fresh("run")
            outer = Made(run, f.sources, f.holders, f.result)
            outer.froms = {n: ["f", *names] for n, names in f.froms.items()}
            text = cat(f"\nfn {f.name}", head, "{\n", *self.body(f), "}\n",
                       f"fn {run}(f: fn{inner}, {', '.join(outer.parameters())}){outer.gives()} {{ f({given}) }}\n")
            f.start = run
            names = ", ".join(f"mut {n}" if t.startswith("mut ") else n for n, t in f.sources)
            f.first = [f.name, f"|{', '.join([names, *(f'mut {n}' for n, _ in f.holders)])}| {f.name}({given})"]
        if f.how in ("trait", "callback"):
            plain = f.start
            pick = r.choice(f.first)
            f.start = f"{plain}#{pick}#"
        self.functions.append(f)
        return text

    def after(self, f, args):
        r = self.r
        out = []
        listed = set(sum(f.froms.values(), []))
        for (name, _), arg in zip(f.sources, args):
            for v in re.findall(r"\bbuf\d+\b", arg):
                if v in self.buffers and r.random() < (0.85 if name not in listed else 0.15):
                    out.append(self.line(r.choice([f"{v}.push_str({v}.clone())", f"{v} = made(n)", f"{v}.clear()", f"{v}.push_str(\", and more than fits in what it had until now, by far\")"])))
        return out

    def turn(self, depth):
        r = self.r
        k = r.random()
        if k < 0.08:
            v = self.fresh("buf")
            self.known.append((v, "String"))
            self.changing.append(v)
            self.buffers.append(v)
            return [self.line(f"var {v} = made(n +% {self.names})")]
        if k < 0.16 and depth > 0:
            saved = [*self.known], [*self.holding], [*self.changing], [*self.buffers]
            v = self.fresh("buf")
            self.known.append((v, "String"))
            self.changing.append(v)
            self.buffers.append(v)
            inside = [x for _ in range(r.randrange(1, 4)) for x in self.turn(depth - 1)]
            self.known, self.holding, self.changing, self.buffers = saved
            start = "provide Alloc = Arena(16.kib)\n" if r.random() < 0.3 else ""
            head = r.choice(["if true", "for _ in 0..2"])
            return [Node(head, " {\n", start, f"var {v} = made(n +% {self.names})\n", *inside, "}\n", removable=True)]
        if k < 0.3:
            return [self.line(self.store(*r.choice(self.holding)))]
        f = r.choice(self.functions)
        made = self.call(f)
        if made is None:
            return []
        text, args, holders = made
        out = []
        for i, (_, t) in enumerate(f.sources):
            if t == "mut String":
                v = self.fresh("buf")
                out.append(self.line(f"var {v} = made(n +% {self.names})"))
                text = text.replace(args[i], f"mut {v}", 1)
                args[i] = f"mut {v}"
                self.known.append((v, "String"))
                self.changing.append(v)
                self.buffers.append(v)
        if f.result == "Iter<str>":
            v = self.fresh("seen")
            out.append(self.line(f"var {v}: Vec<str> = []\nfor x in {text} {{ {v}.push(x) }}"))
        elif f.result:
            v = self.fresh("seen")
            out.append(self.line(f"let {v} = {text}"))
        else:
            v = None
            out.append(self.line(text))
        held = [(self.fresh("sum"), h) for h in [*holders, *([v] if v else [])]]
        out += [self.line(f"let {x} = {h}.sum()") for x, h in held]
        out += self.after(f, args)
        out += [self.line(f"stays({x}, {h}.sum())\nn = n *% 31 +% {x}") for x, h in held]
        if v and r.random() < 0.3:
            self.known.append((v, {"Iter<str>": "Vec<str>"}.get(f.result, f.result)))
        return out

    def program(self):
        r = self.r
        made = [self.function() for _ in range(r.randrange(2, 6))]
        main = []
        for i in range(2):
            self.known, self.holding, self.changing, self.buffers = [], [], [], []
            head = ["var n = 1i64\n", *self.handlers]
            for _ in range(3):
                v = self.fresh("buf")
                self.known.append((v, "String"))
                self.changing.append(v)
                self.buffers.append(v)
                head.append(f"var {v} = made({self.names})\n")
            for kind, start in HOLDERS.items():
                v = self.fresh("h")
                self.holding.append((v, kind))
                if kind in ("Vec<str>", "Row", "str", "Option<str>"):
                    self.known.append((v, kind))
                head.append(f"var {v}: {kind} = {start}\n")
            v = self.fresh("h")
            self.holding.append((v, "Vec<str>"))
            head.append(f"var {v}: Vec<str> = []\n")
            turns = [x for _ in range(r.randrange(8, 20)) for x in self.turn(2)]
            main.append(cat(f"\nfn drive{i}() -> i64\n    needs Alloc\n{{\n", *head, *turns, "n\n}\n"))
        whole = cat(PRELUDE, *made, *main, "\nfn main()\n    needs Alloc, Out\n{\n    Out.println(\"{drive0()} {drive1()}\")\n}\n")
        return started(whole)


def started(node):
    node.parts = [started(p) if isinstance(p, Node) else re.sub(r"#([^#]*)#\(", r"(\1, ", p) for p in node.parts]
    return node


def fixed(path, text):
    path.write_text(text)
    subprocess.run([DREAM, "fix", str(path)], capture_output=True, text=True)
    return path.read_text(), subprocess.run([DREAM, "check", str(path)], capture_output=True, text=True).stderr


def heads(text):
    out = {}
    for line in re.findall(r"^fn (f\d+)\((.*)$", text, re.M):
        for name, names in re.findall(r"mut (o\d+): [^=]*?(?: from (\([^)]*\)|\w+))?(?=, mut|, \w+:|\) ->|\)$|\) needs)", line[1]):
            out[line[0], name] = sorted(re.findall(r"\w+", names))
    return out


def stripped(text):
    return re.sub(r"^fn f\d+\(.*$", lambda m: re.sub(r"(mut (o\d+): (?:[^,()]|, str>)*?) from (?!\2\b)(?:\([^)]*\)|\w+)", r"\1", m[0]), text, flags=re.M)


def written_clauses_differ(path, text):
    needed, said = fixed(path, text)
    if "error" in said:
        return f"the fix broke it: {said}"
    if "W0523" in said:
        return f"a warning stays: {said}"
    found, said = fixed(path, stripped(needed))
    if "error" in said:
        return f"no clause was found: {said}"
    a, b = heads(needed), heads(found)
    wrong = [f"{'.'.join(k)}: {a[k]} is enough, {b.get(k)} was written" for k in a if a[k] != b.get(k)]
    return f"clauses differ: {'; '.join(wrong)}" if wrong else None


def repaired_where_it_began(tree, said):
    lines = {int(n) for n in re.findall(r"^ *(\d+) \|", said, re.M)}
    text, spans = shown(tree)
    starts = [0]
    for line in text.splitlines(True):
        starts.append(starts[-1] + len(line))
    for _, lo, hi, node in spans:
        if any(starts[n - 1] <= lo < starts[n] for n in lines if n < len(starts)) and "\n" not in text[lo:hi - 1] and not node.gone:
            node.gone = True
            return True
    return False


def judge(seeds):
    trees = {str(KEEP / f"{seed}.dream"): Gen(seed).program() for seed in seeds}
    done, open_, turns = {}, dict(trees), 0
    refused = collections.Counter()
    while open_ and turns < REPAIRS * 4:
        turns += 1
        for path, tree in open_.items():
            pathlib.Path(path).write_text(shown(tree)[0])
        said = ask(open_)
        again = {}
        for path, tree in open_.items():
            refused.update(re.findall(r"error\[(E\d+)\]", said[path]))
            if said[path].startswith("rejected") and (repaired(tree, said[path]) or repaired_where_it_began(tree, said[path])):
                again[path] = tree
            else:
                done[path] = said[path]
        open_ = again
    done.update({path: "rejected, too often" for path in open_})
    for path, said in done.items():
        if not said.startswith("agreed"):
            continue
        if "Exit(0)" not in said:
            done[path] = f"stopped, {said}"
            continue
        twin = pathlib.Path(path).with_suffix(".twin.dream")
        wrong = written_clauses_differ(twin, shown(trees[path])[0])
        if wrong:
            done[path] = wrong
        else:
            twin.unlink()
            os.remove(path)
    return list(done.items()), refused


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: origins.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    batches = [range(at, min(at + BATCH, first + count)) for at in range(first, first + count, BATCH)]
    results, refused = [], collections.Counter()
    with concurrent.futures.ProcessPoolExecutor(jobs) as pool:
        for said, codes in pool.map(judge, batches):
            results += said
            refused += codes
    agreed = sum(said.startswith("agreed") for _, said in results)
    rejected = [x for x in results if x[1].startswith("rejected")]
    bad = [x for x in results if not x[1].startswith(("agreed", "rejected"))]
    print(f"{count} programs: {agreed} agreed, {len(rejected)} rejected, {len(bad)} failed; refused on the way: {dict(refused.most_common(12))}")
    for said, n in collections.Counter(re.sub(r"\d+", "#", " ".join(said.split())[:220]) for _, said in rejected).most_common(12):
        print(f"{n} times {said}")
    for path, said in bad[:12]:
        print(f"{path}: {' '.join(said.split())[:500]}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
