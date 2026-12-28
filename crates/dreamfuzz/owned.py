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

PRELUDE = """use std.alloc.{Arena, Heap}
use std.mem.{replace, swap}
use std.task.{Channel, SendError}

trait Parse {
    fn parse(text: str) -> Self
        needs Alloc
    fn sum(self) -> i64
}
trait Machine {
    type Event: Parse + Owned
    type Note: Parse
    fn event(self, of: str) -> Self.Event
        needs Alloc
    fn note(self, e: view Self.Event) -> Self.Note
        needs Alloc
    fn keep(mut self, move e: Self.Event)
    fn last(self) -> view Self.Event
}
trait Post {
    type Item: Parse + Owned
    fn put(self, move i: Self.Item)
        needs Io, Alloc
    fn take(self) -> Self.Item?
        needs Io, Alloc
    fn grow(self)
        needs Io, Alloc
}

fn total(s: str) -> i64 {
    var n = s.len as i64
    for b in s.bytes() { n = n *% 31 +% b as i64 }
    n
}

impl Parse for str {
    fn parse(text: str) -> str { text }
    fn sum(self) -> i64 { total(self) }
}
impl Parse for String {
    fn parse(text: str) -> String
        needs Alloc
    {
        text.to_string()
    }
    fn sum(self) -> i64 { total(self) }
}
impl Parse for i64 {
    fn parse(text: str) -> i64 { total(text) }
    fn sum(self) -> i64 { self }
}
impl<P: Parse> Parse for Vec<P> {
    fn parse(text: str) -> Vec<P>
        needs Alloc
    {
        var out: Vec<P> = []
        out.push(P.parse(text))
        out.push(P.parse(text[text.len / 2..]))
        out
    }
    fn sum(self) -> i64 { self.iter().map(|p| p.sum()).fold(7, |a, b| a *% 31 +% b) }
}
struct Pair<A, B> { a: A, b: B }
impl<A: Parse, B: Parse> Parse for Pair<A, B> {
    fn parse(text: str) -> Pair<A, B>
        needs Alloc
    {
        Pair { a: A.parse(text), b: B.parse(text) }
    }
    fn sum(self) -> i64 { self.a.sum() *% 31 +% self.b.sum() }
}
impl<A: Parse> Parse for A? {
    fn parse(text: str) -> A?
        needs Alloc
    {
        if text.len % 2 == 0 { None } else { Some(A.parse(text)) }
    }
    fn sum(self) -> i64 {
        match self {
            Some(a) => a.sum()
            None => 3
        }
    }
}

struct Texts { last: String }
impl Machine for Texts {
    type Event = String
    type Note = str
    fn event(self, of: str) -> String
        needs Alloc
    {
        "{of}{self.last.len}"
    }
    fn note(self, e: view String) -> str { e.as_str() }
    fn keep(mut self, move e: String) { self.last = move e }
    fn last(self) -> view String { self.last }
}
struct Lists { last: Vec<String> }
impl Machine for Lists {
    type Event = Vec<String>
    type Note = Vec<str>
    fn event(self, of: str) -> Vec<String>
        needs Alloc
    {
        [of.to_string(), self.last.len.to_string()]
    }
    fn note(self, e: view Vec<String>) -> Vec<str>
        needs Alloc
    {
        var out: Vec<str> = []
        for s in e { out.push(s) }
        out
    }
    fn keep(mut self, move e: Vec<String>) { self.last = move e }
    fn last(self) -> view Vec<String> { self.last }
}
struct Bus { lines: Channel<String> }
impl Post for Bus {
    type Item = String
    fn put(self, move i: String)
        needs Io, Alloc
    {
        if self.lines.len < 60 { self.lines.send(move i) else {} }
    }
    fn take(self) -> String?
        needs Io, Alloc
    {
        if self.lines.len == 0 { return None }
        let got = self.lines.receive() else { return None }
        got
    }
    fn grow(self)
        needs Io, Alloc
    {
        var s = self.take() else { return }
        s.push_str("grown in the channel")
        self.put(move s)
    }
}

fn feed<T, R>(move t: T, f: fn(move T) -> R) -> R { f(move t) }
fn lend<T, R>(t: view T, f: fn(view T) -> R) -> R { f(t) }
fn fill<T>(mut t: T, f: fn(mut T)) { f(mut t) }
fn read<T: Parse>(text: str) -> T
    needs Alloc
{
    T.parse(text)
}
fn within<R>(text: str, f: fn(str) -> R) -> R
    needs Alloc
{
    let own = "{text}, within"
    let held = own.to_string()
    f(held)
}
fn first<T>(xs: Vec<T>) -> view T
    requires xs.len > 0
{
    xs[0]
}
fn made<T>(make: fn() -> T) -> T { make() }
fn both<A: Parse, B: Parse>(text: str) -> (A, B)
    needs Alloc
{
    (A.parse(text), B.parse(text))
}

struct Cell<K: Owned, V> { key: K, value: V, spare: Vec<V> }
impl<K: Parse + Owned, V: Parse + Owned> Cell<K, V> {
    fn renew(mut self, load: fn(view K) -> V) -> view V {
        self.value = load(self.key)
        self.value
    }
}
impl<K: Parse + Owned, V: Parse> Cell<K, V> {
    fn store(mut self, move v: V)
        needs Alloc
    {
        self.spare.push(replace(mut self.value, move v))
    }
}
struct Lines<T: Owned> { sent: Channel<T> }
"""

KINDS = ["T", "U", "M.Event", "M.Note", "P.Item"]
TYPES = {"T": ["String", "i64", "Vec<String>", "Pair<String, i64>", "Option<Vec<String>>", "Vec<Vec<String>>"], "U": ["str", "String", "Vec<str>", "Pair<String, str>", "Option<str>", "Vec<String>"]}
MACHINES = {"Texts": ("String", "str", 'Texts { last: "first".to_string() }'), "Lists": ("Vec<String>", "Vec<str>", 'Lists { last: ["first".to_string()] }')}


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.names = 0
        self.functions = []

    def fresh(self, x):
        self.names += 1
        return f"{x}{self.names}"

    def line(self, *parts):
        return Node(*parts, "\n", removable=True)

    def text(self):
        r = self.r
        return r.choice([*self.texts, *self.texts, *self.lent_texts, '"a literal"'])

    def make(self, kind):
        r = self.r
        k = r.random()
        t = self.text()
        if k < 0.3:
            return f"read<{kind}>({t})"
        if k < 0.38:
            return f"within({t}, |s| read<{kind}>(s))"
        if k < 0.46:
            return f"made(|| read<{kind}>({t}))"
        if k < 0.52:
            return f"both<{kind}, {r.choice(KINDS)}>({t}).0"
        if k < 0.58:
            return f"feed(read<{r.choice(KINDS)}>({t}), |move q| read<{kind}>({r.choice([t, self.text()])}))"
        if k < 0.64:
            return f"lend({t}.to_string(), |q| read<{kind}>(q))"
        if kind == "M.Event" and k < 0.85:
            return f"m.event({t})"
        if kind == "M.Note" and k < 0.95:
            return f"m.note({self.some('M.Event')})"
        if kind == "P.Item" and k < 0.85:
            return f"(p.take() else {{ read<P.Item>({t}) }})"
        if self.owned[kind] and r.random() < 0.7:
            v = r.choice(self.owned[kind])
            return r.choice([f"move {v}", f"replace(mut {v}, read<{kind}>({t}))"])
        if self.lists[kind] and r.random() < 0.8:
            v = r.choice(self.lists[kind])
            return f"({v}.pop() else {{ read<{kind}>({t}) }})"
        return f"read<{kind}>({t})"

    def some(self, kind):
        r = self.r
        known = [*self.owned[kind], *self.views[kind], *self.views[kind]]
        if kind == "M.Event" and r.random() < 0.3:
            return "m.last()"
        if self.lists[kind] and r.random() < 0.3:
            return f"first({r.choice(self.lists[kind])})"
        return r.choice(known) if known else self.make(kind)

    def look(self, kind=None):
        r = self.r
        kind = kind or r.choice(KINDS)
        k = r.random()
        if k < 0.15:
            return f"total({self.text()})"
        if self.lists[kind] and k < 0.4:
            return f"{r.choice(self.lists[kind])}.sum()"
        if self.cells and k < 0.5:
            c, k1, k2 = r.choice(self.cells)
            return r.choice([f"{c}.key.sum()", f"{c}.value.sum()", f"{c}.spare.sum()"])
        return f"{self.some(kind)}.sum()"

    def scoped(self, head, count, depth):
        saved = ([*self.texts], [*self.lent_texts], [*self.cells], *({k: [*v] for k, v in x.items()} for x in (self.owned, self.views, self.lists)))
        inside = [self.statement(depth - 1) for _ in range(count)]
        self.texts, self.lent_texts, self.cells, self.owned, self.views, self.lists = saved
        return Node(head, " {\n", *inside, "}\n", removable=True)

    def statement(self, depth):
        r = self.r
        kind = r.choice(KINDS)
        k = r.random()
        if k < 0.17:
            v = self.fresh("v")
            value = self.make(kind)
            self.owned[kind].append(v)
            return self.line(f"var {v}: {kind} = {value}")
        if k < 0.24:
            v = self.fresh("w")
            value = self.some(kind)
            self.views[kind].append(v)
            return self.line(f"var {v}: view {kind} = {value}")
        if k < 0.30:
            v = self.fresh("xs")
            made = r.choice(["[]", f"[{self.make(kind)}]", f"[{self.make(kind)}, {self.make(kind)}]"])
            self.lists[kind].append(v)
            return self.line(f"var {v}: Vec<{kind}> = {made}")
        if k < 0.38 and self.lists[kind]:
            return self.line(f"{r.choice(self.lists[kind])}.push({self.make(kind)})")
        if k < 0.42 and self.owned[kind]:
            return self.line(f"{r.choice(self.owned[kind])} = {self.make(kind)}")
        if k < 0.45 and self.views[kind][-1:] not in ([], ["t"], ["u"]):
            return self.line(f"{self.views[kind][-1]} = {self.some(kind)}")
        if k < 0.50:
            t = r.choice(self.texts)
            return self.line(r.choice([f'{t}.push_str(" and some more of it")', f"{t} = {self.text()}.to_string()", f"{t}.clear()", f"let {self.fresh('gone')} = move {t}"]))
        if k < 0.54:
            t = self.fresh("text")
            source = self.text()
            if r.random() < 0.6:
                self.texts.append(t)
                return self.line(f'var {t} = "{{{source}}} {t}".to_string()')
            self.lent_texts.append(t)
            return self.line(f"var {t}: str = {source}")
        if k < 0.58:
            return self.line(r.choice([f"m.keep({self.make('M.Event')})", f"p.put({self.make('P.Item')})", "p.grow()", f"d.sent.send({self.make('T')}) else {{}}"]))
        if k < 0.62:
            c, k1, k2 = self.fresh("cell"), r.choice(["T", "M.Event", "P.Item"]), kind
            made = f"var {c}: Cell<{k1}, {k2}> = Cell {{ key: {self.make(k1)}, value: {self.make(k2)}, spare: [] }}"
            self.cells.append((c, k1, k2))
            return self.line(made)
        if k < 0.68 and self.cells:
            c, k1, k2 = r.choice(self.cells)
            j = r.random()
            if j < 0.5 and k2 not in ("U", "M.Note"):
                v = self.fresh("w")
                self.views[k2].append(v)
                return self.line(f"var {v}: view {k2} = {c}.renew(|key| {{ out = out +% key.sum()\n{self.make(k2)} }})")
            if j < 0.7:
                return self.line(f"{c}.store({self.make(k2)})")
            return self.line(f"{c}.{r.choice(['key', 'value'])} = {self.make(r.choice([k1, k2]))}")
        if k < 0.72:
            into = r.choice([*self.owned[kind], "none"])
            if into != "none":
                return self.line(f"fill(mut {into}, |mut q| {{ q = {self.make(kind)} }})")
            return self.line(f"out = out +% lend({self.some(kind)}, |q| {self.look()} *% q.sum())")
        if depth > 0 and k < 0.92:
            alloc = r.choice(["Arena(4.kib)", "Arena(64.kib)", "Heap {}"])
            head = r.choice(["if out % 3 != 1", "for _ in 0..2", "", "", "made(||"])
            if head == "":
                node = self.scoped("if true", r.randrange(2, 5), depth)
                if r.random() < 0.7:
                    node.parts.insert(2, self.line(f"provide Alloc = {alloc}"))
                return node
            if head.startswith("made"):
                node = self.scoped("made(||", r.randrange(1, 4), depth)
                node.parts[-1] = "})\n"
                return node
            return self.scoped(head, r.randrange(1, 5), depth)
        return self.line(f"out = out *% 31 +% {self.look(kind)}")

    def function(self, name):
        r = self.r
        self.texts, self.lent_texts, self.cells = ["own"], ["given"], []
        self.owned = {k: [] for k in KINDS}
        self.views = {k: [] for k in KINDS}
        self.lists = {k: [] for k in KINDS}
        self.lists["T"].append("ts")
        self.lists["U"].append("us")
        self.views["T"].append("t")
        self.views["U"].append("u")
        gives = r.choice(["T", "U", "M.Event", "M.Note", "P.Item", "view T", "view U", "Vec<T>", "Vec<U>", "(T, U)"])
        head = f"(given: str, t: view T, u: view U, mut ts: Vec<T>, mut us: Vec<U>, mut m: M, p: P, d: Lines<T>, mut out: i64) -> {gives}\n    needs Io, Alloc\n{{\n"
        head += 'var own = "{given}, own".to_string()\n'
        made = [self.statement(3) for _ in range(r.randrange(6, 16))]
        for k in KINDS:
            for v in [*self.owned[k], *self.views[k], *self.lists[k]]:
                made.append(self.line(f"out = out *% 31 +% {v}.sum()"))
        ends = []
        for _ in range(4):
            if gives.startswith("view"):
                value = self.some(gives[5:])
            elif gives.startswith("Vec"):
                known = self.lists[gives[4]]
                value = f"move {r.choice(known)}" if known and r.random() < 0.6 else f"[{self.make(gives[4])}]"
            elif gives.startswith("("):
                value = f"({self.make('T')}, {self.make('U')})"
            else:
                value = self.make(gives)
            ends.append(self.line(f"if out % {r.randrange(2, 5)} == 0 {{ return {value} }}"))
        safe = {"view T": "t", "view U": "u", "Vec<T>": "[]", "Vec<U>": "[]", "(T, U)": '(read<T>("a"), read<U>("b"))'}.get(gives) or f'read<{gives}>("end")'
        body = cat(head, *made, *ends, safe, "\n}\n")
        self.functions.append((name, gives, body))
        return body

    def program(self):
        r = self.r
        names = [self.fresh("f") for _ in range(2)]
        made = [cat(f"\nfn {n}<T: Parse + Owned, U: Parse, M: Machine, P: Post>", self.function(n)) for n in names]
        main = ["\nfn main(args: [str])\n    needs Out, Io, Alloc\n{\n", 'let line = "one {args.len - args.len} two three"\n', "var out = 1i64\n"]
        for n in names:
            for _ in range(3):
                t, u, m = r.choice(TYPES["T"]), r.choice(TYPES["U"]), r.choice(list(MACHINES))
                i = self.fresh("i")
                main.append(f"let t{i} = read<{t}>(line)\nlet u{i} = read<{u}>(line)\nvar ts{i}: Vec<{t}> = [read<{t}>(line)]\nvar us{i}: Vec<{u}> = [read<{u}>(line)]\n")
                main.append(f"var m{i} = {MACHINES[m][2]}\nlet p{i} = Bus {{ lines: Channel.new(64) }}\nlet d{i}: Lines<{t}> = Lines {{ sent: Channel.new(999) }}\n")
                main.append(f"let r{i} = {n}(line, t{i}, u{i}, mut ts{i}, mut us{i}, mut m{i}, p{i}, d{i}, mut out)\n")
                gives = next(f[1] for f in self.functions if f[0] == n)
                seen = f"r{i}.0.sum() +% r{i}.1.sum()" if gives.startswith("(") else f"r{i}.sum()"
                main.append(f"while p{i}.take() is Some(x) {{ out = out +% x.sum() }}\nd{i}.sent.close()\nwhile (d{i}.sent.receive() else {{ None }}) is Some(x) {{ out = out +% x.sum() }}\n")
                main.append(f'Out.println("{n} {{out}} {{{seen}}} {{ts{i}.sum()}} {{us{i}.sum()}} {{m{i}.last().sum()}}")\n')
        return cat(PRELUDE, *made, *main, "}\n")


def twins(gen):
    r = gen.r
    out = []
    for name, _, body in gen.functions:
        for n in range(2):
            m = r.choice(list(MACHINES))
            as_types = {"T": r.choice(TYPES["T"]), "U": r.choice(["String", "i64", "Vec<String>"]), "M.Event": MACHINES[m][0], "M.Note": MACHINES[m][1], "P.Item": "String"}
            text = shown(body)[0]
            text = re.sub(r"\b(M\.Event|M\.Note|P\.Item|T|U)\b", lambda x: as_types[x[1]], text)
            text = re.sub(r"\bm: M\b", f"m: {m}", text)
            text = re.sub(r"\bp: P\b", "p: Bus", text)
            if as_types["T"] != "i64":
                text = text.replace(", mut out: i64)", " from ts, mut out: i64)", 1)
            out.append(f"\nfn twin{n}_{name}{text}")
    return "".join(out)


def checked(path, text):
    path.write_text(text)
    return subprocess.run([DREAM, "check", str(path)], capture_output=True, text=True).stderr


def warnings_are_wrong(path, text):
    needless = set(re.findall(r"`(f\d+)` does not need `T: Owned`", checked(path, text)))
    heads = re.findall(r"fn (f\d+)<T: Parse \+ Owned,", text)
    for name in heads:
        without = checked(path, text.replace(f"fn {name}<T: Parse + Owned,", f"fn {name}<T: Parse,"))
        if ("error" in without) == (name in needless):
            return f"wrong about the bound of {name}, {'needed' if name in needless else 'not needed'}: {without}"
    return None


def judge(seeds):
    gens = {str(KEEP / f"{seed}.dream"): Gen(seed) for seed in seeds}
    trees = {path: g.program() for path, g in gens.items()}
    done, open_ = {}, dict(trees)
    for _ in range(REPAIRS * 2):
        for path, tree in open_.items():
            pathlib.Path(path).write_text(shown(tree)[0])
        said = ask(open_)
        again = {}
        for path, tree in open_.items():
            if said[path].startswith("rejected") and repaired(tree, said[path]):
                again[path] = tree
            else:
                done[path] = said[path]
        open_ = again
        if not open_:
            break
    done.update({path: "rejected, too often" for path in open_})
    for path, said in done.items():
        if not said.startswith("agreed"):
            continue
        twin = pathlib.Path(path).with_suffix(".twin.dream")
        text = shown(trees[path])[0]
        refused = checked(twin, text + twins(gens[path]))
        if "error" in refused:
            done[path] = f"twin refused: {refused}"
            continue
        wrong = warnings_are_wrong(twin, text)
        if wrong:
            done[path] = wrong
        else:
            twin.unlink()
            os.remove(path)
    return list(done.items())


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: owned.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    batches = [range(at, min(at + BATCH, first + count)) for at in range(first, first + count, BATCH)]
    with concurrent.futures.ProcessPoolExecutor(jobs) as pool:
        results = [x for batch in pool.map(judge, batches) for x in batch]
    agreed = sum(said.startswith("agreed") for _, said in results)
    rejected = [x for x in results if x[1].startswith("rejected")]
    refused = [x for x in results if x[1].startswith("twin")]
    bad = [x for x in results if not x[1].startswith(("agreed", "rejected", "twin"))]
    print(f"{count} programs: {agreed} agreed, {len(rejected)} rejected, {len(refused)} refused without the bound's types, {len(bad)} failed")
    for group in (rejected, refused):
        for said, n in collections.Counter(re.sub(r"\d+", "#", " ".join(said.split())[:180]) for _, said in group).most_common(8):
            print(f"{n} times {said}")
    for path, said in (bad + refused)[:12]:
        print(f"{path}: {' '.join(said.split())[:500]}")
    sys.exit(bool(bad or refused))


if __name__ == "__main__":
    main()
