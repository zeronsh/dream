import collections
import concurrent.futures
import os
import pathlib
import random
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or "/tmp/dream-many-handles")
JOBS = int(os.environ.get("JOBS") or 6)
SEEDS_OF_A_PART = 12
WITH_VIEWS = ("str", "Of", "Ref<u32>", "move fn() -> usize", "Channel<u32>", "Own")
SEEN = {"Of": ".text", "Ref<u32>": ".get()", "move fn() -> usize": "()", "Channel<u32>": ".len()", "Own": ".see()"}
COPIED = ("u32", "Ref<u32>")
FROM_WHAT_IT_SHOWS = ("str", "Of", "move fn() -> usize")


def module(kind, content, generic, is_shared):
    t = "T" if generic else content
    bound = "" if not generic else "<T>" if content in WITH_VIEWS else "<T: Owned>"
    use = "<T>" if generic else ""
    says = "" if kind in ("copy", "silent") else "\n    invariant lasting(at, 1)"
    more = f"impl{bound} Copy for Shown{use} {{}}\n" if kind == "copy" else ""
    if kind == "clone":
        more = f"impl{bound} Clone for Shown{use} {{\n    fn clone(self) -> Shown{use} {{ Shown {{ at: self.at }} }}\n}}\n"
    seen = "u32" if t == "u32" else f"view {t} from self"
    imports = ("use std.memory.lasting\n" if says else "") + ("use std.traits.Clone\n" if kind == "clone" else "")
    return f"""@trusted

use std.intrinsics.{{align_of, size_of}}
{imports}
{"@shared" if is_shared else ""}
pub struct Shown{bound} {{
    at: ptr<{t}>{says}
}}

{more}pub fn shown{bound}(move value: {t}) -> Shown{use}
    needs Alloc
{{
    let at = Alloc.alloc(size_of<{t}>(), align_of<{t}>()).cast<{t}>()
    at.store(move value)
    Shown {{ at }}
}}

impl{bound} Shown{use} {{
    pub fn same(self) -> Shown{use} {{ Shown {{ at: self.at }} }}
    pub fn here(self) -> {seen} {{ self.at.peek() }}
    pub fn put(self, move value: {t}) {{ self.at.store(move value) }}
}}

@exclusive
pub struct Own {{ at: ptr<u32> }}

pub fn own(value: u32) -> Own
    needs Alloc
{{
    let at = Alloc.alloc(size_of<u32>(), align_of<u32>()).cast<u32>()
    at.store(value)
    Own {{ at }}
}}

impl Own {{
    pub fn see(self) -> u32 {{ self.at.peek() }}
}}
"""


WITH_WORDS = "\nfn main(args: [str])\n    needs Alloc, Out\n{\n    let n = args.len - args.len\n"
WITHOUT_WORDS = "\nfn main()\n    needs Alloc, Out\n{\n    var n = 1usize\n    n -= 1\n"

HELPERS = """
struct Room { one: H }

fn keep(mut all: Vec<H>FROM((one, Alloc)), one: H) needs Alloc { all.push(one.same()) }
fn move_in(mut room: RoomFROM(one), one: H) { room.one = one.same() }
fn twice(one: H) -> H { one.same().same() }
fn pick(a: H, b: H, is_first: bool) -> H { if is_first { a.same() } else { b.same() } }
fn perhaps(a: H, is_there: bool) -> H? { if is_there { Some(a.same()) } else { None } }
fn a_room(a: H) -> Room { Room { one: a.same() } }
fn last(all: Vec<H>) -> H? { if all.len == 0 { None } else { Some(all[all.len - 1].same()) } }
fn all_of(all: Vec<H>) -> Vec<H> needs Alloc { all.iter().map(|x| x.same()).collect() }
fn run<R>(f: fn() -> R) -> R { f() }
fn run_twice<R>(f: fn() -> R) -> R { run(|| f()) }
fn one_of(first: fn() -> H, second: fn() -> H, is_first: bool) -> H { if is_first { first() } else { second() } }
MIXED
struct Kept { give: move fn() -> H }
trait Gives { fn give(self) -> H }
struct Giver { one: H }
impl Gives for Giver { fn give(self) -> H { self.one.same() } }
fn given<G: Gives>(g: G) -> H { g.give() }
fn given_behind(g: any Gives) -> H { g.give() }
fn fill(one: HFROM(value), move value: V) { one.put(move value) }
fn change<R>(mut room: Room, act: fn(mut Room) -> R) -> R { act(mut room) }
fn change_twice<R>(mut room: Room, act: fn(mut Room) -> R) -> R { change(mut room, |mut it| act(mut it)) }
fn change_with(mut room: Room, one: H, act: fn(mut Room, H)) { act(mut room, one) }
fn on<T>(one: T, act: fn(T)) { act(one) }
fn on_mut<T>(mut one: T, act: fn(mut T)) { act(mut one) }
"""


class Cell:
    def __init__(self, depth, text, of):
        self.block, self.text, self.of = depth, text, of


class Program:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.kind = self.r.choice(["copy", "copy", "lasting", "lasting", "clone", "clone", "silent"])
        self.is_generic = self.r.random() < 0.6
        self.is_shared = self.r.random() < 0.3
        self.content = self.r.choice(["u32", "String", "String", *WITH_VIEWS])
        if self.kind == "silent":
            self.content = self.r.choice(["u32", "str", "Of", "Ref<u32>"])
        self.takes_words = self.r.random() < 0.5
        self.blocks, self.dead = [0], set()
        self.lines, self.said, self.is_bad = [], [], False
        self.names = [{}]
        self.n = 0
        self.ways = [w for w in range(19) for _ in range(self.r.choice([1, 1, 2, 4]))]
        self.risk = self.r.choice([0, 0.2, 0.5])

    def name(self, of):
        self.n += 1
        return f"{of}{self.n}"

    def add(self, line):
        self.lines.append("    " * len(self.blocks) + line)

    def of(self, sort):
        return [(d, n) for d, level in enumerate(self.names) for n, x in level.items() if x[0] == sort]

    def value(self, name):
        return next(level[name] for level in reversed(self.names) if name in level)

    def pick(self, sort):
        all_ = self.of(sort)
        return self.r.choice(all_) if all_ else None

    def is_gone(self, cell):
        return cell.block in self.dead or cell.of in self.dead

    def fits(self, cell, depth):
        lives = lambda b: b in self.blocks[: depth + 1]
        return self.r.random() < self.risk or (lives(cell.block) and lives(cell.of))

    def handle(self, below=None):
        found = [(d, n, self.value(n)[1]) for d, n in self.of("handle")]
        found = [x for x in found if not self.is_gone(x[2])]
        if below is not None:
            found = [x for x in found if self.fits(x[2], below)]
        return self.r.choice(found) if found else None

    def made(self):
        k = self.r.randrange(1000)
        block = self.blocks[-1]
        if self.content == "u32":
            return str(k), str(k), 0
        if self.content == "String":
            return f'"text {{{k} + n}} of its own that is long"', f"text {k} of its own that is long", block
        if self.content == "Ref<u32>":
            return f"Ref.new({k})", str(k), block
        if self.content == "Own":
            return f"own({k})", str(k), block
        if self.content == "Channel<u32>":
            return "Channel.new(2)", "0", block
        if self.content.startswith("move"):
            n = self.name("s")
            self.add(f'let {n}: String = "kept {{{k} + n}}"')
            return f"move || {n}.len + {k}", str(len(f"kept {k}") + k), block
        texts = [(d, n, self.value(n)[1]) for d, n in self.of("text")]
        if not texts or self.r.random() < 0.2:
            return self.shows(f'"plain {k}"'), f"plain {k}", 0
        if self.r.random() < 0.15:
            return self.shows(f'"made {{{k} + n}} here"'), f"made {k} here", block
        d, n, x = self.r.choice(texts)
        return self.shows(f"{n}[..]"), x[0], x[1]

    def shows(self, text):
        return f"Of {{ text: {text} }}" if self.content == "Of" else text

    def see(self, cell, how):
        if self.is_gone(cell):
            self.is_bad = True
        self.said.append(cell.text)
        self.add(f'Out.println("{{{how}.here(){SEEN.get(self.content, '')}}}")')

    def expression(self, below=None):
        r = self.r
        a = self.handle(below)
        if a is None:
            return None
        name, cell = a[1], a[2]
        c = self.pick("ref")
        if c and r.random() < 0.3 and not self.is_gone(self.value(c[1])[1][0]) and (below is None or self.fits(self.value(c[1])[1][0], below)):
            return f"{c[1]}.get()", self.value(c[1])[1][0]
        way = r.randrange(18)
        if way in (9, 10):
            k = r.randrange(1000)
            if self.content == "u32":
                made = Cell(self.blocks[-1], str(k), 0)
                return f"{r.choice(['run', 'run_twice'])}(|| shown({k}))", made
            if self.content == "Ref<u32>":
                made = Cell(self.blocks[-1], str(k), self.blocks[-1])
                return f"{r.choice(['run', 'run_twice'])}(|| shown(Ref.new({k})))", made
        if way == 11:
            return f"run_twice(|| {name}.same())", cell
        if way == 12:
            b = self.handle(below) or a
            first = r.random() < 0.5
            return f"one_of(|| {name}.same(), || {b[1]}.same(), n {'==' if first else '!='} 0)", cell if first else b[2], b[2] if first else cell
        if way == 13:
            return f"given(Giver {{ one: {name}.same() }})", cell
        if way == 14:
            return f"given_behind(Giver {{ one: {name}.same() }})", cell
        if way == 15:
            k = self.name("k")
            self.add(f"let {k} = Kept {{ give: move || {name}.same() }}")
            return f"({k}.give)()", cell
        if way == 16:
            k = self.name("c")
            self.add(f"let {k} = || {name}.same()")
            return f"{r.choice([f'{k}()', f'run({k})', f'run_twice({k})'])}", cell
        if way == 0:
            return f"{name}.same()", cell
        if way == 1:
            return f"twice({name})", cell
        if way == 2:
            b = self.handle(below) or a
            first = r.random() < 0.5
            return f"pick({name}, {b[1]}, n {'==' if first else '!='} 0)", cell if first else b[2], b[2] if first else cell
        if way == 3:
            return f"run(|| {name}.same())", cell
        if way == 4:
            return f"a_room({name}).one.same()", cell
        if way == 5:
            return f"[{name}.same()][0].same()", cell
        if way == 6:
            return f"(perhaps({name}, n == 0) else {{ {name}.same() }})", cell
        if way == 7 and self.kind == "copy":
            return name, cell
        if way == 8 and self.kind == "clone":
            return f"{name}.clone()", cell
        return f"{name}.same()", cell

    def step(self):
        r = self.r
        here = self.names[-1]
        way = r.choice(self.ways)
        if way <= 1:
            self.filled()
        elif way == 2:
            n = self.name("t")
            k = r.randrange(1000)
            self.add(f'let {n}{r.choice([": String", ""])} = "lent {{{k} + n}} for a while and long"')
            here[n] = ("text", (f"lent {k} for a while and long", self.blocks[-1]))
        elif way == 3:
            n = self.name("l")
            self.add(f"var {n}: Vec<H> = []")
            here[n] = ("list", [])
        elif way == 4 and self.kind == "copy" and r.random() < 0.4:
            x = self.expression()
            if x:
                n = self.name("f")
                self.add(f"let {n}: Ref<H> = Ref.new({x[0]})")
                here[n] = ("ref", [x[1]])
        elif way == 4:
            x = self.expression()
            if x:
                n = self.name("r")
                self.add(f"var {n} = Room {{ one: {x[0]} }}")
                here[n] = ("room", [x[1]])
        elif way == 5:
            x = self.expression()
            if x:
                n = self.name("h")
                self.add(f"let {n} = {x[0]}")
                here[n] = ("handle", x[1])
        elif way in (6, 7, 8):
            l = self.pick("list")
            x = l and self.expression(l[0])
            if x:
                self.add(f"keep(mut {l[1]}, {x[0]})" if r.random() < 0.6 else f"{l[1]}.push({x[0]})")
                self.value(l[1])[1].append(x[1])
        elif way == 9 and r.random() < 0.5 and self.pick("ref"):
            l = self.pick("ref")
            x = self.expression(l[0])
            if x:
                self.add(f"{l[1]}.set({x[0]})")
                self.value(l[1])[1][0] = x[1]
        elif way == 9:
            l = self.pick("room")
            x = l and self.expression(l[0])
            if x:
                self.add(f"move_in(mut {l[1]}, {x[0]})" if r.random() < 0.6 else f"{l[1]}.one = {x[0]}")
                self.value(l[1])[1][0] = x[1]
        elif way == 10:
            a = self.handle()
            if a:
                code, text, of = self.made()
                cell = a[2]
                if of in (0, cell.block) or r.random() < self.risk:
                    self.add(r.choice([f"fill({a[1]}, {code})", f"{a[1]}.put({code})", f"run(|| {{ {a[1]}.put({code}) }})", f"[{a[1]}.same()][0].put({code})", f"run(|| {a[1]}.same()).put({code})"]))
                    cell.text, cell.of = text, of
        elif way == 16 and self.content in COPIED:
            a, b, l, m = self.handle(), self.handle(), self.pick("room"), self.pick("list")
            if a and b:
                into = [(f"mix({a[1]}, {b[1]})", [a[2]])]
                if l:
                    into.append((f"mix_in(mut {l[1]}, {b[1]})", self.value(l[1])[1]))
                if m:
                    into.append((f"mix_all(mut {m[1]}, {b[1]})", self.value(m[1])[1]))
                call, cells = r.choice(into)
                if not any(self.is_gone(c) for c in cells) and (r.random() < self.risk or all(b[2].of in (0, c.block) for c in cells)):
                    self.add(call)
                    text, of = b[2].text, b[2].of
                    for c in cells:
                        c.text, c.of = text, of
        elif way == 17:
            self.one_of_two()
        elif way == 18:
            self.by_a_callback()
        elif way == 11 and len(self.blocks) < 4:
            self.block()
        elif way == 12:
            a, b = self.pick("list"), self.pick("list")
            if a and b and a[1] != b[1] and all(self.fits(c, a[0]) and not self.is_gone(c) for c in self.value(b[1])[1]):
                self.add(f"{a[1]} = all_of({b[1]})")
                self.value(a[1])[1][:] = self.value(b[1])[1]
                self.lists_made_here(a)
        elif way == 13:
            a = self.handle()
            if a:
                self.see(a[2], a[1])
        elif way == 14:
            l = self.pick("list")
            if l and self.value(l[1])[1]:
                i = r.randrange(len(self.value(l[1])[1]))
                self.see(self.value(l[1])[1][i], f"{l[1]}[{i}]")
        elif way == 15:
            l = self.pick("room")
            if l:
                self.see(self.value(l[1])[1][0], f"{l[1]}.one")

    def filled(self):
        code, text, of = self.made()
        n = self.name("h")
        given = f"<{self.content}>" if self.content == "String" and self.is_generic or self.content.startswith(("move", "Channel")) else ""
        self.add(f"let {n} = shown{given}({code})")
        self.names[-1][n] = ("handle", Cell(self.blocks[-1], text, of))
        return n

    def one_of_two(self):
        r = self.r
        a, b = self.handle(), self.handle()
        if not a:
            return
        if r.random() < 0.6:
            t, of = self.name("t"), self.blocks[-1]
            k = r.randrange(1000)
            self.add(f'let {t}{r.choice([": String", ""])} = "beside {{{k} + n}} of a block"')
            self.names[-1][t] = ("text", (f"beside {k} of a block", of))
            b = (0, self.filled(), None)
            b = (0, b[1], self.value(b[1])[1])
        n = self.name("h")
        x, y = [f"{h[1]}{'.same()' if self.kind != 'copy' or r.random() < 0.4 else ''}" for h in (a, b)]
        first = r.random() < 0.5
        test = f"n {'==' if first else '!='} 0"
        way = r.randrange(11 if self.kind == "copy" else 8)
        if way == 0:
            self.add(f"let {n} = if {test} {{ {x} }} else {{ {y} }}")
        elif way == 1:
            self.add(f"let {n} = match {test} {{ true => {x}, false => {y} }}")
        elif way == 2:
            self.add(f"let {n} = ({x}, {y}).{0 if first else 1}")
        elif way == 3:
            self.add(f"var {n} = {y}")
            if first:
                self.add(f"{n} = {x}")
            else:
                self.add(f"if n > 0 {{ {n} = {x} }}")
        elif way == 4:
            o = self.name("o")
            self.add(f"let {o} = if {test} {{ Some({x}) }} else {{ None }}")
            self.add(f"let {n} = if {o} is Some(x) {{ x.same() }} else {{ {y} }}")
        elif way == 5:
            o = self.name("r")
            self.add(f"let {o} = if {test} {{ Room {{ one: {x} }} }} else {{ Room {{ one: {y} }} }}")
            self.add(f"let {n} = {o}.one.same()")
        elif way == 6:
            o = self.name("c")
            self.add(f"let {o} = || if {test} {{ {x} }} else {{ {y} }}")
            self.add(f"let {n} = run({o})")
        elif way > 7:
            o = self.name("f")
            self.add(f"let {o}: Ref<H> = Ref.new({y})")
            self.add(f"{o}.set({x})" if first else f"if n > 0 {{ {o}.set({x}) }}")
            self.add(f"let {n} = {o}.get()")
        else:
            self.add(f"var {n} = {y}")
            self.add(f"for i in 0..2 {{ if i > 0 {{ {n} = {x if first else y} }} }}")
        cell = a[2] if first else b[2]
        self.names[-1][n] = ("handle", cell)
        code, text, of = self.made()
        if all(x[2].block == self.blocks[-1] or of in (0, x[2].block) for x in (a, b)) or r.random() < (0.8 if way > 7 else max(self.risk, 0.3)):
            self.add(r.choice([f"{n}.put({code})", f"fill({n}, {code})"]))
            cell.text, cell.of = text, of

    def by_a_callback(self):
        r = self.r
        a = self.handle()
        if a and r.random() < 0.4:
            code, text, of = self.made()
            cell = a[2]
            if of in (0, cell.block) or r.random() < max(self.risk, 0.3):
                self.add(r.choice([f"on({a[1]}, |it| {{ it.put({code}) }})", f"on([{a[1]}.same()], |it| {{ it[0].put({code}) }})", f"on({a[1]}, |it| on(it, |it| {{ it.put({code}) }}))"]))
                cell.text, cell.of = text, of
            return
        l = self.pick("room")
        if not l:
            return
        cells = self.value(l[1])[1]
        way = r.randrange(4)
        call = f"{r.choice(['change', 'change_twice'] + ['on_mut'] * (way != 2))}(mut {l[1]}, "
        if way == 0:
            x = self.expression(l[0])
            if x:
                self.add(f"{call}|mut it| {{ it.one = {x[0]} }})")
                cells[0] = x[1]
        elif way == 1:
            x = self.expression(l[0])
            if x:
                self.add(f"change_with(mut {l[1]}, {x[0]}, |mut it, one| {{ it.one = one.same() }})")
                cells[0] = x[1]
        elif way == 2 and not self.is_gone(cells[0]):
            n = self.name("h")
            self.add(f"let {n} = {call}|mut it| it.one.same())")
            self.names[-1][n] = ("handle", cells[0])
        elif way == 3 and not self.is_gone(cells[0]):
            code, text, of = self.made()
            if of in (0, cells[0].block) or r.random() < max(self.risk, 0.3):
                self.add(f"{call}|mut it| {{ it.one.put({code}) }})")
                cells[0].text, cells[0].of = text, of

    def lists_made_here(self, a):
        if self.blocks[-1] != self.blocks[a[0]]:
            self.names[a[0]].pop(a[1])

    def block(self):
        self.n += 1
        me = self.n
        self.add("{")
        self.blocks.append(me)
        self.names.append({})
        self.add(f"provide Alloc = {self.r.choice(['Heap {}', 'Arena.new(64)', 'Arena {}'])}")
        for _ in range(self.r.randrange(3, 12)):
            self.step()
        self.names.pop()
        self.blocks.pop()
        self.dead.add(me)
        self.add("}")
        self.look_at_all()

    def look_at_all(self):
        for d, n in self.of("list"):
            for i, c in enumerate(self.value(n)[1]):
                self.see(c, f"{n}[{i}]")
        for d, n in self.of("room"):
            self.see(self.value(n)[1][0], f"{n}.one")
        for d, n in self.of("ref"):
            self.see(self.value(n)[1][0], f"{n}.get()")
        for d, n in self.of("handle"):
            self.see(self.value(n)[1], n)

    def for_all(self, line):
        if not line.startswith("fn ") or "Room" in line or "<R>" in line or "<T>" in line or "Gives" in line or line.startswith("fn mix"):
            return line
        line = line.replace(f"Shown<{self.content}>", "Shown<T>").replace(f"move value: {self.content}", "move value: T")
        return re.sub(r"^fn (\w+)\(", r"fn \1<T: Owned>(", line)

    def whole(self):
        for _ in range(self.r.randrange(1, 3)):
            for _ in range(self.r.randrange(4, 12)):
                self.step()
            self.block()
        self.is_generic |= self.content in WITH_VIEWS
        h = f"Shown<{self.content}>" if self.is_generic else "Shown"
        of = lambda m: f" from {m[1]}, " if self.content in FROM_WHAT_IT_SHOWS else ", "
        helpers = re.sub(r"\bH\b", h, re.sub(r"FROM\((one|value|\(.*?\))\), ", of, HELPERS))
        mixed = "fn mix(one: H, other: H) { one.put(other.here()) }\nfn mix_in(mut room: Room, other: H) { room.one.put(other.here()) }\nfn mix_all(mut all: Vec<H>, other: H) { for x in all { x.put(other.here()) } }"
        helpers = helpers.replace("MIXED", re.sub(r"\bH\b", h, mixed) if self.content in COPIED else "")
        helpers = re.sub(r"\bV\b", self.content, helpers)
        if self.content.startswith("Channel"):
            helpers = helpers.replace("{ one.put", "needs Alloc { one.put")
        if self.is_generic and self.content not in WITH_VIEWS and self.kind != "silent" and self.r.random() < 0.5:
            helpers = "\n".join(self.for_all(line) for line in helpers.split("\n"))
        lines = [re.sub(r"\bH\b", h, line) for line in self.lines]
        more = "use std.refs.Ref\n" + {"Of": "\nstruct Of { text: str }\n", "Own": "use q.{Own, own}\n"}.get(self.content, "")
        text = "use q.{Shown, shown}\n" + more + helpers + (WITH_WORDS if self.takes_words else WITHOUT_WORDS) + "\n".join(lines) + "\n}\n"
        return module(self.kind, self.content, self.is_generic, self.is_shared), text


def ran(args, more=None):
    env = {**os.environ, "NO_COLOR": "1", "DREAM_VERIFY": "1", **(more or {})}
    try:
        done = subprocess.run([DREAM, *args], capture_output=True, text=True, timeout=120, env=env, errors="replace")
        return done.returncode, done.stdout, done.stderr
    except subprocess.TimeoutExpired:
        return 124, "", "too slow"


def look_at(seed):
    p = Program(seed)
    module_, text = p.whole()
    folder = KEEP / str(seed)
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "q.dream").write_text(module_)
    file = folder / "main.dream"
    file.write_text(text)
    about = f"{p.kind}{" @shared" * p.is_shared} {p.content}"

    def end(kind, why=""):
        if kind in ("right", "refused as it must be"):
            for f in folder.iterdir():
                f.unlink()
            folder.rmdir()
        return kind, about, seed, why

    code, _, said = ran(["check", "--no-cache", "--accept-assume", str(file)])
    if code != 0:
        codes = sorted(set(re.findall(r"error (E\d+)", said)))
        if not codes or "internal compiler error" in said or not all(c.startswith("E05") for c in codes):
            return end("BROKEN", said[:600])
        return end("refused as it must be" if p.is_bad else "refused though right", " ".join(codes))
    if p.is_bad:
        return end("WRONG", "accepted, though it reads what is gone")
    for way in (["run"], ["run", "-O"], ["run", "--interp"]):
        for closes in ("always", "never"):
            code, out, err = ran([*way, "--no-cache", str(file)], {"DREAM_CLOSES": closes})
            if code != 0 or out.split("\n")[:-1] != p.said:
                return end("WRONG", f"{' '.join(way)} {closes}: {code} {err[:300]}")
    return end("right")


def main():
    if os.environ.get("PART"):
        first, count = SEEDS_OF_A_PART * int(os.environ["PART"].split("/")[0]), SEEDS_OF_A_PART
    else:
        first, count = int(sys.argv[1]), int(sys.argv[2])
    counts, why = collections.Counter(), collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for kind, about, seed, said in pool.map(look_at, range(first, first + count)):
            counts[kind] += 1
            why[kind, about, said if kind.startswith("refused") else ""] += 1
            if kind in ("WRONG", "BROKEN") or os.environ.get("SHOW") == kind:
                print(kind, about, seed, said, sep=" | ", flush=True)
    print(dict(counts))
    for k, n in why.most_common(40):
        print("   ", n, *k)
    sys.exit(bool(counts["WRONG"] or counts["BROKEN"]))


if __name__ == "__main__":
    main()
