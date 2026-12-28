import concurrent.futures
import os
import pathlib
import random
import re
import subprocess
import sys

from facts import KEEP, ROOT, ask
os.environ.setdefault("DREAM_VERIFY", "1")

DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
BATCH = 20
PATHS = [0, 0xFFFF, 0xA5C3, 0x5A3C, 0x0FF0, 0x3333]
SEEN = ["struct Ui { items: Vec<u32> }", "struct Ui { items: Vec<u32>, seen: [u32] = [] }"]
PRELUDE = """use std.alloc.{Arena, Heap}
use std.mem.{replace, swap}

struct Eye { seen: [u32] = [] }

fn quiet(mut a: Ui, inside: fn(mut Ui)) { inside(mut a) }
fn el(mut a: Ui, inside: fn(mut Ui))
    needs Alloc
{
    inside(mut a)
    a.items.push(1)
}
fn both(mut a: Ui, mut b: Ui, inside: fn(mut Ui, mut Ui)) { inside(mut a, mut b) }
fn made(make: fn() -> Ui, inside: fn(mut Ui)) {
    var a = make()
    inside(mut a)
}
fn keeps(move a: Ui, inside: fn(mut Ui)) -> Ui {
    var a = move a
    inside(mut a)
    a
}
fn deep(mut a: Ui, inside: fn(mut Ui))
    needs Alloc
{
    el(mut a) |mut b| { quiet(mut b) |mut c| { inside(mut c) } }
}
fn peek(mut a: Eye, inside: fn(mut Eye)) { inside(mut a) }
fn each(a: Ui, inside: fn([u32])) { inside(a.items) }
fn given(inside: fn([u32]))
    needs Alloc
{
    var x: Vec<u32> = [1, 2, 3]
    inside(x)
    x = [7, 7, 7]
}
"""
PAGES = """
trait Pages {
    fn view(mut self, mut ui: Ui)
        needs Alloc
    fn lend(mut self, inside: fn(mut Ui))
}
struct Keep { last: Ui }
impl Pages for Keep {
    fn view(mut self, mut ui: Ui)
        needs Alloc
    {
        swap(mut self.last, mut ui)
        ui.items.push(2)
    }
    fn lend(mut self, inside: fn(mut Ui)) { inside(mut self.last) }
}
fn shell<G: Pages>(mut a: Ui, mut g: G)
    needs Alloc
{
    g.view(mut a)
    a.items.push(1)
}
fn lends<G: Pages>(mut a: Ui, mut g: G)
    needs Alloc
{
    g.view(mut a)
    a.items.push(3)
}
"""
OPENS = {
    "arena": ("{{\nprovide Alloc = {0}", "}"),
    "if": ("if maybe >> {0} & 1 == 1 {{", "}"),
    "quiet": ("quiet(mut {0}) |mut {1}| {{", "}"),
    "el": ("el(mut {0}) |mut {1}| {{", "}"),
    "deep": ("deep(mut {0}) |mut {1}| {{", "}"),
    "both": ("both(mut {0}, mut {1}) |mut {2}, mut {3}| {{", "}"),
    "made": ("made(|| Ui {{ items: [{1}] }}) |mut {0}| {{", "}"),
    "keeps": ("var {0} = keeps(replace(mut {1}, Ui {{ items: [{3}] }}), |mut {2}| {{", "})"),
    "lend": ("{0}.lend(|mut {1}| {{", "})"),
    "peek": ("peek(mut {0}) |mut {1}| {{", "}"),
    "each": ("each({0}) |{1}| {{", "}"),
    "given": ("given() |{0}| {{", "}"),
}
LINES = {
    "new": "var {0} = Ui {{ items: [{1}] }}",
    "list": "var {0}: Vec<Ui> = []",
    "keep": "var {0} = Keep {{ last: Ui {{ items: [{1}] }} }}",
    "eye": "var {0} = Eye {{}}",
    "swap": "swap(mut {0}, mut {1})",
    "swapkeep": "swap(mut {0}, mut {1}.last)",
    "swapeye": "swap(mut {0}, mut {1})",
    "replace": "{0} = replace(mut {1}, Ui {{ items: [{2}] }})",
    "push": "{0}.items.push({1})",
    "put": "{0}.push(replace(mut {1}, Ui {{ items: [] }}))",
    "out": "if {0}.pop() is Some(move x) {{ {1} = move x }}",
    "read": 'Out.println("{{{0}.items:?}}")',
    "readlist": 'for x in {0} {{ Out.println("{{x.items:?}}") }}',
    "shell": "shell(mut {0}, mut {1})",
    "lends": "lends(mut {0}, mut {1})",
    "view": "{1}.view(mut {0})",
    "look": "{0}.seen = {1}.items",
    "hold": "{0}.seen = {1}",
    "readeye": 'Out.println("{{{0}.seen:?}}")',
    "readview": 'Out.println("{{{0}:?}}")',
    "return": "if maybe >> {0} & 1 == 1 {{ return }}",
}
MOVES = {"swap", "replace", "put", "swapkeep", "shell", "lends", "view", "look", "hold", "swapeye"}
RUNS = set(OPENS) - {"arena", "if"}


class Step:
    def __init__(self, kind, *args, body=()):
        self.kind, self.args, self.body = kind, args, list(body)


class Known:
    def __init__(self, uis=(), lists=(), keeps=(), eyes=(), views=()):
        self.uis, self.lists, self.keeps, self.eyes, self.views = list(uis), list(lists), list(keeps), list(eyes), list(views)

    def inside(self, without=(), uis=(), eyes=(), views=()):
        left = lambda names: [n for n in names if n not in without]
        known = Known(left(self.uis) + list(uis), self.lists, left(self.keeps), left(self.eyes) + list(eyes), self.views + list(views))
        known.new = [*uis, *eyes, *views][-1]
        return known


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.count, self.with_views = 0, seed // BATCH % 2 == 1

    def fresh(self, stem):
        self.count += 1
        return f"{stem}{self.count}"

    def number(self):
        self.count += 1
        return self.count + 10

    def nested(self, k, depth):
        r = self.r
        body = lambda known: self.called(known, depth - 1)
        how, q = r.random(), self.fresh("q")
        if how < 0.24:
            return Step("arena", r.choice(["Arena(4096)", "Arena(4096)", "Heap {}"]), body=self.block(k, depth - 1, r.randint(3, 7)))
        if how < 0.36:
            a, b, p = *r.sample(k.uis, 2), self.fresh("q")
            return Step("both", a, b, q, p, body=self.called(k.inside([a, b], [q, p]), depth - 1))
        if how < 0.42:
            return Step("made", q, self.number(), body=body(k.inside(uis=[q])))
        if how < 0.48:
            a, n = r.choice(k.uis), self.fresh("u")
            step = Step("keeps", n, a, q, self.number(), body=body(k.inside([a], [q])))
            k.uis.append(n)
            return step
        if how < 0.53 and k.keeps and not self.with_views:
            g = r.choice(k.keeps)
            return Step("lend", g, q, body=body(k.inside([g], [q])))
        if how < 0.57:
            return Step("if", r.randrange(16), body=self.block(k, depth - 1, r.randint(1, 5)))
        if how < 0.65 and k.eyes:
            a = r.choice(k.eyes)
            return Step("peek", a, q, body=body(k.inside([a], eyes=[q])))
        if how < 0.71:
            a = r.choice(k.uis)
            return Step("each", a, q, body=body(k.inside([a], views=[q])))
        if how < 0.76:
            return Step("given", q, body=body(k.inside(views=[q])))
        a = r.choice(k.uis)
        return Step(r.choice(["quiet", "quiet", "el", "deep"]), a, q, body=body(k.inside([a], [q])))

    def stored(self, k):
        r, a = self.r, k.new
        eyes = [e for e in k.eyes + (k.uis if self.with_views else []) if e != a]
        if k.views and k.views[-1] == a:
            return [Step("hold", r.choice(eyes), a)] if eyes else []
        if a in k.eyes:
            return [Step("swapeye", r.choice(eyes), a)] if eyes and eyes[0] in k.eyes else []
        if eyes and r.random() < 0.4:
            return [Step("look", r.choice(eyes), a)]
        b = r.choice([u for u in k.uis if u != a] or k.uis)
        return [r.choice([Step("swap", b, a), Step("swap", a, b), Step("replace", b, a, self.number())])] if a != b else []

    def called(self, k, depth):
        r, a = self.r, k.new
        body = self.block(k, depth, r.randint(1, 4))
        if r.random() < 0.5:
            body[:0] = self.stored(k)
        if depth > 0 and r.random() < 0.4:
            u, inner = self.fresh("u"), Known(k.uis, k.lists, k.keeps, k.eyes, k.views)
            inner.uis.append(u)
            q = self.fresh("q")
            how, over = r.choice([("quiet", ([u], [q])), ("each", ([u], (), (), [q]))])
            within = [Step("new", u, self.number()), Step(how, u, q, body=self.called(inner.inside(*over), depth - 1))]
            what = Step("arena", "Arena(4096)", body=within) if r.random() < 0.7 else Step("if", r.randrange(16), body=within)
            body.insert(r.randint(0, len(body)), what)
        if a in k.uis:
            body.append(Step("read", a))
        if a in k.eyes or a in k.uis and self.with_views:
            body.append(Step("readeye", a))
        return body

    def step(self, k, depth):
        r, how = self.r, self.r.random()
        two = lambda: r.sample(k.uis, 2)
        eyes = k.eyes + (k.uis if self.with_views else [])
        if len(k.uis) < 2 or how < 0.1:
            k.uis.append(self.fresh("u"))
            return Step("new", k.uis[-1], self.number() if r.random() < 0.75 else "")
        if how < 0.13:
            k.lists.append(self.fresh("l"))
            return Step("list", k.lists[-1])
        if how < 0.16:
            k.keeps.append(self.fresh("k"))
            return Step("keep", k.keeps[-1], self.number())
        if how < 0.19:
            k.eyes.append(self.fresh("e"))
            return Step("eye", k.eyes[-1])
        if how < 0.31:
            return Step("swap", *two())
        if how < 0.38:
            return Step("replace", *two(), self.number())
        if how < 0.43:
            return Step("push", r.choice(k.uis), self.number())
        if how < 0.50 and k.lists:
            return r.choice([Step("put", r.choice(k.lists), r.choice(k.uis)), Step("out", r.choice(k.lists), r.choice(k.uis))])
        if how < 0.54:
            return Step("read", r.choice(k.uis))
        if how < 0.56 and k.lists:
            return Step("readlist", r.choice(k.lists))
        if how < 0.60 and k.keeps:
            return Step("swapkeep" if self.with_views else r.choice(["shell", "lends", "view", "view", "swapkeep"]), r.choice(k.uis), r.choice(k.keeps))
        if how < 0.65 and eyes:
            if k.views and r.random() < 0.5:
                return Step("hold", r.choice(eyes), r.choice(k.views))
            return Step("look", r.choice(eyes), r.choice(k.uis))
        if how < 0.67 and len(k.eyes) > 1:
            return Step("swapeye", *r.sample(k.eyes, 2))
        if how < 0.71 and eyes:
            return Step("readeye", r.choice(eyes))
        if how < 0.72 and k.views:
            return Step("readview", r.choice(k.views))
        if how < 0.74:
            return Step("return", r.randrange(16))
        return self.nested(k, depth) if depth else Step("read", r.choice(k.uis))

    def block(self, known, depth, size):
        k = Known(known.uis, known.lists, known.keeps, known.eyes, known.views)
        return [self.step(k, depth) for _ in range(size)]

    def function(self):
        k = Known([self.fresh("u") for _ in range(3)], [self.fresh("l")], [self.fresh("k")], [self.fresh("e") for _ in range(2)])
        first = [Step("new", u, self.number()) for u in k.uis] + [Step("list", k.lists[0]), Step("keep", k.keeps[0], self.number())] + [Step("eye", e) for e in k.eyes]
        last = [Step("read", u) for u in k.uis] + [Step("readeye", e) for e in k.eyes + (k.uis if self.with_views else [])] + [Step("readlist", k.lists[0])]
        nested = [self.nested(k, 4), Step("arena", "Arena(4096)", body=self.block(k, 3, 5)), self.nested(k, 4)]
        return first + nested + self.block(k, 3, 4) + last


def show(function, body, out, at):
    for step in body:
        start, close = OPENS.get(step.kind, (LINES.get(step.kind), None))
        for line in start.format(*step.args).split("\n"):
            at[len(out) + 1] = (function, body, step)
            out.append(line)
        if close:
            show(function, step.body, out, at)
            at[len(out) + 1] = (function, body, step)
            out.append(close)


class Hole(Exception):
    pass


class Return(Exception):
    pass


class View:
    def __init__(self, of=None):
        self.of = of if of and of.items else None
        self.items, self.grown = (list(of.items), of.grown) if self.of else ([], 0)


class Value:
    def __init__(self, items=(), home=None):
        self.items, self.home, self.grown, self.freed, self.seen = list(items), home if items else None, 0, False, View()


class Cell:
    def __init__(self, value):
        self.value = value


class Model:
    def __init__(self, maybe):
        self.maybe, self.ended, self.arenas, self.said = maybe, set(), 0, []

    def alive(self, value, what):
        if value.freed or value.home in self.ended:
            raise Hole(f"{what}: its memory has ended")

    def says(self, value, what):
        self.alive(value, what)
        self.said.append(str(value.items))

    def says_view(self, view, what):
        if view.of:
            self.alive(view.of, what)
            if view.of.grown != view.grown:
                raise Hole(f"{what}: the list has grown since")
        self.said.append(str(view.items))

    def push(self, cell, number, alloc, what):
        value = cell.value
        self.alive(value, what)
        if value.home not in (None, alloc):
            raise Hole(f"{what}: grown with another Alloc")
        value.home = alloc
        value.items.append(number)
        value.grown += 1

    def free(self, x):
        for value in x if isinstance(x, list) else [x.value]:
            if isinstance(value, Value):
                value.freed = True

    def swap(self, a, b):
        a.value, b.value = b.value, a.value

    def run(self, body, env, alloc):
        outer, env, own = env, dict(env), []
        try:
            for step in body:
                made = self.step(step, env, alloc)
                if made:
                    own.append(env[made])
        finally:
            for x in own:
                self.free(x)

    def called(self, step, env, alloc, **given):
        try:
            self.run(step.body, {**env, **given}, alloc)
        except Return:
            pass

    def seen(self, x):
        return x.value.seen if isinstance(x.value, Value) else x.value

    def see(self, x, view):
        if isinstance(x.value, Value):
            x.value.seen = view
        else:
            x.value = view

    def step(self, step, env, alloc):
        kind, a = step.kind, step.args
        x = env.get(a[0]) if a else None
        y = env.get(a[1]) if len(a) > 1 else None
        value = lambda n: Value([n] if n != "" else [], alloc)
        what = f"{kind} {a[0]}"
        if kind in ("new", "keep"):
            env[a[0]] = Cell(value(a[1]))
            return a[0]
        if kind == "list":
            env[a[0]] = []
            return a[0]
        if kind == "eye":
            env[a[0]] = Cell(View())
        elif kind in ("swap", "swapkeep", "swapeye"):
            self.swap(x, y)
        elif kind == "replace":
            old, x.value, y.value = x.value, y.value, value(a[2])
            old.freed = True
        elif kind == "push":
            self.push(x, a[1], alloc, what)
        elif kind == "put":
            x.append(y.value)
            y.value = Value()
        elif kind == "out":
            if x:
                y.value.freed = True
                y.value = x.pop()
        elif kind == "read":
            self.says(x.value, what)
        elif kind == "readlist":
            for v in x:
                self.says(v, what)
        elif kind == "shell":
            self.swap(x, y)
            self.push(x, 2, alloc, what)
            self.push(x, 1, alloc, what)
        elif kind == "lends":
            self.swap(x, y)
            self.push(x, 2, alloc, what)
            self.push(x, 3, alloc, what)
        elif kind == "view":
            self.swap(x, y)
            self.push(x, 2, alloc, what)
        elif kind == "look":
            self.see(x, View(y.value))
        elif kind == "hold":
            self.see(x, y)
        elif kind == "readeye":
            self.says_view(self.seen(x), what)
        elif kind == "readview":
            self.says_view(x, what)
        elif kind == "return":
            if self.maybe >> a[0] & 1:
                raise Return
        elif kind == "if":
            if self.maybe >> a[0] & 1:
                self.run(step.body, env, alloc)
        elif kind == "arena":
            self.arenas += 1
            own = self.arenas
            try:
                self.run(step.body, env, own)
            finally:
                self.ended.add(own)
        elif kind == "both":
            self.called(step, env, alloc, **{a[2]: x, a[3]: y})
        elif kind == "made":
            own = Cell(value(a[1]))
            self.called(step, env, alloc, **{a[0]: own})
            self.free(own)
        elif kind == "keeps":
            env[a[0]] = Cell(y.value)
            y.value = value(a[3])
            self.called(step, env, alloc, **{a[2]: env[a[0]]})
            return a[0]
        elif kind == "each":
            self.called(step, env, alloc, **{a[1]: View(x.value)})
        elif kind == "given":
            own = Value([1, 2, 3], alloc)
            self.called(step, env, alloc, **{a[0]: View(own)})
            own.freed = True
        else:
            self.called(step, env, alloc, **{a[1]: x})
            if kind in ("el", "deep"):
                self.push(x, 1, alloc, what)


def text_of(functions, with_views):
    out, at = [SEEN[with_views], *PRELUDE.split("\n")], {}
    out += ["struct Keep { last: Ui }"] if with_views else PAGES.split("\n")
    for seed, body in functions:
        out.append(f"fn f{seed}(maybe: u32)\n    needs Alloc, Out\n{{")
        out = "\n".join(out).split("\n")
        show(seed, body, out, at)
        out.append("}")
    out.append("fn main()\n    needs Alloc, Out\n{")
    out += [f"f{seed}({maybe})" for seed, _ in functions for maybe in PATHS]
    return "\n".join([*out, "}", ""]), at


def taken_out(said, at):
    lines = {int(n) for n in re.findall(r"\.dream:(\d+):\d+: error", said)}
    for more in re.findall(r"also at ([\d:, ]+)", said):
        lines |= {int(n) for n in re.findall(r"(\d+):\d+", more)}
    done = set()
    for n in sorted(lines, reverse=True):
        if n in at and at[n][0] not in done:
            function, body, step = at[n]
            done.add(function)
            body[:] = [s for s in body if s is not step]
    return done


def steps(body, called=False):
    for step in body:
        yield step, called
        yield from steps(step.body, called or step.kind in RUNS)


def judge(first, count):
    functions = [(seed, Gen(seed).function()) for seed in range(first, first + count)]
    path = KEEP / f"{first}.dream"
    dream = lambda how: subprocess.run([DREAM, how, "--no-cache", str(path)], capture_output=True, text=True, errors="replace", timeout=600)
    while True:
        text, at = text_of(functions, first // BATCH % 2)
        path.write_text(text)
        done = dream("check")
        said = done.stdout + done.stderr
        if done.returncode == 0:
            break
        if not taken_out(said, at):
            return [(str(path), "stuck: " + said)], 0, 0
    bad, expected = [], []
    for seed, body in functions:
        for maybe in PATHS:
            model = Model(maybe)
            try:
                model.run(body, {}, 0)
            except Return:
                pass
            except Hole as hole:
                bad.append((str(path), f"hole in f{seed}({maybe}): {hole}"))
                break
            expected += model.said
    kept = [x for _, body in functions for x in steps(body)]
    if not bad:
        done = dream("run")
        if done.returncode or done.stdout.splitlines() != expected:
            other = next((f"line {i + 1}: {a} instead of {b}" for i, (a, b) in enumerate(zip(done.stdout.splitlines(), expected)) if a != b), "another length")
            bad.append((str(path), f"it ends with {done.returncode}, {other} {done.stderr[-300:]}"))
        said = ask([str(path)])[str(path)]
        if not said.startswith("agreed"):
            bad.append((str(path), said))
    if not bad:
        path.unlink()
    return bad, len(kept), sum(called and s.kind in MOVES for s, called in kept)


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: lent.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    first -= first % BATCH
    KEEP.mkdir(parents=True, exist_ok=True)
    starts = range(first, first + count, BATCH)
    with concurrent.futures.ProcessPoolExecutor(jobs) as pool:
        results = list(pool.map(judge, starts, [BATCH] * len(starts)))
    bad = [x for b, _, _ in results for x in b]
    kept, inside = sum(r[1] for r in results), sum(r[2] for r in results)
    print(f"{len(starts) * BATCH} functions, {kept} statements kept, {inside} of them move memory or views in a callback, {len(bad)} failed")
    for path, said in bad[:12]:
        print(f"{path}: {' '.join(said.split())[:400]}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
