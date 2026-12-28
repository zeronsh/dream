import collections
import concurrent.futures as cf
import os
import pathlib
import random
import re
import subprocess
import sys
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM", str(ROOT / "target/debug/dream"))
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP", ROOT / "target/pairs_in_a_call"))
MODES = [[], ["-O"], ["--small"], ["--interp"]]

KINDS = {
    "usize": ("1usize", "@ += 5", "@", lambda k: 1 + 5 * k),
    "u8": ("1u8", "@ += 5", "(@ as usize)", lambda k: 1 + 5 * k),
    "f64": ("2.0", "@ += 1.0", "(@ as usize)", lambda k: 2 + k),
    "bool": ("false", "@ = !@", "(if @ { 1usize } else { 0 })", lambda k: k % 2),
    "str": ('"a"', '@ = if @.len == 1 { "bbb" } else { "a" }', "@.len", lambda k: 3 if k % 2 else 1),
    "(u32, u8)": ("(7u32, 1u8)", "@.1 += 3; @.0 += 1", "(@.0 as usize * 100 + @.1 as usize)", lambda k: 701 + 103 * k),
    "Small": ("Small { p: 1, q: 2, r: true }", "@.p += 1; @.q += 2; @.r = !@.r", "(@.p as usize * 100 + @.q as usize * 2 + (if @.r { 1usize } else { 0 }))", lambda k: 100 + 100 * k + 4 + 4 * k + (k + 1) % 2),
    "Only": ("Only { v: 1 }", "@.v += 5", "@.v", lambda k: 1 + 5 * k),
    "[usize; 3]": ("[7usize, 1, 4]", "@[1] += 5; @[2] += 1", "(@[1] * 100 + @[2])", lambda k: 104 + 501 * k),
    "usize?": ("Some(1usize)", "@ = Some((@ else { 0 }) + 5)", "(@ else { 0 })", lambda k: 1 + 5 * k),
    "Vec<usize>": ("[7usize]", "for i in 0..9usize { @.push(i + @[0]) }", "(@[0] + @.len * 10 + @[@.len - 1])", lambda k: 17 + 90 * k + (15 if k else 7)),
    "String": ('"ab{0usize}"', '@.push_str("a text that makes it longer than it was")', "(@.len * 10 + @.bytes()[0] as usize)", lambda k: 127 + 390 * k),
    "Vec<usize>?": ("Some([7usize])", "if @ is Some(mut q) { for i in 0..9usize { q.push(i) } }", "(if @ is Some(q) { q[0] + q.len } else { 0 })", lambda k: 8 + 9 * k),
    "Big": ("Big { v: [7usize], n: 1, w: [1usize] }", "@.n += 1; for i in 0..9usize { @.v.push(i) }; @.w = [@.n, 2]", "(@.v.len * 100 + @.v[0] * 10 + @.n + @.w[0])", lambda k: 172 + 902 * k),
}
HEAD = """use std.alloc.Heap
use std.task.TaskIo
struct Small { p: u8, q: u16, r: bool }
struct Only { v: usize }
struct Big { v: Vec<usize>, n: usize, w: Vec<usize> }
struct Bad { at: usize }
@noinline
fn run_once(f: once fn() -> usize) -> usize { f() }
@noinline
fn run_mut(mut f: fn() -> usize) -> usize { f() }
fn run_here(mut f: fn() -> usize) -> usize { f() }
fn mixed(a: usize, b: usize) -> usize { (a * 31 + b) % 1000003 }
"""
MIX = lambda a, b: (a * 31 + b) % 1000003
SLOTS = "abc"
LAYOUTS = {
    "flat": ("struct S {{ a: {0}, b: {1}, c: {2}, d: usize }}", "S", "S {{ a: {3}, b: {4}, c: {5}, d: 3 }}", ["a", "b", "c"], "d", "S {{ {}: mut {}, .. }}"),
    "packed last": ("struct S {{ d: usize, c: {2}, b: {1}, a: {0} }}", "S", "S {{ a: {3}, b: {4}, c: {5}, d: 3 }}", ["a", "b", "c"], "d", "S {{ {}: mut {}, .. }}"),
    "nested": ("struct X {{ a: {0}, b: {1} }}\nstruct S {{ x: X, c: {2}, d: usize }}", "S", "S {{ x: X {{ a: {3}, b: {4} }}, c: {5}, d: 3 }}", ["x.a", "x.b", "c"], "d", None),
    "deep": ("struct Y {{ a: {0} }}\nstruct X {{ y: Y, b: {1} }}\nstruct S {{ x: X, z: ({2}, usize) }}", "S", "S {{ x: X {{ y: Y {{ a: {3} }}, b: {4} }}, z: ({5}, 3usize) }}", ["x.y.a", "x.b", "z.0"], "z.1", None),
    "tuple": ("", "({0}, {1}, {2}, usize)", "({3}, {4}, {5}, 3usize)", ["0", "1", "2"], "3", None),
}


class Actor:
    def __init__(self, i, kind, place, bound, how):
        self.i, self.kind, self.place = i, kind, place
        first, change, read, self.value = KINDS[kind]
        self.change = lambda p: change.replace("@", p)
        self.read = lambda p: read.replace("@", p)
        both = lambda p: f"{{ {self.change(p)}; {self.read(p)} }}"
        self.tops, self.before, self.param, self.arg, self.needs = [], [], None, None, None
        self.is_changed = True
        n = SLOTS[i]
        T = kind
        if how.startswith("bound"):
            self.before.append(("open", bound(f"q{n}")))
            place = f"q{n}"
            how = how[6:] or "arg"
        self.how = how
        lent = f"fn chg_{n}(mut x: {T}) -> usize needs Alloc {both('x')}"
        match how:
            case "arg":
                self.tops.append(f"@noinline\n{lent}")
                self.param, self.arg, self.act, self.here = f"mut x{n}: {T}", f"mut {place}", both(f"x{n}"), f"chg_{n}(mut {place})"
            case "method":
                self.tops.append(f"trait Chg{n} {{ fn chg_{n}(mut self) -> usize needs Alloc }}\nimpl Chg{n} for {T} {{ fn chg_{n}(mut self) -> usize needs Alloc {both('self')} }}")
                self.param, self.arg, self.act, self.here = f"mut x{n}: {T}", f"mut {place}", f"x{n}.chg_{n}()", f"{place}.chg_{n}()"
            case "closure":
                self.param, self.arg, self.act, self.here = f"mut f{n}: fn() -> usize", f"mut || {both(place)}", f"f{n}()", f"run_mut(mut || {both(place)})"
            case "inner":
                self.before.append(("line", f"var h{n} = || {both(place)}"))
                self.param, self.arg, self.act, self.here = f"mut f{n}: fn() -> usize", f"mut || h{n}()", f"f{n}()", f"h{n}()"
            case "named":
                self.before.append(("line", f"var h{n} = || {both(place)}"))
                self.param, self.arg, self.act, self.here = f"mut f{n}: fn() -> usize", f"mut h{n}", f"f{n}()", f"run_mut(mut h{n})"
            case "in a list":
                self.before.append(("line", f"var h{n} = [|| {both(place)}]"))
                self.param, self.arg, self.act, self.here = f"mut f{n}: fn() -> usize", f"mut h{n}[0]", f"f{n}()", f"h{n}[0]()"
            case "handler":
                self.tops.append(f"service Note{n} {{ fn chg() -> usize needs Alloc }}\nstruct Kept{n} {{ x: mut {T} }}\nimpl Note{n} for Kept{n} {{ fn chg(mut self) -> usize needs Alloc {both('self.x')} }}")
                self.before.append(("open", f"provide Note{n} = Kept{n} {{ x: mut {place} }}"))
                self.needs, self.act, self.here = f"Note{n}", f"Note{n}.chg()", f"Note{n}.chg()"
            case "iterator":
                self.tops.append(f"fn gen_{n}(mut x: {T}) -> Iter<usize> needs Alloc {{ loop {{ yield {both('x')} }} }}")
                self.before.append(("line", f"var h{n} = gen_{n}(mut {place})"))
                self.param, self.arg, self.act, self.here = f"mut i{n}: Iter<usize>", f"mut h{n}", f"(i{n}.next() else {{ 0 }})", f"(h{n}.next() else {{ 0 }})"
            case "iterator of a closure":
                self.tops.append(f"fn gen_{n}(mut f: fn() -> usize) -> Iter<usize> {{ loop {{ yield f() }} }}")
                self.before.append(("line", f"var h{n} = gen_{n}(mut || {both(place)})"))
                self.param, self.arg, self.act, self.here = f"mut i{n}: Iter<usize>", f"mut h{n}", f"(i{n}.next() else {{ 0 }})", f"(h{n}.next() else {{ 0 }})"
            case "read":
                self.is_changed = False
                self.param, self.arg, self.act, self.here = f"x{n}: {T}", place, self.read(f"x{n}"), self.read(place)
            case "reader":
                self.is_changed = False
                self.param, self.arg, self.act, self.here = f"f{n}: fn() -> usize", f"|| {self.read(place)}", f"f{n}()", self.read(place)
            case "first":
                self.param, self.arg, self.act, self.here = f"n{n}: usize", both(place), f"n{n}", f"{both(place)}"
            case "first by a call":
                self.param, self.arg, self.act, self.here = f"n{n}: usize", f"run_mut(mut || {both(place)})", f"n{n}", f"run_mut(mut || {both(place)})"


HOWS = ["arg", "arg", "method", "closure", "closure", "inner", "named", "in a list", "handler", "iterator", "iterator of a closure", "read", "reader", "first", "first by a call"]
BOUND = ["bound arg", "bound closure", "bound inner", "bound named", "bound iterator", "bound handler", "bound method"]
SHAPES = ["call", "call", "call here", "recursion", "in a loop", "assigned", "added", "index", "error", "defer", "inside", "inside once", "inside here", "generator", "operator", "both tasks", "in a closure"]


def program(seed):
    r = random.Random(seed)
    layout = r.choice(list(LAYOUTS))
    top, of, first, paths, last, pattern = LAYOUTS[layout]
    kinds = [r.choice(list(KINDS)) for _ in SLOTS]
    parts = [*kinds, *(KINDS[k][0] for k in kinds)]
    where = r.choice(["local", "parameter", "field", "item"])
    root = {"local": "s", "parameter": "s", "field": "o.s", "item": "o[1]"}[where]
    shape = r.choice(SHAPES)
    hows, actors = [], []
    for i, kind in enumerate(kinds):
        how = r.choice(HOWS + BOUND if pattern else HOWS)
        path = paths[i]
        bound = lambda q, path=path: f"match {root} {{ {pattern.format(path, q)} => "
        hows.append(how)
        actors.append(Actor(i, kind, f"{root}.{path}", bound, how))
    count = r.choice([2, 2, 3])
    who = r.sample(actors, count)
    result = f"{root}.{last}"
    states = {a.i: 0 for a in actors}
    early = {}
    first_of = lambda a: a.how.startswith("first")

    def act(a):
        if first_of(a):
            return early[a.i]
        states[a.i] += a.is_changed
        return a.value(states[a.i])

    order = [r.choice(who) for _ in range(r.randint(3, 6))]
    order += [a for a in who if a not in order]
    params = ", ".join(a.param for a in who if a.param)
    args = ", ".join(a.arg for a in who if a.param)
    needs = ", ".join(["Alloc", *(a.needs for a in who if a.needs)])
    tops = [t for a in who for t in a.tops]
    lines = [f"let t{k} = {a.act}" for k, a in enumerate(order)]
    sums = [f"acc = mixed(acc, t{k})" for k in range(len(order))]
    body = "; ".join(f"{x}; {y}" for x, y in zip(lines, sums))
    after = []
    value_of_d = 3
    acc = 1

    def run_order(acc):
        for a in order:
            acc = MIX(acc, act(a))
        return acc

    def evaluate():
        for a in who:
            if first_of(a):
                states[a.i] += 1
                early[a.i] = a.value(states[a.i])

    inline = "" if shape == "call here" else "@noinline\n"
    middle = []
    if shape in ("call", "call here", "in a loop", "assigned", "added", "index", "defer", "in a closure", "operator"):
        tops.append(f"{inline}fn work({params}) -> usize needs {needs} {{ var acc = 1usize; {body}; acc }}")
    if shape in ("call", "call here"):
        middle.append(f"r = work({args})")
        evaluate()
        acc = run_order(1)
    elif shape == "in a loop":
        middle.append(f"for _ in 0..3usize {{ r = mixed(r, work({args})) }}")
        total = 1
        for _ in range(3):
            evaluate()
            total = MIX(total, run_order(1))
        acc = total
    elif shape == "in a closure":
        middle.append(f"r = run_mut(mut || work({args}))")
        evaluate()
        acc = run_order(1)
    elif shape == "assigned":
        middle.append(f"{result} = work({args})")
        evaluate()
        value_of_d = run_order(1)
    elif shape == "added":
        middle.append(f"{result} += work({args})")
        evaluate()
        value_of_d += run_order(1)
    elif shape == "operator":
        middle.append(f"r = work({args}) * 3 + work({args})")
        evaluate()
        x = run_order(1)
        evaluate()
        acc = x * 3 + run_order(1)
    elif shape == "index":
        middle.append("var all = [0usize, 1, 2, 3, 4]")
        middle.append(f"all[work({args}) % 5] += 10")
        middle.append("for x in all { r = mixed(r, x) }")
        evaluate()
        x = run_order(1) % 5
        for k in range(5):
            acc = MIX(acc, k + (10 if k == x else 0))
    elif shape == "defer":
        a = who[0]
        middle.append(f"{{ defer {{ let _ = {a.here} }}; r = work({args}) }}")
        evaluate()
        acc = run_order(1)
        states[a.i] += a.is_changed
    elif shape == "error":
        tops.append(f"@noinline\nfn work({params}) -> usize needs {needs} fails Bad {{ var acc = 1usize; {body}; if acc > 0 {{ fail Bad {{ at: acc }} }}; acc }}")
        middle.append(f"r = work({args}) catch {{ e => e.at + 7 }}")
        evaluate()
        acc = run_order(1) + 7
    elif shape == "recursion":
        on = ", ".join(("mut " if a.param.startswith("mut ") else "") + a.param.replace("mut ", "", 1).split(":")[0] for a in who if a.param)
        tops.append(f"@noinline\nfn work(n: usize{', ' if params else ''}{params}) -> usize needs {needs} {{ var acc = 1usize; {body}; if n > 0 {{ acc = mixed(acc, work(n - 1{', ' if on else ''}{on})); {body.replace('let t', 'let u').replace('acc, t', 'acc, u')} }}; acc }}")
        middle.append(f"r = work(1{', ' if args else ''}{args})")
        evaluate()
        x = run_order(1)
        x = MIX(x, run_order(1))
        acc = run_order(x)
    elif shape == "generator":
        a, others = who[0], who[1:]
        names = ", ".join(o.param for o in others if o.param)
        if any(o.needs for o in others):
            return None
        tops.append(f"fn work({names}) -> Iter<usize> needs Alloc {{ for _ in 0..2usize {{ {' '.join(f'yield {o.act};' for o in others)} }} }}")
        middle.append(f"for x in work({', '.join(o.arg for o in others if o.param)}) {{ r = mixed(r, x); r = mixed(r, {a.here}) }}")
        for o in others:
            if first_of(o):
                states[o.i] += 1
                early[o.i] = o.value(states[o.i])
        for _ in range(2):
            for o in others:
                acc = MIX(acc, act(o))
                states[a.i] += a.is_changed
                acc = MIX(acc, a.value(states[a.i]))
    elif shape.startswith("inside"):
        runner = {"inside": "run_mut(mut ", "inside once": "run_once(", "inside here": "run_here(mut "}[shape]
        steps = [f"acc = mixed(acc, {a.here})" for a in order]
        ends = [f"acc = mixed(acc, {a.read(a.place)})" for a in who]
        text = "; ".join(["var acc = 1usize", *steps, *ends, "acc"])
        middle.append(f"r = {runner}|| {{ {text} }})")
        for a in order:
            states[a.i] += a.is_changed
            acc = MIX(acc, a.value(states[a.i]))
        for a in who:
            acc = MIX(acc, a.value(states[a.i]))
    elif shape == "both tasks":
        a, b = who[0], who[1]
        middle.append(f"let (x, y) = Io.both(|| {{ let k = {a.here}; {a.here} + k * 3 }}, || {{ let k = {b.here}; {b.here} + k * 3 }})")
        middle.append("r = mixed(x, y)")
        got = []
        for w in (a, b):
            states[w.i] += w.is_changed
            k = w.value(states[w.i])
            states[w.i] += w.is_changed
            got.append(w.value(states[w.i]) + k * 3)
        acc = MIX(*got)
    text, closing = [], 0
    for a in who:
        for how, line in a.before:
            if how == "line":
                text.append(line)
            elif line.startswith("match"):
                text.append(line + "{")
                closing += 2
            else:
                text.append("{ " + line)
                closing += 1
    text = "\n    ".join([*text, *middle, "}" * closing])
    told = of.format(*parts)
    start = first.format(*parts)
    shown = " ".join("{" + (a.read(a.place) if where != "parameter" else a.read(a.place)) + "}" for a in actors)
    shown = f'Out.println("{{r}} {{{result}}} {shown}")'
    heads = top.format(*parts)
    task = "    provide Io = TaskIo.new()\n" if shape == "both tasks" else ""
    main = "fn main() needs Out {\n    provide Alloc = Heap {}\n" + task
    io = ", Io" if task else ""
    if where == "local":
        rest = f"{main}    var s: {told} = {start}\n    var r = 1usize\n    {text}\n    {shown}\n}}\n"
    elif where == "parameter":
        rest = f"@noinline\nfn on(mut s: {told}) needs Alloc, Out{io} {{\n    var r = 1usize\n    {text}\n    {shown}\n}}\n{main}    var s: {told} = {start}\n    on(mut s)\n}}\n"
    elif where == "field":
        heads += f"\nstruct Out0 {{ n: usize, s: {told} }}"
        rest = f"{main}    var o = Out0 {{ n: 1, s: {start} }}\n    var r = 1usize\n    {text}\n    {shown}\n}}\n"
    else:
        rest = f"{main}    var o: [{told}; 2] = [{start}, {start}]\n    var r = 1usize\n    {text}\n    {shown}\n}}\n"
    if shape in ("assigned", "added"):
        acc = 1
    tops = "\n".join(tops)
    right = " ".join(str(x) for x in [acc, value_of_d, *(a.value(states[a.i]) for a in actors)])
    tag = (shape, tuple(sorted(hows[a.i] for a in who)), layout, where)
    return HEAD + heads + "\n" + tops + "\n" + rest, right, tag


def judge(seed):
    made = program(seed)
    if made is None:
        return seed, None, "none", ""
    text, right, tag = made
    path = KEEP / f"{seed}.dream"
    path.write_text(text)
    done = subprocess.run([DREAM, "check", "--no-cache", str(path)], capture_output=True, text=True, timeout=120)
    if done.returncode:
        path.unlink()
        said = re.search(r"error (E\d+): ([^\n]{0,110})(?:\n([^\n]*))?", done.stdout + done.stderr)
        how = "refused" if said and said[1].startswith(("E05", "E02")) else "no program"
        return seed, tag, how, said.groups() if said else (done.stderr[-200:],)
    wrong = {}
    for mode in MODES:
        try:
            done = subprocess.run([DREAM, "run", *mode, "--no-cache", str(path)], capture_output=True, text=True, timeout=120)
            got = done.stdout.strip() if done.returncode == 0 else f"ends with {done.returncode}: {done.stderr[-100:]}"
        except subprocess.TimeoutExpired:
            got = "takes too long"
        if got != right:
            wrong[" ".join(mode) or "--debug"] = got
    if wrong:
        return seed, tag, "WRONG", (right, wrong)
    path.unlink()
    return seed, tag, "right", ""


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: pairs_in_a_call.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    KEEP.mkdir(parents=True, exist_ok=True)
    with cf.ThreadPoolExecutor(jobs) as pool:
        results = list(pool.map(judge, range(first, first + count)))
    print(dict(collections.Counter(how for _, _, how, _ in results)))
    if os.environ.get("SHOW"):
        table = collections.defaultdict(collections.Counter)
        for _, tag, how, said in results:
            if tag:
                for name in (f"shape {tag[0]}", *(f"by {h}" for h in set(tag[1]))):
                    table[name][how] += 1
        for name, n in sorted(table.items()):
            print(f"  {name}: {dict(n)}")
        said = collections.Counter((tag[0], *said[:2]) for _, tag, how, said in results if how in ("no program", "refused") and not (len(said) > 1 and said[0] in ("E0502", "E0503")))
        for k, n in said.most_common(25):
            print("  ", n, *k)
    bad = [x for x in results if x[2] == "WRONG"]
    for seed, tag, _, said in bad[:12]:
        print(f"{KEEP / f'{seed}.dream'}: {tag} {said}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
