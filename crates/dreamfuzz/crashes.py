import concurrent.futures
import os
import random
import re
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

DREAM = os.environ.get("DREAM", "target/fastrel/dream")
KEEP = os.environ.get("DREAM_FUZZ_KEEP")
MOST_CALLS = 6
MOST_SHOWN = 8
WIDTHS = ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "usize"]
COPIED = WIDTHS + ["bool", "char", "f64", "f32", "str", "(u8, i64)", "Option<u16>", "Option<bool>", "Kind", "[u16; 3]", "Spot", "Option<Spot>"]
OWNED = ["String", "Vec<i64>", "Vec<String>", "Item", "Option<String>", "Shape", "(String, u8)", "Option<Item>", "Map<i64, str>"]
PRELUDE = """@derive(Clone, Debug)
enum Kind {
    Red
    Green
    Blue
}

@derive(Clone, Debug)
struct Spot {
    x: i16
    y: f64
}

struct Item {
    name: String
    count: u32
    marks: Vec<i64>
}

impl Spot {
    fn shift(mut self, by: i16, mut turn: i64, until: i64) {
        self.x = by
        turn += 1
        if turn == until { panic("in a method") }
        self.y = 0.5
    }
}

enum Shape {
    Nothing
    Named { label: String, size: i32 }
    Pair(u8, i64)
}

"""


class Stop(Exception):
    pass


def number(rng, kind):
    size = 64 if kind == "usize" else int(kind[1:])
    low, high = (-(1 << size - 1), (1 << size - 1) - 1) if kind[0] == "i" else (0, (1 << size) - 1)
    return max(low, min(high, rng.choice([0, 1, low, high, high // 3, rng.randrange(low, high + 1), rng.randrange(100)])))


def text(rng):
    return "".join(rng.choice("abcxyz é") for _ in range(rng.randrange(0, 9)))


def made(rng, kind):
    if kind in WIDTHS:
        n = str(number(rng, kind))
        return n, n
    if kind == "bool":
        b = rng.choice(["true", "false"])
        return b, b
    if kind == "char":
        c = rng.choice("aZ0é€")
        return f"'{c}'", f"'{c}'"
    if kind in ("f64", "f32"):
        n = f"{rng.randrange(-500, 500)}.{rng.choice(['0', '5', '25'])}"
        return n, n
    if kind == "str":
        t = text(rng)
        return f'"{t}"', f'"{t}"'
    if kind == "String":
        t = text(rng)
        return f'"{t}".to_string()', f'"{t}"'
    if kind == "Kind":
        k = rng.choice(["Red", "Green", "Blue"])
        return f"Kind.{k}", k
    if kind.startswith("Option<"):
        if rng.random() < 0.3:
            return "None", "None"
        a, b = made(rng, kind[7:-1])
        return f"Some({a})", f"Some({b})"
    if kind.startswith("("):
        parts = [made(rng, k) for k in kind[1:-1].split(", ")]
        return tuple("(" + ", ".join(p[i] for p in parts) + ")" for i in (0, 1))
    if kind == "[u16; 3]":
        a = str([number(rng, "u16") for _ in range(3)])
        return a, a
    if kind.startswith("Vec<"):
        parts = [made(rng, kind[4:-1]) for _ in range(rng.randrange(4))]
        return tuple("[" + ", ".join(p[i] for p in parts) + "]" for i in (0, 1))
    if kind == "Spot":
        parts = made(rng, "i16"), made(rng, "f64")
        return tuple(f"Spot {{ x: {parts[0][i]}, y: {parts[1][i]} }}" for i in (0, 1))
    if kind == "Item":
        parts = made(rng, "String"), made(rng, "u32"), made(rng, "Vec<i64>")
        return tuple(f"Item {{ name: {parts[0][i]}, count: {parts[1][i]}, marks: {parts[2][i]} }}" for i in (0, 1))
    if kind == "Shape":
        k = rng.randrange(3)
        if k == 0:
            return "Shape.Nothing", "Nothing"
        parts = (made(rng, "String"), made(rng, "i32")) if k == 1 else (made(rng, "u8"), made(rng, "i64"))
        if k == 1:
            return tuple(f"{p}Named {{ label: {parts[0][i]}, size: {parts[1][i]} }}" for i, p in enumerate(("Shape.", "")))
        return tuple(f"{p}Pair({parts[0][i]}, {parts[1][i]})" for i, p in enumerate(("Shape.", "")))
    if kind == "Map<i64, str>":
        return "Map.new()", "{}"
    raise ValueError(kind)


class Name:
    def __init__(self, name, kind, is_var, is_argument=False, mode="read"):
        self.name, self.kind, self.is_var, self.is_argument, self.mode = name, kind, is_var, is_argument, mode


class Grower:
    def __init__(self, seed):
        self.rng = random.Random(seed)
        self.functions = []
        self.count = 0

    def fresh(self, scope):
        names = [n for s in scope for n in s]
        if names and self.rng.random() < 0.2:
            old = self.rng.choice(names)
            if old.name not in ("turn", "until"):
                return old.name
        self.count += 1
        return f"v{self.count}"

    def seen(self, scope, wanted):
        found = {}
        for s in scope:
            for n in s:
                found[n.name] = n
        return [n for n in found.values() if wanted(n)]

    def block(self, scope, depth, budget, state):
        rng, out = self.rng, []
        scope.append([])
        for _ in range(rng.randrange(1, budget)):
            out += self.statement(scope, depth, state)
        scope.pop()
        return out

    def statement(self, scope, depth, state):
        rng = self.rng
        choice = rng.random()
        inner = depth < 3
        if choice < 0.3:
            kind = rng.choice(COPIED + OWNED)
            n = Name(self.fresh(scope), kind, rng.random() < 0.6)
            code, shown = made(rng, kind)
            scope[-1].append(n)
            state[n] = "full"
            return [("let", n, code, shown)]
        if choice < 0.36:
            kind = rng.choice(COPIED + OWNED)
            n = Name(self.fresh(scope), kind, True)
            scope[-1].append(n)
            state[n] = "empty"
            return [("late", n)]
        if choice < 0.5:
            names = self.seen(scope, lambda n: n.is_var and state[n] != "lent")
            if names:
                n = rng.choice(names)
                code, shown = made(rng, n.kind)
                state[n] = "full"
                return [("set", n, code, shown)]
        if choice < 0.56:
            names = self.seen(scope, lambda n: n.is_var and state[n] == "full" and n.kind in ("Vec<i64>", "Item", "Spot", "String", "i32"))
            if names:
                n = rng.choice(names)
                return [("change", n, str(number(rng, {"Vec<i64>": "i64", "Item": "u32", "Spot": "i16", "String": "u8", "i32": "i32"}[n.kind])), rng.random() < 0.4)]
        if choice < 0.58:
            names = self.seen(scope, lambda n: n.is_var and state[n] == "full" and n.kind == "Spot")
            if names:
                return [("shift", rng.choice(names), str(number(rng, "i16")))]
        if choice < 0.63:
            names = self.seen(scope, lambda n: n.kind in OWNED and state[n] == "full" and n.mode != "lent" and (not n.is_argument or n.mode == "move") and (n not in state.get("outer", ())))
            if names:
                n = rng.choice(names)
                state[n] = "moved"
                return [("eat", n)]
        if choice < 0.67 and inner:
            before = dict(state)
            body = self.block(scope, depth + 1, 5, state)
            after = dict(state)
            for n, s in before.items():
                state[n] = s if after.get(n) == s else "unsure"
            return [("if", rng.random() < 0.6, body)]
        if choice < 0.72 and inner:
            return [("block", self.block(scope, depth + 1, 5, state))]
        if choice < 0.8 and inner:
            self.count += 1
            i = Name(f"i{self.count}", "i64", False)
            scope.append([i])
            state[i] = "full"
            kept = {k: v for k, v in state.items()}
            state["outer"] = [n for s in scope for n in s]
            body = self.block(scope, depth + 1, 5, state)
            for n, s in kept.items():
                if n != "outer" and state[n] != s:
                    state[n] = "unsure"
            state["outer"] = kept.get("outer", ())
            scope.pop()
            return [("for", i, rng.randrange(0, 4), body)]
        if choice < 0.86 and inner:
            names = self.seen(scope, lambda n: n.kind.startswith("Option<") and state[n] == "full" and n.kind[7:-1] in COPIED)
            if names:
                o = rng.choice(names)
                n = Name(self.fresh(scope), o.kind[7:-1], False)
                if n.name == o.name:
                    return []
                scope.append([n])
                state[n] = "full"
                held = state[o]
                state[o] = "lent"
                before = dict(state)
                body = self.block(scope, depth + 1, 4, state)
                for m, s in before.items():
                    if m != "outer" and state[m] != s:
                        state[m] = "unsure"
                state[o] = held
                scope.pop()
                return [("is", o, n, body)]
        if self.functions:
            f = rng.choice(self.functions)
            given, taken = [], []
            for p in f["params"]:
                if p.mode == "read":
                    names = self.seen(scope, lambda n: n.kind == p.kind and state[n] == "full" and n not in taken)
                elif p.mode == "mut":
                    names = self.seen(scope, lambda n: n.kind == p.kind and state[n] == "full" and n.is_var and n not in taken)
                else:
                    names = self.seen(scope, lambda n: n.kind == p.kind and state[n] == "full" and n.kind in OWNED and n.mode != "lent" and (not n.is_argument or n.mode == "move") and n not in taken and n not in state.get("outer", ()))
                n = rng.choice(names) if names else None
                if n:
                    taken.append(n)
                given.append(n)
            before = []
            for k, (p, n) in enumerate(zip(f["params"], given)):
                if n is None:
                    self.count += 1
                    n = Name(f"a{self.count}", p.kind, True)
                    code, shown = made(rng, p.kind)
                    scope[-1].append(n)
                    state[n] = "full"
                    before.append(("let", n, code, shown))
                    given[k] = n
                if p.mode == "move":
                    state[n] = "moved"
            how = rng.choice(["plain", "plain", "result", "callback"]) if all(p.mode == "read" for p in f["params"]) else rng.choice(["plain", "result"])
            r = None
            if how == "result":
                r = Name(self.fresh(scope), "i64", rng.random() < 0.5)
                scope[-1].append(r)
                state[r] = "full"
            return before + [("call", f, given, how, r)]
        return []

    def grow(self):
        rng = self.rng
        for i in range(rng.randrange(2, MOST_CALLS)):
            params = []
            for _ in range(rng.randrange(0, 4)):
                mode = rng.choice(["read", "read", "mut", "move"])
                kind = rng.choice(OWNED if mode == "move" else COPIED + OWNED)
                self.count += 1
                params.append(Name(f"p{self.count}", kind, mode == "mut", True, mode))
            state = {p: "full" for p in params}
            body = self.block([params], 0, 12, state)
            self.functions.append({"name": f"f{i}", "params": params, "body": body, "hint": rng.choice(["", "", "@inline\n", "@noinline\n"])})
        main = {"name": "main", "params": [], "body": self.block([[]], 0, 16, {}), "hint": ""}
        self.functions.append(main)
        blocks = []

        def walk(body):
            blocks.append(body)
            for s in body:
                for part in s:
                    if isinstance(part, list) and part and isinstance(part[0], tuple) and isinstance(part[0][0], str):
                        walk(part)

        for f in self.functions:
            walk(f["body"])
        spot = rng.choice([b for b in blocks for _ in range(1 + len(b))])
        spot.insert(rng.randrange(len(spot) + 1), ("stop", rng.choice(["panic", "index", "divide", "add"])))
        self.wanted = rng.choice([1, 1, 1, 2, 3, 5])
        return main


class Printer:
    def __init__(self):
        self.lines = []
        self.at = {}

    def body(self, body, depth):
        pad = "    " * depth
        for k, s in enumerate(body):
            self.at[id(body), k] = len(self.lines) + 1
            match s:
                case ("let", n, code, _):
                    self.lines.append(f"{pad}{'var' if n.is_var else 'let'} {n.name}: {n.kind} = {code}")
                case ("late", n):
                    self.lines.append(f"{pad}var {n.name}: {n.kind}")
                case ("set", n, code, _):
                    self.lines.append(f"{pad}{n.name} = {code}")
                case ("change", n, by, within):
                    act = {"Vec<i64>": f"{n.name}.push({by})", "Item": f"{n.name}.count = {by}", "Spot": f"{n.name}.x = {by}", "String": f'{n.name}.push_str("{by}")', "i32": f"{n.name} = {by}"}[n.kind]
                    self.lines.append(f"{pad}apply(|| {{ {act}; 0 }})" if within else pad + act)
                case ("shift", n, by):
                    self.lines.append(f"{pad}{n.name}.shift({by}, mut turn, until)")
                case ("eat", n):
                    self.lines.append(f"{pad}eat(move {n.name})")
                case ("if", truth, inner):
                    self.lines.append(f"{pad}if yes(until) == {'true' if truth else 'false'} {{")
                    self.body(inner, depth + 1)
                    self.lines.append(pad + "}")
                case ("block", inner):
                    self.lines.append(pad + "if true {")
                    self.body(inner, depth + 1)
                    self.lines.append(pad + "}")
                case ("for", i, n, inner):
                    self.lines.append(f"{pad}for {i.name} in 0..{n}i64 {{")
                    self.body(inner, depth + 1)
                    self.lines.append(pad + "}")
                case ("is", o, n, inner):
                    self.lines.append(f"{pad}if {o.name} is Some({n.name}) {{")
                    self.body(inner, depth + 1)
                    self.lines.append(pad + "}")
                case ("call", f, given, how, r):
                    words = {"read": "", "mut": "mut ", "move": "move "}
                    given = ["mut turn", "until"] + [words[p.mode] + n.name for p, n in zip(f["params"], given)]
                    call = f"{f['name']}({', '.join(given)})"
                    if how == "callback":
                        call = f"apply(|| {call})"
                    self.lines.append(f"{pad}{('var' if r.is_var else 'let') + ' ' + r.name + ' = ' if r else ''}{call}")
                case ("stop", how):
                    self.lines.append(f"{pad}turn += 1")
                    act = {"panic": 'panic("here")', "index": "pick([1, 2], turn)", "divide": "part(turn - until)", "add": "more(255u8)"}[how]
                    self.at[id(body), k] += 1
                    self.lines.append(f"{pad}if turn == until {{ {act} }}")

    def program(self, functions):
        self.lines = PRELUDE.split("\n")[:-1]
        self.lines += ["fn eat<T>(move x: T) {}", "@noinline", "fn yes(x: i64) -> bool { x > 0 }", "fn apply(f: fn() -> i64) -> i64 { f() }"]
        self.lines += ["fn pick(xs: [i64], at: i64) { if xs[at as usize + 1] == 7 { panic(\"no\") } }", "fn part(by: i64) { if 7 / by == 7 { panic(\"no\") } }", "fn more(x: u8) { if x + 1 == 7 { panic(\"no\") } }", ""]
        for f in functions:
            if f["hint"]:
                self.lines.append(f["hint"].strip())
            if f["name"] == "main":
                self.lines += ["fn main(args: [str]) needs Out, Alloc {", "    var turn = 0", "    let until = @UNTIL@"]
            else:
                words = {"read": "", "mut": "mut ", "move": "move "}
                params = ["mut turn: i64", "until: i64"] + [f"{words[p.mode]}{p.name}: {p.kind}" for p in f["params"]]
                self.lines.append(f"fn {f['name']}({', '.join(params)}) -> i64 needs Alloc {{")
            self.body(f["body"], 1)
            self.lines += ['    Out.println("end {turn}")' if f["name"] == "main" else f"    {len(f['body'])}", "}", ""]
        return "\n".join(self.lines) + "\n"


class Cell:
    def __init__(self, name, shown):
        self.name, self.shown = name, shown


class Runner:
    def __init__(self, at, wanted):
        self.at, self.wanted, self.turn, self.until, self.stack = at, wanted, 0, None, []
        self.steps = 0

    def look(self, frame, n):
        return next(c for s in reversed(frame["scopes"]) for c in reversed(s) if c.name is n)

    def body(self, frame, body):
        frame["scopes"].append([])
        for k, s in enumerate(body):
            self.steps += 1
            if self.steps > 20000:
                raise OverflowError
            frame["line"] = self.at[id(body), k]
            self.step(frame, s)
        frame["scopes"].pop()

    def step(self, frame, s):
        here = frame["scopes"][-1]
        match s:
            case ("let", n, _, shown):
                here.append(Cell(n, shown))
            case ("late", n):
                here.append(Cell(n, "<no value>"))
            case ("set", n, _, shown):
                self.look(frame, n).shown = shown
            case ("change", n, by, _):
                c = self.look(frame, n)
                old = c.shown
                if n.kind == "Vec<i64>":
                    c.shown = f"[{by}]" if old == "[]" else f"{old[:-1]}, {by}]"
                    assert c.shown.count(",") < MOST_SHOWN
                elif n.kind == "String":
                    c.shown = f'{old[:-1]}{by}"'
                elif n.kind == "i32":
                    c.shown = by
                else:
                    c.shown = re.sub(r"(count|x): -?\d+", lambda m: f"{m[1]}: {by}", old, count=1)
            case ("shift", n, by):
                c = self.look(frame, n)
                c.shown = re.sub(r"x: -?\d+", f"x: {by}", c.shown)
                self.turn += 1
                if self.turn == self.wanted:
                    line = PRELUDE[:PRELUDE.index("in a method")].count("\n") + 1
                    self.stack.append({"name": "Spot.shift", "scopes": [], "arguments": [], "given": f"self = {c.shown}, by = {by}", "line": line})
                    self.stops()
                c.shown = re.sub(r"y: [-.\d]+", "y: 0.5", c.shown)
            case ("eat", n):
                self.look(frame, n).shown = "<moved>"
            case ("if", truth, inner):
                if truth:
                    self.body(frame, inner)
            case ("block", inner):
                self.body(frame, inner)
            case ("for", i, n, inner):
                for v in range(n):
                    frame["scopes"].append([Cell(i, str(v))])
                    self.body(frame, inner)
                    frame["scopes"].pop()
            case ("is", o, n, inner):
                shown = self.look(frame, o).shown
                if shown != "None":
                    frame["scopes"].append([Cell(n, shown[5:-1])])
                    self.body(frame, inner)
                    frame["scopes"].pop()
            case ("call", f, given, how, r):
                arguments = []
                for p, n in zip(f["params"], given):
                    c = self.look(frame, n)
                    if p.mode == "mut":
                        arguments.append(Linked(p, c))
                    else:
                        arguments.append(Cell(p, c.shown))
                        if p.mode == "move":
                            c.shown = "<moved>"
                self.call(f, arguments)
                if r:
                    here.append(Cell(r, str(len(f["body"]))))
            case ("stop", _):
                self.turn += 1
                if self.turn == self.wanted:
                    self.stops()

    def stops(self):
        self.until = self.turn
        self.found = [{"name": f["name"], "line": f["line"], "given": f.get("given"), "arguments": [(c.name.name, c.shown) for c in f["arguments"]], "locals": self.locals(f)} for f in reversed(self.stack)]
        raise Stop

    def locals(self, f):
        cells = [c for s in f["scopes"][1:] for c in s]
        return [(c.name.name, c.shown) for k, c in enumerate(cells) if not any(d.name.name == c.name.name for d in cells[k + 1:])]

    def call(self, f, arguments):
        frame = {"name": f["name"], "scopes": [arguments], "arguments": arguments, "line": 0}
        self.stack.append(frame)
        self.body(frame, f["body"])
        self.stack.pop()


class Linked:
    def __init__(self, name, of):
        self.name, self.of = name, of

    @property
    def shown(self):
        return self.of.shown

    @shown.setter
    def shown(self, value):
        self.of.shown = value


def told(report):
    levels, lines = [], report.split("\n")
    for i, l in enumerate(lines):
        m = re.match(r"in (a callback in )?([\w.]+)\((.*)\) at main\.dream:(\d+):\d+$", l)
        if m:
            rest = []
            for more in lines[i + 2:]:
                if not more.startswith("  "):
                    break
                rest.append(more[2:])
            levels.append((bool(m[1]), m[2], m[3], int(m[4]), "\n".join(rest)))
    return levels


def program(seed):
    g = Grower(seed)
    main = g.grow()
    p = Printer()
    text = p.program(g.functions)
    r = Runner(p.at, g.wanted)
    try:
        r.call(main, [])
    except Stop:
        pass
    except (AssertionError, OverflowError):
        return None
    return text.replace("@UNTIL@", str(r.until or 1000)), r


def judge(seed):
    grown = program(seed)
    if grown is None:
        return seed, "skipped", ""
    text, r = grown
    with tempfile.TemporaryDirectory() as folder:
        with open(os.path.join(folder, "main.dream"), "w") as f:
            f.write(text)
        try:
            o = subprocess.run([os.path.abspath(DREAM), "run", "main.dream"], cwd=folder, capture_output=True, text=True, timeout=30)
        except subprocess.TimeoutExpired:
            return seed, "FAILED", "took too long"
    if "error E" in o.stderr:
        return seed, "refused", o.stderr
    if r.until is None:
        return seed, "agreed" if o.returncode == 0 else "FAILED", o.stderr + o.stdout
    levels = [l for l in told(o.stderr) if not l[0] and l[1] not in ("pick", "part", "more", "apply")]
    wanted = r.found
    problems = []
    if len(levels) != len(wanted):
        problems.append(f"{len(levels)} calls are told, {len(wanted)} are open")
    for l, w in zip(levels, wanted):
        _, name, arguments, line, rest = l
        hidden = [("turn", str(r.turn)), ("until", str(r.until))]
        if w["name"] == "main":
            shown = ", ".join(f"{n} = {v}" for n, v in hidden + w["locals"])
            if not re.fullmatch(r'args = \["\.dream/run/\w+"\]', arguments):
                problems.append(f"main({arguments})")
        else:
            shown_arguments = f"{w['given']}, turn = {r.turn}, until = {r.until}" if w["given"] else ", ".join(f"{n} = {v}" for n, v in hidden + w["arguments"])
            if arguments != shown_arguments:
                problems.append(f"{name}: told ({arguments}), wanted ({shown_arguments})")
            shown = ", ".join(f"{n} = {v}" for n, v in w["locals"])
        if (name, line) != (w["name"], w["line"]) or rest != shown:
            problems.append(f"told   {name}:{line}: {rest}\nwanted {w['name']}:{w['line']}: {shown}")
    if not re.search("^panic: ", o.stderr, re.M):
        problems.append("there is no panic")
    return seed, "FAILED" if problems else "agreed", "\n".join(problems) + "\n" + o.stderr[o.stderr.find("panic: "):] if problems else ""


def main():
    if sys.argv[1] == "show":
        text, r = program(int(sys.argv[2]))
        print(text)
        return
    first, count = int(sys.argv[1]), int(sys.argv[2])
    jobs = int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    counts = {}
    with concurrent.futures.ProcessPoolExecutor(jobs) as pool:
        for seed, what, why in pool.map(judge, range(first, first + count)):
            counts[what] = counts.get(what, 0) + 1
            if what == "FAILED" or what == "refused" and os.environ.get("DREAM_FUZZ_REFUSED"):
                print(f"seed {seed}: {what}\n{why}", flush=True)
                if KEEP:
                    os.makedirs(KEEP, exist_ok=True)
                    with open(os.path.join(KEEP, f"{seed}.dream"), "w") as f:
                        f.write(program(seed)[0])
    print(", ".join(f"{n} {what}" for what, n in sorted(counts.items())))
    sys.exit(1 if "FAILED" in counts else 0)


if __name__ == "__main__":
    main()
