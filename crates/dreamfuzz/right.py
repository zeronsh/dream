import collections
import concurrent.futures
import os
import pathlib
import random
import re
import subprocess
import sys
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
OLD = os.environ.get("OLD", "")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP", ROOT / "target/right"))

HEAD = """use std.c.Foreign
use std.lock.Lock
use std.task.{TaskIo, Tasks}

struct Err1 { why: String }
struct At { word: str }

@derive(Clone)
enum Event {
    Key(u32)
    Text(String)
    Close
}

struct Frame { n: u32 = 0, bytes: Vec<u8> = [], names: Vec<String> = [] }

service Bus {
    fn send(n: u32)
    fn waiting() -> u32
}
service Notes {
    fn note(text: str)
}
service Names {
    fn name(i: u32) -> str
}
service Pool {
    fn fill(mut into: Vec<u8>)
        needs Alloc
}

struct Count { n: u32 = 0 }
impl Bus for Count {
    fn send(mut self, n: u32) { self.n = self.n +% n }
    fn waiting(self) -> u32 { self.n }
}
struct OnLock { all: view Lock<u32> }
impl Bus for OnLock {
    fn send(self, n: u32) { self.all.change |mut x| { x = x +% n } }
    fn waiting(self) -> u32 { self.all.read(|x| x) }
}
struct Into { into: mut Vec<String> }
impl Notes for Into {
    fn note(mut self, text: str)
        needs Alloc
    {
        self.into.push(text.to_string())
    }
}
struct Dropped {}
impl Notes for Dropped {
    fn note(self, text: str) {}
}
struct Table { all: Vec<str> }
impl Names for Table {
    fn name(self, i: u32) -> str { if i as usize < self.all.len { self.all[i as usize] } else { "" } }
}
struct Bytes { with: u8 }
impl Pool for Bytes {
    fn fill(mut self, mut into: Vec<u8>)
        needs Alloc
    {
        into.push(self.with)
        self.with = self.with +% 1
    }
}

fn free_say(e: Event) {}
"""

GAMES = {
    "Game": ("struct Game { seen: Vec<Event> = [], bytes: Vec<u8> = [], title: String = String.new() }", "Game {}"),
    "Watch": ("struct Watch { all: view Lock<u32>, bytes: Vec<u8> = [], seen: Vec<Event> = [], title: str }", "Watch { all: lock, title: title }"),
}

SINKS = {
    "Vec<u8>": "[]", "Vec<u32>": "[]", "String": "String.new()", "Vec<String>": "[]", "Map<u32, u32>": "Map.new()",
    "Frame": "Frame {}", "u32": "0", "Option<String>": "None", "Vec<Event>": "[]", "Vec<str>": "[]", "Event": "Close",
}
WEIGHT = ["Vec<u8>", "Vec<u8>", "Vec<u8>", "Frame", "Frame", "String", "Vec<String>", "Vec<u32>", "Map<u32, u32>", "u32", "Option<String>", "Vec<Event>", "Vec<str>"]


class Var:
    def __init__(self, name, ty, mut=False):
        self.name, self.ty, self.mut = name, ty, mut

    def root(self):
        return self.name.split(".")[0].split("[")[0]

    def clashes(self, o):
        a, b = self.name.split("."), o.name.split(".")
        n = min(len(a), len(b))
        return a[:n] == b[:n]


class Method:
    def __init__(self, name, me, params, ret, needs, provided=None):
        self.name, self.me, self.params, self.ret, self.needs, self.provided = name, me, params, ret, needs, provided


class Fn:
    def __init__(self, name, params, ret, needs, form, fails=False):
        self.name, self.params, self.ret, self.needs, self.form, self.fails = name, params, ret, needs, form, fails


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.k = 0
        self.fns = []
        r = self.r
        pool = [["Clock"], ["Alloc"], ["Alloc", "Clock"], [], ["Bus"], ["Alloc", "Bus"], ["Notes"], ["Alloc", "Notes"], ["Foreign"], ["Alloc", "Foreign"], ["Io"], ["Alloc", "Names"], ["Out"], ["Alloc", "Pool", "Clock"]]
        def needs():
            return list(r.choice(pool))
        self.sink = r.choice(WEIGHT)
        s = self.sink
        self.methods = [
            Method("hear", "mut self", [("e", "", "Event")] if r.random() < .6 else [], "", needs()),
            Method("draw", r.choice(["self", "mut self"]), [("t", "mut ", s)], r.choice(["", "", "u32"]), needs()),
            Method("size", "self", [], "u32", r.choice([[], [], ["Clock"]])),
        ]
        if r.random() < .35:
            self.methods.append(Method("title", "self", [], "str", []))
        if r.random() < .3:
            self.methods.append(Method("bytes", "mut self", [], "mut Vec<u8>", []))
        if r.random() < .3:
            self.methods.append(Method("next", "mut self", [], "Event?", needs()))
        if r.random() < .25:
            self.methods.append(Method("each", r.choice(["self", "mut self"]), [("f", "", "fn(Event)")], "", needs()))
        if r.random() < .25:
            self.methods.append(Method("show", "self", [("f", "", f"fn(mut {s})"), ("t", "mut ", s)], "", needs()))
        self.owned = r.random() < .12

    def fresh(self, stem):
        self.k += 1
        return f"{stem}{self.k}"

    def number(self, env):
        r = self.r
        have = [v for v in env if v.ty == "u32"]
        return r.choice(have).name if have and r.random() < .5 else str(r.randrange(9))

    def event(self, env, needs):
        r = self.r
        have = [v.name for v in env if v.ty == "Event"]
        if have and r.random() < .5:
            return r.choice(have)
        if r.random() < .25 and self.allow(needs, "Alloc"):
            return f'Text("t{{{self.number(env)}}}".to_string())'
        return r.choice([f"Key({self.number(env)})", "Close"])

    def allow(self, needs, *more):
        if self.fixed is not None and any(m not in self.fixed for m in more):
            return False
        needs.update(more)
        return True

    def on_sink(self, v, env, needs):
        r, t, n = self.r, v.ty, v.name
        grow = r.random() < .6 and self.allow(needs, "Alloc")
        num = self.number(env)
        if t == "Vec<u8>":
            return [f"{n}.push({num} as u8)"] if grow else [f"{n}.clear()"]
        if t == "Vec<u32>":
            return [f"{n}.push({num})"] if grow else [f"{n}.clear()"]
        if t == "String":
            return [f'{n}.push_str("n{{{num}}}")'] if grow else [f"{n}.clear()"]
        if t == "Vec<String>":
            return [f'{n}.push("n{{{num}}}".to_string())'] if grow else [f"{n}.clear()"]
        if t == "Vec<str>":
            return [f'{n}.push("word")'] if grow else [f"{n}.clear()"]
        if t == "Vec<Event>":
            return [f"{n}.push({r.choice(['Close', 'Key(' + num + ')'])})"] if grow else [f"{n}.clear()"]
        if t == "Map<u32, u32>":
            return [f"{n}.insert({num}, 1)"] if grow else [f"{n}.clear()"]
        if t == "Frame":
            return [r.choice([f"{n}.bytes.push(1)", f'{n}.names.push("n{{{num}}}".to_string())'])] if grow else [r.choice([f"{n}.n = {n}.n +% {num}", f"{n}.bytes.clear()", f"{n}.names.clear()"])]
        if t == "u32":
            return [f"{n} = {n} +% {num}"]
        if t == "Option<String>":
            return [f'{n} = Some("n{{{num}}}".to_string())'] if grow else [f"{n} = None"]
        return []

    def app_type(self, t):
        return t in ("A", "any App", "Game", "Watch")

    def pick(self, env, want, mode, busy):
        r = self.r
        def fits(v):
            if want == "APP":
                return self.app_type(v.ty)
            if want == "any App":
                return self.app_type(v.ty)
            return v.ty == want
        have = [v for v in env if fits(v) and (v.mut or mode != "mut ") and not any(v.clashes(b) and (m == "mut " or mode == "mut ") for b, m in busy)]
        return r.choice(have) if have else None

    def argument(self, env, p, needs, busy, before, depth):
        r = self.r
        name, mode, want = p
        if want.startswith("fn("):
            have = [v for v in env if v.ty == want and not any(v.clashes(b) for b, _ in busy)]
            if have and r.random() < .5:
                busy.append((have[0], ""))
                return have[0].name
            return self.closure(env, want, needs, busy, depth)
        v = self.pick(env, want, mode, busy)
        if v is not None:
            busy.append((v, mode))
            return mode + v.name
        if want == "u32" and not mode:
            return self.number(env)
        if want == "Event" and not mode:
            return self.event([x for x in env if not any(x.clashes(b) and m for b, m in busy)], needs)
        if want in SINKS:
            n = self.fresh("own")
            before.append(f"var {n}: {want} = {SINKS[want]}")
            v = Var(n, want, True)
            env.append(v)
            busy.append((v, mode))
            return mode + n
        return None

    def closure(self, env, want, needs, busy, depth):
        inner = [v for v in env if not any(v.clashes(b) for b, _ in busy)]
        x = self.fresh("x")
        what = want[3:-1]
        mut = what.startswith("mut ")
        t = what[4:] if mut else what
        used = []
        hold = [Var(v.name, v.ty, v.mut) for v in inner if not v.ty.startswith("fn(")]
        body = self.block(hold + [Var(x, t, mut)], needs, depth + 2, self.r.randrange(1, 3))
        text = " ".join(body)
        for v in inner:
            if re.search(r"\b" + re.escape(v.root()) + r"\b", text):
                busy.append((v, "mut "))
        return f"|{'mut ' if mut else ''}{x}| {{ " + "; ".join(body) + " }"

    def call_method(self, env, needs, depth):
        r = self.r
        apps = [v for v in env if self.app_type(v.ty)]
        if not apps:
            return None
        v = r.choice(apps)
        ms = [m for m in self.methods if (v.mut or m.me == "self") and (self.fixed is None or set(m.needs) <= self.fixed)]
        if not ms:
            return None
        m = r.choice(ms)
        busy, before = [(v, "mut " if m.me != "self" else "")], []
        args = [self.argument(env, p, needs, busy, before, depth) for p in m.params]
        if None in args:
            return None
        if not self.allow(needs, *m.needs):
            return None
        call = f"{v.name}.{m.name}({', '.join(args)})"
        return before + self.with_result(call, m.ret, env, needs, v, depth)

    def with_result(self, call, ret, env, needs, v, depth):
        r = self.r
        if not ret:
            return [call]
        if ret == "u32":
            n = self.fresh("n")
            env.append(Var(n, "u32"))
            return [f"let {n} = {call}"]
        if ret == "str":
            if self.allow(needs, "Notes"):
                return [r.choice([f"Notes.note({call})", f"let {self.fresh('s')} = {call}.len"])]
            return [f"let _ = {call}.len"]
        if ret == "mut Vec<u8>":
            n = self.fresh("b")
            act = f"push({self.number([])} as u8)" if self.allow(needs, "Alloc") else "clear()"
            return r.choice([[f"{call}.{act}"], [f"let {n} = mut {call}", f"{n}.{act}"]])
        if ret == "Event?":
            n = self.fresh("e")
            rest = [x for x in env]
            body = self.block(rest + [Var(n, "Event")], needs, depth + 1, r.randrange(1, 3))
            if r.random() < .5:
                return [f"if {call} is Some({n}) {{ " + "; ".join(body) + " }"]
            return [f"while {call} is Some({n}) {{ " + "; ".join(body) + " }"]
        return [call]

    def call_fn(self, env, needs, depth):
        r = self.r
        fns = [f for f in self.fns if self.fixed is None or f.needs <= self.fixed]
        if not fns:
            return None
        f = r.choice(fns[-3:])
        busy, before = [], []
        at = f.name
        if f.form == "method":
            loops = [v for v in env if v.ty == "Loop<A>" and v.mut]
            if not loops:
                return None
            busy.append((loops[0], "mut "))
            at = f"{loops[0].name}.{f.name}"
        args = []
        for p in f.params:
            a = self.argument(env, p, needs, busy, before, depth)
            if a is None:
                return None
            args.append(a)
        if not self.allow(needs, *f.needs):
            return None
        call = f"{at}({', '.join(args)})"
        if f.fails:
            call = r.choice([f"{call} else {{ return }}", f"{call} catch {{ e => {{ let _ = e.word.len }} }}"])
            return before + [call]
        return before + self.with_result(call, f.ret, env, needs, None, depth)

    def statement(self, env, needs, depth):
        r = self.r
        k = r.random()
        if depth > 5:
            k = .62 + k * .2
        if k < .30:
            return self.call_method(env, needs, depth)
        if k < .62:
            return self.call_fn(env, needs, depth)
        if k < .74:
            have = [v for v in env if v.mut and v.ty in SINKS]
            return self.on_sink(r.choice(have), env, needs) if have else None
        if k < .80:
            service, call = r.choice([("Clock", "let _ = Clock.now()"), ("Bus", f"Bus.send({self.number(env)})"), ("Bus", "let _ = Bus.waiting()"), ("Notes", 'Notes.note("x")'), ("Names", "let _ = Names.name(1).len")])
            return [call] if self.allow(needs, service) else None
        if k < .84:
            have = [v for v in env if v.ty.startswith("fn(")]
            if not have:
                return None
            f = r.choice(have)
            busy, before = [(f, "")], []
            what = f.ty[3:-1]
            mode, want = ("mut ", what[4:]) if what.startswith("mut ") else ("", what)
            a = self.argument(env, ("x", mode, want), needs, busy, before, depth)
            return before + [f"{f.name}({a})"] if a else None
        if depth > 2:
            return None
        if k < .94:
            i = self.fresh("i")
            body = self.block(env + [Var(i, "u32")], needs, depth + 1, r.randrange(1, 4))
            queue = [v for v in env if v.ty == "Vec<Event>"]
            if queue and r.random() < .5:
                q = r.choice(queue)
                rest = [v for v in env if not v.clashes(q) and not q.clashes(v)]
                body = self.block(rest + [Var(i, "Event")], needs, depth + 1, r.randrange(1, 4))
                return [f"for {i} in {q.name} {{ " + "; ".join(body) + " }"]
            if r.random() < .3:
                return [f"var {i} = 0u32", f"while {i} < 3 {{ {i} += 1; " + "; ".join(body) + " }"]
            return [f"for {i} in 0..{r.randrange(1, 4)}u32 {{ " + "; ".join(body) + " }"]
        body = self.block(env, needs, depth + 1, r.randrange(1, 3))
        other = self.block(env, needs, depth + 1, r.randrange(1, 3))
        return [f"if {self.number(env)} < 4 {{ " + "; ".join(body) + " }" + (" else { " + "; ".join(other) + " }" if r.random() < .5 else "")]

    def block(self, env, needs, depth, n):
        env, out = [*env], []
        tries = 0
        while len(out) < n and tries < 30:
            tries += 1
            before, asked = [*env], {*needs}
            s = self.statement(env, needs, depth)
            if s:
                out += s
            else:
                env[:] = before
                needs.intersection_update(asked)
        return out or ["let _ = 0"]

    def function(self):
        r = self.r
        form = r.choice(["free", "free", "free", "method", "method", "provided"])
        name = self.fresh("f")
        params = []
        env = []
        if form != "method" and form != "provided":
            if r.random() < .8:
                t = r.choice(["A", "A", "A", "any App"])
                mut = r.random() < .8
                params.append(("app", "mut " if mut else "", t))
        for i in range(r.randrange(0, 3)):
            params.append((self.fresh("t"), "mut ", r.choice([self.sink, self.sink, r.choice(WEIGHT)])))
        if r.random() < .3:
            params.append((self.fresh("p"), "", r.choice(["u32", "Event", self.sink, "Vec<Event>"])))
        if r.random() < .3:
            params.append((self.fresh("g"), "", r.choice(["fn(Event)", f"fn(mut {self.sink})"])))
        r.shuffle(params)
        env = [Var(n, t, m == "mut ") for n, m, t in params]
        if form == "method":
            env += [Var("self.app", "A", True), Var("self.queue", "Vec<Event>", True), Var("self.frame", "Frame", True), Var("self.sink", self.sink, True)]
            if [f for f in self.fns if f.form == "method"] and r.random() < .7:
                env.append(Var("self", "Loop<A>", True))
        needs = set()
        self.fixed = None
        if form == "provided":
            self.fixed = set(r.choice(self.methods).needs)
            env += [Var("self", "A", True)]
        body = self.block(env, needs, 0, r.randrange(1, 5))
        if form == "provided":
            needs = self.fixed
        self.fixed = None
        ret = ""
        if r.random() < .2:
            ret = "u32"
            body.append(self.number([v for v in env]))
        return Fn(name, params, ret, needs, form), body

    def text(self):
        r = self.r
        bound = "App + Owned" if self.owned else "App"
        free, methods, provided = [], [], []
        for _ in range(r.randrange(2, 6)):
            f, body = self.function()
            uses_a = any(t == "A" for _, _, t in f.params)
            inline = "@inline\n" if r.random() < .15 else ""
            ps = ", ".join(f"{m}{n}: {t}" for n, m, t in f.params)
            needs = " needs " + ", ".join(sorted(f.needs)) if f.needs else ""
            ret = f" -> {f.ret}" if f.ret else ""
            lines = "\n".join("    " + s for s in body)
            if f.form == "free":
                free.append(f"{inline}fn {f.name}{f'<A: {bound}>' if uses_a else ''}({ps}){ret}{needs}\n{{\n{lines}\n}}\n")
                self.fns.append(f)
            elif f.form == "method":
                methods.append(f"{inline}fn {f.name}(mut self{', ' if ps else ''}{ps}){ret}{needs}\n{{\n{lines}\n}}\n")
                self.fns.append(f)
            else:
                provided.append(f"fn {f.name}(mut self{', ' if ps else ''}{ps}){ret}{needs}\n{{\n{lines}\n}}\n")
                self.methods.append(Method(f.name, "mut self", f.params, f.ret, sorted(f.needs), True))
        out = [HEAD, "trait App {"]
        for m in self.methods:
            if not m.provided:
                needs = " needs " + ", ".join(m.needs) if m.needs else ""
                out.append(f"    fn {m.name}({', '.join([m.me] + [f'{mo}{n}: {t}' for n, mo, t in m.params])}){' -> ' + m.ret if m.ret else ''}{needs}")
        out += provided + ["}"]
        out.append(f"struct Loop<A: {bound}> {{ app: A, queue: Vec<Event> = [], frame: Frame = Frame {{}}, sink: {self.sink} = {SINKS[self.sink]} }}")
        if methods:
            out += [f"impl<A: {bound}> Loop<A> {{"] + methods + ["}"]
        out += free
        out.append(self.end())
        return "\n".join(out)

    def end(self):
        r = self.r
        g = r.choice(["Game", "Game", "Watch"]) if not self.owned else "Game"
        out = [GAMES[g][0], f"impl App for {g} {{"]
        self.fixed = None
        for m in self.methods:
            if m.provided:
                continue
            self.fixed = set(m.needs)
            env = [Var(n, t, mo == "mut ") for n, mo, t in m.params]
            if m.me != "self":
                env += [Var("self.seen", "Vec<Event>", True), Var("self.bytes", "Vec<u8>", True)]
            save, self.fns = self.fns, []
            body = self.block(env, set(), 2, r.randrange(1, 3))
            self.fns = save
            if m.ret == "u32":
                body.append("self.seen.len as u32")
            if m.ret == "str":
                body.append("self.title")
            if m.ret == "mut Vec<u8>":
                body = ["self.bytes"]
            if m.ret == "Event?":
                body.append("self.seen.pop()")
            needs = " needs " + ", ".join(m.needs) if m.needs else ""
            out.append(f"fn {m.name}({', '.join([m.me] + [f'{mo}{n}: {t}' for n, mo, t in m.params])}){' -> ' + m.ret if m.ret else ''}{needs}\n{{\n" + "\n".join("    " + s for s in body) + "\n}")
        out.append("}")
        self.fixed = None
        provides = {"Bus": r.choice(["Count {}", "OnLock { all: lock }"]), "Notes": r.choice(["Into { into: mut told }", "Dropped {}"]), "Names": 'Table { all: ["a", "b"] }', "Pool": "Bytes { with: 3 }", "Io": "TaskIo.new()"}
        env = [Var("app", g, True), Var("loop1", "Loop<A>", True), Var("t1", self.sink, True), Var("t2", self.sink, True), Var("more", "Vec<Event>", True)]
        needs = set()
        body = self.block(env, needs, 0, r.randrange(3, 8))
        head = ["let lock = Lock.new(1u32)", 'let title = "title"', "var told: Vec<String> = []"]
        head += [f"var app = {GAMES[g][1]}", f"var loop1 = Loop {{ app: {GAMES[g][1]} }}", f"var t1: {self.sink} = {SINKS[self.sink]}", f"var t2: {self.sink} = {SINKS[self.sink]}", "var more: Vec<Event> = [Close]"]
        have = {"Alloc", "Clock", "Out", "Foreign"} & needs
        body = [f"provide {s} = {provides[s]}" for s in sorted(needs) if s in provides] + body
        out.append(f"fn main()\n    needs Alloc" + "".join(", " + s for s in sorted(have - {"Alloc"})) + "\n{\n" + "\n".join("    " + s for s in head + body) + "\n}")
        return "\n".join(out)


def told(dream, file):
    ran = subprocess.run([dream, "check", "--accept-assume", str(file)], capture_output=True, text=True, timeout=120, env={**os.environ, "NO_COLOR": "1"})
    said = ran.stdout + ran.stderr
    return [m for m in re.findall(r":(\d+):\d+: error (E\d+): (.*)", said)], said


def kind(errors):
    return " ".join(sorted({f"{c} " + re.sub(r"`[^`]*`", "`_`", w) for _, c, w in errors}))[:300]


def judged(seed):
    text = Gen(seed).text()
    file = KEEP / f"{seed}.dream"
    file.write_text(text)
    now, said = told(DREAM, file)
    before = told(OLD, file)[0] if OLD and now else []
    if not now:
        file.unlink()
        return "taken", "", seed
    if any(not c.startswith("E05") for _, c, _ in now):
        return "invalid", kind([e for e in now if not e[1].startswith("E05")]), seed
    if OLD and not before:
        return "NEW", kind(now), seed
    return "refused", kind(now), seed


def main():
    first, count = int(sys.argv[1]), int(sys.argv[2])
    KEEP.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS", 8))) as pool:
        found = list(pool.map(judged, range(first, first + count)))
    print(dict(collections.Counter(f[0] for f in found)))
    groups = collections.defaultdict(list)
    for verdict, why, seed in found:
        if verdict != "taken":
            groups[verdict, why].append(seed)
    for (verdict, why), seeds in sorted(groups.items(), key=lambda g: (g[0][0], -len(g[1]))):
        print(f"{verdict} {len(seeds)} {seeds[:4]} {why}")


if __name__ == "__main__":
    main()
