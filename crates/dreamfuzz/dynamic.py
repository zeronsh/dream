import os
import random
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
os.environ.setdefault("DREAM_VERIFY", "1")

DREAM = os.environ.get("DREAM", "target/debug/dream")
KEEP = os.environ.get("DREAM_FUZZ_KEEP", "target/tmp/dynamic")
FUNCTIONS = 24
LATE = os.environ.get("DREAM_FUZZ_LATE", "1") == "1"
ASKS = "was computed as"
INTS = {"i8": (8, 1), "i16": (16, 1), "i32": (32, 1), "i64": (64, 1), "isize": (64, 1), "u8": (8, 0), "u16": (16, 0), "u32": (32, 0), "u64": (64, 0), "usize": (64, 0)}
FLOATS = ["f32", "f64"]
WORDS = ["", "a", "abc", "a,b,,c", " x y ", "héé", "HeLLo", "42", "-7", "ß=Straße", "a\\tb", "zz=zz"]


class Writer:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.vars = []
        self.count = 0
        self.lines = []
        self.depth = 1
        self.loops = 0

    def say(self, text):
        self.lines.append("    " * self.depth + text)

    def fresh(self):
        self.count += 1
        return f"v{self.count}"

    def type(self):
        r = self.r
        kind = r.random()
        if kind < 0.5:
            return r.choice(list(INTS))
        if kind < 0.65:
            return r.choice(FLOATS)
        if kind < 0.72:
            return "bool"
        if kind < 0.76:
            return "char"
        if kind < 0.85:
            return "String"
        return f"Vec<{r.choice(list(INTS) + FLOATS)}>"

    def known(self, t, changed=False):
        return [n for n, k, fixed in self.vars if k == t and not (changed and fixed)]

    def integer(self, t):
        bits, signed = INTS[t]
        low, high = (-(1 << bits - 1), (1 << bits - 1) - 1) if signed else (0, (1 << bits) - 1)
        near = [low, low + 1, high, high - 1, 0, 1, 2, 3, 7, 10]
        v = self.r.choice(near) if self.r.random() < 0.5 else self.r.randint(0, min(high, 200))
        if v == low and signed:
            return f"{t}.MIN"
        return f"{v}{t}" if v >= 0 else f"(-{-v}{t})"

    def expr(self, t, deep=0):
        r = self.r
        names = self.known(t)
        if names and (deep > 3 or r.random() < 0.35):
            return r.choice(names)
        e = lambda k: self.expr(k, deep + 1)
        if t in INTS:
            if deep > 3:
                return self.integer(t)
            bits, signed = INTS[t]
            other = r.choice(list(INTS))
            picks = [
                lambda: self.integer(t),
                lambda: f"({e(t)} {r.choice(['+%', '-%', '*%', '&', '|', '^', '+|', '-|'])} {e(t)})",
                lambda: f"({e(t)} {r.choice(['+', '-', '*'])} {r.randint(0, 3)})",
                lambda: f"({e(t)} {r.choice(['/', '%'])} {r.randint(1, 9)})",
                lambda: f"({e(t)} {r.choice(['<<%', '>>%'])} {e('u32')})",
                lambda: f"({e(t)} >> {r.randint(0, bits - 1)})",
                lambda: f"(~{e(t)})",
                lambda: f"({e(other)} as {t})",
                lambda: f"({e(r.choice(FLOATS))} as {t})",
                lambda: f"({e('bool')} as {t})",
                lambda: f"({e(t)}).min({e(t)})",
                lambda: f"max({e(t)}, {e(t)})",
                lambda: f"({e(t)}).rotate_left({r.randint(0, bits - 1)})",
                lambda: f"({e(t)}).overflowing_add({e(t)}).0",
                lambda: f"({e(t)}).checked_mul({e(t)}).or({e(t)})",
                lambda: f"(if {e('bool')} \x7b {e(t)} \x7d else \x7b {e(t)} \x7d)",
                lambda: f"{e(f'Vec<{t}>')}.at({r.randint(0, 3)}).or({e(t)})",
                lambda: f"{e(f'Vec<{t}>')}.iter().fold({e(t)}, |a, b| a *% 3 +% b)",
            ]
            if t == "u32":
                picks += [lambda: f"({e(other)}).{r.choice(['count_ones', 'leading_zeros', 'trailing_zeros'])}()"] * 2
                picks += [lambda: f"({e('f32')}).to_bits()"]
            if t == "u64":
                picks += [lambda: f"({e('f64')}).to_bits()"]
            if t == "usize":
                picks += [lambda: f"{e('String')}.len", lambda: f"{e('String')}.char_count()", lambda: f"{e('String')}.count(\"a\")"]
            return r.choice(picks)()
        if t in FLOATS:
            if deep > 3:
                return r.choice([f"0.1{t}", f"1.5{t}", f"16777217.0{t}", f"1e-7{t}"])
            return r.choice([
                lambda: f"{r.choice(['0.1', '2.5', '1e10', '1e-5', '0.0', '123456.789', '1e30'])}{t}",
                lambda: f"({e(t)} {r.choice('+-*/')} {e(t)})",
                lambda: f"({e(t)} * {r.choice(['0.1', '3.0', '1e5'])})",
                lambda: f"(-{e(t)})",
                lambda: f"({e(r.choice(FLOATS + list(INTS)))} as {t})",
                lambda: f"({e(t)}).{r.choice(['abs', 'floor', 'ceil', 'trunc', 'fract'])}()",
                lambda: f"({e(t)}).abs().sqrt()",
                lambda: f"({e(t)}).{r.choice(['min', 'max'])}({e(t)})",
                lambda: f"{e(f'Vec<{t}>')}.iter().sum()",
                lambda: f"(if {e('bool')} \x7b {e(t)} \x7d else \x7b {e(t)} \x7d)",
            ])()
        if t == "bool":
            if deep > 3:
                return r.choice(["true", "false"])
            k = r.choice(list(INTS) + FLOATS + ["String", "char"])
            return r.choice([
                lambda: f"({e(k)} {r.choice(['<', '<=', '>', '>=', '==', '!='])} {e(k)})",
                lambda: f"({e('bool')} {r.choice(['&&', '||', 'implies'])} {e('bool')})",
                lambda: f"(!{e('bool')})",
                lambda: f"{e('String')}.{r.choice(['contains', 'starts_with', 'ends_with'])}({e('String')})",
                lambda: f"({e(r.choice(FLOATS))}).is_nan()",
            ])()
        if t == "char":
            return r.choice([lambda: r.choice(["'a'", "'Z'", "'é'", "'\\n'", "'7'"]), lambda: f"{e('String')}.first_char().or('q')", lambda: f"({e('u8')} as char)"])()
        if t == "String":
            if deep > 2:
                return f'"{r.choice(WORDS)}".to_string()'
            k = r.choice(list(INTS) + FLOATS)
            whole = r.choice(list(INTS))
            return r.choice([
                lambda: f'"{r.choice(WORDS)}".to_string()',
                lambda: f'"\x7b{e(k)}\x7d|".to_string()',
                lambda: f'"\x7b{e(k)}:{r.choice(["?", ">12", "<9", "+", "^15"])}\x7d".to_string()',
                lambda: f'"\x7b{e(r.choice(FLOATS))}:.{r.randint(0, 6)}\x7d".to_string()',
                lambda: f'"\x7b{e(whole)}:{r.choice(["x", "08b", "#o", "#012x", "X", "05"])}\x7d".to_string()',
                lambda: f"{e('String')}.{r.choice(['to_upper', 'to_lower'])}()",
                lambda: f'''{e('String')}.replace({r.choice(['"a"', '","', '""'])}, "--")''',
                lambda: f"{e('String')}.repeat({r.randint(0, 2)})",
                lambda: f"{e('String')}.trim().to_string()",
                lambda: f"{e('String')}.split(\",\").collect().join(\"+\")",
                lambda: f"{e(f'Vec<{k}>')}.iter().join(\";\")",
            ])()
        item = t[4:-1]
        if deep > 2:
            return f"[{self.expr(item, 4)}, {self.expr(item, 4)}].to_vec()"
        return r.choice([
            lambda: f"[{', '.join(self.expr(item, 3) for _ in range(r.randint(1, 4)))}].to_vec()",
            lambda: f"{e(t)}.iter().map(|x| x {'*% 3' if item in INTS else '* 3.0'}).collect()",
            lambda: f"{e(t)}.iter().filter(|x| x {r.choice(['<', '>', '!='])} {self.expr(item, 4)}).collect()",
            lambda: f"{e(t)}.iter().skip({r.randint(0, 2)}).collect()",
        ])()

    def statement(self):
        r = self.r
        kind = r.random()
        if kind < 0.45 or not self.vars:
            t = self.type()
            value = self.expr(t)
            name = self.fresh()
            self.say(f"var {name}: {t} = {value}")
            self.vars.append((name, t, False))
            return
        name, t, fixed = r.choice(self.vars)
        if fixed:
            return
        if kind < 0.6:
            if t in INTS:
                self.say(f"{name} {r.choice(['+%=', '-%=', '*%=', '^=', '|=', '&='])} {self.expr(t, 1)}")
            elif t in FLOATS:
                self.say(f"{name} {r.choice(['+=', '*=', '-='])} {self.expr(t, 1)}")
            elif t == "String":
                self.say(r.choice([f"{name}.push({self.expr('char', 2)})", f"{name}.push_str({self.expr('String', 2)})", f"{name}.insert_str(0, \"é\")"]))
            elif t.startswith("Vec"):
                item = t[4:-1]
                self.say(r.choice([
                    f"{name}.push({self.expr(item, 2)})", f"{name}.sort()", f"{name}.reverse()", f"{name}.truncate(2)", f"{name}.dedup()",
                    f"for mut x in {name} \x7b x {'+%=' if item in INTS else '+='} {self.expr(item, 3)} \x7d",
                    f"if {name}.len > 1 \x7b {name}[1] = {self.expr(item, 3)} \x7d",
                    f"if {name}.len > 1 \x7b {name}.rotate_right(1) \x7d",
                    f"{name}.retain(|x| x > {self.expr(item, 4)})",
                ]))
            else:
                self.say(f"{name} = {self.expr(t, 1)}")
            return
        if self.depth > 3:
            return
        if kind < 0.75:
            self.block(f"if {self.expr('bool', 1)}")
        elif self.loops < 2:
            index = self.fresh()
            self.loops += 1
            self.block(f"for {index} in 0..{r.randint(1, 6)}", (index, "i64", True))
            self.loops -= 1

    def bare(self, t, names):
        r = self.r
        if t in FLOATS:
            return r.choice(names) if r.random() < 0.5 else r.choice(["0.1", "2.5", "1e-5", "3.0"])
        if r.random() < 0.6:
            return r.choice(names)
        return str(r.choice([0, 1, 2, 3, 5, 7, 60, 100, 127]))

    def told_late(self):
        r = self.r
        t = r.choice(list(INTS) + FLOATS)
        name, other = self.fresh(), self.fresh()
        listed = r.random() < 0.3
        self.say(f"var {name} = {'[' if listed else ''}{self.bare(t, ['1' if t in INTS else '1.5'])}{', 2' if listed and t in INTS else ''}{']' if listed else ''}")
        self.say(f"var {other} = {self.bare(t, ['3' if t in INTS else '0.3'])}")
        place = f"{name}[0]" if listed else name
        names = [place, other]
        for _ in range(r.randint(1, 5)):
            to = r.choice(names)
            a, b = self.bare(t, names), self.bare(t, names)
            ops = ["+%", "-%", "*%", "&", "|", "^", "+", "-", "*", "+|", "-|"] if t in INTS else ["+", "-", "*", "/"]
            value = f"({a} {r.choice(ops)} {b})"
            if t in INTS and r.random() < 0.5:
                value = r.choice([f"{value} >> {r.randint(0, 7)}", f"{value} / {r.randint(1, 9)}", f"{value} % {r.randint(1, 9)}", f"~{value}", f"{value} <<% {r.randint(0, 7)}"])
            shape = r.random()
            if shape < 0.7:
                self.say(f"{to} = {value}")
            elif shape < 0.85:
                self.say(f"if {place} > {self.bare(t, names)} \x7b {to} = {value} \x7d")
            else:
                self.say(f"for _ in 0..{r.randint(1, 5)} \x7b {to} = {value} \x7d")
        for one in names:
            last = self.fresh()
            self.say(r.choice([
                f"let {last}: {t} = {one}",
                f"let {last} = told_{t}({one})",
                f"let {last}: {t} = if {place} > {other} \x7b {one} \x7d else \x7b {other} \x7d",
                f"var {last}: Vec<{t}> = []; {last}.push({one})",
                f"let {last}: {t} = {one} + {'1' if t in INTS else '0.1'}",
                f"let {last}: [{t}; 2] = [{one}, {other}]",
                f"let {last} = {one} == {'(1 as ' + t + ')'}",
                f"let {last}: Option<{t}> = Some({one})",
            ]))
            self.vars.append((last, "told", True))
            self.vars.append((one, "told", True))

    def block(self, head, extra=None):
        self.say(head + " {")
        self.depth += 1
        kept = len(self.vars)
        if extra:
            self.vars.append(extra)
        for _ in range(self.r.randint(1, 3)):
            self.statement()
        self.say("let _ = 0")
        del self.vars[kept:]
        self.depth -= 1
        self.say("}")

    def function(self, name):
        for _ in range(self.r.randint(3, 9)):
            self.statement()
        if LATE:
            self.told_late()
        out = "\n".join(self.lines)
        shown = " ".join("\x7b" + n + ":?\x7d" for n, _, _ in self.vars)
        return f'fn {name}() -> String\n    needs Alloc\n\x7b\n{out}\n    "{shown}".to_string()\n\x7d\n'


def run(path, release):
    flags = ["--release"] if release else []
    return subprocess.run([DREAM, "run", *flags, path], capture_output=True, text=True, timeout=120)


def program(bodies, early):
    text = "use std.macros.{Code, Tokens}\n" + "".join(f"fn told_{t}(x: {t}) -> {t} \x7b x \x7d\n" for t in list(INTS) + FLOATS)
    owner = {}
    line = text.count("\n") + 1
    for i, body in bodies.items():
        part = body
        if early:
            part += f"macro m{i}(_input: Tokens) -> Code \x7b\n    let s = f{i}()\n    quote \x7b $s \x7d\n\x7d\n"
        for k in range(part.count("\n")):
            owner[line + k] = i
        line += part.count("\n")
        text += part
    text += "fn main()\n    needs Out, Alloc\n{\n"
    line += 3
    for i in bodies:
        text += f'    Out.println("§{i}§\x7bf{i}()\x7d§' + (f'\x7bm{i}! \x7b\x7d\x7d§' if early else "") + '")\n'
        owner[line] = i
        line += 1
    return text + "}\n", owner


def refused(text, name, owner):
    out = {}
    why = ""
    for row in text.split("\n"):
        head = re.match(re.escape(name) + r":(\d+):\d+: error (.*)", row.split("/")[-1])
        if head:
            why = head[2]
        also = re.findall(r"(\d+):\d+", row) if row.startswith("  also at") else []
        for line in ([head[1]] if head else []) + also:
            if int(line) in owner:
                out.setdefault(owner[int(line)], why)
    return out


def campaign(seed):
    bodies = {i: Writer(seed * 1000 + i).function(f"f{i}") for i in range(FUNCTIONS)}
    os.makedirs(KEEP, exist_ok=True)
    name = f"{seed}.dream"
    path = os.path.join(KEEP, name)
    stopped, bad, ill, asked = {}, [], 0, 0
    done = None
    for _ in range(12):
        text, owner = program(bodies, True)
        open(path, "w").write(text)
        done = run(path, seed % 2 == 1)
        if done.stdout.count("§") or not bodies:
            break
        why = refused(done.stderr, name, owner)
        if not why:
            return 0, 0, 0, 0, [f"{path}: {done.stderr[-400:]}"]
        for i, text in why.items():
            if "E0310" in text:
                stopped[i] = (bodies[i], text)
            else:
                ill += 1
            del bodies[i]
    pairs = re.findall(r"§(\d+)§(.*?)§(.*?)§\n", done.stdout, re.S)
    for i, late, early in pairs:
        if late != early:
            bad.append(f"{path} f{i}\n  run   {late}\n  macro {early}")
    if len(pairs) != len(bodies):
        bad.append(f"{path}: ran {len(pairs)} of {len(bodies)}: {done.stderr[-400:]}")
    for i, (body, why) in stopped.items():
        alone = os.path.join(KEEP, f"{seed}_{i}.dream")
        open(alone, "w").write(program({i: body}, False)[0])
        out = run(alone, False)
        if out.returncode == 0 and ASKS in why:
            asked += 1
            os.remove(alone)
        elif out.returncode == 0:
            bad.append(f"{alone}: runs, but the macro stops: {why}")
        else:
            os.remove(alone)
    if not bad:
        os.remove(path)
    return len(pairs), len(stopped) - asked, ill, asked, bad


def main():
    first, count, jobs = (int(x) for x in (sys.argv[1:] + ["0", "20", "4"][len(sys.argv) - 1:]))
    total = [0, 0, 0, 0]
    failures = []
    with ThreadPoolExecutor(jobs) as pool:
        for same, stopped, ill, asked, bad in pool.map(campaign, range(first, first + count)):
            total = [total[0] + same, total[1] + stopped, total[2] + ill, total[3] + asked]
            failures += bad
            for b in bad:
                print(b, flush=True)
    print(f"{total[0]} compared, {total[1]} stopped in both, {total[2]} refused, {total[3]} asked for a type, {len(failures)} failed")
    sys.exit(bool(failures))


main()
