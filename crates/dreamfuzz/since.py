import collections
import concurrent.futures as cf
import hashlib
import itertools
import os
import pathlib
import random
import re
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import traceback
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or ROOT / "target/since")
JOBS = int(os.environ.get("JOBS") or os.cpu_count())
MODES = ["--debug", "-O", "--small"]
OTHERWISE = ["late", "late in branches", "late in arms"]
FOLDERS = ["tests", "examples", "packages", "apps"]
NOT_ASKED = {
    "compares two compilers itself": ["since", "written_otherwise", "release", "watch", "on_wasm", "upgraded"],
    "only a part of other generators": ["apart", "generic", "kinds_blocks", "kinds_written", "grown", "kinds_parts", "own_blocks"],
    "makes no program in Dream": ["buffers", "calls", "facts", "kept", "lowering", "names", "origins", "owned", "refreshed"],
    "its programs need files beside them": ["bits", "foreign", "losses", "nested_types", "sessions"],
    "its programs are only checked": ["machine"],
    "needs the whole machine": ["connections", "crowded"],
}
SEARCH_FAILS = "THE SEARCH FAILS"
LONGEST = 10
MOST_OF_ONE = 300
MOST_WITH_ANSWERS = 20
LONGEST_FOR_ONE = 300
MOST_CUTS = 12
MOST_PIECES = 60
LARGEST = {True: 400000, False: 60000}
MOST_WRITTEN = 128 << 20
MOST_MEMORY = 3 << 30
MOST_FOR_CORES = 8 << 30
MANY_TIMES = 2
MUCH_MORE = 8 << 10
MEASURED = """
import os, sys
pid = os.posix_spawn(sys.argv[2], sys.argv[2:], os.environ, setsigdef=[13, 25])
_, status, used = os.wait4(pid, 0)
with open(sys.argv[1], "w") as f:
    f.write(str(used.ru_maxrss))
if os.WIFSIGNALED(status):
    import signal
    if os.WTERMSIG(status) != 9:
        signal.signal(os.WTERMSIG(status), signal.SIG_DFL)
    os.kill(os.getpid(), os.WTERMSIG(status))
os._exit(os.WEXITSTATUS(status))
"""
BESIDE = "zz_changed.dream"
HELPERS = {
    "zz_yes": "@noinline\nfn zz_yes(n: usize) -> bool { n % 2 == 1 }\n",
    "zz_try": "struct ZzBad { at: usize }\n@noinline\nfn zz_try(n: usize) -> usize\n    fails ZzBad\n{\n    if n > 3 { fail ZzBad { at: n } }\n    n\n}\n",
    "zz_long": "@noinline\nfn zz_long(s: str) -> String\n    needs Alloc\n{\n    var o = String.new()\n    while o.len < 300000 {\n        o.push_str(s)\n        o.push('.')\n    }\n    o\n}\n",
    "ZzHold": "struct ZzHold<F> { f: F }\n",
}
TOKEN = re.compile(r"//[^\n]*|'(?:\\.[^']*|[^'\\])'|[A-Za-z_][A-Za-z0-9_]*|\d[\d_]*(?:\.\d+)?[a-z0-9]*|\n|[ \t\r]+|=>|->|\|\||&&|==|!=|<=|>=|\.\.=?|.", re.S)
OPEN, CLOSE = {"(": ")", "[": "]", "{": "}"}, {")", "]", "}"}
BEFORE_A_VALUE = {"(", ",", "=", "{", "=>", "[", ":", "move", "mut", "return", "yield", "\n", "else"}
ITEMS = {"struct", "enum", "impl", "trait", "service", "union", "extern", "kernel"}


def end_of_text(s, at):
    raw = s.startswith('"""', at)
    k = at + (3 if raw else 1)
    depth = 0
    while k < len(s):
        if s[k] == "\\" and not raw:
            k += 2
        elif depth == 0 and s.startswith('"""' if raw else '"', k):
            return k + (3 if raw else 1)
        elif s[k] == '"' and depth:
            k = end_of_text(s, k)
        else:
            depth += (s[k] == "{") - (s[k] == "}" and depth > 0)
            k += 1
    return len(s)


class Code:
    def __init__(self, text):
        self.text, self.toks = text, []
        at = 0
        while at < len(text):
            if text[at] == '"':
                end = end_of_text(text, at)
            else:
                end = TOKEN.match(text, at).end()
            t = text[at:end]
            if not (t.isspace() and "\n" not in t) and not t.startswith("//"):
                self.toks.append((t, at, end))
            at = end
        self.pair, self.within, stack = {}, [], []
        for i, (t, _, _) in enumerate(self.toks):
            if t in CLOSE and stack:
                o = stack.pop()
                self.pair[o], self.pair[i] = i, o
            self.within.append(stack[-1] if stack else -1)
            if t in OPEN:
                stack.append(i)
        self.blocks = [i for i, (t, _, _) in enumerate(self.toks) if t == "{" and i in self.pair and self.is_code(i)]

    def word(self, i):
        return self.toks[i][0] if 0 <= i < len(self.toks) else ""

    def is_code(self, i):
        k, items = i - 1, 0
        while k >= 0 and self.within[k] == self.within[i] and self.toks[k][0] not in ("}", "{"):
            if self.toks[k][0] in ITEMS:
                items += 1
            if self.toks[k][0] == "\n" and self.toks[k + 1][0] in ("fn", "pub", "test", "for", "while", "if", "let", "var"):
                break
            k -= 1
        up = self.within[i]
        return not items and (up >= 0 or any(t[0] in ("fn", "test") for t in self.toks[max(0, k):i]))

    def statements(self):
        out = []
        for b in self.blocks:
            starts = []
            for i in range(b + 1, self.pair[b]):
                if self.within[i] == b and self.word(i - 1) in ("\n", "{") and self.word(i) not in ("\n", ".", "|", "}", "else", "+", "-", "*", "&&", "||", ")", "needs", "fails", "invariant", "@"):
                    starts.append(i)
            for a, z in zip(starts, starts[1:] + [self.pair[b]]):
                while self.word(z - 1) == "\n":
                    z -= 1
                if a < z:
                    out.append((b, a, z))
        return out

    def closures(self):
        out = []
        i = 0
        while i < len(self.toks):
            t = self.word(i)
            before = self.word(i - 1)
            if t in ("|", "||") and (before in BEFORE_A_VALUE or before == ")" and self.word(i + 1) != " " and t == "|"):
                k = i
                if t == "|":
                    k = next((j for j in range(i + 1, min(i + 40, len(self.toks))) if self.word(j) == "|" and self.within[j] == self.within[i]), None)
                    if k is None:
                        i += 1
                        continue
                a = k + 1
                if self.word(a) == "->":
                    while a < len(self.toks) and self.word(a) not in ("{", "\n"):
                        a += 1
                if a >= len(self.toks):
                    break
                if self.word(a) == "{" and a in self.pair:
                    z = self.pair[a] + 1
                else:
                    z = a
                    while z < len(self.toks) and not (self.within[z] == self.within[i] and self.word(z) in (",", "\n", ";") or self.word(z) in CLOSE and self.pair.get(z) == self.within[i]):
                        z += 1
                if a < z:
                    out.append((i, a, z))
            i += 1
        return out

    def cut(self, a, z):
        return self.text[self.toks[a][1]:self.toks[z - 1][2]]

    def put(self, a, z, new):
        end = self.toks[z - 1][2] if z > a else self.toks[a][1]
        return self.text[:self.toks[a][1]] + new + self.text[end:]


def pick(r, all):
    return r.choice(all) if all else None


def condition(r):
    return f"zz_yes({r.randrange(6)})"


def short_text(r):
    return r.choice(['"zz"', '"a text that is longer than most of them are"', '""', '"z{1 + 1}"'])


def leaves_a_closure_early(c, r):
    it = pick(r, c.closures())
    if not it:
        return None
    _, a, z = it
    body = c.cut(a, z)
    inner = body[1:-1].rstrip() if body.startswith("{") else body
    inside = [s for s in c.statements() if s[0] == a]
    tail = c.cut(inside[-1][1], inside[-1][2]) if inside else inner
    given = short_text(r) if '"' in tail and r.random() < 0.7 else tail
    how = r.randrange(5)
    if how == 0:
        first = f"if {condition(r)} {{ return }}"
    elif how == 1:
        first = f"let _ = zz_try({r.randrange(6)}) else {{ return {given} }}"
    elif how == 2:
        first = f"let _ = zz_try({r.randrange(6)}) catch {{ _ => {{ return {given} }} }}"
    else:
        first = f"if {condition(r)} {{ return {given} }}"
    if inside and r.random() < 0.4:
        last = inside[-1][1]
        return c.put(last, last, f"{first}\n        ")
    return c.put(a, z, f"{{\n        {first}\n        {inner.strip()}\n    }}")


def fails_in_a_closure(c, r):
    it = pick(r, c.closures())
    if not it:
        return None
    _, a, z = it
    body = c.cut(a, z)
    inner = body[1:-1] if body.startswith("{") else body
    what = r.choice(["zz_try({n})?", "if zz_yes({n}) {{ fail ZzBad {{ at: 1 }} }}"]).format(n=r.randrange(4))
    return c.put(a, z, f"{{\n        {what}\n        {inner.strip()}\n    }}")


def provides_other_memory(c, r):
    text = c.text
    given = [m for m in re.finditer(r"provide Alloc = (Heap|Arena) \{\}", text)]
    kind = r.choice(["Heap", "Arena"])
    if given and r.random() < 0.4:
        m = r.choice(given)
        other = "Arena" if m[1] == "Heap" else "Heap"
        return text[:m.start(1)] + other + text[m.end(1):]
    s = pick(r, c.statements())
    if not s:
        return None
    b, a, z = s
    line = f"provide Alloc = {kind} {{}}"
    if r.random() < 0.5:
        return c.put(a, a, f"{line}\n    ")
    return c.put(a, z, f"{{\n        {line}\n        {c.cut(a, z)}\n    }}")


def both_memories(c, r):
    bodies = [b for b in c.blocks if c.within[b] == -1]
    if not bodies:
        return None
    b = r.choice(bodies)
    outer, inner = r.choice([("Arena", "Heap"), ("Heap", "Arena")])
    inside = [s for s in c.statements() if s[0] == b]
    if not inside:
        return None
    s = r.choice(inside)
    late = c.put(s[1], s[1], f"provide Alloc = {inner} {{}}\n    ")
    at = c.toks[b][2]
    return late[:at] + f"\n    provide Alloc = {outer} {{}}" + late[at:]


def becomes_large(c, r):
    how = r.randrange(4)
    if how == 0:
        numbers = [i for i, t in enumerate(c.toks) if re.fullmatch(r"\d{1,5}(usize|u32|i64|u64|i32)?", t[0]) and c.word(i - 1) in ("..", "(", ";", "[", "=", "<", ",")]
        i = pick(r, numbers)
        return None if i is None else c.put(i, i + 1, str(r.choice([300000, 70000, 40000])) + re.sub(r"^\d+", "", c.word(i)))
    texts = [i for i, t in enumerate(c.toks) if t[0].startswith('"') and c.within[i] >= 0 and c.word(i - 1) not in ("test", "expect")]
    i = pick(r, texts)
    if i is None:
        return None
    if how == 1:
        return c.put(i, i + 1, f"zz_long({c.word(i)})")
    if how == 2:
        return c.put(i, i + 1, f"zz_long({c.word(i)})[..{r.choice([3, 20])}]")
    return c.put(i, i + 1, '"' + r.choice("xyz") * r.choice([600, 5000]) + '"')


def keeps_an_item(c, r):
    loops = [s for s in c.statements() if c.word(s[1]) == "for"]
    s = pick(r, loops)
    if not s:
        return None
    _, a, z = s
    k = a
    while k < z and c.word(k) != "in":
        k += 1
    name = c.word(a + 1) if k == a + 2 else r.choice([t[0] for t in c.toks[a + 1:k] if re.fullmatch(r"[a-z_]\w*", t[0]) and t[0] != "mut"] or [""])
    opens = next((j for j in range(z - 1, k, -1) if c.word(j) == "{" and c.within[j] == c.within[a]), None)
    if not name or opens is None:
        return None
    body = c.cut(a, opens + 1)
    rest = c.text[c.toks[opens][2]:c.toks[z - 1][2]]
    value = r.choice([name, f"{name}.clone()", f"move {name}", f"{name}.to_string()"])
    shown = r.choice(["{zz_kept.len}", "{zz_kept:?}", "{zz_kept.len()}"])
    if r.random() < 0.5:
        return c.put(a, z, f"var zz_kept = Vec.new()\n    {body}\n        zz_kept.push({value})\n{rest}\n    Out.println(\"{shown}\")")
    return c.put(a, z, f"var zz_last = None\n    {body}\n        zz_last = Some({value})\n{rest}\n    if zz_last is Some(zz) {{ Out.println(\"{{zz}}\") }}")


def walks_otherwise(c, r):
    loops = [s for s in c.statements() if c.word(s[1]) in ("for", "while")]
    s = pick(r, loops)
    if not s:
        return None
    _, a, z = s
    text = c.cut(a, z)
    m = re.match(r"for (.+?) in (.+?) \{\s*\n", text)
    if m:
        return c.put(a, z, f"var zz_it = {m[2]}{r.choice(['', '.iter()'])}\n    while zz_it.next() is Some({m[1]}) {{\n" + text[m.end():])
    m = re.match(r"while (\w+)\.next\(\) is Some\((.+?)\) \{", text)
    return c.put(a, z, f"for {m[2]} in {m[1]} {{" + text[m.end():]) if m else None


def keeps_a_closure(c, r):
    all = [x for x in c.closures() if c.word(x[0] - 1) in ("(", ",", "mut", "move")]
    it = pick(r, all)
    if not it:
        return None
    i, _, z = it
    around = [s for s in c.statements() if s[1] <= i < s[2]]
    if not around:
        return None
    s = max(around, key=lambda s: s[1])
    start = i - 1 if c.word(i - 1) == "move" else i
    closure = c.cut(start, z)
    is_changed = c.word(start - 1) == "mut"
    kind = r.choice(["let", "var"]) if not is_changed else "var"
    made, used = r.choice([
        (f"{kind} zz_f = {closure}", "zz_f"),
        (f"{kind} zz_f = ZzHold {{ f: {closure} }}", "zz_f.f"),
        (f"{kind} zz_f = [{closure}]", "zz_f[0]"),
        (f"{kind} zz_f = ({closure}, 1)", "zz_f.0"),
        (f"{kind} zz_g = {closure}\n    {kind} zz_f = ZzHold {{ f: zz_g }}", "zz_f.f"),
    ])
    late = c.put(start, z, used)
    at = c.toks[s[1]][1]
    return late[:at] + made + "\n    " + late[at:]


def placed_or_not(c, r):
    fns = [m for m in re.finditer(r"^(?:@(noinline|inline)\n)?((?:pub )?fn (?!main\b)\w)", c.text, re.M)]
    m = pick(r, fns)
    if not m:
        return None
    new = r.choice([w for w in ("", "@noinline\n", "@inline\n") if w.strip("@\n") != (m[1] or "")])
    return c.text[:m.start()] + new + m[2] + c.text[m.end():]


def goes_round_again(c, r):
    s = pick(r, [s for s in c.statements() if c.word(s[1]) not in ("let", "var", "return", "provide", "fail", "yield")])
    if not s:
        return None
    _, a, z = s
    return c.put(a, z, f"for _ in 0..{r.choice([2, 3])}usize {{\n        {c.cut(a, z)}\n    }}")


def hands_out_a_piece(c, r):
    s = pick(r, [s for s in c.statements() if c.word(s[1]) in ("let", "var") and c.word(s[1] + 2) == "="])
    if not s:
        return None
    _, a, z = s
    value = c.cut(a + 3, z)
    how = r.choice(["{{ let zz = {v}; zz }}", "if zz_yes({n}) {{ {v} }} else {{ {v} }}", "(|| {v})()", "[{v}][0]", "ZzHold {{ f: {v} }}.f"])
    return c.put(a + 3, z, how.format(v=value, n=r.randrange(4)))


CHANGES = [leaves_a_closure_early] * 4 + [fails_in_a_closure] + [provides_other_memory] * 3 + [both_memories] * 2 + [becomes_large] * 3 + [keeps_an_item] * 2 + [walks_otherwise] * 2 + [keeps_a_closure] * 3 + [placed_or_not] * 2 + [goes_round_again, hands_out_a_piece]


def changed(text, r):
    names = []
    for _ in range(20):
        if len(names) == wanted_changes(r, names):
            break
        change = r.choice(CHANGES)
        new = change(Code(text), r)
        if new and new != text:
            text = new
            names.append(change.__name__)
    for name, helper in HELPERS.items():
        if re.search(rf"\b{name}\b", text) and helper not in text:
            text = text.rstrip("\n") + "\n\n" + helper
    if "ZzBad" in text and "struct ZzBad" not in text:
        text += "\n" + HELPERS["zz_try"]
    return text, names


def wanted_changes(r, names):
    if not names:
        return -1
    return len(names) if len(names) == 3 or r.random() < 0.5 else -1


class Pieces:
    def __init__(self, r):
        self.r, self.n, self.vars = r, 0, []
        self.owned = r.random() < float(os.environ.get("OWNED") or 0.7)

    def name(self, kind):
        self.n += 1
        return f"{kind}{self.n}"

    def count(self):
        return self.r.choice([2, 3, 4, 7])

    def text(self, x, of):
        r = self.r
        shown = {"text": f"{{{x}}}", "string": f"{{{x}}}", "number": f"{{{x}}}", "item": f"{{{x}.name}}", "pair": f"{{{x}.0}}{{{x}.1}}", "list": f"{{{x}.len}}"}[of]
        all = [f'"{shown}!"', f'"{shown}!".to_string()', f'"a{shown}b{shown}"', f'long("{shown}")', f'made("{shown}")', f'long("{shown}")', f'made("{shown}")']
        if of == "string":
            all += [f"{x}.clone()", f"move {x}", x]
        if of == "text":
            all += [x, f"{x}.to_string()"]
        if self.owned:
            all = [a for a in all if a.startswith(("made", "long")) or a.endswith(("()", f"move {x}"))]
        return r.choice(all)

    def given(self, x, of, to):
        r = self.r
        if to == "text":
            return self.text(x, of)
        if to == "number":
            return {"text": f"{x}.len", "string": f"{x}.len", "number": f"{x} * 3", "item": f"{x}.n", "pair": f"{x}.1", "list": f"{x}.len"}[of]
        if to == "item":
            return f"Item {{ name: made(\"{{{self.given(x, of, 'number')}}}\"), n: {self.given(x, of, 'number')} }}"
        if to == "pair":
            return f"({self.text(x, of)}, {self.given(x, of, 'number')})"
        return f"listed({self.given(x, of, 'number')} % 5)" if r.random() < 0.7 else f"[{self.text(x, of)}]"

    def closure(self, of, to, wrap="{}"):
        r = self.r
        x = self.name("x")
        value = wrap.format(self.given(x, of, to))
        plain = {"text": ['"early"', '""', '"a{1 + 2}"', 'made("e")'], "number": ["7"], "item": ['Item { name: made("e"), n: 1 }'], "pair": ['("early", 5)'], "list": ["listed(2)"]}[to]
        if self.owned:
            plain = [re.sub(r'^\("early"', '(made("early")', t) if to == "pair" else t if t.startswith("made") or to != "text" else f"made({t})" for t in plain]
        early = r.choice([value, wrap.format(r.choice(plain)), wrap.format(r.choice(plain))] + (["None"] if "Some" in wrap else []))
        test = f"{self.given(x, of, 'number')} % 2 == {r.randrange(2)}"
        how = r.randrange(8)
        outer = r.choice([v for v in self.vars if v[1] == "count"] or [None])
        does = f"{outer[0]} += 1; " if outer and r.random() < 0.4 else ""
        if how == 0:
            return f"|{x}| {{ {does}if {test} {{ return {early} }}; {value} }}"
        if how == 1:
            return f"|{x}| {{ {does}let held = {value}; if {test} {{ return {early} }}; held }}"
        if how == 2:
            return f"|{x}| {{ {does}if {test} {{ {early} }} else {{ {value} }} }}"
        if how == 3:
            return f"|{x}| {{ {does}let k = tried({self.given(x, of, 'number')}) else {{ return {early} }}; let _ = k; {value} }}"
        if how == 4:
            return f"|{x}| {{ {does}match {self.given(x, of, 'number')} % 3 {{ 0 => {early}, 1 => {{ return {value} }}, _ => {value} }} }}"
        return f"|{x}| {{ {does}{value} }}" if does else f"|{x}| {value}"

    def source(self):
        r = self.r
        lists = [v for v in self.vars if v[1] in ("texts", "items")]
        if lists and r.random() < 0.35:
            v = r.choice(lists)
            return (f"{v[0]}.iter()", "string" if v[1] == "texts" else "item")
        return r.choice([
            ('["ab", "abcdefg", "c"].iter()', "text"),
            (f"(0..{self.count()}usize)", "number"),
            (f"gives({self.count()})", "string"),
            (f"gives({self.count()})", "string"),
            (f"gives_items({self.count()})", "item"),
            (f"gives_lists({self.count()})", "list"),
            ('"one two three four".split(\' \')', "text"),
            (f"lent({self.count()}, |n| made(\"{{n}}\"))", "string"),
        ])

    def chain(self):
        r = self.r
        it, of = self.source()
        for _ in range(r.choice([0, 1, 1, 2, 3])):
            to = r.choice(["text", "text", "number", "item", "pair", "list"])
            how = r.randrange(8)
            if how < 4:
                it, of = f"{it}.map({self.closure(of, to)})", "string" if to == "text" else to
            elif how == 4:
                it, of = f"{it}.filter_map({self.closure(of, to, 'Some({})')})", "string" if to == "text" else to
            elif how == 5:
                x = self.name("x")
                it = f"{it}.filter(|{x}| {self.given(x, of, 'number')} % 3 != 1)"
            elif how == 6:
                it = f"{it}.{r.choice(['take', 'skip'])}({r.choice([1, 2])})"
            else:
                it, of = f"{it}.flat_map(|n| gives({self.given('n', of, 'number')} % 4))", "string"
        return it, of

    def shows(self, x, of):
        small = {"text": f"sum({x})", "string": f"sum({x})", "number": x, "item": f"sum({x}.name) + {x}.n", "pair": f"sum(\"{{{x}.0}}{{{x}.1}}\")", "list": f"sums({x})"}[of]
        return f"total = (total * 31 + {small}) % 1000003"

    def uses(self, it, of):
        r = self.r
        x = self.name("x")
        use = self.shows(x, of)
        how = r.randrange(11)
        if how <= 2:
            stops = r.choice(["", "", f"if total % 5 == 2 {{ break }}; ", f"if total % 5 == 1 {{ continue }}; "])
            return f"for {x} in {it} {{ {stops}{use} }}"
        if how == 3:
            i = self.name("i")
            return f"var {i} = {it}\nwhile {i}.next() is Some({x}) {{ {use} }}"
        if how == 4:
            i = self.name("i")
            return f"var {i} = {it}\nif {i}.next() is Some({x}) {{ {use} }}\n" + r.choice([f"for {x} in {i} {{ {use} }}", f"if {i}.next() is Some({x}) {{ {use} }}", ""])
        if how == 5:
            v = self.name("v")
            kind = {"string": "Vec<String>", "item": "Vec<Item>", "number": "Vec<usize>", "text": "Vec<str>", "list": "Vec<Vec<String>>", "pair": "Vec<(String, usize)>"}[of]
            return f"let {v}: {kind} = {it}.collect()\nfor {x} in {v}.iter() {{ {use} }}"
        kept = [v for v in self.vars if v[1] in ("texts", "items")]
        if how <= 7 and kept and of in ("string", "item", "text"):
            v = r.choice(kept)
            if (v[1] == "items") == (of == "item"):
                value = f"{x}.to_string()" if of == "text" else r.choice([f"move {x}", f"{x}.clone()"])
                return f"for {x} in {it} {{ {v[0]}.push({value}) }}"
        last = [v for v in self.vars if v[1] == "last"]
        if how == 8 and last and of in ("string", "text"):
            return f"for {x} in {it} {{ {r.choice(last)[0]} = {x}{'.to_string()' if of == 'text' else r.choice(['', '.clone()'])} }}"
        if how == 9 and of in ("string", "text"):
            return f"total += sum({it}.fold({r.choice(['String.new()', chr(34) * 2])}, |a, {x}| \"{{a}}{{{x}}}\"))"
        if of in ("string", "text"):
            return f"total += sum({it}.join(\",\"))"
        return f"for {x} in {it} {{ {use} }}"

    def block(self, depth):
        r = self.r
        known = len(self.vars)
        lines = []
        for _ in range(r.choice([1, 2, 2, 3])):
            how = r.randrange(12)
            if how == 0:
                v = self.name("all")
                lines.append(f"var {v}: Vec<String> = Vec.new()")
                self.vars.append((v, "texts"))
            elif how == 1:
                v = self.name("all")
                lines.append(f"var {v}: Vec<Item> = Vec.new()")
                self.vars.append((v, "items"))
            elif how == 2:
                v = self.name("last")
                lines.append(f"var {v} = made(\"first\")")
                self.vars.append((v, "last"))
            elif how <= 6 and depth < 3:
                memory = r.choice(["provide Alloc = Heap {}", "provide Alloc = Arena {}", "provide Alloc = Heap {}", ""])
                head = r.choice(["", "", "", f"for _ in 0..{r.choice([2, 3])}usize ", f"if total % 2 == {r.randrange(2)} "])
                lines.append(f"{head}{{\n{memory}\n{self.block(depth + 1)}\n}}")
            elif how == 7:
                it, of = self.chain()
                i = self.name("late")
                x = self.name("x")
                lines.append(f"var {i} = {it}\n{{\nprovide Alloc = {r.choice(['Heap', 'Arena'])} {{}}\nfor {x} in {i} {{ {self.shows(x, of)} }}\n}}")
            elif how == 8:
                v = self.name("s")
                lines.append(f"let {v} = {self.text('total', 'number')}\ntotal = (total + {r.choice(['sum', 'takes'])}({v})) % 1000003")
            else:
                lines.append(self.uses(*self.chain()))
        for v in self.vars[known:]:
            x = self.name("x")
            if v[1] == "last":
                lines.append(self.shows(v[0], "string"))
            else:
                lines.append(f"for {x} in {v[0]}.iter() {{ {self.shows(x, 'string' if v[1] == 'texts' else 'item')} }}")
        del self.vars[known:]
        return "\n".join(lines)

    def program(self):
        r = self.r
        inlined = lambda: r.choice(["", "@noinline\n", ""])
        size = r.choice([20, 20, 5000, 100000, 300000])
        works = []
        for i in range(r.choice([1, 1, 2])):
            needs = r.random() < 0.6
            head = "" if needs else f"provide Alloc = {r.choice(['Heap', 'Arena'])} {{}}\n"
            works.append(f"{inlined()}fn work{i}(n: usize) -> usize{' needs Alloc' if needs else ''} {{\n{head}var total = n\n{self.block(0)}\ntotal\n}}\n")
        calls = "\n".join(f"Out.println(\"{{work{i}({r.randrange(5)})}}\")" for i in range(len(works)))
        return f"""@derive(Clone)
struct Item {{ name: String, n: usize }}
{inlined()}fn made(s: str) -> String needs Alloc {{ s.to_string() }}
{inlined()}fn long(s: str) -> String needs Alloc {{
    var o = String.new()
    o.push_str(s)
    while o.len < {size} {{ o.push_str("0123456789") }}
    o
}}
{inlined()}fn sum(s: str) -> usize {{ if s.len == 0 {{ 0 }} else {{ s.len * 7 + s.bytes()[0] as usize + s.bytes()[s.len - 1] as usize * 3 }} }}
{inlined()}fn sums(all: [String]) -> usize {{ var n = 1usize; for s in all {{ n = (n * 31 + sum(s)) % 1000003 }}; n }}
{inlined()}fn takes({r.choice(['s: String', 's: str'])}) -> usize {{ sum(s) }}
{inlined()}fn tried(n: usize) -> usize? {{ if n % 3 == 0 {{ None }} else {{ Some(n) }} }}
{inlined()}fn listed(n: usize) -> Vec<String> needs Alloc {{
    var o: Vec<String> = Vec.new()
    for i in 0..n {{ o.push({r.choice(['made', 'long'])}("l{{i}}")) }}
    o
}}
fn gives(n: usize) -> Iter<String> needs Alloc {{ for i in 0..n {{ yield {r.choice(['made', 'long'])}("g{{i}}") }} }}
fn gives_items(n: usize) -> Iter<Item> needs Alloc {{ for i in 0..n {{ yield Item {{ name: {r.choice(['made', 'long'])}("i{{i}}"), n: i }} }} }}
fn gives_lists(n: usize) -> Iter<Vec<String>> needs Alloc {{ for i in 0..n {{ yield listed(i) }} }}
fn lent(n: usize, mut f: fn(usize) -> String) -> Iter<String> needs Alloc {{ for i in 0..n {{ yield f(i) }} }}
{"".join(works)}fn main() needs Out {{
    provide Alloc = {r.choice(['Heap', 'Arena'])} {{}}
    {calls}
}}
"""


def limited(memory):
    resource.setrlimit(resource.RLIMIT_FSIZE, (MOST_WRITTEN, MOST_WRITTEN))
    resource.setrlimit(resource.RLIMIT_DATA, (memory, memory))


class Judge:
    def __init__(self, old, new, folder, spoiled):
        self.old, self.new, self.folder, self.spoiled, self.is_cut = old, new, folder, spoiled, False
        self.peak = 0
        self.measured(pathlib.Path("/bin/true"), [], folder, dict(os.environ), LONGEST, MOST_MEMORY)
        self.least = self.peak + (1 << 10)

    def measured(self, program, given, folder, env, seconds, memory):
        told = folder / f"{threading.get_ident()}.peak"
        try:
            ran = self.finished([sys.executable, "-I", "-S", "-c", MEASURED, str(told), str(program), *given], folder, env, seconds, False, memory)
            self.peak = max(self.peak, int(told.read_text() or 0) if told.exists() else 0)
            return ran
        finally:
            told.unlink(missing_ok=True)

    def needs_much_more(self, before, now):
        return now - before > MUCH_MORE and (now > MANY_TIMES * before or before < self.least)

    def ran(self, dream, mode, path, seconds, std=None):
        self.peak = 0
        env = {k: v for k, v in os.environ.items() if not k.startswith("DREAM")} | {"DREAM_WAITS_FOR_STD": "1", "DREAM_DIAGNOSTICS": "text", "DREAM_CLOSES": "never"}
        if std:
            env["DREAM_STD"] = std
        program = path.with_suffix(f".{threading.get_ident()}.out")
        memory = MOST_FOR_CORES if re.search(r"\bCores\b", path.read_text(errors="replace")) else MOST_MEMORY
        try:
            if mode == "--interp" and not self.is_test(path):
                return self.finished([dream, "run", mode, "--no-cache", "--accept-assume", path.name], path.parent, env, seconds, False, memory)
            if self.is_test(path):
                return self.finished([dream, "test", mode, "-j1", "--no-cache", "--accept-assume", path.name], path.parent, env, seconds, True, memory)
            built = self.finished([dream, "build", mode, "-j1", "--no-cache", "--accept-assume", path.name, "-o", str(program)], path.parent, env, 60, False)
            if built[0] != 0:
                return ("refuses", built[0] if built[0] != "takes too long" else -1, (built[1] if isinstance(built[1], bytes) else b"") + built[2])
            try:
                asks_which = "/tests/run/" in str(path) and re.search(r"^let from = args\[1\]", path.read_text(errors="replace"), re.M)
                run = lambda *given: self.measured(program, given, path.parent, env, seconds, memory)
                return case_after_case(run) if asks_which else run()
            except OSError as e:
                return ("cannot run", e.errno, b"")
        finally:
            program.unlink(missing_ok=True)

    def is_test(self, path):
        return not re.search(r"^(?:pub )?fn main\b", path.read_text(errors="replace"), re.M)

    def finished(self, command, folder, env, seconds, is_test, memory=MOST_MEMORY):
        with tempfile.TemporaryFile() as told, tempfile.TemporaryFile() as failed:
            p = subprocess.Popen(command, cwd=folder, env=env, stdin=subprocess.DEVNULL, stdout=told, stderr=failed, start_new_session=True, preexec_fn=lambda: limited(memory))
            try:
                p.wait(seconds)
            except subprocess.TimeoutExpired:
                os.killpg(p.pid, signal.SIGKILL)
                p.wait()
                return ("takes too long", -1, b"")
            out, err = (f.seek(0) or f.read() for f in (told, failed))
        if is_test:
            if p.returncode == 0:
                return ("test", 0, b"")
            is_refused = re.search(rb"^\d+ errors?\b[^\n]*; `dream ", out + err, re.M)
            return ("refuses" if is_refused else "test", p.returncode, out[-60000:] + err[-60000:])
        return (p.returncode, out if len(out) < 100000 else hashlib.sha256(out).digest(), err[-3000:] if p.returncode else b"")

    def differs(self, path, spoils, interprets=False):
        verdict, found = self.compared(path, spoils, interprets)
        if found and found[3][0] == "refuses" and is_an_answer(found[3]):
            verdict, found = self.beside_a_refusal(path, spoils, interprets, verdict, found)
        is_short = found and any(isinstance(x, bytes) and b"cannot reserve memory" in x for ran in found[2:] for x in ran)
        return (TOO_LITTLE_MEMORY, None) if is_short else (verdict, found)

    def compared(self, path, spoils, interprets):
        right = self.ran(self.old, "--debug", path, LONGEST)
        peak, more = self.peak, None
        good = right[:2] == ("test", 0) or right[0] == 0
        if right[0] == "refuses" and not self.is_cut:
            return self.after_a_refusal(path, spoils, interprets, right)
        if not good:
            return self.stops(path, right)
        ways = [(m, None) for m in MODES] + [("--debug", self.spoiled[1])] * spoils
        for mode, std in ways:
            got = self.ran(self.new, mode, path, 4 * LONGEST, std)
            if got == right:
                if not more and not std and self.needs_much_more(peak, self.peak):
                    more = self.needs_more_again(path, mode, self.peak)
                continue
            if any(self.ran(self.old, m, path, LONGEST) != right for m in {"-O", "--debug", mode}):
                return "unsure", None
            found = (mode, std, right, got)
            if self.ran(self.new, mode, path, 4 * LONGEST, std) == right:
                return "now and then", found
            before = self.ran(self.old, "--debug", path, LONGEST, self.spoiled[0])
            return ("DIFFERS" if before == right else "BOTH WRONG"), found
        if interprets and self.ran(self.old, "--interp", path, LONGEST) == right:
            got = self.ran(self.new, "--interp", path, 4 * LONGEST)
            if got != right:
                is_only_slow = got[0] == "takes too long" and self.ran(self.new, "--interp", path, 4 * LONGEST) == right
                return "now and then" if is_only_slow else "DIFFERS", ("--interp", None, right, got)
        return more or ("same", None)

    def needs_more_again(self, path, mode, now):
        before = 0
        for _ in range(2):
            self.ran(self.old, mode, path, LONGEST)
            before = max(before, self.peak)
            self.ran(self.new, mode, path, 4 * LONGEST)
            now = min(now, self.peak)
        if self.needs_much_more(before, now):
            return NEEDS_MORE, (mode, None, (f"{before >> 10} MB", 0, b""), (f"{now >> 10} MB", 0, b""))

    def beside_a_refusal(self, path, spoils, interprets, verdict, found):
        whole = path.read_text()
        self.is_cut = True
        try:
            if self.cut_until_taken(self.new, path) and self.cut_until_taken(self.old, path):
                other = self.compared(path, spoils, interprets)
                if other[1] and other[1][3][0] != "refuses" and not other[0].startswith("STOP"):
                    return other
        finally:
            self.is_cut = False
        path.write_text(whole)
        return verdict, found

    def cut_until_taken(self, dream, path):
        for _ in range(MOST_CUTS):
            said = self.checked(dream, path)
            if said[0] == 0:
                return True
            text = path.read_text()
            left = without_what_is_refused(text, wrong_lines((said[1] + said[2]).decode(errors="replace"), path.name)) if said[0] == 1 else None
            if left is None or left == text:
                return False
            path.write_text(left)
        return False

    def checked(self, dream, path):
        env = {k: v for k, v in os.environ.items() if not k.startswith("DREAM")} | {"DREAM_WAITS_FOR_STD": "1", "DREAM_DIAGNOSTICS": "brief"}
        return self.finished([dream, "check", "-j1", "--no-cache", "--accept-assume", path.name], path.parent, env, 60, False)

    def after_a_refusal(self, path, spoils, interprets, right):
        got = self.checked(self.new, path)
        if not is_an_answer(("refuses", got[0], got[1] + got[2])):
            return "DIFFERS", ("check", None, right, ("refuses", got[0] if got[0] != "takes too long" else -1, got[1] + got[2]))
        self.is_cut = True
        try:
            if self.cut_until_taken(self.old, path):
                return self.compared(path, spoils, interprets)
        finally:
            self.is_cut = False
        return "refused by OLD", None

    def stops(self, path, right):
        if right[0] == "refuses":
            return "refused by OLD", None
        if right[0] == "takes too long":
            return "too long with OLD", None
        if how_it_ends(self.ran(self.old, "--debug", path, LONGEST)) != how_it_ends(right):
            return "OLD ends now so, now so", None
        for mode in MODES:
            before = right if mode == "--debug" else self.ran(self.old, mode, path, LONGEST)
            got = self.ran(self.new, mode, path, 4 * LONGEST)
            if how_it_ends(got) == how_it_ends(before):
                continue
            if got[0] == before[0] == "test" and failed_in(got) - failed_in(before):
                again = failed_in(self.ran(self.new, mode, path, 4 * LONGEST)) - failed_in(self.ran(self.old, mode, path, LONGEST)) - failed_in(before)
                return ("DIFFERS" if again else "now and then"), (mode, None, before, got)
            if mode != "--debug" and how_it_ends(self.ran(self.old, mode, path, LONGEST)) != how_it_ends(before):
                return "OLD ends now so, now so", None
            if got[0] == 0 or got[:2] == ("test", 0):
                return "STOPPED BEFORE", (mode, None, before, got)
            alike = how_it_ends(got, PLACE) == how_it_ends(before, PLACE)
            return "STOPS THE SAME WAY, NAMES ANOTHER PLACE" if alike else "STOPS OTHERWISE", (mode, None, before, got)
        return "stops alike", None


def case_after_case(run):
    told, first = b"", 0
    for _ in range(MOST_PIECES):
        ran = run(str(first), "0" * 4000)
        if not isinstance(ran[0], int):
            return ran
        told += ran[1] + str(ran[0]).encode() + how_it_ends(ran)[-1].encode() * (ran[0] != 0)
        reached = re.findall(rb"^(\d+) ", ran[1], re.M)
        if ran[0] == 0 or not reached:
            break
        first = int(reached[-1]) + 1
    return 0, told, b""


STARTS_AN_ITEM = re.compile(r" ?(?:pub |@|fn |struct |enum |impl\b|trait |test |const |service |macro |foreign |linear |type )")


def is_an_answer(refused):
    return refused[1] in (0, 1) and b"internal compiler error" not in refused[2]


def wrong_lines(said, name):
    lines, is_error, of = set(), False, ""
    for line in said.splitlines():
        if at := re.match(r"(\S+\.dream):(\d+):\d+: (error|warning)", line):
            is_error, of = at[3] == "error", at[1]
            if is_error and of.endswith(name):
                lines.add(int(at[2]))
        elif is_error and re.match(r"  also at \S", line):
            for other, n in re.findall(r"(?:([^\s,:]+):)?\b(\d+):\d+", line):
                of = other or of
                if of.endswith(name):
                    lines.add(int(n))
    return lines


def without_what_is_refused(text, wrong):
    lines = text.split("\n")
    starts = [i for i, line in enumerate(lines) if STARTS_AN_ITEM.match(line) and not (i and lines[i - 1].startswith("@") and lines[i - 1].strip() != "@trusted")]
    gone = set()
    for at in (min(n, len(lines)) - 1 for n in wrong):
        first = max((i for i in starts if i <= at), default=None)
        if first is None:
            return None
        end = min((i for i in starts if i > first), default=len(lines))
        if any(re.match(r"(?:pub )?fn main\b", lines[i]) for i in range(first, end)):
            if at == first or lines[at].count("{") != lines[at].count("}") or not lines[at].startswith(" "):
                return None
            gone.add(at)
        else:
            gone.update(range(first, end))
    left = "\n".join(line for i, line in enumerate(lines) if i not in gone)
    return left if re.search(r"^(?:pub )?fn main\b|^ ?test ", left, re.M) else None


PLACE = r" at [\w/.@-]+\.dream:\d+(?::\d+)?"
PLACE_IN_STD = r" at std/[\w/.]+:\d+(?::\d+)?"


def how_it_ends(ran, place=PLACE_IN_STD):
    said = [re.sub(place + r"|/tmp/[^\s:]*|\b0x[0-9a-f]+\b", "", part.decode(errors="replace")) for part in ran[1:] if isinstance(part, bytes)]
    return (*(part for part in ran if not isinstance(part, bytes)), *said)


def failed_in(ran):
    return set(re.findall(rb"^FAILED ([^\n]*)", ran[2], re.M))


def last_words(ran):
    said = b"\n".join(part for part in ran[1:] if isinstance(part, bytes)).decode(errors="replace")
    lines = [line for line in said.splitlines() if re.search(r"panic|error|FAILED|never given back|signal", line)] or said.splitlines()[-1:]
    return f"{ran[0]} {ran[1] if ran[0] == 'test' else ''} " + (re.sub(r"\d+", "_", lines[0])[:110] if lines else "")


def kind_of(found):
    mode, std, right, got = found
    said = b"".join(x for x in got[1:] if isinstance(x, bytes)).decode(errors="replace")
    if str(got[0]).endswith(" MB"):
        return mode
    where = re.search(r"panicked at ([\w/.]+:\d+)", said)
    code = re.search(r"error[ \[](E\d+)\]?: ([^\n]*)", said)
    memory = " with freed memory spoiled" if std else ""
    if where:
        return f"the compiler stops at {where[1]}"
    if code:
        return f"refuses with {code[1]}: " + re.sub(r"`[^`]*`|\d+", "_", code[2])[:100]
    if got[0] == "refuses":
        return f"does not compile, {got[1]}: {said[:80]!r}"
    if got[0] == "test":
        return f"a test fails{memory}: " + re.sub(r"`[^`]*`|\"[^\"]*\"|\d+", "_", next((l for l in said.splitlines() if "test" not in l and l.strip()), said[:80]))[:100]
    if got[0] == "takes too long":
        return f"takes too long{memory}"
    if got[0] != 0:
        panic = re.search(r"panic: ([^\n]*)", said)
        return f"ends with {got[0]}{memory}: " + (re.sub(r"\d+", "_", panic[1])[:80] if panic else "")
    return f"prints something else{memory}, {mode}"


NOTHING_TO_WRITE = "nothing to write otherwise"
NEEDS_MORE = "NEEDS MORE MEMORY"
ADDED_SINCE = "the test is newer than OLD, which does it otherwise"
TOO_LITTLE_MEMORY = "more memory than this search gives"
NOT_COMPARED = (ADDED_SINCE, TOO_LITTLE_MEMORY, "refused by OLD", "too long with OLD", "OLD ends now so, now so", "unsure")


def seeds_of(folder):
    out, too_large = [], []
    for name in FOLDERS:
        for path in sorted((folder / name).rglob("*.dream")):
            text = path.read_text(errors="replace")
            if name == "examples" and len(list(path.parent.glob("*.dream"))) > 60 and path.parent != folder / name:
                continue
            if re.search(r"^(?:pub )?fn main\b|^ ?test ", text, re.M):
                seed = str(path.relative_to(folder))
                (out if len(text) < LARGEST["/zg_" in seed] else too_large).append(seed)
    if too_large:
        print(f"too large to be compared: {' '.join(too_large)}", flush=True)
    return out


def added_since(tag, ref, folder):
    held = lambda commit: subprocess.run(["git", "ls-tree", "-r", "--name-only", commit, *FOLDERS], cwd=ROOT, capture_output=True, text=True, check=True).stdout.splitlines()
    whole = lambda path: "/".join(path.split("/")[:3 if path.startswith("tests/") else 2])
    before = {whole(p) for p in held(tag)}
    new = sorted({whole(p) for p in held(ref)} - before)
    if new:
        packed = subprocess.run(["git", "archive", ref, *new], cwd=ROOT, capture_output=True, check=True).stdout
        subprocess.run(["tar", "-x", "-C", str(folder)], input=packed, check=True)
    return tuple(new)


def asked_with(name, text, compiler, seed, count):
    usage = re.search(r"usage: \w+\.py ([^\"']*)", text)
    usage = usage[1] if usage else ""
    if name in ("large", "limits"):
        return [compiler, 1, seed]
    if name == "shared_out" or "shared_out.main(" in text or re.match(r"COMPILER( here\S*)? \[SECONDS\]", usage):
        return [compiler, *["here"] * usage.startswith("COMPILER here"), 2 * LONGEST_FOR_ONE, seed]
    if "import taken_over as base" in text:
        return [compiler, count, seed]
    if "seconds, start = float(sys.argv[1])" in text:
        return [2 * LONGEST_FOR_ONE, seed]
    if "seed, seconds_, jobs = " in text:
        return [seed, 2 * LONGEST_FOR_ONE, 1]
    if usage.startswith("FIRST EVERY"):
        return [0, 1, 2]
    if name in ("every_layer", "std_calls"):
        return []
    if usage.startswith("COMPILER here"):
        return [compiler, "here", count, seed]
    if usage.startswith("COMPILER,"):
        return [compiler]
    if usage.startswith("COMPILER"):
        return [compiler, count, seed]
    if usage.startswith("OLDER_COMPILER"):
        return [compiler, compiler]
    if usage.startswith("FIRST_SEED COUNT") and "[" not in usage:
        return [seed, count]
    if re.search(r"^\s*\w+, \w+, \w+ = sys\.argv\[1\], int", text, re.M):
        return [compiler, seed, count]
    if usage == "[JOBS]" or re.search(r"jobs = int\(sys\.argv\[1\]\) if len\(sys\.argv\) > 1", text):
        return [2]
    if re.search(r"= sys\.argv\[1:\]|in sys\.argv\[1:\]|group = int\(sys\.argv\[1\]\)|every = int\(sys\.argv\[1\]\)|sys\.argv\[1\] if len\(sys\.argv\) > 1|re\.search\(sys\.argv\[1\]", text):
        return []
    return [seed, count, 2]


TAKES = """#!/bin/sh
for a; do case "$a" in *.dream)
  if [ -f "$a" ]; then
    d=$(dirname "$a"); to="START$(cksum < "$a" | cut -d' ' -f1)"; with=
    [ -e "$to.dream" ] || [ -e "$to" ] && continue
    [ "$(wc -l < "COUNT")" -lt MOST ] || { : > "COUNT.full"; continue; }
    echo >> "COUNT"
    for m in $(sed -n 's/^\\(pub \\)\\{0,1\\}use \\([a-z_0-9]*\\).*/\\2/p' "$a"); do [ -f "$d/$m.dream" ] && with="$with $m"; done
    if [ -z "$with" ]; then cp "$a" "$to.dream" 2>/dev/null
    else
      mkdir -p "$to"; cp "$a" "$to/main.dream"
      for m in $with; do
        cp "$d/$m.dream" "$to/"
        for k in $(sed -n 's/^\\(pub \\)\\{0,1\\}use \\([a-z_0-9]*\\).*/\\2/p' "$d/$m.dream"); do [ -f "$d/$k.dream" ] && cp "$d/$k.dream" "$to/"; done
      done
    fi
  fi;; esac; done
ANSWER
"""


ONE_AFTER_ANOTHER = """
import concurrent.futures as cf, concurrent.futures.process, concurrent.futures.thread, os, runpy, sys
class Alone(cf.Executor):
    def __init__(self, max_workers=None, *given, initializer=None, initargs=(), **named):
        self._max_workers = 1
        if initializer:
            initializer(*initargs)
    def submit(self, does, /, *given, **named):
        done = cf.Future()
        try:
            done.set_result(does(*given, **named))
        except BaseException as e:
            done.set_exception(e)
        return done
cf.ThreadPoolExecutor = cf.thread.ThreadPoolExecutor = cf.ProcessPoolExecutor = cf.process.ProcessPoolExecutor = Alone
os.cpu_count = lambda: 1
sys.argv = sys.argv[1:]
sys.path[0] = os.path.dirname(sys.argv[0])
runpy.run_path(sys.argv[0], run_name="__main__")
"""


def programs_of_generators(tag, new, into, seed):
    tools = pathlib.Path(__file__).resolve().parent
    known = subprocess.run(["git", "ls-tree", "--name-only", f"{tag}:crates/dreamfuzz"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.split()
    why = {name: reason for reason, names in NOT_ASKED.items() for name in names}
    every = [p.stem for p in sorted(tools.glob("*.py"))]
    names = [n for n in every if n not in why]
    left = {reason: [n for n in every if why.get(n) == reason] for reason in NOT_ASKED}
    print(f"generators that {tag} did not have: {' '.join(n for n in names if f'{n}.py' not in known)}", flush=True)


    def one(name, most, answer):
        with tempfile.TemporaryDirectory(prefix="dream-since-", ignore_cleanup_errors=True) as keep:
            count, full = pathlib.Path(keep) / "taken", pathlib.Path(keep) / "taken.full"
            count.touch()
            wrapper = pathlib.Path(keep) / "takes.sh"
            start = f"{into}/zg_{'' if f'{name}.py' in known else '0_'}{name}_"
            wrapper.write_text(TAKES.replace("START", start).replace("COUNT", str(count)).replace("MOST", str(most)).replace("ANSWER", answer))
            wrapper.chmod(0o755)
            kept = pathlib.Path(keep) / "kept"
            kept.mkdir()
            env = {**os.environ, "DREAM": str(wrapper), "DREAM_FOR_WASM": str(wrapper), "DREAM_FUZZ_KEEP": str(kept), "JOBS": "1", "PYTHONHASHSEED": "0", "TMPDIR": keep} | ({"KEPT_IN": keep} if name == "kept_callbacks" else {})
            asked = [str(a) for a in asked_with(name, (tools / f"{name}.py").read_text(), str(wrapper), seed, most)]
            p = subprocess.Popen([sys.executable, "-c", ONE_AFTER_ANOTHER, str(tools / f"{name}.py"), *asked], cwd=keep, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)
            ends = time.time() + LONGEST_FOR_ONE
            while p.poll() is None and time.time() < ends and not full.exists():
                time.sleep(0.1)
            by_the_clock = p.poll() is None and not full.exists()
            if p.poll() is None:
                os.killpg(p.pid, signal.SIGKILL)
                p.wait()
            return count.stat().st_size, by_the_clock

    with cf.ThreadPoolExecutor(JOBS) as pool:
        ran = dict(zip(names, pool.map(lambda n: one(n, MOST_OF_ONE, "exit 0"), names)))
        few = [n for n in names if ran[n][0] < MOST_WITH_ANSWERS]
        ran.update(zip(few, pool.map(lambda n: one(n, MOST_WITH_ANSWERS, f'exec "{new}" "$@"'), few)))
    left["GAVE NO PROGRAM"] = [n for n in names if not ran[n][0] and not any(into.glob(f"zg_*{n}_[0-9]*"))]
    for reason, which in left.items():
        if which:
            print(f"generators not used, {reason}: {' '.join(which)}", flush=True)
    late = [n for n in names if ran[n][1]]
    if late:
        print(f"STOPPED BY THE CLOCK, so another run with this seed may have other programs of these: {' '.join(late)}", flush=True)


def one_of_each(made):
    of = collections.defaultdict(list)
    for s in made:
        of[s.rsplit("_", 1)[0]].append(s)
    longest = max((len(all) for all in of.values()), default=0)
    return [all[k] for k in range(longest) for all in of.values() if k < len(all)]


def made_by(name):
    return re.sub(r"_\d+(\.dream|/.*)$", "", name.split("/zg_", 1)[1]).removeprefix("0_") if "/zg_" in name else name.split("/")[0] + "/" + name.split("/")[1].split(" ")[0]


def in_turn(seeds, first, of):
    is_new = lambda s: "/zg_0_" in s
    written = [s for s in seeds if "/zg_" not in s]
    made = one_of_each([s for s in seeds if "/zg_" in s and not is_new(s)])
    now, later = made[first % of :: of], [s for k in range(1, of) for s in made[(first + k) % of :: of]]
    ours = written + one_of_each([s for s in seeds if is_new(s)] + now)
    return ours + later, len(ours)


def both_ways(seeds, seed):
    return [job for k, s in enumerate(seeds) for job in ((s, None), (s, OTHERWISE[(seed + k) % len(OTHERWISE)]))]


def spoiled_std(ref, folder):
    folder.mkdir(parents=True)
    packed = subprocess.run(["git", "archive", ref, "std"], cwd=ROOT, capture_output=True, check=True).stdout
    subprocess.run(["tar", "-x", "-C", str(folder)], input=packed, check=True)
    path = folder / "std/alloc.dream"
    text, n = re.subn(r"(    fn (?:free|hand_back)\(mut self, p: ptr<u8>, size: usize, align: usize\) \{\n        let class = size_class\(size, align\)\n        if class == 0 \{ return \}\n)", r"\1        ptr_set(p, 165, size)\n", path.read_text())
    if n != 1 + ("struct CameBack" in text):
        sys.exit(f"std/alloc.dream of {ref} has no `Heap.free` of the kind this program changes")
    path.write_text(text)
    return str(folder / "std")


def main():
    if len(sys.argv) < 3 or not all("=" in a for a in sys.argv[1:3]):
        sys.exit("usage: since.py OLD=COMPILER NEW=COMPILER [SECONDS] [SEED], where OLD and NEW are the commits the compilers are from; PART=K/N begins with that part of the generated programs, without it with the quarter of the day; WITHOUT_CHANGES=1 ends when every program had its turn; PROGRAMS=FOLDER keeps the generated programs there, or takes those that lie there; CASES_FROM=N or N-M begins with that case, and M is the first it leaves out")
    (tag, old), (ref, new) = ((t, str(pathlib.Path(c).resolve())) for t, c in (a.split("=", 1) for a in sys.argv[1:3]))
    seconds = int(sys.argv[3]) if len(sys.argv) > 3 else 600
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else int(time.time())
    KEEP.mkdir(parents=True, exist_ok=True)
    os.environ.setdefault("DREAM_FUZZ_KEEP", str(KEEP))
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
    import written_otherwise
    with tempfile.TemporaryDirectory(prefix="dream-since-", dir=os.environ.get("TMPDIR")) as home:
        home = pathlib.Path(home)
        first = home / "0"
        first.mkdir()
        there = [f for f in FOLDERS if not subprocess.run(["git", "cat-file", "-e", f"{tag}:{f}"], cwd=ROOT, capture_output=True).returncode]
        packed = subprocess.run(["git", "archive", tag, *there], cwd=ROOT, capture_output=True, check=True).stdout
        subprocess.run(["tar", "-x", "-C", str(first)], input=packed, check=True)
        later = added_since(tag, ref, first)
        written = pathlib.Path(os.environ.get("PROGRAMS") or home / "written")
        if not written.exists() and not os.environ.get("WITHOUT_GENERATORS"):
            written.mkdir(parents=True)
            programs_of_generators(tag, new, written, seed % 1000000)
        only = os.environ.get("CASES_WITH")
        made = len([shutil.copytree(p, first / "tests/run" / p.name) if p.is_dir() else shutil.copy(p, first / "tests/run") for p in written.glob("zg_*") if not only or re.search(only, f"tests/run/{p.name}")])
        for k in range(1, JOBS):
            shutil.copytree(first, home / str(k), symlinks=True)
        spoiled = [spoiled_std(tag, home / "spoiled_old"), spoiled_std(ref, home / "spoiled_new")]
        seeds = seeds_of(first)
        share = float(os.environ.get("PIECES") or 0.5)
        seeds = [s for s in seeds if not only or re.search(only, s)]
        first_part, parts = (int(n) for n in (os.environ.get("PART") or f"{int(time.time() // 86400) % 4}/4").split("/"))
        seeds, of_today = in_turn(seeds, first_part, parts)
        is_later = lambda name: name.startswith(later) and "/zg_" not in name
        small = [s for s in seeds if (first / s).stat().st_size < 9000 and not s.startswith("tests/fail/") and not is_later(s) and not os.environ.get("WITHOUT_CHANGES")]
        jobs = both_ways(seeds, seed)
        of_today *= 2
        print(f"seed {seed}: {len(seeds)} programs, {made} of them from generators, {sum(map(is_later, seeds))} that {tag} did not have, each as it is and written otherwise; {of_today} of these {len(jobs)} are the turn of part {first_part} of {parts}; {seconds} s on {JOBS} cores", flush=True)
        ends, counts, kinds, lock = time.time() + seconds, collections.Counter(), collections.Counter(), threading.Lock()
        by_change, reached = collections.Counter(), [0]
        begin, _, end = (os.environ.get("CASES_FROM") or "0").partition("-")
        begin, end = int(begin), min(int(end or len(jobs)), len(jobs))
        turns = itertools.count(begin)
        from_where, refused_now = collections.Counter(), collections.Counter()
        covered = collections.defaultdict(collections.Counter)

        def work(k):
            folder = home / str(k)
            judge = Judge(old, new, folder, spoiled)
            while time.time() < ends:
                with lock:
                    n = next(turns)
                if n >= end and (not small or end < len(jobs)):
                    return
                r = random.Random(f"{seed}/{n}")
                is_older = n < len(jobs) and not os.environ.get("CHANGED_ONLY")
                name, way = jobs[n] if is_older else (r.choice(small), None)
                text, changes = (folder / name).read_text(errors="replace"), [way or "as it is"]
                if not is_older:
                    if r.random() < share:
                        pieces = Pieces(r)
                        name, text, changes = "tests/run/pieces", pieces.program(), ["pieces"]
                        name += " with owned texts" * pieces.owned
                    if changes != ["pieces"] or r.random() < 0.3:
                        text, more = changed(text, r)
                        changes = more + [c for c in changes if c == "pieces"]
                path = (folder / name.split(" ")[0]).with_name(BESIDE)
                try:
                    if way:
                        text = written_otherwise.rewritten(text, way, written_otherwise.asks(old, path))[0]
                    if text is None:
                        verdict, found = NOTHING_TO_WRITE, None
                    else:
                        path.write_text(text)
                        verdict, found = judge.differs(path, is_older or r.random() < 0.5, bool(way))
                except Exception as e:
                    at = traceback.extract_tb(e.__traceback__)[-1]
                    verdict, found = f"{SEARCH_FAILS}: {type(e).__name__} {e}, {pathlib.Path(at.filename).name}:{at.lineno}"[:200], None
                    with lock:
                        kinds[verdict] += 1
                        if kinds[verdict] <= 6:
                            kept = KEEP / f"{seed}_{n}.dream"
                            kept.write_text(text if isinstance(text, str) else (folder / name).read_text(errors="replace"))
                            print(f"{verdict}\n    {kept} ({name}; {', '.join(changes)})", flush=True)
                if found and is_older and is_later(name) and not (found[3][0] == "takes too long" or found[3][0] == "refuses" and not is_an_answer(found[3])):
                    verdict, found = ADDED_SINCE, None
                with lock:
                    counts[verdict] += 1
                    covered[made_by(name)][verdict] += 1
                    reached[0] += is_older
                    if verdict not in (*NOT_COMPARED, NOTHING_TO_WRITE) and not verdict.startswith(SEARCH_FAILS):
                        by_change.update(set(changes))
                    if found:
                        kind = f"{verdict}: {kind_of(found)}" if not verdict.startswith("STOP") else f"{verdict}: {last_words(found[2])} -> {last_words(found[3])}"
                        kinds[kind] += 1
                        source = made_by(name)
                        from_where[kind, source] += 1
                        refused_now[source] += found[3][0] == "refuses"
                        if kinds[kind] <= 6 or from_where[kind, source] == 1:
                            kept = KEEP / f"{seed}_{n}.dream"
                            kept.write_text(path.read_text())
                            said = b"".join(x for x in found[3][1:] if isinstance(x, bytes)).decode(errors="replace")
                            (KEEP / f"{seed}_{n}.txt").write_text(f"{name}\n{', '.join(changes)}\n{found[0]} {'spoiled' if found[1] else ''}\nold: {found[2]}\nnew: {found[3][0]}\n{said}\n")
                            print(f"{kind}{f' {found[2][0]} -> {found[3][0]}' * (verdict == NEEDS_MORE)}\n    {kept} ({found[0]}; {name}; {', '.join(changes)})", flush=True)

        with cf.ThreadPoolExecutor(JOBS) as pool:
            list(pool.map(work, range(JOBS)))
        print(dict(counts))
        print("compared, by change:", dict(by_change.most_common()))
        for kind, n in kinds.most_common():
            print(n, kind)
        if refused_now.total():
            print("refused now and not before, by who made the program; a generator that also writes wrong programs says itself whether that is right:", ", ".join(f"{n} {source}" for source, n in refused_now.most_common() if n))
        compared = {source: sum(n for v, n in all.items() if v not in (*NOT_COMPARED, NOTHING_TO_WRITE) and not v.startswith(SEARCH_FAILS)) for source, all in covered.items()}
        print("compared, by who made the program:", ", ".join(f"{n} of {covered[source].total()} {source}" for source, n in sorted(compared.items(), key=lambda x: -x[1]) if n))
        print("NOTHING COMPARED OF:", ", ".join(f"{source} ({covered[source].total()}, {covered[source].most_common(1)[0][0]})" for source, n in compared.items() if not n) or "none")
        left = {why: n for why, n in counts.items() if why in NOT_COMPARED or why.startswith(SEARCH_FAILS)}
        left["no time left"] = end - begin - reached[0]
        left["left out by CASES_FROM"] = len(jobs) - end + begin
        print(f"NOT COMPARED: {sum(left.values())} of {sum(counts.values()) + left['no time left'] + left['left out by CASES_FROM']}; " + ", ".join(f"{n} {why}" for why, n in left.items() if n) + f"; {max(0, min(of_today, end) - begin - reached[0])} of the {of_today} whose turn it was were not reached, and the next is {begin + reached[0]}")
        sys.exit(any(k.startswith(("DIFFERS", "BOTH WRONG", "STOPS OTHERWISE", NEEDS_MORE, SEARCH_FAILS)) for k in kinds))


if __name__ == "__main__":
    main()
