import collections
import concurrent.futures as cf
import os
import pathlib
import random
import re
import sys
import tempfile
import time

import since
from given_back import FILLED, compiler_that_fills
from taken_out import ran

KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or since.ROOT / "target/kept_texts")
MODES = ["--debug", "-O", "--small", "--interp"]
LISTS = [["ab", "abcdefg", "c", "bb "], ["zz", "b"], []]
HEAD = """fn made(s: str) -> String needs Alloc { "{s}." }
fn noise(n: usize) -> usize needs Alloc {
    var k = 0
    for i in 0..n { let v = ["noise{i}".to_string(), made("a longer noise {i}")]; k += v[0].len + v[1].len }
    k
}
fn after(t: str) -> str from t { if t.len > 1 { t[1..] } else { t } }
trait Takes { fn take(mut self, t: str) }
struct Page { seen: usize = 0 }
impl Takes for Page { fn take(mut self, t: str) { self.seen += t.len } }
fn seen(mut to: Page, t: str) -> str from t { to.take(t); t }
fn seen_open<D: Takes>(mut to: D, t: str) -> str from t { to.take(t); t }
fn weighed<D: Takes>(mut to: D, t: str) -> usize { to.take(t); t.len }
"""
SIGNATURES = ["fn run(mut to: Page, l: [str])", "fn run<D: Takes>(mut to: D, l: [str])"]


class Break(Exception):
    pass


class Continue(Exception):
    pass


class Program:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.n = 0
        self.names = []
        self.numbers = 0
        self.depth = 0
        self.is_open = self.r.random() < 0.5
        self.shows = self.r.choice([0, 0.3, 0.6])

    def fresh(self, stem):
        self.n += 1
        return f"{stem}{self.n}"

    def text(self, d=2):
        r = self.r
        shown = [n for n, k in self.names if k == "S"] * 3 + [f"{n}.0" for n, k in self.names if k == "P"]
        way = r.random()
        if shown and (way < 0.5 or d <= 0):
            name = r.choice(shown)
            said = f"{'seen_open' if self.is_open or r.random() < 0.3 else 'seen'}(mut to, {name})" if r.random() < self.shows else name
            return said, lambda e: e[name] if name in e else e[name[:-2]][0]
        if way < 0.6 or d <= 0:
            lit = r.choice(["", "lit", "m", "a longer one"])
            return f'"{lit}"', lambda e: lit
        if way < 0.82:
            (a, fa), (b, fb) = self.text(0), self.text(0)
            if "\"" in a or "\"" in b:
                k, fk = self.number()
                return f'"k{{{k}}}"', lambda e: f"k{fk(e)}"
            return f'"{{{a}}}{{{b}}}"', lambda e: (fa(e) + fb(e))
        if way < 0.88:
            a, fa = self.text(0)
            return (f"{a}.trim()", lambda e: fa(e).strip(" ")) if '"' not in a else (a, fa)
        if way < 0.93:
            a, fa = self.text(0)
            return f"after({a})", lambda e: fa(e)[1:] if len(fa(e)) > 1 else fa(e)
        (c, fc), (a, fa), (b, fb) = self.condition(), self.text(d - 1), self.text(d - 1)
        return f"if {c} {{ {a} }} else {{ {b} }}", lambda e: fa(e) if fc(e) else fb(e)

    def number(self):
        k = self.r.randrange(4)
        return self.r.choice([("n", lambda e: e["n"]), (f"{k}", lambda e: k), ("l.len", lambda e: len(e["l"]))])

    def condition(self):
        r = self.r
        (a, fa), (b, fb), k = self.text(0), self.text(0), r.randrange(1, 9)
        options = [r.randrange(3)] * 3 + [n for n, kind in self.names if kind == "O"]
        way = r.choice(options)
        if isinstance(way, str):
            return f"{way} is None", lambda e: e[way] is None
        if '"' in a or way == 2:
            return f"n % {k + 1} == {k // 2}", lambda e: e["n"] % (k + 1) == k // 2
        if way == 0:
            return f"{a} > {b}", lambda e: fa(e).encode() > fb(e).encode()
        return f"{a}.len > {k}", lambda e: len(fa(e)) > k

    def variables(self, kinds):
        return [n for n, k in self.names if k in kinds and n.startswith("v")]

    def block(self, count, in_loop):
        known = list(self.names)
        self.depth += 1
        out = [self.statement(in_loop) for _ in range(count)]
        self.depth -= 1
        self.names = known
        return "\n".join(o[0] for o in out), lambda e: [o[1](e) for o in out]

    def assigned(self):
        r = self.r
        v = r.choice(self.variables("SOP"))
        kind = dict(self.names)[v]
        t, ft = self.text()
        if kind == "S":
            return f"{v} = {t}", lambda e: e.update({v: ft(e)})
        if kind == "O":
            if r.random() < 0.1:
                return f"{v} = None", lambda e: e.update({v: None})
            return f"{v} = Some({t})", lambda e: e.update({v: ft(e)})
        name = re.fullmatch(r"\w+", t)
        k, fk = (f"{t}.len", lambda e: len(ft(e))) if name and t != "n" else self.number()
        return f"{v} = ({t}, {k})", lambda e: e.update({v: (ft(e), fk(e))})

    def statement(self, in_loop):
        r = self.r
        way = r.random()
        if way < 0.34:
            return self.assigned()
        if way < 0.52 and self.depth < 4:
            c, fc = self.condition()
            a, fa = self.block(r.randrange(1, 3), in_loop)
            if r.random() < 0.4:
                b, fb = self.block(r.randrange(1, 3), in_loop)
                return f"if {c} {{\n{a}\n}} else {{\n{b}\n}}", lambda e: fa(e) if fc(e) else fb(e)
            return f"if {c} {{\n{a}\n}}", lambda e: fa(e) if fc(e) else None
        if way < 0.62:
            t, ft = self.text()
            name = self.fresh("t")
            self.names.append((name, "S"))
            return f"let {name} = {t}", lambda e: e.update({name: ft(e)})
        if way < 0.72:
            t, ft = self.text(0)
            return f"n = (n * 3 + {t}.len) % 1000" if '"' not in t else "n += 1", lambda e: e.update(n=(e["n"] * 3 + len(ft(e))) % 1000 if '"' not in t else e["n"] + 1)
        if way < 0.8:
            t, ft = self.text()
            return f"log.push_str({t})\nlog.push('|')", lambda e: e["log"].append(ft(e) + "|")
        if way < 0.82:
            return "noise(1)", lambda e: None
        if way < 0.84:
            texts = [n for n, k in self.names if k == "S" and n.startswith("t")]
            if texts:
                t, f = r.choice(texts), self.fresh("f")
                return f"let {f} = |k: usize| if k % 2 == 0 {{ {t} }} else {{ after({t}) }}\nlog.push_str({f}(n))\nn += weighed(mut to, {t})", lambda e: (e["log"].append(e[t] if e["n"] % 2 == 0 or len(e[t]) < 2 else e[t][1:]), e.update(n=e["n"] + len(e[t])))
        if way < 0.9 and self.variables("O"):
            o = r.choice(self.variables("O"))
            name = self.fresh("q")
            known = list(self.names)
            self.names.append((name, "S"))
            a, fa = self.block(r.randrange(1, 3), in_loop)
            self.names = known

            def run(e):
                if e[o] is not None:
                    e[name] = e[o]
                    fa(e)

            return f"if {o} is Some({name}) {{\n{a}\n}}", run
        if way < 0.94 and in_loop:
            c, fc = self.condition()
            how, stop = r.choice([("break", Break), ("continue", Continue)])

            def leave(e):
                if fc(e):
                    raise stop

            return f"if {c} {{ {how} }}", leave
        if self.depth < 3:
            return self.loop()
        return self.assigned()

    def items(self):
        r = self.r
        plain = [("{n}!", lambda s: s + "!"), ("{n} {n}", lambda s: s + " " + s), ("k{n.len}", lambda s: f"k{len(s)}"), ("({n})", lambda s: f"({s})")]
        text, f = r.choice(plain)
        text = text.replace("{n", "{x")
        ways = [
            (f'l.iter().map(|x| "{text}")', lambda s: f(s)),
            (f'l.iter().map(|x| if x.len > 2 {{ "long" }} else {{ made("{text}") }})', lambda s: "long" if len(s) > 2 else f(s) + "."),
            (f'l.iter().map(|x| {{ if x.len > 2 {{ return "long" }}; let k = "{text}"; k }})', lambda s: "long" if len(s) > 2 else f(s)),
            (f'l.iter().map(|x| "{text}").peekable()', lambda s: f(s)),
        ]
        return r.choice(ways)

    def loop(self):
        r = self.r
        known = list(self.names)
        name = self.fresh("t")
        way = r.random()

        def turns(e, items, body):
            for x in items:
                e[name] = x
                try:
                    body(e)
                except Continue:
                    continue
                except Break:
                    break

        if way < 0.55:
            it, f = self.items()
            self.names.append((name, "S"))
            a, fa = self.block(r.randrange(1, 5), True)
            self.names = known
            return f"for {name} in {it} {{\n{a}\n}}", lambda e: turns(e, [f(s) for s in e["l"]], fa)
        if way < 0.7:
            self.names.append((name, "S"))
            a, fa = self.block(r.randrange(1, 5), True)
            self.names = known
            return f"for {name} in l {{\n{a}\n}}", lambda e: turns(e, list(e["l"]), fa)
        if way < 0.8:
            a, fa = self.block(r.randrange(1, 4), True)
            return f"for _ in 0..2usize {{\n{a}\n}}", lambda e: turns(e, [0, 0], fa)
        if way < 0.88 and self.variables("S"):
            it, f = self.items()
            v = r.choice(self.variables("S"))
            self.names.append((name, "S"))
            c, fc = self.condition()
            d, fd = self.condition()
            self.names = known
            of, wanted = r.choice([("any", True), ("all", False)])
            got = self.fresh("g")

            def ask(e):
                for s in e["l"]:
                    e[name] = f(s)
                    if fc(e):
                        e[v] = e[name]
                    if fd(e) == wanted:
                        return wanted
                return not wanted

            return f"let {got} = {it.replace('.peekable()', '')}.{of}(|{name}| {{ if {c} {{ {v} = {name} }}; {d} }})\nif {got} {{ log.push('+') }}", lambda e: e["log"].append("+" if ask(e) else "")
        if self.variables("S"):
            it, f = self.items()
            v = r.choice(self.variables("S"))
            pair = r.random() < 0.4
            got = self.fresh("g")
            if pair:
                src = f"let {got} = {it.replace('.peekable()', '')}.fold((\"\", 0), |a, x| if x.len > a.1 {{ (x, x.len) }} else {{ a }})\nlog.push_str(\"{{{got}.0}}{{{got}.1}}\")"
            else:
                src = f"log.push_str({it.replace('.peekable()', '')}.fold(\"\", |a, x| if x > a {{ x }} else {{ a }}))"

            def fold(e):
                best = ""
                for s in e["l"]:
                    x = f(s)
                    if (len(x) > len(best)) if pair else x.encode() > best.encode():
                        best = x
                e["log"].append(best + (str(len(best)) if pair else ""))

            return src, fold
        return self.assigned()

    def whole(self):
        r = self.r
        starts, first = [], {}
        for _ in range(r.randrange(1, 4)):
            v = self.fresh("v")
            kind = r.choice("SSSOP")
            if kind == "S":
                src, val = r.choice([('""', lambda l: ""), ('"start"', lambda l: "start"), ('if l.len > 0 { l[0] } else { "none" }', lambda l: l[0] if l else "none"), ('"{l.len} names"', lambda l: f"{len(l)} names")])
                starts.append(f"var {v} = {src}")
            elif kind == "O":
                src, val = "None", lambda l: None
                starts.append(f"var {v}: Option<str> = None")
            else:
                src, val = '("", 0)', lambda l: ("", 0)
                starts.append(f"var {v} = {src}")
            first[v] = val
            self.names.append((v, kind))
        body, f = self.block(r.randrange(2, 5), False)
        loop, g = self.loop()
        ends = []
        for v, kind in self.names:
            ends.append({"S": f'log.push_str("[{{{v}}}]")', "P": f'log.push_str("[{{{v}.0}}{{{v}.1}}]")', "O": f'if {v} is Some(q) {{ log.push_str("[{{q}}]") }}'}[kind])
        lines = ["var log = String.new()", "var n = 1", *starts, body, loop, "noise(2)", *ends, 'log.push_str("{n}")', "log"]
        text = HEAD + SIGNATURES[self.is_open] + " -> String needs Alloc {\n" + "\n".join(lines) + "\n}\nfn main() needs Out {\n    provide Alloc = Heap {}\n    var to = Page {}\n"
        for l in LISTS:
            text += "    Out.println(run(mut to, [" + ", ".join(f'"{x}"' for x in l) + "]))\n    noise(3)\n"
        said = []
        for l in LISTS:
            e = {"l": l, "n": 1, "log": [], **{v: val(l) for v, val in first.items()}}
            f(e)
            g(e)
            for v, kind in self.names:
                if kind == "S":
                    e["log"].append(f"[{e[v]}]")
                elif kind == "P":
                    e["log"].append(f"[{e[v][0]}{e[v][1]}]")
                elif e[v] is not None:
                    e["log"].append(f"[{e[v]}]")
            said.append("".join(e["log"]) + str(e["n"]))
        return text + "}\n", "\n".join(said) + "\n"


def main():
    if len(sys.argv) < 2:
        sys.exit("usage: kept_texts.py COMPILER [SECONDS] [SEED] [OLDER COMPILER]")
    new = os.path.abspath(sys.argv[1])
    seconds = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else int(time.time())
    old = os.path.abspath(sys.argv[4]) if len(sys.argv) > 4 else None
    KEEP.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="dream-kept-texts-") as home:
        home = pathlib.Path(home)
        filling = compiler_that_fills(new, home / "filling")
        (home / "first.dream").write_text("fn main() {}\n")
        for compiler in filter(None, [filling, new, old]):
            ran(compiler, MODES[0], home / "first.dream")
        ends, counts, bad = time.time() + seconds, collections.Counter(), []

        def work(at):
            if time.time() > ends:
                return
            text, said = Program(seed * 1000003 + at).whole()
            path = home / f"p{at}.dream"
            path.write_text(text)
            first = ran(filling, MODES[0], path)
            if first[0] == "refuses":
                code = re.search(rb"error (E\d+)", first[2])
                is_new = old and ran(old, MODES[0], path)[0] != "refuses"
                how = "crashes" if code is None else "NEWLY refused" if is_new else "refused " + code[1].decode()
                ways = {"filled": first}
            else:
                ways = {"filled": first} | {mode: ran(new, mode, path) for mode in MODES}
                is_right = all(w[0] == 0 and w[1] == said.encode() for w in ways.values())
                is_told = b"W0526" in first[2]
                how = ("right" if is_told else "right, nothing is left") if is_right else "READS WHAT WAS GIVEN BACK" if bytes([FILLED]) in first[1] or "\ufffd".encode() in first[1] else "WRONG"
            counts[how] += 1
            if how.isupper() or how in ("crashes", "NEWLY refused"):
                bad.append(at)
                kept = KEEP / f"{seed}_{at}.dream"
                kept.write_text(text)
                print(f"{how}: {kept}\n    wanted: {said.encode()}\n" + "\n".join(f"    {m}: {w[0]} {(w[2] if w[0] else w[1])[:300]}" for m, w in ways.items()), flush=True)
            path.unlink()

        with cf.ThreadPoolExecutor(since.JOBS) as pool:
            list(pool.map(work, range(seconds * 200)))
        print(f"seed {seed}: {sum(counts.values())} programs", dict(counts.most_common()))
        sys.exit(bool(bad))


if __name__ == "__main__":
    main()
