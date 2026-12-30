import collections
import concurrent.futures
import os
import pathlib
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time

import given_back
os.environ.setdefault("DREAM_VERIFY", "1")

HERE = pathlib.Path(__file__).resolve().parent
QEMU = shutil.which("qemu-aarch64")
ARM = "--target=aarch64-linux"
MODES = {"--debug": 3, "-O": 4, "--small": 2}
LEFT_OUT = (os.environ.get("CASES_WITHOUT") or "").split(",")
KNOWN = """@trusted
use counting.{Counting, ledger}
fn main() needs Out {
    provide Alloc = Counting.new(ledger())
    let p = Alloc.alloc(24, 8)
    p.store(65)
    Alloc.free(p, 24, 8)
    if p.load() == 165 { Out.println("seen as given back") }
    Alloc.free(p, 24, 8)
}
"""
KEPT_SHARE = float(os.environ.get("KEPT_SHARE") or 0.1)
KEPT = [
    "GIVEN(MADE)", "GIVEN(itself(MADE))", "let f0 = Keeps { f: MADE }\nGIVEN(move || { (f0.f)()DONE })", "let f0 = MADE\nGIVEN(move || { f0()DONE })",
    "let f0 = MADE\nGIVEN(f0)", "let f0 = MADE\nGIVEN(f0)", "let f0 = MADE\nlet f0b = move f0\nGIVEN(f0b)", "let f0 = Keeps { f: MADE }\nlet f0b = move f0.f\nGIVEN(f0b)", "let f0 = Keeps { f: MADE }\nlet Keeps { f } = move f0\nGIVEN(f)",
    "for f in [MADE].into_iter() { GIVEN(f) }", "var f0: Vec<_> = Vec.new()\nf0.push(MADE)\nif f0.pop() is Some(f) { GIVEN(f) }", "match Some(MADE) { Some(f) => { GIVEN(f) }, None => {} }", "let f0 = Some(MADE)\nif f0 is Some(f) { GIVEN(f) }",
    "var f0 = Some(MADE)\nif f0.take() is Some(f) { GIVEN(f) }", "let (f0, f0n) = (MADE, 3)\nGIVEN(f0)", "let f0 = itself(MADE)\nGIVEN(f0)", "let f0 = { let f0b = MADE\nmove f0b }\nGIVEN(f0)", "let f0 = Box.new(MADE).unbox()\nGIVEN(f0)",
    "let f0 = MADE\nlet f0b = move || { f0()DONE }\nGIVEN(f0b)", "let f0 = MADE\nGIVEN({ let f0b = move f0\nf0b })", "let f0 = { MADE }\nif k < 90 { GIVEN(f0) }",
]
MORE = """fn itself<F>(move f: F) -> F { move f }
fn all_seen(l: Vec<String>) -> usize { var h = l.len; for s in l { h += look(s) }; h }
fn on_another(f: once fn()) { threads(|mut t| { t.start(|| f()) }) }
fn beside(f: once fn(), g: once fn()) { threads(|mut t| { t.start(|| f()); g() }) }
fn on_two(f: once fn(), g: once fn()) { threads(|mut t| { t.start(|| f()); t.start(|| g()) }) }
fn hands(mut t: Threads<never> from f, f: once fn()) { t.start(f) }
fn hands_on(mut t: Threads<never> from f, f: once fn()) { hands(mut t, f) }
fn got(f: once fn() -> String fails Bad) -> String fails Bad { var o: String? = None; threads(|mut t| { t.start(|| { o = Some(f()?) }) })?; o else { panic("nothing") } }
"""


def as_a_task(text, how):
    out, at = "", 0
    while (start := text.find("GIVEN(", at)) >= 0:
        end, open_ones = start + 6, 1
        while open_ones:
            open_ones += {"(": 1, ")": -1}.get(text[end], 0)
            end += 1
        out += text[at:start] + how.format(text[start + 6 : end - 1])
        at = end
    return out + text[at:]


class Beside(given_back.Ways):
    def __init__(self, r):
        super().__init__(r)
        self.tasks = r.random() < 0.4
        self.inside = 0

    def test(self):
        return self.r.choice(["k == 1", "k > 1", "n % 2 == 0", "n > k", "k == 0"])

    def ends_body(self, fails=False):
        r = self.r
        q = self.name("q")
        ways = ["", "", "", f"if {self.test()} {{ return }}\n", f"let {q} = small({self.r.choice(['k', 'n'])}) else {{ return }}\nseen.add({q})\n"]
        if fails:
            ways += [f"let {q} = checked({r.choice(['k', 'n'])})?\nseen.add({q})\n", "seen.add(checked(k)?)\n"] * 2
        return r.choice(ways)

    def body(self, some, fails=False):
        r = self.r
        parts = []
        if r.random() < 0.3:
            t = self.name("t")
            parts.append(f"let {t} = {self.owned('S')}\n{self.ends_body(fails)}seen.add(look({t}))")
        for v, kind in some:
            x = r.random()
            if x < 0.5:
                parts.append(f"{self.ends_body(fails)}seen.add({self.taken(v, kind)})")
            elif x < 0.6:
                w = self.name("w")
                parts.append(f"let {w} = move {v}\n{self.ends_body(fails)}seen.add({self.looked(w, kind)})")
            elif x < 0.7:
                parts.append(f"if {self.test()} {{ seen.add({self.taken(v, kind)}) }}")
            else:
                parts.append(f"{self.ends_body(fails)}seen.add({self.looked(v, kind)})")
        r.shuffle(parts)
        return "\n".join(parts) + f"\n{self.ends_body(fails)}seen.add(1)"

    def shared_out(self, here):
        r = self.r
        some = r.sample(here, min(len(here), r.choice([0, 1, 1, 2])))
        for o in some:
            here.remove(o)
        half = r.randrange(len(some) + 1)
        leaves = lambda: self.leaves(False) if r.random() < 0.6 else "noise(1)"
        a, b, c = self.name("a"), self.name("b"), self.name("c")
        made = lambda: self.owned("S")
        after = "" if self.ends != "fails" else "?"
        x = 11 if r.random() < KEPT_SHARE else r.choice([k for k in range(16) if str(k) not in LEFT_OUT])
        if x == 0:
            return f"threads(|mut t| {{\nt.start(|| {{\n{self.body(some[:half])}\n}})\n{self.ends_body()}t.start(|| {{\n{self.body(some[half:])}\n}})\n}})"
        if x == 1:
            how = after or f" catch {{ _ => {{ {self.leave()} }} }}"
            return f"threads(|mut t| {{\nt.start(|| {{\nseen.add(checked({r.choice(['k', 'n'])})?)\n{self.body(some[:half], True)}\n}})\n{self.ends_body()}t.start(|| {{\n{self.body(some[half:])}\n}})\n}}){how}"
        if x == 2:
            return f"{r.choice(['on_another', 'on_another', 'onced_here'])}(|| {{\n{self.body(some)}\n}})"
        if x == 3:
            return f"{r.choice(['on_two', 'beside'])}(|| {{\n{self.body(some[:half])}\n}}, || {{\n{self.body(some[half:])}\n}})"
        if x == 4:
            kept = r.choice([f"total += all_seen({a}.end())", f"total += {a}.read(|l| all_seen(l))", f"let {b} = {a}.end()\n{leaves()}\ntotal += all_seen({b})", "total += 1"])
            return f"let {a}: Lock<Vec<String>> = Lock.new([{made()}])\nthreads(|mut t| {{\nfor i in 0..{r.choice([1, 2, 4])}usize {{ t.start(|| {{ let x = made(\"i{{i}}\"); {a}.change(|mut l| {{ if l.len > 40 {{ return }}; l.push(move x) }}) }}) }}\n{a}.change(|mut l| {{ l.push({made()}) }})\n}})\n{leaves()}\n{kept}"
        if x == 5:
            count = r.choice([2, 5, 9])
            less = r.choice([0, 0, 1])
            return f"let {a}: Lock<Vec<String>> = Lock.new([])\nthreads(|mut t| {{\nt.start(|| {{ for i in 0..{count}usize {{ let x = made(\"p{{i}}\"); {a}.change(|mut l| l.push(move x)) }} }})\nt.start(|| {{ for i in 0..{count - less}usize {{ if {a}.change_when(|l| l.len > 0, |mut l| l.pop()) is Some(y) {{ seen.add({'1 + y.len' if less or r.random() < 0.3 else 'takes(move y)'}) }} }} }})\n}})\n{leaves()}\ntotal += {a}.read(|l| l.len)"
        if x == 6:
            return f"var {a}: String? = None\nvar {b} = {made()}\nthreads(|mut t| {{\nt.start(|| {{ {self.ends_body()}{a} = Some({made()}) }})\nt.start(|| {{ {self.ends_body()}{b} = {made()} }})\n}})\n{leaves()}\ntotal += takes_maybe(move {a}) + look({b})"
        if x == 7:
            how = after or f" catch {{ _ => {{ {self.leave()} }} }}"
            return f"let {a} = got(|| {{ let x = {made()}; let q = checked({r.choice(['k', 'n'])})?; if q == 0 {{ return {made()} }}; x }}){how}\n{leaves()}\ntotal += look({a})"
        if x == 8:
            how = after or f" catch {{ _ => {{ {self.leave()} }} }}"
            return f"let {a} = Lock.new({made()})\ntotal += {a}.change(|mut l| {{ let x = made(\"new\"); let q = checked({r.choice(['k', 'n'])})?; l = move x; q }}){how}\n{leaves()}\ntotal += {r.choice([f'takes({a}.end())', f'{a}.read(|l| look(l))'])}"
        if x == 9:
            how = after or f" catch {{ _ => {{ {self.leave()} }} }}"
            return f"let {a}: Once<String> = Once.new()\nthreads(|mut t| {{ for i in 0..3usize {{ t.start(|| {{ seen.add(look({a}.get(|| {made()}))) }}) }} }})\n{leaves()}\nlet {b}: Once<String> = Once.new()\ntotal += look({b}.get(|| {{ let x = {made()}; if checked(k)? == 0 {{ return {made()} }}; x }}){how})"
        if x == 10:
            each = r.choice([f"let {b}: Vec<String> = {a}.par_map(|s| made(s))\n{leaves()}\ntotal += looks({b})", f"{a}.par_each(|s| {{ {self.ends_body()}seen.add(look(s)) }})", f"{a}.par_change(|mut s| {{ {self.ends_body()}s = made(s) }})", f"total += ({a}.par_reduce(|s| look(s), |x, y| x + y) else {{ 5 }})", f"let {b} = {a}.par_reduce(|s| made(s), |x, y| if x.len < y.len {{ x.clone() }} else {{ y.clone() }}) else {{ {self.leave()} }}\ntotal += {b}.len"])
            return f"var {a} = {self.owned('L')}\n{leaves()}\n{each}\ntotal += looks({a})"
        if x == 11:
            work = f"{self.ends_body()}let _ = seen.add({r.choice(['takes(move ' + a + ')', 'look(' + a + ')'])})"
            return self.handed_on("threads(|mut t| {{\n{}\n}})", "t.start", a, work, True)
        if x == 12:
            return f"threads(|mut t| {{\nlet {a} = {made()}\nt.start(|| {{ let {b} = {made()}; threads(|mut u| {{ u.start(|| {{ seen.add(look({b})) }}); u.start(|| {{\n{self.body(some)}\n}}) }}) }})\n{self.ends_body()}seen.add({a}.len)\n}})"
        if x == 13:
            return f"let {a} = Lock.new({self.owned('L')})\nthreads(|mut t| {{\nfor i in 0..3usize {{ t.start(|| {{ let x = {a}.change(|mut l| l.pop()); if x is Some(y) {{ seen.add(look(y)) }} }}) }}\n}})\ntotal += {a}.end().len"
        if x == 14:
            return f"let {a} = Lock.new({self.owned('O')})\nthreads(|mut t| {{\nfor i in 0..3usize {{ t.start(|| {{ let x = {a}.change(|mut l| l.take()) else {{ return }}; {self.ends_body()}seen.add(takes(move x)) }}) }}\n}})\ntotal += {a}.read(|l| if l is Some(_) {{ 1 }} else {{ 0 }})"
        return f"{{\nlet {a} = {made()}\nprovide Alloc = OwnHeap {{}}\nlet {b} = {made()}\nthreads(|mut t| t.start(|| {{\nprovide Alloc = {r.choice(['OwnHeap', 'OwnArena'])} {{}}\nlet {c} = {made()}\n{self.ends_body()}seen.add(look({a}) + look({b}) + takes(move {c}))\n}}))\n{leaves()}\n}}"

    def handed_on(self, around, call, a, work, on_a_thread):
        r = self.r
        f = self.name("f")
        way = r.choice(KEPT if "named" not in LEFT_OUT else KEPT[:4])
        given = r.choice([call + "(", "hands(mut t, ", "hands_on(mut t, "]) if on_a_thread else call + "("
        if call == "Io.spawn":
            t = self.name("t")
            way = as_a_task(way, r.choice(["{{{{ let T = Io.spawn({})\nseen.add(Io.wait(move T)) }}}}", "{{{{ let T = Io.spawn({})\nnoise(3)\nIo.yield() catch {{{{ _ => {{{{}}}} }}}}\nseen.add(Io.wait(move T)) }}}}", "{{{{ let T = Io.spawn({})\nIo.cancel(T)\nseen.add(Io.wait(move T)) }}}}", "{{{{ let T = Io.spawn({})\nlet Tb = Io.spawn(|| {{{{ Io.yield() catch {{{{ _ => {{{{}}}} }}}}; 1 }}}})\nseen.add(Io.wait(move Tb) + Io.wait(move T)) }}}}"]).replace("{{{{", "{{").replace("}}}}", "}}").replace("T", t))
        begun = way.replace("GIVEN(", given).replace("DONE", "" if on_a_thread else "?").replace("MADE", f"move || {{ {work} }}").replace("f0", f)
        text = self.owned("S")
        turn = r.choice([
            f"for {a} in {self.owned('L')}.into_iter() {{ {begun} }}", f"for i in 0..3usize {{ let {a} = {text}\n{begun} }}", f"for {a}s in {self.owned('L')} {{ let {a} = {a}s.clone()\n{begun} }}",
            f"{{ let {a} = {text}\n{begun} }}\n{{ let {a} = {text}\n{begun} }}", f"if {self.test()} {{ let {a} = {text}\n{begun} }}\nlet {a}n = {self.owned('S')}\nseen.add({a}n.len)",
            f"match k {{ 1 => {{ let {a} = {text}\n{begun} }}, _ => {{ let ({a}, {a}n) = ({text}, {self.owned('S')})\n{begun}\nseen.add({a}n.len) }} }}", f"if maybe(\"ab\") is Some({a}o) {{ let {a} = {a}o.clone()\n{begun} }}\nseen.add({self.owned('L')}.len)",
        ])
        return around.format(turn)

    def in_tasks(self, here):
        r = self.r
        some = r.sample(here, min(len(here), r.choice([0, 1, 1])))
        for o in some:
            here.remove(o)
        a, b, c = self.name("a"), self.name("b"), self.name("c")
        made = lambda: self.owned("S")
        stops = lambda: r.choice(["", "", f"if {self.test()} {{ break }}\n", f"if {self.test()} {{ {a}.close(); break }}\n"])
        leave = r.choice(["seen.add(3)", self.leave()])
        leaves = lambda: self.leaves(False) if r.random() < 0.6 else "noise(1)"
        io = r.choice(["TaskIo.new()"] * 3 + ["TaskIo.with_fake_time()"])
        x = r.choice([8, 10]) if r.random() < KEPT_SHARE else r.choice([k for k in range(11) if f"t{k}" not in LEFT_OUT])
        if x <= 2:
            count, room = r.choice([1, 3, 6]), r.choice([1, 2, 8])
            sent = r.choice([made(), "move x"])
            work = f"Io.both(\n|| {{ for i in 0..{count}usize {{ let x = {made()}\n{stops()}{a}.send({sent})? }}\n{a}.close() }},\n|| {{ while {a}.receive()? is Some(y) {{ {stops()}seen.add({r.choice(['takes(move y)', 'look(y)'])}) }} }}\n) catch {{ _ => {{ {leave} }} }}"
            return f"{{\nprovide Io = {io}\nlet {a}: Channel<String> = Channel.new({room})\n{work}\n{leaves()}\n{r.choice(['', f'{a}.close()', f'if {a}.receive_now() is Some(y) {{ seen.add(y.len) }}'])}\n}}"
        if x == 3:
            return f"{{\nprovide Io = {io}\nlet {a} = Io.spawn(|| {{\nonced_here(|| {{\n{self.body(some)}\n}})\n{made()} }})\n{leaves()}\nlet {b} = Io.wait(move {a})\n{leaves()}\nseen.add(look({b}))\n}}"
        if x == 4:
            return f"{{\nprovide Io = {io}\nIo.scope(|mut t| {{\nt.spawn(|| {{\n{self.body(some)}\n}})\nt.spawn(|| {{ let x = {made()}; Io.yield()?; seen.add(look(x)) }})\n}}) catch {{ _ => {{ {leave} }} }}\n{leaves()}\n}}"
        if x == 5:
            return f"{{\nprovide Io = {io}\nlet {a} = Io.map({self.owned('L')}, 2, |s| {{ let x = made(s); Io.yield()?; {self.r.choice(['x', 'made(x)'])} }}) catch {{ _ => {{ {self.leave()} }} }}\n{leaves()}\nseen.add(looks({a}))\n}}"
        if x == 6:
            return f"{{\nprovide Io = {io}\nlet {a}: Channel<String> = Channel.new(4)\nlet {b} = Io.within(Duration {{ nanos: {r.choice([1, 20])}000000 }}, || {{ let x = {made()}; {a}.send(made(\"in\")) catch {{ _ => {{}} }}; {r.choice([f'{a}.receive()?', f'{a}.receive()?; {a}.receive()?'])}; look(x) }}) catch {{ _ => {{ {self.leave()} }} }}\n{leaves()}\nif {b} is Some(q) {{ seen.add(q) }}\n}}"
        if x == 7:
            return f"{{\nprovide Io = {io}\nlet {a} = Io.spawn(|| {{ let x = {made()}; let {c}: Channel<String> = Channel.new(1); if {c}.receive()? is Some(y) {{ seen.add(y.len) }}; look(x) }})\nIo.yield() catch {{ _ => {{}} }}\nIo.cancel({a})\nlet {b} = Io.wait(move {a}) catch {{ _ => 4 }}\n{leaves()}\nseen.add({b})\n}}"
        if x == 8:
            work = f"Io.yield()?\n{self.ends_body()}let _ = seen.add({r.choice(['takes(move ' + a + ')', 'look(' + a + ')'])})"
            return f"{{\nprovide Io = {io}\n" + self.handed_on(f"Io.scope(|mut t| {{{{\n{{}}\n}}}}) catch {{{{ _ => {{{{ {leave} }}}} }}}}", "t.spawn", a, work, False) + "\n}"
        if x == 10:
            work = f"{r.choice(['', 'Io.yield() catch {{ _ => {{}} }}'.replace('{{', '{').replace('}}', '}')])}\n{r.choice(['', f'if {self.test()} {{ return 2 }}'])}\n{r.choice(['takes(move ' + a + ')', 'look(' + a + ')', a + '.len'])}"
            return f"{{\nprovide Io = {io}\n" + self.handed_on("{}", "Io.spawn", a, work, True) + "\n}"
        return f"{{\nprovide Io = {io}\nlet {a}: Channel<Vec<String>> = Channel.new(3)\n{a}.send({self.owned('L')}) catch {{ _ => {{ {self.leave()} }} }}\n{a}.send({self.owned('L')}) catch {{ _ => {{}} }}\n{leaves()}\nlet {b} = {a}.receive() catch {{ _ => {{ {self.leave()} }} }}\nif {b} is Some(y) {{ seen.add(looks(y)) }}\n{r.choice(['', self.leaves(False)])}\n}}"

    def step(self, here, d, in_loop):
        r = self.r
        if r.random() < 0.4:
            return self.in_tasks(here) if self.tasks and r.random() < 0.7 else self.shared_out(here)
        return super().step(here, d, in_loop)

    def program(self):
        self.ends = self.r.choice(["?", "fails", "fails", "plain", "plain"])
        text = super().program()
        text = text.replace("use std.lock.Lock\n", "use counting.{Counting, ledger}\nuse std.alloc.{SharedArena, SharedHeap}\nuse std.lock.{Lock, Once}\nuse std.sync.Atomic\nuse std.task.{Channel, TaskIo}\nuse std.time.Duration\n").replace("fn small(k: usize)", MORE + "fn onced_here(f: once fn()) { f() }\nfn small(k: usize)", 1)
        text = text.replace("for b in s.bytes() { h", "for b in s.bytes() { if b > 127 { panic(\"reads what was given back\") }; h", 1)
        at = text.index("fn ways(")
        head, body, main = text[:at], text[at:text.index("fn main()")], text[text.index("fn main()"):]
        body = body.replace("needs Alloc", "needs shared Alloc").replace("ways(k: usize, n: usize)", "ways(k: usize, n: usize, seen: view Atomic<usize>)")
        body = body.replace("provide Alloc = Heap {}", "provide Alloc = SharedHeap {}").replace("provide Alloc = Arena {}", "provide Alloc = SharedArena.new()").replace("Own", "")
        body = body.replace("\nSome(total)\n}\n", "\nSome(total + seen.load())\n}\n").replace("\ntotal\n}\n", "\ntotal + seen.load()\n}\n")
        main = main.replace("ways(k, n)", "ways(k, n, seen)").replace("        let r = ", "        let seen = Atomic.new(0usize)\n        let r = ")
        main = re.sub(r"provide Alloc = \w+ \{\}", "provide Alloc = Counting.new(ledger())", main)
        return head + body + main


def finished(command, folder, seconds=60):
    try:
        p = subprocess.run(command, cwd=folder, capture_output=True, stdin=subprocess.DEVNULL, timeout=seconds, env={**os.environ, "DREAM_DIAGNOSTICS": "text", "DREAM_WAITS_FOR_STD": "1"})
    except subprocess.TimeoutExpired:
        return "no end", b"", b""
    return p.returncode, p.stdout, p.stderr


def told_by_the_ledger(ended):
    code, out, said = ended
    return code, out, said.replace(b"handed out again or already has back", b"was given back twice")


def ran(dream, way, path, times=1):
    out = f"{path.stem}-{way[0].strip('-')}"
    built = finished([dream, "build", "--no-cache", "-j1", "--accept-assume", *way, "-o", out, path.name], path.parent)
    if built[0]:
        return [("refused", b"", built[2])]
    seen = [told_by_the_ledger(finished([*[QEMU] * (ARM in way), f"./{out}"], path.parent, 30)) for _ in range(times)]
    (path.parent / out).unlink()
    return seen


def judged(made, dream, seed, home, more):
    folder = home / str(seed)
    folder.mkdir()
    path = folder / "main.dream"
    shutil.copy(HERE / "counting.dream", folder / "counting.dream")
    path.write_text(made(random.Random(seed)).program())
    all = [("--debug", x) for x in ran(dream, ["--debug", *more], path, MODES["--debug"])]
    first = all[0][1]
    if first[0] == "refused":
        code = re.search(rb"error\[(E\d+)", first[2])
        if not code:
            return "WRONG: the compiler stops", seed, first[2].decode(errors="replace")[-300:]
        shutil.rmtree(folder)
        return f"refused {code[1].decode()}", seed, first[2].decode(errors="replace")
    for way in list(MODES)[1:]:
        all += [(way, x) for x in ran(dream, [way, *more], path, MODES[way])]
    for way, x in all:
        if x[0] == 101 and b"every task is waiting" in x[2] and first[0] == 101:
            continue
        if x[0] == 101 and b"given back twice" in x[2]:
            return "WRONG: given back twice", seed, way
        if b"not what it should be" in x[2]:
            return "WRONG: not what it should be", seed, way
        if b"reads what was given back" in x[2] or bytes([165]) in x[1] or bytes([201]) in x[1] or b"\xef\xbf\xbd" in x[1]:
            return "WRONG: reads what was given back", seed, way
        if x[0] != 0:
            return f"WRONG: ends with {x[0]}", seed, f"{way}: {x[2][-300:].decode(errors='replace')}"
        if first[0] != 0 or x[1] != first[1]:
            return "WRONG: differs", seed, f"{way}: {first[1][:200]} | {x[1][:200]}"
    shutil.rmtree(folder)
    return "stops by itself" if first[0] else "right", seed, ""


def knows(dream, home, more):
    folder = home / "known"
    folder.mkdir(exist_ok=True)
    shutil.copy(HERE / "counting.dream", folder / "counting.dream")
    path = folder / "main.dream"
    path.write_text(KNOWN)
    for way, times in MODES.items():
        for code, out, said in ran(dream, [way, *more], path, times):
            if code != 101 or b"seen as given back" not in out or b"given back twice" not in said:
                sys.exit(f"a second free is not seen with {way}: {code} {out} {said.decode(errors='replace')[-600:]}")
    shutil.rmtree(folder)


def main(made):
    if len(sys.argv) < 2:
        sys.exit(f"usage: {pathlib.Path(sys.argv[0]).name} COMPILER [SECONDS] [SEED]")
    dream = str(pathlib.Path(sys.argv[1]).resolve())
    seconds, seed = float(sys.argv[2]) if len(sys.argv) > 2 else 60, int(sys.argv[3]) if len(sys.argv) > 3 else random.randrange(1 << 30)
    home = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-shared-out-"))
    home.mkdir(parents=True, exist_ok=True)
    more = [ARM] if os.environ.get("ON_ARM") else []
    jobs, count = int(os.environ.get("JOBS") or os.cpu_count()), int(os.environ.get("PROGRAMS") or 1 << 60)
    knows(dream, home, more)
    counts, until, next_seed, wrong = collections.Counter(), time.time() + seconds, seed, 0
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        waiting = set()
        while waiting or time.time() < until and next_seed < seed + count:
            while len(waiting) < 2 * jobs and time.time() < until and next_seed < seed + count:
                waiting.add(pool.submit(judged, made, dream, next_seed, home, more))
                next_seed += 1
            done, waiting = concurrent.futures.wait(waiting, return_when=concurrent.futures.FIRST_COMPLETED)
            for x in done:
                what, at, said = x.result()
                counts[what] += 1
                wrong += what.startswith("WRONG")
                if what.startswith("WRONG") or os.environ.get("SHOW_REFUSED") and what.startswith("refused"):
                    print(f"{what} {home}/{at}: {said}", flush=True)
    print(f"seed {seed}: " + ", ".join(f"{n} {what}" for what, n in counts.most_common()))
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main(Beside)
