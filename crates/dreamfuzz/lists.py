import collections
import concurrent.futures
import os
import pathlib
import random
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-lists-"))
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug --release --small --interp").split()
FUNCTIONS = 24
BITS = {"i64": 64, "i32": 32, "i16": 16, "u8": 8}


def cut(x, ty="i64"):
    x &= (1 << BITS[ty]) - 1
    return x - (1 << BITS[ty]) if ty[0] == "i" and x >> BITS[ty] - 1 else x


class View:
    def __init__(self, items, start, end):
        self.items, self.start, self.len = items, start, end - start

    def __getitem__(self, k):
        assert 0 <= k < self.len
        return self.items[self.start + k]

    def __setitem__(self, k, x):
        assert 0 <= k < self.len
        self.items[self.start + k] = x

    def part(self, a, b):
        assert 0 <= a <= b <= self.len
        return View(self.items, self.start + a, self.start + b)


class List:
    def __init__(self, items):
        self.items = list(items)

    @property
    def len(self):
        return len(self.items)

    def view(self):
        return View(self.items, 0, len(self.items))


class Box:
    def __init__(self, n, items):
        self.n, self.list = n, List(items)


class State:
    pass


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.dream, self.model, self.calls = [], [], []
        self.at = 0
        self.names = 0
        for k in range(FUNCTIONS):
            self.case(k)

    def line(self, dream, model=None):
        self.dream.append("    " * self.at + dream)
        for m in [dream] if model is None else [model] if isinstance(model, str) else model:
            self.model.append("    " * self.at + m)

    def end(self):
        self.at -= 1
        self.dream.append("    " * self.at + "}")

    def name(self, word):
        self.names += 1
        return f"{word}{self.names}"

    def where(self, turns):
        t = self.r.choice(turns)
        c = self.r.randint(1, 5)
        return self.r.choice([t, t, f"({t} + {c})", f"({t} * {c})", f"({t} / {c + 1})", f"({t} % {c + 1})", f"(({t} * 5) % 7)", str(c - 1)])

    def place(self, k):
        return k.replace("/", "//")

    def number(self, cx, deep=2):
        r = self.r
        if deep == 0 or r.random() < 0.3:
            pick = r.random()
            if pick < 0.35:
                return "total", "total"
            if pick < 0.55:
                t = r.choice(cx.turns)
                return f"{t} as i64", t
            if pick < 0.7 and cx.record:
                return r.choice([("s.a", "s.a"), ("s.b", "s.b"), ("s.log.len as i64", "s.log.len"), ("s.xs.len as i64", "s.xs.len")][:3 if cx.taken else 4])
            c = r.choice([1, 2, 3, 7, -1, 255, 65537])
            return f"{c}", f"({c})"
        (a, x), (b, y) = self.number(cx, deep - 1), self.number(cx, deep - 1)
        op, by = r.choice([("+%", "+"), ("+%", "+"), ("-%", "-"), ("*%", "*"), ("^", "^"), ("&", "&")])
        return f"({a} {op} {b})", f"cut({x} {by} {y})"

    def spot(self, cx, p):
        k = self.r.choice(["0", "0", "0", f"{p}.len - 1", "1", "2", "K"])
        if k == "K":
            k = f"{self.where(cx.turns)} % {p}.len"
        least = {"1": 1, "2": 2}.get(k, 0)
        return f"{p}.len > {least}", k, self.place(k)

    def act(self, cx, places):
        r = self.r
        p, q = r.choice(places), r.choice(places)
        ty = cx.ty
        kind = r.randrange(11)
        if kind <= 2:
            c, k, m = self.spot(cx, p)
            a, x = self.number(cx)
            op, by = r.choice([("+%", "+"), ("*%", "*"), ("^", "^"), ("-%", "-")])
            self.line(f"if {c} {{ {p}[{k}] = ({p}[{k}] as i64 {op} {a}) as {ty} }}", f"if {c}: {p}[{m}] = cut({p}[{m}] {by} {x}, '{ty}')")
        elif kind <= 5:
            c, k, m = self.spot(cx, p)
            self.line(f"if {c} {{ total = total *% 3 +% {p}[{k}] as i64 }}", f"if {c}: total = cut(total * 3 + {p}[{m}])")
        elif kind == 6:
            c, k, m = self.spot(cx, p)
            a, x = self.number(cx, 1)
            self.line(f"if {c} {{ {p}[{k}] = {a} as {ty} }}", f"if {c}: {p}[{m}] = cut({x}, '{ty}')")
        elif kind == 7:
            j = self.name("j")
            a, x = self.number(cx, 1)
            self.line(f"for ({j}, mut x) in {p}.iter_mut().enumerate() {{ x = (x as i64 +% {a} ^ {j} as i64) as {ty} }}", f"for {j} in range({p}.len): {p}[{j}] = cut(({p}[{j}] + {x}) ^ {j}, '{ty}')")
        elif kind == 8 and p != q:
            j = self.name("j")
            back = r.random() < 0.3
            k = f"{q}.len - 1 - {j}" if back else j
            op, by = r.choice([("+%", "+"), ("^", "^"), ("-%", "-")])
            first = f"{p}[{j}] {op} " if r.random() < 0.6 else ""
            self.line(f"for {j} in 0..{p}.len.min({q}.len) {{ {p}[{j}] = {first}{q}[{k}] }}", f"for {j} in range(min({p}.len, {q}.len)): {p}[{j}] = cut({first.replace(op, by)}{q}[{k}], '{ty}')")
        elif kind == 9:
            k = self.where(cx.turns)
            self.line(f"if {p}.at({k}) is Some(v) {{ total = total ^ v as i64 }}", f"if {self.place(k)} < {p}.len: total = cut(total ^ {p}[{self.place(k)}])")
        else:
            j = self.name("j")
            c = r.choice([0, 1, 5, 40])
            leave = r.random() < 0.4
            self.line(f"for {j} in 0..{p}.len {{", f"for {j} in range({p}.len):")
            self.at += 1
            self.line(f"total = total *% 5 +% {p}[{j}] as i64", f"total = cut(total * 5 + {p}[{j}])")
            if leave:
                self.line(f"if total & 63 == {c} {{ break }}", f"if total & 63 == {c}: break")
            elif r.random() < 0.4:
                self.line(f"{p}[{j}] = total as {ty}", f"{p}[{j}] = cut(total, '{ty}')")
            self.end()

    def step(self, name, ty):
        r = self.r
        cx = State()
        cx.ty, cx.turns, cx.record, cx.taken = ty, ["i"], False, False
        self.dream.append(r.choice(["", "", "@noinline\n"]) + f"fn {name}(mut low: [{ty}], mut high: [{ty}], i: usize, was: i64) -> i64 {{")
        self.model.append(f"def {name}(low, high, i, was):")
        self.at += 1
        self.line("var total = was", "total = was")
        for _ in range(r.randint(2, 4)):
            self.act(cx, ["low", "high"])
            if r.random() < 0.08:
                c = r.choice([1, 5, 9])
                self.line(f"if total & 31 == {c} {{ return total }}", f"if total & 31 == {c}: return total")
        self.line("total", "return total")
        self.end()

    def group(self, cx):
        r = self.r
        source = r.choice(["cells", "cells", "s.xs", "row", "box"])
        cx.taken = source == "s.xs"
        whole = {"cells": "cells", "s.xs": "s.xs.view()"}.get(source)
        text = source
        if whole is None:
            at = self.name("r")
            many, text = ("s.rows", f"s.rows[{at}]") if source == "row" else ("s.boxes", f"s.boxes[{at}].list")
            k = self.where(cx.turns)
            self.line(f"let {at} = {k} % {many}.len", f"{at} = {self.place(k)} % len({many})")
            whole = f"{text}.view()"
        places = []

        def split(text, whole):
            low, high, at = self.name("low"), self.name("high"), self.where(cx.turns)
            whole_name = self.name("w")
            self.line(f"let (mut {low}, mut {high}) = {text}.split_at_mut({at} % ({text}.len + 1))", [f"{whole_name} = {whole}", f"{low}, {high} = {whole_name}.part(0, {self.place(at)} % ({whole_name}.len + 1)), {whole_name}.part({self.place(at)} % ({whole_name}.len + 1), {whole_name}.len)"])
            return [low, high]

        way = r.randrange(10)
        if way < 7:
            places = split(text, whole)
            if r.random() < 0.25:
                k = r.randrange(2)
                places[k:k + 1] = split(places[k], places[k])
        elif way < 9:
            part, a, b, w = (self.name(x) for x in ["part", "a", "b", "w"])
            k, n = self.where(cx.turns), self.where(cx.turns)
            self.line(f"let {a} = {k} % ({text}.len + 1)", f"{w} = {whole}; {a} = {self.place(k)} % ({w}.len + 1)")
            self.line(f"let {b} = {a} + {n} % ({text}.len - {a} + 1)", f"{b} = {a} + {self.place(n)} % ({w}.len - {a} + 1)")
            self.line(f"let {part} = mut {text}[{a}..{b}]", f"{part} = {w}.part({a}, {b})")
            places = [part]
        else:
            w = self.name("w")
            self.model.append("    " * self.at + f"{w} = {whole}")
            keep = len(self.model)
            places = [text]
            self.act(cx, places)
            self.model[keep:] = [m.replace(text + ".", w + ".").replace(text + "[", w + "[") for m in self.model[keep:]]
            return
        steps = r.randint(1, 3)
        for _ in range(steps):
            if len(places) > 1 and r.random() < 0.45:
                low, high = r.sample(places, 2)
                f = r.choice(cx.steps)
                i = r.choice(cx.turns)
                self.line(f"total = {f}(mut {low}, mut {high}, {i}, total)", f"total = {f}({low}, {high}, {i}, total)")
            else:
                self.act(cx, places)

    def head(self, cx):
        r = self.r
        cx.taken = False
        kind = r.randrange(6)
        if kind == 0:
            self.line("total +%= s.log.len as i64 +% s.xs.len as i64", "total = cut(total + s.log.len + s.xs.len)")
        elif kind == 1:
            self.line("if s.log.len > 0 { total +%= s.log[0] }", "if s.log.len > 0: total = cut(total + s.log.items[0])")
        elif kind == 2:
            k = self.where(cx.turns)
            self.line(f"total +%= s.xs[{k} % s.xs.len] as i64", f"total = cut(total + s.xs.items[{self.place(k)} % s.xs.len])")
        elif kind == 3:
            self.line("total +%= s.a *% s.b +% s.xs.len as i64", "total = cut(total + s.a * s.b + s.xs.len)")
        elif kind == 4:
            k = self.where(cx.turns)
            self.line(f"total ^= s.boxes[{k} % s.boxes.len].n", f"total = cut(total ^ s.boxes[{self.place(k)} % len(s.boxes)].n)")
        else:
            a, x = self.number(cx)
            self.line(f"s.b = {a}", f"s.b = {x}")

    def rare(self, cx):
        r = self.r
        t = cx.turns[-1]
        c = r.choice([(f"{t} == 5",) * 2, (f"{t} % 8 == 7",) * 2, (f"{t} == 0",) * 2, ("total & 15 == 3",) * 2, ("s.log.len == s.log.cap && s.log.len < 40", None), (f"{t} % 3 == 1",) * 2])
        if c[1] is None:
            c = ("s.log.len & 3 == 0 && s.log.len < 40",) * 2 if r.random() < 0.5 else (f"{t} & 3 == 2",) * 2
        self.line(f"if {c[0]} {{ grow(mut s, {t}) }}", f"if {c[1].replace('&&', 'and').replace('total & 15 ==', '(total & 15) ==').replace('s.log.len & 3 ==', '(s.log.len & 3) ==').replace(f'{t} & 3 ==', f'({t} & 3) ==')}: grow(s, {t})")

    def body(self, cx, deep):
        r = self.r
        for _ in range(r.randint(0, 2)):
            self.head(cx)
        rare = r.random() < 0.8
        first = rare and r.random() < 0.3
        if first:
            self.rare(cx)
        if deep and r.random() < 0.35:
            if r.random() < 0.5:
                self.group(cx)
            j = self.name("k")
            n = r.randint(1, 6)
            end = r.choice([str(n), str(n), f"{cx.turns[-1]} % {n + 1}"])
            self.line(f"for {j} in 0..{end}{'usize' if end.isdigit() else ''} {{", f"for {j} in range({end}):")
            self.at += 1
            cx.turns.append(j)
            self.body(cx, False)
            cx.turns.pop()
            self.end()
        for _ in range(r.randint(1, 2)):
            self.group(cx)
        if r.random() < 0.2:
            c = r.choice([3, 8, 20])
            way = r.choice(["break", "continue", "return total"])
            self.line(f"if total & 31 == {c} {{ {way} }}", f"if total & 31 == {c}: {way}")
        if rare and not first:
            self.rare(cx)

    def case(self, k):
        r = self.r
        ty = r.choice(["i64", "i64", "i32", "i16", "u8"])
        steps = [f"step{k}{x}" for x in "ab"]
        for s in steps:
            self.step(s, ty)
        self.dream.append(f"struct Box{k} {{ n: i64, list: Vec<{ty}> }}\nstruct S{k} {{ xs: Vec<{ty}>, log: Vec<i64>, a: i64, b: i64, rows: Vec<Vec<{ty}>>, boxes: Vec<Box{k}> }}")
        self.dream.append(f"@noinline\nfn grow{k}(mut s: S{k}, i: usize)\n    needs Alloc\n{{\n    s.log.push(i as i64)\n    s.xs.push(7)\n    s.a +%= 1\n    s.b +%= 2\n    let at = i % s.rows.len\n    s.rows[at].push(i as {ty})\n    if s.rows.len < 6 {{ s.rows.push([3, 1]) }}\n    if s.boxes.len < 5 {{ s.boxes.push(Box{k} {{ n: i as i64, list: [2, 4, 6] }}) }}\n}}")
        self.model.append(f"def grow{k}(s, i):\n    s.log.items.append(i); s.xs.items.append(7); s.a = cut(s.a + 1); s.b = cut(s.b + 2)\n    s.rows[i % len(s.rows)].items.append(cut(i, '{ty}'))\n    if len(s.rows) < 6: s.rows.append(List([3, 1]))\n    if len(s.boxes) < 5: s.boxes.append(Box(i, [2, 4, 6]))")
        given = r.random() < 0.5
        ending = f", f: fn(mut [{ty}], mut [{ty}], usize, i64) -> i64, g: fn(mut [{ty}], mut [{ty}], usize, i64) -> i64" if given else ""
        cx = State()
        cx.ty, cx.turns, cx.record, cx.steps = ty, ["i"], True, ["f", "g"] if given else steps
        at = len(self.dream)
        self.dream.append(f"@noinline\nfn run{k}(mut s: S{k}, mut cells: [{ty}], n: usize{ending}) -> i64\n    needs Alloc\n{{")
        self.model.append(f"def run{k}(s, cells, n{', f, g' if given else ''}):")
        self.at += 1
        self.line("var total = 0i64", ["total = 0", f"grow = grow{k}"])
        self.line("for i in 0..n {", "for i in range(n):")
        self.at += 1
        self.body(cx, True)
        self.end()
        self.line("total", "return total")
        self.end()
        self.dream[at + 1:] = [x.replace("grow(", f"grow{k}(") for x in self.dream[at + 1:]]
        cells = [cut(r.choice([10 * j, -j, 1 << j, 77]), ty) for j in range(r.choice([0, 1, 2, 5, 17, 18, 40]))]
        xs, log = [1, 2, 3][:r.randint(1, 3)], [5] * r.randrange(2)
        rows, boxes = [[1, 2, 3, 4, 5], [6], []][:r.randint(1, 3)], [(1, [9, 8, 7]), (2, [])][:r.randint(1, 2)]
        n = r.choice([0, 1, 6, 9, 12, 17, 33])
        more = "".join(f", {x}" for x in (steps if r.random() < 0.7 else steps[::-1])) if given else ""
        self.calls.append((k, ty, cells, xs, log, rows, boxes, n, more))

    def text(self):
        out = ["\n".join(self.dream)]
        main = []
        for k, ty, cells, xs, log, rows, boxes, n, more in self.calls:
            made = ", ".join(f"Box{k} {{ n: {a}, list: {b} }}" for a, b in boxes)
            out.append(f"@noinline\nfn case{k}() needs Alloc, Out {{\n    var s = S{k} {{ xs: {xs}, log: {log}, a: 1, b: 2, rows: {rows}, boxes: [{made}] }}\n    var cells: Vec<{ty}> = {cells}")
            out.append(f"    let total = run{k}(mut s, mut cells, {n}{more})\n    var sum = s.a *% 31 +% s.b\n    for x in s.xs {{ sum = sum *% 31 +% x as i64 }}\n    for x in s.log {{ sum = sum *% 31 +% x }}")
            out.append("    for row in s.rows { for x in row { sum = sum *% 31 +% x as i64 } }\n    for b in s.boxes {\n        sum = sum *% 31 +% b.n\n        for x in b.list { sum = sum *% 31 +% x as i64 }\n    }")
            out.append(f"    for x in cells {{ sum = sum *% 31 +% x as i64 }}\n    Out.println(\"{k} {{total}} {{sum}}\")\n}}")
            main.append(f"    case{k}()")
        return "\n".join(out) + "\nfn main()\n    needs Alloc, Out\n{\n" + "\n".join(main) + "\n}\n"

    def expected(self):
        names = {"cut": cut, "List": List, "Box": Box}
        exec("\n".join(self.model), names)
        lines = []
        for k, ty, cells, xs, log, rows, boxes, n, more in self.calls:
            s = State()
            s.xs, s.log, s.a, s.b, s.rows, s.boxes = List(xs), List(log), 1, 2, [List(x) for x in rows], [Box(*b) for b in boxes]
            all = List(cells)
            total = names[f"run{k}"](s, all.view(), n, *(names[x] for x in more.split(", ")[1:]))
            seen = [s.b, *s.xs.items, *s.log.items, *(x for row in s.rows for x in row.items), *(x for b in s.boxes for x in [b.n, *b.list.items]), *all.items]
            sum = s.a
            for x in seen:
                sum = cut(sum * 31 + x)
            lines.append(f"{k} {total} {sum}\n")
        return "".join(lines)


def judge(seed):
    gen = Gen(seed)
    path = KEEP / f"{seed}.dream"
    path.write_text(gen.text())
    want = gen.expected()
    for mode in MODES:
        try:
            ran = subprocess.run([DREAM, "run", mode, "--no-cache", str(path)], capture_output=True, text=True, timeout=300)
        except subprocess.TimeoutExpired:
            return seed, f"failed: {mode} takes too long", ""
        if (ran.returncode, ran.stdout) != (0, want):
            differ = [w.split()[0] for w, g in zip(want.splitlines(), ran.stdout.splitlines()) if w != g]
            return seed, "failed: rejected" if "error E" in ran.stderr else f"failed: {mode} differs", f"in run{', run'.join(differ)}\n" + "\n".join(x for x in ran.stderr.splitlines() if "arning" not in x)[:600]
    path.unlink()
    return seed, "agreed", ""


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: lists.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    KEEP.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        results = list(pool.map(judge, range(first, first + count)))
    for said, n in collections.Counter(x[1] for x in results).most_common():
        print(f"{n} times {said}")
    bad = [x for x in results if x[1].startswith("failed")]
    for seed, said, more in bad[:10]:
        print(f"{KEEP / f'{seed}.dream'}: {said}\n{more}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
