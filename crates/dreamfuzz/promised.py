import concurrent.futures
import operator
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile
import time
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-promised-"))
COMPARED = {"==": operator.eq, "!=": operator.ne, "<": operator.lt, "<=": operator.le, ">": operator.gt, ">=": operator.ge}
NAMES = ["A", "B", "Q", "R"]
SAMPLES = 60


class Writer:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.lines = ["use std.intrinsics.size_of"]
        self.claims = []

    def line(self, text, truth=None, rests_on=()):
        self.lines.append(text)
        if truth is not None:
            self.claims.append((len(self.lines), truth, rests_on))
        return len(self.lines)

    def held(self, holds):
        return all(holds() for _ in range(SAMPLES))

    def sizes(self, names, const):
        r = self.r
        terms = [(f"size_of<{n}>()", lambda e, n=n: e[n]) for n in names] + [(n, lambda e, n=n: e[n]) for n in const]
        a = r.choice(terms)
        if r.random() < 0.6 or len(terms) < 2:
            return a
        b, op = r.choice(terms), r.choice(["+", "|"])
        act = {"+": operator.add, "|": operator.or_}[op]
        return f"({a[0]} {op} {b[0]})", lambda e: act(a[1](e), b[1](e))

    def parameters(self, k):
        r = self.r
        own, inner, outer = r.sample(NAMES, r.choice([1, 2])), None, r.sample(NAMES, r.choice([0, 1, 2]))
        free = [n for n in NAMES + ["Z", "W"] if n not in outer]
        inner = r.sample(free, len(own))
        const = "N" if r.random() < 0.4 else None
        held = "N" if const and r.random() < 0.6 else None
        given = "M" if held else r.choice(["N", "M"])
        service = r.random() < 0.4
        generic = not service and r.random() < 0.4
        words = lambda names, c: ", ".join(names + ([f"const {c}: usize"] if c else []))
        taken = lambda names, c: ", ".join([f"a{i}: {n}" for i, n in enumerate(names)] + ([f"c: [u8; {c}]"] if c else []))
        said = self.sizes(own + (["T0"] if generic else []), ["N"] if const else [])
        visible = inner + outer
        done = self.sizes(visible, ([given] if const else []) + ([held] if held else []))
        of = r.choice(outer) if outer else "u8"
        asks = self.sizes(own, ["N"] if const else []) if r.random() < 0.4 else None
        op, c = r.choice(list(COMPARED)), r.choice([1, 2, 4, 5, 8])

        def holds():
            e = {n: r.choice([1, 2, 4, 8]) for n in visible}
            if const:
                e[given] = r.choice([1, 2, 3, 4, 8])
            if held:
                e[held] = r.choice([1, 2, 3, 4, 8])
            seen = {o: e[i] for o, i in zip(own, inner)}
            seen["T0"] = 1 if of == "u8" else e[of]
            if const:
                seen["N"] = e[given]
            return asks is not None and not COMPARED[op](asks[1](seen), c) or said[1](seen) == done[1](e)

        truth = self.held(holds)
        self.line(f"{'service' if service else 'trait'} T{k}{'<T0>' if generic else ''} {{")
        self.line(f"    fn m<{words(own, const)}>({'' if service else 'self, '}{taken(own, const)}) -> usize")
        if asks:
            self.line(f"        requires {asks[0]} {op} {c}")
        self.line(f"        ensures result == {said[0]}", truth)
        self.line("}")
        fields = ", ".join([f"f{i}: {n}" for i, n in enumerate(outer)] + ([f"g: [u8; {held}]"] if held else []) + ["h: u8"])
        params = words(outer, held)
        params = f"<{params}>" if params else ""
        args = ", ".join(outer + ([held] if held else []))
        args = f"<{args}>" if args else ""
        self.line(f"struct S{k}{params} {{ {fields} }}")
        self.line(f"impl{params} T{k}{f'<{of}>' if generic else ''} for S{k}{args} {{")
        self.line(f"    fn m<{words(inner, given if const else None)}>(self, {taken(inner, given if const else None)}) -> usize {{ {done[0]} }}")
        self.line("}")

    def number(self, names):
        r = self.r
        k = r.random()
        if k < 0.3:
            c = r.choice([0, 1, 2, 3, 5])
            return str(c), lambda e: c
        x = r.choice(names)
        if k < 0.6:
            return x, lambda e: e[x]
        c, op = r.choice([1, 2, 3]), r.choice(["+", "*"])
        act = {"+": operator.add, "*": operator.mul}[op]
        return f"({x} {op} {c})", lambda e: act(e[x], c)

    def fact(self, names, first=None):
        a, b, op = self.number(names), self.number(names), self.r.choice(list(COMPARED))
        if first:
            a = first
        return f"{a[0]} {op} {b[0]}", lambda e: COMPARED[op](a[1](e), b[1](e))

    def lemma(self, k):
        r = self.r
        xs = ["x", "y"]
        body = self.number(xs)
        if r.random() < 0.4:
            c, other = self.fact(xs), self.number(xs)
            whole = body
            body = f"if {c[0]} {{ {whole[0]} }} else {{ {other[0]} }}", lambda e: whole[1](e) if c[1](e) else other[1](e)
        given = self.fact(xs) if r.random() < 0.5 else ("true", lambda e: True)
        own = given
        stronger = r.random() < 0.3 and given[0] != "true"
        if stronger:
            own = self.fact(xs)
        kept = self.fact(xs, ("self.f(x, y)", lambda e: e["f"](e["x"], e["y"])))
        direct = self.fact(xs, ("result", lambda e: e["f"](e["x"], e["y"]))) if r.random() < 0.4 else None
        point = lambda: {"x": r.choice([0, 1, 2, 3, 4, 5, 9]), "y": r.choice([0, 1, 2, 3, 4, 7])}
        value = lambda x, y: body[1]({"x": x, "y": y})

        def of_impl(needed, promised):
            def holds():
                e = point() | {"f": value}
                return not needed(e) or promised(e)
            return self.held(holds)

        began = self.line(f"trait L{k} {{")
        self.line("    ghost fn f(self, x: usize, y: usize) -> usize")
        if direct:
            self.line(f"        ensures {direct[0]}", of_impl(lambda e: True, direct[1]))
        self.line("    ghost fn lemma(self, x: usize, y: usize)")
        self.line(f"        requires {given[0]}")
        self.line(f"        ensures {kept[0]}", of_impl(lambda e: given[1](e) and own[1](e), kept[1]))
        told_here = [n for n, _, _ in self.claims if n > began]
        self.line("}")
        self.line(f"struct K{k} {{ n: u8 }}")
        self.line(f"impl L{k} for K{k} {{")
        self.line(f"    ghost fn f(self, x: usize, y: usize) -> usize {{ {body[0]} }}")
        self.line("    ghost fn lemma(self, x: usize, y: usize)")
        if stronger:
            told_here.append(self.line(f"        requires {own[0]}", of_impl(given[1], own[1])))
        self.line("    { }")
        self.line("}")
        for n in range(2):
            asked = self.fact(xs) if r.random() < 0.5 else ("true", lambda e: True)
            wanted = self.fact(xs, ("g.f(x, y)", lambda e: e["f"](e["x"], e["y"])))
            if r.random() < 0.4:
                wanted = kept[0].replace("self.f", "g.f"), kept[1]
            swapped = r.random() < 0.3
            u, v = ("y", "x") if swapped else ("x", "y")

            def allowed(x, y, told):
                for _ in range(100):
                    n = r.choice([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 2**64])
                    e = {"x": x, "y": y, "f": lambda a, b: n}
                    if (not direct or direct[1](e)) and (not told or not given[1](e) or kept[1](e)):
                        return n
                return None

            def holds():
                e = point()
                if not asked[1](e):
                    return True
                told = {"x": e[u], "y": e[v]}
                if not given[1](told):
                    return False
                if allowed(told["x"], told["y"], True) is None:
                    return True
                known = (e["x"], e["y"]) == (told["x"], told["y"])
                n = allowed(e["x"], e["y"], known)
                return n is None or wanted[1](e | {"f": lambda a, b: n})

            truth = self.held(holds)
            how = r.random()
            head = f"ghost fn c{k}_{n}<G: L{k}>(g: G, x: usize, y: usize) requires {asked[0]}"
            if how < 0.5:
                self.line(f"{head} ensures {wanted[0]} {{ g.lemma({u}, {v}) }}", truth)
            else:
                self.line(f"{head} {{ assert {wanted[0]} by g.lemma({u}, {v}) }}", truth)
        if r.random() < 0.5:
            told = self.fact(xs, ("g.f(x, y)", lambda e: e["f"](e["x"], e["y"])))

            def concrete():
                e = point() | {"f": value}
                return given[1](e) and told[1](e)
            self.line(f"ghost fn d{k}(g: K{k}, x: usize, y: usize) {{ assert {told[0]} by g.lemma(x, y) }}", self.held(concrete), told_here)

    def checked(self, k):
        r = self.r
        xs = ["x", "y"]
        first, second = self.fact(xs), self.fact(xs)
        out, other = self.number(xs), self.number(xs)
        shape = r.choice(["one", "two", "way", "call"])
        self.line(f"fn e{k}(x: u32, y: u32) -> u32 {{")
        ok = first[1]
        if shape == "way":
            way = self.fact(xs)
            self.line(f"    if {way[0]} {{ assert {first[0]} }}")
            ok = lambda e: not way[1](e) or first[1](e)
        else:
            self.line(f"    assert {first[0]}")
        if shape == "two":
            self.line(f"    assert {second[0]}")
            ok = lambda e: first[1](e) and second[1](e)
        self.line(f"    {out[0]}")
        self.line("}")
        name, value = f"e{k}", out[1]
        if shape == "call":
            name = f"o{k}"
            self.line(f"fn o{k}(x: u32, y: u32) -> u32 {{ e{k}(y, x) }}")
            value = lambda e: out[1]({"x": e["y"], "y": e["x"]})
            straight = ok
            ok = lambda e: straight({"x": e["y"], "y": e["x"]})
        for n in range(3):
            asked = self.fact(xs) if r.random() < 0.6 else first
            wanted = self.fact(xs, (f"{name}(x, y)", lambda e: e["v"]))
            if r.random() < 0.4:
                wanted = f"{name}(x, y) == {out[0]}", lambda e: e["v"] == out[1](e)
            learns = r.random() < 0.3
            if learns:
                wanted = first

            def holds():
                e = {"x": r.randrange(8), "y": r.randrange(8)}
                e["v"] = value(e) if ok(e) else r.choice([0, 1, 7, 100])
                return not asked[1](e) or wanted[1](e)

            within = f"requires x < 9 && y < 9 && {asked[0]}"
            if learns:
                self.line(f"ghost fn l{k}_{n}(x: u32, y: u32) {within} ensures {wanted[0]} {{ let z = {name}(x, y) }}", self.held(holds))
            else:
                self.line(f"ghost fn l{k}_{n}(x: u32, y: u32) {within} {{ assert {wanted[0]} }}", self.held(holds))


def batch(seed):
    w = Writer(seed)
    for k in range(6):
        w.r.choice([w.parameters, w.lemma, w.checked])(k)
    w.line("fn main() {}")
    name = f"promised{seed}"
    path = KEEP / f"{name}.dream"
    path.write_text("\n".join(w.lines) + "\n")
    said = subprocess.run([DREAM, "check", "--no-cache", "--color=never", str(path)], capture_output=True, text=True)
    said = said.stdout + said.stderr
    refused, others = set(), []
    for block in re.split(r"\n(?=\S+\.dream:\d+:\d+: )", said):
        m = re.match(r"\S+\.dream:(\d+):\d+: error (E\d+): (.*)", block)
        if not m:
            continue
        if m[2] not in ("E0700", "E0701", "E0706", "E0713"):
            others.append(m[0])
        refused.add(int(m[1]))
        for also in re.findall(r"also at (.*)", block):
            refused.update(int(x) for x in re.findall(r"(\d+):\d+", also))
    if others:
        return seed, 0, 0, 0, [f"stopped {name}: {others[0]}"]
    if re.search(r"^\.\.\. and \d+ more", said, re.M):
        return seed, 0, 0, 0, [f"stopped {name}: not every error is shown"]
    if "panicked" in said:
        return seed, 0, 0, 0, [f"FALSE {name}: the compiler stopped"]
    proven = [c for c in w.claims if c[0] not in refused]
    false = [n for n, truth, rests_on in proven if not truth and not refused.intersection(rests_on)]
    lost = sum(truth for n, truth, _ in w.claims if n in refused)
    told = [f"FALSE {name}:{n}: {w.lines[n - 1].strip()}" for n in false]
    if not told and not os.environ.get("ALL"):
        path.unlink()
    return seed, len(w.claims), len(proven), lost, told


def main():
    count, first, jobs = (int(x) for x in (sys.argv[1:4] + ["1", "1", "4"][len(sys.argv) - 1:]))
    KEEP.mkdir(parents=True, exist_ok=True)
    began, claims, proven, lost, bad = time.time(), 0, 0, 0, 0
    with concurrent.futures.ProcessPoolExecutor(jobs) as pool:
        for _, n, p, l, told in pool.map(batch, range(first, first + count)):
            claims, proven, lost, bad = claims + n, proven + p, lost + l, bad + len(told)
            for t in told:
                print(t, flush=True)
    print(f"{claims} claims, {proven} proven, {lost} seem true and are not proven, {bad} to look at, {time.time() - began:.0f} s, kept in {KEEP}")
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()
