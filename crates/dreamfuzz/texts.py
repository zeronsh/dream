import collections
import concurrent.futures
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

DREAM = os.environ.get("DREAM") or str(pathlib.Path(__file__).resolve().parents[2] / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-texts-"))
WAYS = (["run", "--debug"], ["run", "--release"], ["run", "--interp"])

HELPERS = """struct Keep { a: str, b: [u8] }

fn pick(a: str, b: str) -> str { if a.len % 3 > b.len % 3 { a } else { b } }

fn cut(a: str, n: usize) -> str { if a.len > n { a[n..] } else { a } }

fn made(a: str, n: usize) -> str
    needs Alloc
{
    "{a}<{n}>"
}

fn maybe(a: str) -> Option<str> { if a.len % 2 == 0 { Some(a) } else { None } }

fn hash(a: [u8]) -> usize {
    var h = 7
    for x in a { h = (h * 31 + x as usize) % 1000003 }
    h
}

@noinline
fn noise(n: usize)
    needs Alloc
{
    for i in 0..6 {
        let a = "zzzzzz{i}zzzzzzzzzzzzzzzzzzzzzzzzzzzzzz".to_string()
        let b = a[..(n * 7 + i * 5) % a.len].to_string()
        let c = b.bytes().to_vec()
        if c.len > 1000 { return }
    }
}

"""


def hashed(a):
    h = 7
    for x in a.encode():
        h = (h * 31 + x) % 1000003
    return h


def split(a, k):
    parts = a.split(" ")
    return parts[k] if k < len(parts) else "none"


class Stop(Exception):
    pass


class Next(Exception):
    pass


class Program:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.n = 0
        self.names = []

    def name(self):
        self.n += 1
        return f"v{self.n}"

    def known(self, kind):
        return [n for n, k in self.names if k == kind]

    def number(self, d):
        k = self.r.randrange(5)
        if k == 0:
            c = self.r.randrange(9)
            return str(c), lambda e: c
        if k == 1:
            a, f = self.text(d - 1)
            return f"{a}.len", lambda e: len(f(e))
        if k == 2:
            a, f = self.bytes(d - 1)
            return f"hash({a})", lambda e: hashed(f(e))
        loop = self.r.choice(self.known("n"))
        return loop, lambda e: e[loop]

    def test(self, d):
        k = self.r.randrange(7)
        c = self.r.randrange(2, 4)
        if k < 2:
            a, f = self.number(d)
            return f"({a}) % {c} == 1", lambda e: f(e) % c == 1
        if k == 2:
            (a, f), (b, g) = self.text(d - 1), self.text(d - 1)
            return f"({a} == {b})", lambda e: f(e) == g(e)
        if k == 3:
            (a, f), (b, g) = self.text(d - 1), self.text(d - 1)
            return f"({a} < {b})", lambda e: f(e) < g(e)
        if k == 4:
            (a, f), (b, g) = self.bytes(d - 1), self.bytes(d - 1)
            return f"({a} == {b})", lambda e: f(e) == g(e)
        if k == 5:
            (a, f), (b, g) = self.owned(d - 1), self.owned(d - 1)
            return f"({a} == {b})", lambda e: f(e) == g(e)
        a, f = self.text(d - 1)
        return f'{a}.contains("{c}")', lambda e: str(c) in f(e)

    def interp(self, d):
        lead = self.r.choice(["", " ", "ab ", "long words before it "])
        tail = self.r.choice(["", " ", " cd", " and more words after it"])
        if self.r.randrange(3) == 0:
            a, f = self.text(d - 1)
        else:
            a, f = self.number(min(d - 1, 0))
        return f'"{lead}{{{a}}}{tail}"', lambda e: f"{lead}{f(e)}{tail}"

    def text(self, d):
        r = self.r
        names = self.known("s")
        if d <= 0:
            if names and r.randrange(3):
                n = r.choice(names)
                return n, lambda e: e[n]
            if r.randrange(3) == 0:
                w = r.choice(["", "a word", " spaces ", "x y z"])
                return f'"{w}"', lambda e: w
            return self.interp(0)
        k = r.randrange(16)
        if k < 2:
            return self.interp(d)
        if k < 4:
            a, f = self.text(d - 1)
            return f"{a}.trim()", lambda e: f(e).strip(" ")
        if k == 4:
            a, f = self.text(d - 1)
            c = r.randrange(5)
            return f"cut({a}, {c})", lambda e: f(e)[c:] if len(f(e)) > c else f(e)
        if k == 5:
            (a, f), (b, g) = self.text(d - 1), self.text(d - 1)
            return f"pick({a}, {b})", lambda e: f(e) if len(f(e)) % 3 > len(g(e)) % 3 else g(e)
        if k == 6:
            (c, h), (a, f), (b, g) = self.test(d - 1), self.text(d - 1), self.text(d - 1)
            return f"if {c} {{ {a} }} else {{ {b} }}", lambda e: f(e) if h(e) else g(e)
        if k == 7:
            (c, h), (a, f), (b, g) = self.number(d - 1), self.text(d - 1), self.text(d - 1)
            return f"match ({c}) % 3 {{\n1 => {a}\n_ => {b}\n}}", lambda e: f(e) if h(e) % 3 == 1 else g(e)
        if k == 8:
            a, f = self.text(d - 1)
            c = r.randrange(4)
            return f'{a}.split(" ").nth({c}).or("none")', lambda e: split(f(e), c)
        if k == 9:
            a, f = self.owned(d - 1)
            return f"{a}.trim()", lambda e: f(e).strip(" ")
        if k == 10:
            n = self.name()
            a, f = self.text(d - 1)
            self.names.append((n, "s"))
            b, g = self.text(d - 1)
            self.names.pop()
            return f"{{\nlet {n} = {a}\n{b}\n}}", lambda e: g({**e, n: f(e)})
        if k == 11:
            (a, f), (b, g) = self.text(d - 1), self.number(d - 1)
            return f"made({a}, {b})", lambda e: f"{f(e)}<{g(e)}>"
        if k == 12:
            (a, f), (b, g) = self.text(d - 1), self.text(d - 1)
            return f"(maybe({a}) else {{ {b} }})", lambda e: f(e) if len(f(e)) % 2 == 0 else g(e)
        if k == 13:
            a, f = self.interp(d)
            return f"\"pq{a[1:]}[1..]", lambda e: "q" + f(e)
        if k == 14:
            (a, f), (b, g) = self.text(d - 1), self.bytes(d - 1)
            return f"(Keep {{ a: {a}, b: {b} }}).a", lambda e: f(e)
        return self.text(0)

    def owned(self, d):
        r = self.r
        names = self.known("t")
        if names and (d <= 0 or r.randrange(4) == 0):
            n = r.choice(names)
            return n, lambda e: e[n]
        k = r.randrange(4)
        a, f = self.text(d - 1)
        if k == 0:
            return f"{a}.to_upper()", lambda e: f(e).upper()
        if k == 1:
            b, g = self.text(d - 1)
            return f'[{a}, {b}].join("+")', lambda e: f"{f(e)}+{g(e)}"
        return f"{a}.to_string()", lambda e: f(e)

    def bytes(self, d):
        r = self.r
        names = self.known("b")
        if names and (d <= 0 or r.randrange(4) == 0):
            n = r.choice(names)
            return n, lambda e: e[n]
        k = r.randrange(5)
        if k == 0 and d > 0:
            a, f = self.bytes(d - 1)
            return f"{a}.to_vec()[..]", f
        if k == 1:
            a, f = self.owned(d - 1)
            return f"{a}.bytes()", f
        a, f = self.text(d - 1)
        return f"{a}.bytes()", f

    def block(self, depth, size):
        kept = len(self.names)
        steps = [self.step(depth) for _ in range(size)]
        del self.names[kept:]
        return "\n".join(s for s, _ in steps), [f for _, f in steps]

    def step(self, depth):
        r = self.r
        k = r.randrange(20)
        if k < 6:
            kind = r.choice("sssbbt")
            a, f = {"s": self.text, "b": self.bytes, "t": self.owned}[kind](r.randrange(1, 4))
            n = self.name()
            self.names.append((n, kind))

            def let(e, out):
                e[n] = f(e)
            return f"let {n} = {a}", let
        if k == 6:
            a, f = self.text(2)
            n = self.name()
            self.names.append((n, "s"))
            self.names.append((n, "changes"))

            def var(e, out):
                e[n] = f(e)
            return f"var {n}: str = {a}", var
        if k == 7 and self.known("changes"):
            n = r.choice(self.known("changes"))
            a, f = self.text(2)

            def assign(e, out):
                e[n] = f(e)
            return f"{n} = {a}", assign
        if k == 8:
            a, f = self.text(2)
            return f"kept.push({a})", lambda e, out: e["kept"].append(f(e))
        if k == 9 and depth > 0:
            a, f = self.bytes(2)
            n = self.name()
            s, body = self.block(depth - 1, 2)

            def each(e, out):
                t = 0
                for x in f(e).encode():
                    t += x
                    try:
                        go(body, e, out)
                    except Next:
                        continue
                    if t % 5 == 0:
                        break
                out.append(str(t))
            return f"var {n} = 0\nfor x in {a} {{\n{n} += x as usize\n{s}\nif {n} % 5 == 0 {{ break }}\n}}\nOut.println(\"{{{n}}}\")", each
        if k == 10 and depth > 0:
            n = self.name()
            self.names.append((n, "n"))
            s, body = self.block(depth - 1, r.randrange(1, 5))
            self.names.pop()

            def loop(e, out):
                for i in range(3):
                    e[n] = i
                    try:
                        go(body, e, out)
                    except Next:
                        pass
            self.loops = True
            return f"for {n} in 0..3usize {{\n{s}\n}}", loop
        if k in (11, 12) and depth > 0:
            c, h = self.test(2)
            s, body = self.block(depth - 1, r.randrange(1, 4))
            t, other = self.block(depth - 1, r.randrange(1, 3))
            return f"if {c} {{\n{s}\n}} else {{\n{t}\n}}", lambda e, out: go(body if h(e) else other, e, out)
        if k == 13 and depth > 0:
            a, f = self.text(2)
            n = self.name()
            self.names.append((n, "s"))
            s, body = self.block(depth - 1, 2)
            self.names.pop()

            def some(e, out):
                e[n] = f(e)
                if len(e[n]) % 2 == 0:
                    go(body, e, out)
            return f"if maybe({a}) is Some({n}) {{\n{s}\n}}", some
        if k == 14 and self.known("s"):
            seen = r.choice(self.known("s"))
            n = self.name()
            a, f = self.number(1)
            if seen in self.known("changes"):
                return "noise(1)", lambda e, out: None
            return f"let {n} = |k: usize| {seen}.len + k\nnoise(2)\nOut.println(\"{{{n}({a})}}\")", lambda e, out: out.append(str(len(e[seen]) + f(e)))
        if k == 15 and depth < 2:
            c, h = self.test(1)

            def leave(e, out):
                if h(e):
                    raise Next
            return f"if {c} {{ continue }}", leave
        if k == 16:
            c, h = self.test(1)

            def back(e, out):
                if h(e):
                    raise Stop
            return f"if {c} {{ return }}", back
        if k == 17:
            return "noise(3)", lambda e, out: None
        a, f = self.r.choice([self.text, self.owned, self.text])(3)
        return f"noise(1)\nOut.println(\"[{{{a}}}]\")", lambda e, out: out.append(f"[{f(e)}]")

    def whole(self):
        self.names = [("n", "n"), ("i", "n")]
        s, body = self.block(2, self.r.randrange(4, 10))
        source = HELPERS + "fn all(n: usize, mut kept: Vec<str>)\n    needs Out, Alloc\n{\nfor i in 0..4usize {\n" + s + "\nnoise(i)\n" + "}\n}\n\n"
        source += "fn go()\n    needs Out, Alloc\n{\nvar kept: Vec<str> = []\nall(5, mut kept)\nall(8, mut kept)\nnoise(7)\nfor k in kept { Out.println(\"kept {k}\") }\n}\n\n"
        source += "fn main()\n    needs Alloc, Out\n{\nif true {\nprovide Alloc = Heap {}\ngo()\n}\nif true { go() }\nprovide Alloc = Arena(4.kib)\ngo()\n}\n"
        out, kept = [], []
        for n in (5, 8):
            try:
                for i in range(4):
                    try:
                        go(body, {"n": n, "i": i, "kept": kept}, out)
                    except Next:
                        pass
            except Stop:
                pass
        out += [f"kept {k}" for k in kept]
        return source, "".join(x + "\n" for x in out * 3)


def go(body, e, out):
    for f in body:
        f(e, out)


def judge(seed):
    source, expected = Program(seed).whole()
    path = KEEP / f"{seed}.dream"
    path.write_text(source)
    for way in WAYS:
        try:
            ran = subprocess.run([DREAM, *way, "-j", "1", "--no-cache", str(path)], capture_output=True, text=True, errors="replace", timeout=60)
        except subprocess.TimeoutExpired:
            return path, f"timeout {way[1]}"
        if ran.returncode and "error E0" in ran.stderr and "E0999" not in ran.stderr:
            said = ran.stderr
            path.unlink()
            return seed, "rejected " + re.sub(r"^\S+ ", "", said.split("\n")[0])
        if ran.returncode or ran.stdout != expected:
            wrong = next((f"line {i}: {a!r} for {b!r}" for i, (a, b) in enumerate(zip(ran.stdout.split("\n"), expected.split("\n"))) if a != b), "")
            return path, f"wrong {way[1]} {ran.returncode} {wrong} {ran.stderr[:300]}"
    path.unlink()
    return seed, "agreed"


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: texts.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    with concurrent.futures.ProcessPoolExecutor(jobs) as pool:
        results = list(pool.map(judge, range(first, first + count), chunksize=4))
    rejected = [said for _, said in results if said.startswith("rejected")]
    bad = [x for x in results if x[1].startswith(("wrong", "timeout"))]
    print(f"{count} programs: {count - len(rejected) - len(bad)} agreed, {len(rejected)} rejected, {len(bad)} failed")
    for said, n in collections.Counter(re.sub(r"\bv\d+", "v", s) for s in rejected).most_common(8):
        print(f"{n} times {said}")
    for path, said in bad[:12]:
        print(f"{path}: {said}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
