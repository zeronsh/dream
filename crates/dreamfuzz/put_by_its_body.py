import os
import random
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
os.environ.setdefault("DREAM_VERIFY", "1")

KINDS = {
    "Vec<{t}>": {"push": "{a}.push({x})", "first": "{a}[0]", "clear": "{a}.clear()", "make": "[{x}]", "show": "{a}[{a}.len - 1]"},
    "W<{t}>": {"push": "{a}.v.push({x})", "first": "{a}.v[0]", "clear": "{a}.v.clear()", "make": "W {{ v: [{x}], n: 1 }}", "show": "{a}.v[{a}.v.len - 1]"},
    "Map<u64, {t}>": {"push": "{a}.insert(1, {x})", "first": "({a}.get(0) else {{ z }})", "clear": "{a}.clear()", "make": "one({x})", "show": "({a}.get(1) else {{ {a}.get(0) else {{ \"none\" }} }})"},
}
HEAD = '''use std.alloc.{Arena, Heap}
struct W<T> { v: Vec<T>, n: u32 }
fn one<T>(x: T) -> Map<u64, T> from (x, Alloc) needs Alloc { var m: Map<u64, T> = Map.new(); m.insert(0, x); m }
fn run(f: fn()) { f() }
'''


class Made:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.fns = []

    def body(self, name, kinds, generic, depth):
        r = self.r
        n = len(kinds)
        flow = [set() for _ in kinds]
        lines = []
        for _ in range(r.randint(1, 4)):
            i, j = r.randrange(n), r.randrange(n)
            k = r.choice(["copy", "swap", "text", "clear", "count", "helper", "borrow", "closure", "again", "local"])
            a = f"p{i}"
            z = f"p{j}"
            put = lambda x, at=a, of=kinds[i]: KINDS[of]["push"].format(a=at, x=x)
            if kinds[j].startswith("Map") and k in ("copy", "borrow", "closure", "local"):
                k = "count"
            if k in ("copy", "local", "borrow", "closure"):
                if generic and i != j:
                    x = KINDS[kinds[j]]["first"].format(a=z)
                    if k == "copy":
                        lines.append(put(x))
                    elif k == "local":
                        lines.append(f"let l{len(lines)} = {x}\n    " + put(f"l{len(lines)}"))
                    elif k == "borrow":
                        w = f"w{len(lines)}"
                        lines.append(f"{{ let {w} = mut {a}\n    " + put(x, w) + " }")
                    else:
                        lines.append("run(|| { " + put(x) + " })")
                    flow[i] |= flow[j] | {j}
            elif k == "swap":
                if i != j and kinds[i] == kinds[j]:
                    lines.append(f"swap(mut {a}, mut {z})")
                    flow[i], flow[j] = flow[i] | flow[j] | {i, j}, flow[i] | flow[j] | {i, j}
            elif k == "text":
                if not generic:
                    lines.append(put('"x{n}"'))
                    flow[i] |= {"alloc"}
            elif k == "clear":
                lines.append(f"if n == 77 {{ {KINDS[kinds[i]]['clear'].format(a=a)} }}")
            elif k == "count":
                lines.append(f"if n == 78 {{ {KINDS[kinds[j]]['clear'].format(a=z)} }}")
            elif k == "again":
                order = [q for q in range(n)]
                same = [q for q in range(n) if kinds[q] == kinds[0]]
                if len(same) > 1:
                    x, y = r.sample(same, 2)
                    order[x], order[y] = order[y], order[x]
                lines.append(f"if n > 90 {{ {name}(" + ", ".join(f"mut p{q}" for q in order) + ", n - 1) }")
                self.again.append((name, order))
            elif k == "helper" and depth < 2:
                pick = r.sample(range(n), r.randint(1, n))
                other = f"{name}h{len(self.fns)}"
                inner = self.make(other, [kinds[q] for q in pick], generic, depth + 1)
                lines.append(f"{other}(" + ", ".join(f"mut p{q}" for q in pick) + ", n)")
                before = [set(f) for f in flow]
                for at, q in enumerate(pick):
                    for s in inner[at]:
                        flow[q] |= {"alloc"} if s == "alloc" else before[pick[s]] | {pick[s]}
        return lines, flow

    def make(self, name, kinds, generic, depth):
        outer, self.again = getattr(self, "again", []), []
        lines, flow = self.body(name, kinds, generic, depth)
        for _ in range(4):
            for of, order in [a for a in self.again if a[0] == name]:
                before = [set(f) for f in flow]
                for at, q in enumerate(order):
                    for s in before[at]:
                        flow[q] |= {"alloc"} if s == "alloc" else before[order[s]] | {order[s]}
        for _ in range(4):
            for i in range(len(flow)):
                for s in list(flow[i]):
                    if s != "alloc":
                        flow[i] |= flow[s]
        self.again = outer
        t = "T" if generic else "str"
        g = "<T: Copy>" if generic else ""
        params = ", ".join(f"mut p{i}: {k.format(t=t)}" for i, k in enumerate(kinds))
        self.fns.append(f"fn {name}{g}({params}, n: u32) needs Alloc {{\n    " + "\n    ".join(lines or ["let _ = n"]) + "\n}")
        return flow

    def text(self):
        r = self.r
        generic = r.random() < 0.6
        few = r.sample(list(KINDS), r.randint(1, 2))
        kinds = [r.choice(few) for _ in range(r.randint(2, 3))]
        flow = self.make("put", kinds, generic, 0)
        n = len(kinds)
        inner = [r.random() < 0.5 for _ in range(n)]
        if not any(inner):
            inner[r.randrange(n)] = True
        if all(inner):
            inner[r.randrange(n)] = False
        arena = r.random() < 0.3
        out, within, after = [], [], []
        for i, k in enumerate(kinds):
            ty = k.format(t="str")
            x = f"s{i}[..]" if inner[i] else f'"outer {i}"'
            line = f"var v{i}: {ty} = " + KINDS[k]["make"].format(x=x)
            if inner[i]:
                within += [f'let s{i}: String = "a longer inner text of its own {{{i}u32}}"', line]
            else:
                out.append(line)
                after.append(f'Out.println("{{{KINDS[k]["show"].format(a=f"v{i}")}}}")'.replace('"none"', "z"))
        bad = any(s in range(n) and inner[s] for i in range(n) if not inner[i] for s in flow[i])
        direct = r.random() < 0.6
        call = "put(" + ", ".join(f"mut v{i}" for i in range(n)) + ", 5)"
        if not direct:
            told = []
            gives = [i for i in range(n)]
            of = r.randrange(n)
            t = "T" if generic and r.random() < 0.5 else "str"
            for i, k in enumerate(kinds):
                told.append(f"mut p{i}: {k.format(t=t)}" + (" from t" if i == of else ""))
            g = "<T: Copy>" if t == "T" else ""
            self.fns.append(f"fn on{g}(t: {t}, {', '.join(told)}) needs Alloc {{\n    " + KINDS[kinds[of]]["push"].format(a=f"p{of}", x="t") + "\n    put(" + ", ".join(f"mut p{i}" for i in gives) + ", 5)\n}")
            is_inner = r.random() < 0.5
            within.append('let own: String = "the text that is given {9u32}"')
            call = f"on({'own[..]' if is_inner else chr(34) + 'told' + chr(34)}, " + ", ".join(f"mut v{i}" for i in range(n)) + ")"
            if is_inner:
                bad = bad or any(not inner[i] and (i == of or of in flow[i]) for i in range(n))
            else:
                within.pop()
        if arena:
            return self.program(out, within, call, after), bad, True
        return self.program(out, within, call, after), bad, False

    def program(self, out, within, call, after):
        main = "fn main() needs Out {\n    provide Alloc = Heap {}\n    let z = \"none\"\n    " + "\n    ".join(out) + "\n    {\n        " + "\n        ".join(within + [call]) + "\n    }\n    let other: String = \"words that take the place of what was given back {8u32}\"\n    " + "\n    ".join(after) + "\n    Out.println(\"{other.len} {z}\")\n}\n"
        body = "\n".join(self.fns)
        if "z })" in body:
            body = body
        return HEAD + body + "\n" + main


def tried(dream, seed, folder):
    text, bad, _ = Made(seed).text()
    path = os.path.join(folder, f"p{seed}.dream")
    with open(path, "w") as f:
        f.write(text)
    done = subprocess.run([dream, "check", "--no-cache", path], capture_output=True, text=True, timeout=60)
    os.remove(path)
    said = done.stdout + done.stderr
    codes = set(re.findall(r"error (E\d+)", said))
    if done.returncode == 0:
        return seed, "wrong accepted" if bad else "right accepted", text, said
    if any(not c.startswith("E05") for c in codes) or not codes:
        return seed, "no program", text, said
    return seed, "wrong refused" if bad else "right refused", text, said


def main():
    dream, first, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    seen, kept = {}, {}
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(int(os.environ.get("J", "8"))) as pool:
        for seed, what, text, said in pool.map(lambda s: tried(dream, s, folder), range(first, first + count)):
            seen[what] = seen.get(what, 0) + 1
            kept.setdefault(what, []).append((seed, text, said))
    print(seen)
    for what in ("wrong accepted", "no program", os.environ.get("SHOW", "")):
        for seed, text, said in kept.get(what, [])[: int(os.environ.get("MOST", "2"))]:
            print("----", what, seed, "\n" + text + "\n" + said)
    sys.exit(1 if kept.get("wrong accepted") else 0)


main()
