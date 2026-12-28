import concurrent.futures
import os
import pathlib
import random
import subprocess
import sys
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM", str(ROOT / "target/debug/dream"))
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP", ROOT / "target/once"))
KINDS = ["u8", "u16", "u64", "bytes", "list", "text"]
MASK = {"u8": 0xFF, "u16": 0xFFFF, "u64": (1 << 64) - 1}


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.fields = [(f"f{i}", self.r.choice(KINDS), self.r.choice([3, 9, 17, 40])) for i in range(self.r.randint(1, 8))]
        if self.r.random() < 0.8:
            self.fields.append(("big", "bytes", self.r.choice([33, 49, 65])))
        self.names = 0
        self.text = []
        self.out = []
        self.shelf = []
        self.count = 0
        self.build()

    def type_of(self, kind, n):
        return {"bytes": f"[u8; {n}]", "list": "Vec<u32>", "text": "String"}.get(kind, kind)

    def fresh(self, k):
        spelled, value = [], {}
        for i, (name, kind, n) in enumerate(self.fields):
            x = (k * 7 + i) % 90
            value[name] = x if kind in MASK else [x] * n if kind == "bytes" else [x, x + 1] if kind == "list" else f"t{x}"
            spelled.append(f"{name}: " + {"bytes": f"[{x}; {n}]", "list": f"[{x}, {x + 1}]", "text": f'"t{x}".to_string()'}.get(kind, str(x)))
        return f"P {{ {', '.join(spelled)} }}", value

    def changes(self, k):
        name, kind, n = self.fields[k % len(self.fields)]
        if kind in MASK:
            return f"p.{name} = p.{name} +% {k + 1}", lambda v: v.update({name: (v[name] + k + 1) & MASK[kind]})
        if kind == "bytes":
            return f"p.{name}[{k % n}] = {k + 100}", lambda v: v[name].__setitem__(k % n, k + 100)
        if kind == "list":
            return f"p.{name}.push({k})", lambda v: v[name].append(k)
        return f'p.{name}.push_str("+{k}")', lambda v: v.update({name: v[name] + f"+{k}"})

    def shown(self, v):
        return " ".join(str(v[n]) if kind in MASK or kind == "text" else "-".join(map(str, v[n])) for n, kind, _ in self.fields)

    def name(self, start):
        self.names += 1
        return f"{start}{self.names}"

    def run(self, held, depth):
        lines = []
        for name in list(held):
            if name not in held or self.r.random() < 0.25:
                continue
            value = held.pop(name)
            k = self.r.randint(0, 11)
            _, act = self.changes(k)
            how = self.r.choice(["push", "turn", "turn_twice", "keep", "shown", "nested", "maybe"] if depth < 3 else ["push", "turn", "shown"])
            if how == "nested":
                inner = {name: value}
                for other in list(held):
                    if self.r.random() < 0.5:
                        inner[other] = held.pop(other)
                hold = self.r.choice(["act", "act_slow", "act_deep"])
                body = self.run(inner, depth + 1)
                lines += [f"{hold}(mut s, |mut s| {{", *body, "})"]
            elif how == "push":
                lines.append(f"s.held.push(move {name})")
                self.shelf.append(value)
            elif how == "turn":
                lines.append(f"s.held.push(turn{k}(move {name}))")
                act(value)
                self.shelf.append(value)
            elif how == "turn_twice":
                j = self.r.randint(0, 11)
                lines.append(f"s.held.push(turn{j}(turn{k}(move {name})))")
                act(value)
                self.changes(j)[1](value)
                self.shelf.append(value)
            elif how == "keep":
                new = self.name("q")
                lines.append(f"var {new} = turn{k}(move {name})")
                act(value)
                j = self.r.randint(0, 11)
                spelled, again = self.changes(j)
                lines.append(spelled.replace("p.", f"{new}."))
                again(value)
                lines.append(f"s.held.push(move {new})")
                self.shelf.append(value)
            elif how == "maybe":
                lines.append(f"if s.count % 2 == {self.count % 2} {{ s.held.push(move {name}) }} else {{ s.sum += weigh(move {name}) }}")
                self.shelf.append(value)
            else:
                lines.append(f"s.sum += weigh(move {name})")
        for name in held:
            lines.append(f"s.sum += weigh({name}.clone())")
        if self.r.random() < 0.5:
            self.count += 1
            lines.append("s.count += 1")
        return lines

    def build(self):
        kinds = "\n".join(f"    {n}: {self.type_of(kind, size)}" for n, kind, size in self.fields)
        parts = " ".join("{p.%s%s}" % (n, "" if kind in MASK or kind == "text" else '.iter().map(|x| "{x}".to_string()).collect().join("-")') for n, kind, _ in self.fields)
        t = [f"@derive(Clone)\nstruct P {{\n{kinds}\n}}\n\nstruct S {{ held: Vec<P> = [], sum: usize = 0, count: usize = 0 }}\n"]
        t.append("fn act(mut s: S, f: once fn(mut S)) { f(mut s) }\n\n@noinline\nfn act_slow(mut s: S, f: once fn(mut S)) { f(mut s) }\n")
        t.append("@noinline\nfn act_deep(mut s: S, f: once fn(mut S)) { act_slow(mut s, |mut s| f(mut s)) }\n")
        t.append("@noinline\nfn weigh(move p: P) -> usize { 0 }\n")
        for k in range(12):
            t.append(f"@noinline\nfn turn{k}(move p: P) -> P\n    needs Alloc\n{{\n    var p = move p\n    {self.changes(k)[0]}\n    p\n}}\n")
        t.append("fn main()\n    needs Out, Alloc\n{\n    var s = S {}")
        for _ in range(self.r.randint(1, 4)):
            held = {}
            for _ in range(self.r.randint(1, 3)):
                name = self.name("p")
                spelled, held[name] = self.fresh(self.names)
                t.append(f"    let {name} = {spelled}")
            hold = self.r.choice(["act", "act_slow", "act_deep"])
            t += [f"    {hold}(mut s, |mut s| {{", *self.run(held, 1), "    })"]
        t.append(f'    for p in s.held {{ Out.println("{parts}") }}\n    Out.println("{{s.sum}} {{s.count}}")\n}}')
        self.program = "\n".join(t) + "\n"
        self.expected = "".join(self.shown(v) + "\n" for v in self.shelf) + f"0 {self.count}\n"


def judge(seed):
    g = Gen(seed)
    path = KEEP / f"{seed}.dream"
    path.write_text(g.program)
    for flags in (["run", "-O"], ["run"], ["run", "--interp"]):
        program = [] if "--interp" in flags else ["-o", str(KEEP / f"{seed}.bin")]
        try:
            ran = subprocess.run([DREAM, *flags, *program, "--no-cache", str(path)], capture_output=True, text=True, timeout=120)
        except subprocess.TimeoutExpired:
            return seed, f"{' '.join(flags)}: no end"
        if ran.stdout != g.expected or ran.returncode != 0:
            return seed, f"{' '.join(flags)}: exit {ran.returncode}\n{ran.stderr[:1500]}\nexpected\n{g.expected[:400]}\nprinted\n{ran.stdout[:400]}"
    for left in (path, KEEP / f"{seed}.bin"):
        left.unlink(missing_ok=True)
    return seed, None


def main():
    first, count = int(sys.argv[1]), int(sys.argv[2])
    jobs = int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    KEEP.mkdir(parents=True, exist_ok=True)
    bad = 0
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        for seed, why in pool.map(judge, range(first, first + count)):
            if why:
                bad += 1
                if bad <= 5:
                    print(f"seed {seed}: {why}\n")
    print(f"{count} programs, {bad} bad")
    sys.exit(bad > 0)


main()
