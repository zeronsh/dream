import os
import random
import re
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

SCALARS = {"u8": 255, "u16": 65535, "u32": 2**32 - 1, "u64": 2**64 - 1, "i16": 32767, "bool": 1}
WHOLE = 2**64 - 1


class Case:
    def __init__(self, dice):
        self.dice, self.types, self.names = dice, [], 0

    def kind(self, deep, foreign):
        d = self.dice
        what = d.choice(["scalar", "array", "array", "struct"] + ([] if foreign else ["tuple"])) if deep else "scalar"
        if what == "scalar":
            return ("scalar", d.choice([s for s in SCALARS if not (foreign and s == "bool")]))
        if what == "array":
            return ("array", self.kind(deep - 1, foreign), d.randint(1, 6))
        parts = [self.kind(deep - 1, foreign) for _ in range(d.randint(2, 4))]
        if what == "tuple":
            return ("tuple", parts)
        name = f"S{len(self.types)}"
        self.types.append(None)
        packed = foreign and d.random() < 0.1
        fields = ", ".join(f"f{k}: {self.name(p)}" for k, p in enumerate(parts))
        self.types[int(name[1:])] = ("@packed\n" if packed else "") + ("foreign " if foreign else "") + f"struct {name} {{ {fields} }}\n" + f"impl Copy for {name} {{}}\n"
        return ("struct", parts, name)

    def name(self, t):
        if t[0] == "scalar":
            return t[1]
        if t[0] == "array":
            return f"[{self.name(t[1])}; {t[2]}]"
        return t[2] if t[0] == "struct" else "(" + ", ".join(map(self.name, t[1])) + ")"

    def value(self, t):
        if t[0] == "scalar":
            return self.dice.randint(0, SCALARS[t[1]])
        return [self.value(p) for p in ([t[1]] * t[2] if t[0] == "array" else t[1])]

    def written(self, t, v):
        if t[0] == "scalar":
            return ("true" if v else "false") if t[1] == "bool" else str(v)
        if t[0] == "array":
            return "[" + ", ".join(self.written(t[1], x) for x in v) + "]"
        parts = [self.written(p, x) for p, x in zip(t[1], v)]
        return f"{t[2]} {{ " + ", ".join(f"f{k}: {p}" for k, p in enumerate(parts)) + " }" if t[0] == "struct" else "(" + ", ".join(parts) + ")"

    def leaves(self, t, v, at):
        if t[0] == "scalar":
            return [(at, v)]
        parts = [(t[1], f"{at}[{k}]") for k in range(t[2])] if t[0] == "array" else [(p, f"{at}.{'f' if t[0] == 'struct' else ''}{k}") for k, p in enumerate(t[1])]
        return [leaf for (p, a), x in zip(parts, v) for leaf in self.leaves(p, x, a)]

    def pattern(self, t, v, top=False):
        d = self.dice
        if not top and d.random() < 0.15:
            return "_", []
        if t[0] == "scalar" or not top and d.random() < 0.2:
            self.names += 1
            name = f"v{self.names}"
            return ("mut " if t[0] == "scalar" and t[1] != "bool" and d.random() < 0.2 else "") + name, self.leaves(t, v, name)
        if t[0] != "array":
            each = [self.pattern(p, x) for p, x in zip(t[1], v)]
            seen = [leaf for e in each for leaf in e[1]]
            if t[0] == "tuple":
                return "(" + ", ".join(e[0] for e in each) + ")", seen
            kept = [f"f{k}: {e[0]}" for k, e in enumerate(each) if d.random() < 0.8 or e[1]]
            return f"{t[2]} {{ " + ", ".join(kept + [".."]) + " }", seen
        n = t[2]
        if d.random() < 0.5:
            each = [self.pattern(t[1], x) for x in v]
            return "[" + ", ".join(e[0] for e in each) + "]", [leaf for e in each for leaf in e[1]]
        before = d.randint(0, n)
        after = d.randint(0, n - before)
        first, last = [self.pattern(t[1], x) for x in v[:before]], [self.pattern(t[1], x) for x in v[n - after:]]
        rest, seen = "..", []
        if d.random() < 0.4 and n - before - after > 0:
            self.names += 1
            rest = f"..v{self.names}"
            seen = self.leaves(("array", t[1], n - before - after), v[before:n - after], f"v{self.names}")
        return "[" + ", ".join([e[0] for e in first] + [rest] + [e[0] for e in last]) + "]", [leaf for e in first + last for leaf in e[1]] + seen


def summed(leaves):
    text, total = "    var sum = 7u64\n", 7
    for at, v in leaves:
        text += f"    sum = (sum ^ {at} as u64) *% 1000003\n"
        total = (total ^ v) * 1000003 & WHOLE
    return text + "    sum\n", total


def program(seed):
    dice = random.Random(seed)
    case, work, calls, wanted = Case(dice), "", "", []
    for k in range(12):
        while True:
            foreign = dice.random() < 0.4
            t = case.kind(3, foreign)
            if t[0] != "scalar":
                break
        v, w, name = case.value(t), case.value(t), case.name(t)
        pattern, leaves = case.pattern(t, v, True)
        text, total = summed(leaves)
        wanted.append(total)
        load = dice.choice(["p.load()", "p.load()", "p.peek()", "p.add(1).load()"])
        at = "p.add(1)" if "add" in load else "p"
        store = "" if "peek" in load else f"    {at}.store(other)\n"
        work += f"@noinline\nfn c{k}(p: ptr<{name}>, other: {name}) -> u64 {{\n    let {pattern} = {load}\n{store}{text}}}\n"
        calls += f"    var a{k}: [{name}; 2] = [{case.written(t, w if 'add' in load else v)}, {case.written(t, v if 'add' in load else w)}]\n    Out.println(\"{{c{k}(addr_of_mut(mut a{k}).cast<{name}>(), {case.written(t, w)})}}\")\n"
    head = "@trusted\n\nuse std.intrinsics.addr_of_mut\n\n"
    return head + "\n".join(case.types) + work + "fn main()\n    needs Out\n{\n" + calls + "}\n", wanted


def main():
    first, count = int(sys.argv[1]), int(sys.argv[2])
    dream = os.environ.get("DREAM", "target/fastrel/dream")
    ways = os.environ.get("WAYS", "--debug -O --small").split()
    bad = refused = apart = 0
    with tempfile.TemporaryDirectory() as place:
        source, made = f"{place}/loaded.dream", f"{place}/loaded"
        for seed in range(first, first + count):
            text, wanted = program(seed)
            open(source, "w").write(text)
            for way in ways:
                built = subprocess.run([dream, "build", way, "--no-cache", "--accept-assume", source, "-o", made], capture_output=True, text=True, cwd=place)
                if built.returncode and set(re.findall("error (E\\d+)", built.stderr)) == {"E0721"}:
                    apart += 1
                    break
                if built.returncode:
                    refused += 1
                    print(f"seed {seed} {way}: refused\n{built.stderr[:600]}")
                    break
                ran = subprocess.run([made], capture_output=True, text=True)
                if ran.returncode or ran.stdout.split() != [str(x) for x in wanted]:
                    bad += 1
                    print(f"seed {seed} {way}: wrong, wanted {wanted}\ngot {ran.stdout.split()} {ran.stderr[:300]}")
    print(f"{count} programs from {first}: {bad} wrong, {refused} refused, {apart} left out for a place in a packed struct")
    sys.exit(bad > 0 or refused > 0)


main()
