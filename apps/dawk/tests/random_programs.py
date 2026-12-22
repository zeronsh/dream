import concurrent.futures
import os
import random
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from escaping import escape

NAMES = ["a", "b", "c", "x"]
TABLES = ["t", "u"]
WORDS = ["foo", "bar", "a", "ab", "10", "9", "3.5", "0", "", "-2", "1e2", "abc", "B", "x1", "007", " 4 ", "+7", ".5"]
PATTERNS = ["a", "^a", "b$", "[0-9]+", "[a-z]*", "o|a", "(ab)+", ".", "a.b", "^$", "x?1", "[^a-c]", "[[:digit:]]+$", "\\.", "(a|ab)(c|bcd)?", "b{2}", "^[-+]?[0-9]"]
SEPARATORS = [" ", ":", ",", "o", "[ ,]+", "\\t", "a|b", "|", "[0-9]"]


class Maker:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.functions = []

    def number(self):
        return self.r.choice(["0", "1", "2", "3", "5", "10", "0.5", "1.25", "100", "1e3", "7"])

    def text(self):
        return '"%s"' % self.r.choice(WORDS)

    def place(self, d):
        k = self.r.randrange(8)
        if k < 4:
            return self.r.choice(NAMES)
        if k < 6:
            return "$" + self.r.choice(["1", "2", "3", "NF", "(NF > 1 ? 2 : 1)", "0"])
        return "%s[%s]" % (self.r.choice(TABLES), self.value(d - 1))

    def pattern(self):
        return "/%s/" % self.r.choice(PATTERNS)

    def value(self, d):
        r = self.r
        if d <= 0:
            return r.choice([self.number, self.text, lambda: r.choice(NAMES), lambda: "$" + r.choice("0123"), lambda: r.choice(["NF", "NR", "NF"])])()
        k = r.randrange(22)
        a = lambda: self.value(d - 1)
        if k < 4:
            return "(%s %s %s)" % (a(), r.choice("+-*"), a())
        if k == 4:
            return "(%s %s %s)" % (a(), r.choice("/%"), self.number().replace("0", "4") if r.randrange(9) else "3")
        if k < 7:
            return "(%s %s)" % (a(), a())
        if k < 9:
            return "(%s %s %s)" % (a(), r.choice(["<", "<=", "==", "!=", ">", ">="]), a())
        if k == 9:
            return "(%s ~ %s)" % (a(), self.pattern())
        if k == 10:
            return "(%s ? %s : %s)" % (a(), a(), a())
        if k == 11:
            return "(%s %s %s)" % (a(), r.choice(["&&", "||"]), a())
        if k == 12:
            return "%s(%s)" % (r.choice(["length", "int", "toupper", "tolower"]), a())
        if k == 13:
            return "substr(%s, %s%s)" % (a(), r.choice(["0", "1", "2", "3", "-1", "1.5", "NF"]), r.choice(["", ", 2", ", 0", ", 1.5", ", NF"]))
        if k == 14:
            return "index(%s, %s)" % (a(), self.text())
        if k == 15:
            return "(match(%s, %s) \":\" RSTART \":\" RLENGTH)" % (a(), self.pattern())
        if k == 16:
            return "sprintf(\"%s\", %s)" % (r.choice(["%d", "%s", "%5.1f", "%-4s|", "%04d", "%x", "%g", "%.2s", "%c", "%e", "%+d", "%i"]), a())
        if k == 17:
            return "%s%s" % (r.choice(["-", "!", "+", "- -"]), "(" + a() + ")")
        if k == 18:
            return "(%s %s %s)" % (r.choice(NAMES), r.choice(["=", "+=", "-=", "*="]), a())
        if k == 19:
            return r.choice(["%s++", "%s--", "++%s", "--%s"]) % self.r.choice(NAMES)
        if k == 20:
            return "((%s) in %s)" % (a(), r.choice(TABLES))
        if self.functions:
            return "%s(%s, %s)" % (r.choice(self.functions), a(), a())
        return a()

    def statement(self, d, inside=False):
        r = self.r
        k = r.randrange(20)
        v = lambda: self.value(r.randrange(3))
        if k < 5:
            return "print " + ", ".join(v() for _ in range(r.randrange(1, 4)))
        if k < 8:
            return "%s %s %s" % (self.place(1), r.choice(["=", "=", "=", "+=", "-=", "*="]), v())
        if k == 8:
            return "printf \"%s\\n\", %s, %s" % (r.choice(["%s-%d", "%5s|%.3f", "%d %s", "%c%s", "%-6d|%s"]), v(), v())
        if k == 9:
            return "%s(%s, %s%s)" % (r.choice(["sub", "gsub"]), self.pattern(), r.choice(['"<&>"', '""', '"x"', '"\\\\&"', '"&&"']), r.choice(["", ", $1", ", x", ", t[1]"]))
        if k == 10:
            return "n = split(%s, %s%s)" % (v(), r.choice(TABLES), r.choice(["", ', "o"', ', /[0-9]/', ', ""', ', " "', ', ":"']))
        if d <= 0:
            return self.place(0) + "++"
        body = lambda: "{ " + "; ".join(self.statement(d - 1, inside) for _ in range(r.randrange(1, 4))) + " }"
        if k == 11 or k == 12:
            return "if (%s) %s%s" % (v(), body(), r.choice(["", " else " + body()]))
        if k == 13:
            i = r.choice(["i", "j"]) + str(d)
            return "for (%s = 0; %s < %d; %s++) %s" % (i, i, r.randrange(1, 5), i, "{ " + "; ".join(self.statement(d - 1, inside) for _ in range(2)) + r.choice(["", "; if (%s == 1) continue; print %s" % (i, i), "; if (%s > 1) break" % i]) + " }")
        if k == 14:
            i = "w" + str(d)
            return "%s = 0; while (%s++ < %d) %s" % (i, i, r.randrange(1, 4), body())
        if k == 15:
            i = "q" + str(d)
            return "%s = 0; do %s while (++%s < %d)" % (i, body(), i, r.randrange(1, 4))
        if k == 16:
            return "delete %s[%s]" % (r.choice(TABLES), v())
        if k == 17:
            return "print length(%s)" % r.choice(TABLES)
        if k == 18 and not inside:
            return "if (%s) next" % v()
        return "NF = %d" % r.randrange(1, 6) if r.randrange(4) == 0 else "$%d = %s" % (r.randrange(0, 6), v())

    def program(self):
        r = self.r
        parts = ["BEGIN { t[0]; u[0]; delete t[0]; delete u[0] }"]
        for i in range(r.randrange(3)):
            name = "f%d" % i
            parts.append("function %s(a, x, l, k) { %s; return %s }" % (name, "; ".join(self.statement(1, True) for _ in range(r.randrange(1, 3))), self.value(2)))
            self.functions.append(name)
        if r.randrange(2):
            begin = [r.choice(['FS = "%s"' % r.choice(SEPARATORS), 'OFS = "-"', 'x = 3', 'CONVFMT = "%.3g"', 'RS = "%s"' % r.choice(["", ";", " ", "a", "[0-9]"]), 'c = "q"'])]
            parts.append("BEGIN { %s }" % "; ".join(begin + [self.statement(1, True) for _ in range(r.randrange(2))]))
        for _ in range(r.randrange(1, 4)):
            when = r.choice(["", "", self.value(1), self.pattern(), "NR == 2, NR == 3", "$1 ~ " + self.pattern()])
            parts.append("%s { %s }" % (when, "; ".join(self.statement(2) for _ in range(r.randrange(1, 4)))))
        parts.append("END { %s }" % "; ".join(self.statement(1, True) for _ in range(r.randrange(1, 3))) + "")
        return "\n".join(parts)

    def data(self):
        r = self.r
        lines = []
        for _ in range(r.randrange(7)):
            lines.append(r.choice(["", " ", "  "]) * (r.randrange(3) == 0) + r.choice([" ", ":", ",", "  ", "\t", " "]).join(r.choice(WORDS) for _ in range(r.randrange(6))))
        return "\n".join(lines) + r.choice(["\n", "\n", "\n", "", "\n\n"])


WAYS = [[], [], [], ["-F:"], ["-F[ :]+"], ["-F,"], ["-vRS="], ["-vRS=:"], ["-vRS=[\n ]"], ["-F:", "-vRS="], ["-vFS=a"], ["-F\\t"]]


def run(tool, program, place, words=[], files=["/i"]):
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C"}
    try:
        r = subprocess.run(tool + words + ["-f", place + "/p"] + [place + f for f in files], env=env, stdin=subprocess.DEVNULL, capture_output=True, timeout=5)
    except subprocess.TimeoutExpired:
        return ("timeout", b"")
    return (r.returncode, r.stdout[:200000])


def put(place, program, data):
    with open(place + "/p", "w") as out:
        out.write(program + "\n")
    with open(place + "/i", "w") as out:
        out.write(data)


def record(count):
    seed = kept = 0
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "random.txt"), "w") as out:
        while kept < count:
            seed += 1
            m = Maker(seed)
            program, data = m.program(), m.data()
            with tempfile.TemporaryDirectory(dir="/dev/shm") as place:
                put(place, program, data)
                first, second = run(["gawk"], program, place), run(["mawk"], program, place)
            if first == second and first[0] == 0 and 10 < len(first[1]) < 1000:
                kept += 1
                out.write("in seed%d %s\n== 0 C seed%d\n - %s\n - input\n > %s\n" % (seed, escape(data.encode()), seed, escape(program.encode()), escape(first[1])))
    print("recorded", kept, "of", seed)


def one(job):
    ours, seed = job
    m = Maker(seed)
    program, data = m.program(), m.data()
    with tempfile.TemporaryDirectory(dir="/dev/shm") as place:
        put(place, program, data)
        with open(place + "/j", "w") as out:
            out.write("\n".join(reversed(data.split("\n"))))
        r = random.Random(seed + 1)
        words, files = r.choice(WAYS), r.choice([["/i"], ["/i", "/j"], ["/j", "/i", "/i"]])
        got = run([ours], program, place, words, files)
        first = run(["gawk"], program, place, words, files)
        if got == first:
            return seed, "same", None
        others = {"posix": run(["gawk", "--posix"], program, place, words, files), "mawk": run(["mawk"], program, place, words, files)}
        if got in others.values():
            return seed, "one original", None
        if first not in others.values():
            return seed, "originals disagree", None
        if got[0] == 2 and first[0] == 2:
            return seed, "both refuse", None
    return seed, "DIFFERENT", (" ".join(words + files) + "\n" + program, data, got, first)


def main():
    if sys.argv[1] == "--record":
        return record(int(sys.argv[2]))
    ours, count, start = os.path.abspath(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    show = int(sys.argv[4]) if len(sys.argv) > 4 else 3
    counts, bad = {}, []
    with concurrent.futures.ProcessPoolExecutor(5) as pool:
        for seed, how, detail in pool.map(one, [(ours, s) for s in range(start, start + count)], chunksize=16):
            counts[how] = counts.get(how, 0) + 1
            if detail:
                bad.append((len(detail[0]) + len(detail[1]), seed, detail))
    bad.sort(key=lambda b: b[0])
    for _, seed, (program, data, got, first) in bad[:show]:
        print("--- seed", seed)
        print(program)
        print("input", repr(data))
        a, b = got[1].split(b"\n"), first[1].split(b"\n")
        at = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        print("line", at + 1, "dawk", got[0], a[at:at + 2], "gawk", first[0], b[at:at + 2])
    print(count, "programs:", ", ".join("%s %d" % c for c in sorted(counts.items())))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
