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

import facts
import kept
import leaves
os.environ.setdefault("DREAM_VERIFY", "1")

KEEP = pathlib.Path(tempfile.gettempdir()) / "dreamfuzz-unnamed"
TESTS = 10
REPAIRS = 30
DAMAGE = re.compile(r"panic|fatal|expected |given back before|given back already|did not make it|wrong place|a second time")
GUARD = "@trusted\n\nuse std.alloc.Heap\nuse std.intrinsics.ptr_set\nuse std.rt.panic\n\n" + re.sub(r"^(const|struct)", r"pub \1", kept.GUARD.strip(), flags=re.M).replace("        self.heap.free(", "        ptr_set(p, 0xDD, size)\n        self.heap.free(") + "\n"

PRELUDE = """use std.alloc.{Arena, Heap}
use guard.Guard

struct In { looks: Vec<u64> = [], other: String = "" }
struct S { inner: In = In {}, all: Vec<u64> = [], two: (Vec<u64>, String) = ([], ""), id: usize = 0 }
struct Wide { s: S = S {}, more: String = "", may: S? = None, id: usize = 0 }
enum Way { Left(Vec<u64>), Both { v: Vec<u64>, s: S }, Gone }

impl S {
    fn new(n: usize) -> S
        needs Alloc
    {
        S { inner: In { looks: ones(n), other: name(n) }, all: ones(n + 1), two: (ones(n + 2), name(n + 3)), id: n }
    }
    fn seen(self) -> usize { self.all.len + self.id }
    fn step(mut self) -> usize { self.id += 1; self.id }
    fn grow(mut self) -> usize needs Alloc { self.all.push(2); self.inner.other.push_str(" and more"); self.all.len }
    fn renamed(move self, id: usize) -> S { S { ..self, id } }
    fn grown(move self) -> S needs Alloc { var s = move self; s.all.push(7); s }
    fn insides(move self) -> In { move self.inner }
    fn first(self) -> view In { self.inner }
    fn word(self) -> str { self.inner.other }
    fn row(self) -> [u64] { self.all }
    fn given(mut self) -> Vec<u64> { take(mut self.all) }
}
trait Step {
    fn go(mut self) -> usize
    fn weigh(self) -> usize
}
impl Step for S {
    fn go(mut self) -> usize { self.id += 2; self.id }
    fn weigh(self) -> usize { weight(self) }
}
impl Step for Vec<u64> {
    fn go(mut self) -> usize { self.pop() else { 4 }; self.len }
    fn weigh(self) -> usize { sum(self) }
}

fn ones(n: usize) -> Vec<u64> needs Alloc { [n as u64 + 1; n % 7 + 1] }
fn name(n: usize) -> String needs Alloc { "a name that needs a block {n}" }
fn sum(v: [u64]) -> usize { var all = 0usize; for x in v { all = all *% 31 +% x as usize }; all }
fn weight(s: S) -> usize { sum(s.inner.looks) +% s.inner.other.len *% 7 +% sum(s.all) *% 3 +% sum(s.two.0) *% 5 +% s.two.1.len +% s.id }
fn pair(n: usize) -> (Vec<u64>, S) needs Alloc { (ones(n), S.new(n + 1)) }
fn maybe(n: usize) -> S? needs Alloc { if n % 3 > 0 { Some(S.new(n)) } else { None } }
fn maybe_list(n: usize) -> Vec<u64>? needs Alloc { if n % 3 > 0 { Some(ones(n)) } else { None } }
fn wide(n: usize) -> Wide needs Alloc { Wide { s: S.new(n), more: name(n), may: maybe(n + 1), id: n } }
fn beside_it(n: usize) -> (String, Wide) needs Alloc { (name(n), wide(n + 1)) }
fn failing(n: usize) -> S needs Alloc fails usize { if n % 3 == 0 { fail n }; S.new(n) }
fn failing_list(n: usize) -> Vec<u64> needs Alloc fails usize { if n % 3 == 0 { fail n }; ones(n) }
fn way(n: usize) -> Way needs Alloc { match n % 3 { 0 => Left(ones(n)), 1 => Both { v: ones(n), s: S.new(n) }, _ => Gone } }
fn same<T>(move x: T) -> T { move x }
fn used<T: Step>(move x: T) -> usize { x.weigh() }
fn lost<T>(move x: T) -> usize { 3 }
fn any_step<T: Step>(mut it: T) -> usize { it.go() }
fn both(move a: Vec<u64>, move b: S, n: usize) -> usize { sum(a) ^ weight(b) ^ n }
fn beside(a: [u64], b: S, c: str) -> usize { sum(a) ^ weight(b) ^ c.len }
fn many(n: usize) -> Iter<S> needs Alloc { for i in 0..n % 4 { yield S.new(i) } }
fn run<T>(f: fn() -> T) -> T { f() }
"""


class Gen(kept.Gen):
    def __init__(self, seed):
        super().__init__(seed)
        self.r = random.Random(seed)

    def n(self, deep=0):
        r = self.r
        if deep <= 0 or r.random() < 0.6:
            return r.choice(["k", "sum % 9", str(r.randrange(9)), str(r.randrange(9))])
        return f"{self.count_of(deep - 1)} % 9"

    def list_of(self, deep):
        r, d = self.r, deep - 1
        if deep <= 0:
            return f"ones({self.n()})"
        return r.choice([
            lambda: f"ones({self.n(d)})",
            lambda: f"{self.thing(d)}.all",
            lambda: f"{self.thing(d)}.inner.looks",
            lambda: f"{self.thing(d)}.two.0",
            lambda: f"{self.inside(d)}.looks",
            lambda: f"pair({self.n(d)}).0",
            lambda: f"pair({self.n(d)}).1.all",
            lambda: f"{self.thing(d)}.given()",
            lambda: f"same({self.list_of(d)})",
            lambda: f"(maybe_list({self.n(d)}) else {{ {self.list_of(d)} }})",
            lambda: f"(failing_list({self.n(d)}) catch {{ e => ones(e) }})",
            lambda: f"(if {self.true(d)} {{ {self.list_of(d)} }} else {{ {self.list_of(d)} }})",
            lambda: f"(match way({self.n(d)}) {{ Left(v) => v, Both {{ s, .. }} => {self.r.choice(['s.all', 'move s.inner.looks', 'ones(s.id)'])}, Gone => {self.list_of(d)} }})",
            lambda: f"run(|| {self.list_of(d)})",
            lambda: f"{{ var {(v := self.fresh('v'))} = {self.thing(d)}; {v}.id += 1; move {v}.all }}",
            lambda: f"({self.list_of(d)}, {self.thing(d)}).0",
            lambda: f"S {{ all: {self.list_of(d)}, inner: {self.inside(d)} }}.all",
            lambda: f"{self.list_of(d)}.clone()",
            lambda: f"({self.failed(d)}).all",
        ])()

    def failed(self, d):
        return self.r.choice([f"failing({self.n(d)})?", f"failing({self.n(d)}) else {{ return sum }}", f"maybe({self.n(d)}) else {{ {self.r.choice(['return sum', 'break', 'continue'] if self.loops else ['return sum'])} }}", f"failing({self.n(d)}) catch {{ e => return e }}"])

    def inside(self, deep):
        r, d = self.r, deep - 1
        if deep <= 0:
            return f"S.new({self.n()}).inner"
        return r.choice([
            lambda: f"{self.thing(d)}.inner",
            lambda: f"{self.thing(d)}.insides()",
            lambda: f"In {{ looks: {self.list_of(d)}, other: name({self.n(d)}) }}",
            lambda: f"same({self.inside(d)})",
        ])()

    def thing(self, deep):
        r, d = self.r, deep - 1
        if deep <= 0:
            return f"S.new({self.n()})"
        return r.choice([
            lambda: f"S.new({self.n(d)})",
            lambda: f"S.new({self.n(d)})",
            lambda: f"{self.thing(d)}.renamed({self.n(d)})",
            lambda: f"{self.thing(d)}.grown()",
            lambda: f"pair({self.n(d)}).1",
            lambda: f"same({self.thing(d)})",
            lambda: f"(maybe({self.n(d)}) else {{ {self.thing(d)} }})",
            lambda: f"(failing({self.n(d)}) catch {{ e => {self.thing(d)} }})",
            lambda: f"({self.failed(d)})",
            lambda: f"(if {self.true(d)} {{ {self.thing(d)} }} else {{ {self.thing(d)} }})",
            lambda: f"S {{ all: {self.list_of(d)}, inner: {self.inside(d)}, id: {self.n(d)} }}",
            lambda: f"S {{ ..{self.thing(d)}, all: {self.list_of(d)} }}",
            lambda: f"(match way({self.n(d)}) {{ Both {{ s, .. }} => s, _ => {self.thing(d)} }})",
            lambda: f"run(|| {self.thing(d)})",
        ])()

    def part(self, d):
        r = self.r
        w = r.choice([f"wide({self.n(d)})", f"beside_it({self.n(d)}).1", f"same(wide({self.n(d)}))", f"Wide {{ s: {self.thing(d)}, may: maybe({self.n(d)}) }}"])
        return r.choice([f"{w}.s", f"pair({self.n(d)}).1", f"({self.list_of(d)}, {self.thing(d)}).1"]), w

    def fields(self):
        r, x, y = self.r, self.fresh("x"), self.fresh("y")
        return r.choice([
            (f"all: {x}", f"sum({x})"),
            (f"inner: {x}", f"{x}.looks.len +% {x}.other.len"),
            (f"inner: In {{ looks: {x}, .. }}", f"sum({x})"),
            (f"two: ({x}, _)", f"sum({x})"),
            (f"two: ({x}, {y}), all: _", f"sum({x}) +% {y}.len"),
            (f"id: {x}", x),
            (f"id: {x}, inner: {y}", f"{x} +% {y}.other.len"),
        ])

    def opened(self, d):
        r = self.r
        s, w = self.part(d)
        (one, a), (two, b) = self.fields(), self.fields()
        x = self.fresh("x")
        first, second = f"S {{ {one}, .. }}", f"S {{ {two}, .. }}"
        of, then = r.choice([
            (s, [(first, a)]),
            (s, [(f"{first} if {self.n()} > 4", a), (second, b)]),
            (s, [(first if "id:" in one else f"S {{ id: 1..=4, {one}, .. }}", a), ("_", "5")]),
            (f"{w}.may", [(f"Some({first})", a), ("None", "6")]),
            (f"{w}.may", [(f"Some({x})", f"weight({x})"), ("_", "7")]),
            (w, [(f"Wide {{ s: {first}, more: {x}, .. }}", f"({a}) +% {x}.len")]),
        ])
        return of, then

    def true(self, deep):
        r, d = self.r, deep - 1
        if deep <= 0:
            return f"{self.n()} % 2 == {r.randrange(2)}"
        return r.choice([
            lambda: f"{self.count_of(d)} % 2 == 0",
            lambda: f"{self.list_of(d)} == {self.list_of(d)}",
            lambda: f"{self.n(d)} > 3 && {self.count_of(d)} > 4",
            lambda: f"(maybe_list({self.n(d)}) is Some({(v := self.fresh('v'))}) && {v}.len > {r.randrange(5)})",
            lambda: f"(way({self.n(d)}) is Both {{ s, .. }} && s.id > {r.randrange(5)})",
            lambda: f"(maybe({self.n(d)}) is None)",
        ])()

    def looked_into(self, d):
        of, arms = self.opened(d)
        if self.r.random() < 0.6:
            tail = "" if arms[-1][0] in ("_", "None") or " if " in arms[0][0] or len(arms) == 1 else "_ => 9"
            return f"(match {of} {{\n" + "\n".join(f"{p} => {v}" for p, v in arms) + f"\n{tail}}})"
        p, v = arms[0]
        return f"(if {of} is {p.replace(' if ', ' && ')} {{ {v} }} else {{ 8 }})"

    def count_of(self, deep):
        r, d = self.r, deep - 1
        if deep <= 0:
            return r.choice([f"ones({self.n()}).len", f"S.new({self.n()}).{r.choice(['step()', 'go()', 'grow()', 'seen()', 'id'])}"])
        x = self.fresh("x")
        return r.choice([
            lambda: self.looked_into(d),
            lambda: self.looked_into(d),
            lambda: f"{self.list_of(d)}.len",
            lambda: f"sum({self.list_of(d)})",
            lambda: f"weight({self.thing(d)})",
            lambda: f"{self.thing(d)}.{r.choice(['step()', 'go()', 'grow()', 'seen()', 'id', 'weigh()'])}",
            lambda: f"{self.thing(d)}.{r.choice(['first().looks.len', 'first().other.len', 'word().len', 'row().len', 'inner.looks.len', 'inner.other.len', 'two.1.len', 'all[0] as usize'])}",
            lambda: f"used({self.list_of(d) if r.random() < 0.5 else self.thing(d)})",
            lambda: f"lost({r.choice([self.list_of, self.thing, self.inside])(d)})",
            lambda: f"any_step(mut {self.list_of(d) if r.random() < 0.5 else self.thing(d)})",
            lambda: f"both({self.list_of(d)}, {self.thing(d)}, {self.n(d)})",
            lambda: f"beside({self.list_of(d)}, {self.thing(d)}, {self.thing(d)}.{r.choice(['word()', 'inner.other', 'two.1'])})",
            lambda: f"[{self.list_of(d)}, {self.list_of(d)}][{r.randrange(2)}].len",
            lambda: f"{self.list_of(d)}.iter().map(|{x}| {x} as usize +% {self.n(d)}).sum()",
            lambda: f"[{self.thing(d)}, {self.thing(d)}].iter().map(|{x}| weight({x})).max() else {{ 1 }}",
            lambda: f"\"{{{self.n(d)}}} {{S.new({self.n()}).inner.other}}\".len",
            lambda: f"(match {self.thing(d)} {{ S {{ inner, id, .. }} => {r.choice(['inner.looks.len', 'id', 'used(inner.looks)'])} }})",
            lambda: f"(if {self.true(d)} {{ {self.count_of(d)} }} else {{ {self.count_of(d)} }})",
        ])()

    def statement(self, deep):
        r, d = self.r, r_depth(self.r)
        v, w = self.fresh("v"), self.fresh("v")
        how = r.randrange(19 if deep > 0 else 11)
        if how == 17:
            return self.line(f"sum +%= {self.looked_into(d)}")
        if how == 18:
            of, arms = self.opened(d)
            p, n = arms[0][0].split(" if ")[0], self.fresh("n")
            self.loops += 1
            inner = self.statement(deep - 1)
            self.loops -= 1
            return self.line(f"var {n} = 0\nwhile {n} < 3 && {of} is {p} {{\n{n} += 1\nsum +%= {arms[0][1]}\n", inner, "}")
        if how < 3:
            return self.line(f"sum +%= {self.count_of(d)}")
        if how == 3:
            return self.line(f"let {v} = {self.list_of(d)}\nsum = sum *% 7 +% sum({v})")
        if how == 4:
            return self.line(f"let {v} = {self.thing(d)}\nsum = sum *% 7 +% weight({v})")
        if how == 5:
            return self.line(f"let ({v}, _) = {r.choice([f'pair({self.n(d)})', f'({self.list_of(d)}, {self.thing(d)})'])}\nsum +%= sum({v})")
        if how == 6:
            return self.line(f"var S {{ inner: {v}, id: {w}, .. }} = {self.thing(d)}\nsum +%= {v}.looks.len +% {w}")
        if how == 7:
            return self.line(r.choice([self.list_of, self.thing, self.inside])(d))
        if how == 8:
            return self.line(f"var {v} = {self.list_of(d)}\n{v} = {self.list_of(d)}\nsum +%= sum({v})")
        if how == 9:
            return self.line(f"var {v} = {self.thing(d)}\n{v}.{r.choice(['all', 'inner.looks', 'two.0'])} = {self.list_of(d)}\nsum +%= weight({v})")
        if how == 10:
            return self.line(f"{self.thing(d)}.{r.choice(['step()', 'grow()', 'insides()', 'given()', 'renamed(3)', 'first()'])}")
        self.loops += how in (13, 14, 15)
        inner = [self.statement(deep - 1) for _ in range(r.randrange(1, 3))]
        self.loops -= how in (13, 14, 15)
        if how == 11:
            return self.line(f"if {self.true(d)} {{\n", *inner, "}")
        if how == 12:
            return self.line(f"match {self.r.choice([f'maybe({self.n(d)})', f'Some({self.thing(d)})'])} {{\nSome({v}) => {{\nsum +%= {v}.id\n", *inner, "}\nNone => {}\n}")
        if how == 13:
            return self.line(f"var {w} = 0\nwhile {w} < 4 && {self.true(d)} {{\n{w} += 1\n", *inner, "}")
        if how == 14:
            return self.line(f"for {v} in {r.choice([f'many({self.n(d)})', f'[{self.thing(d)}, {self.thing(d)}]'])} {{\nsum +%= weight({v})\n", *inner, "}")
        if how == 15:
            return self.line(f"for {v} in {self.list_of(d)} {{\nsum +%= {v} as usize\n", *inner, "}")
        return self.line("{\n", *inner, "}")

    def program(self):
        parts = []
        for k in range(TESTS):
            self.loops = 0
            body = [self.statement(2) for _ in range(self.r.choice([1, 1, 2, 3]))]
            parts.append(kept.cat(f"\nfn made{k}(k: usize) -> usize\n    needs Alloc\n    fails usize\n{{\nvar sum = k\n", *body, "sum\n}\n"))
            parts.append(test_of(k, f"(made{k}(i) catch {{ e => e +% 1 }})"))
        return facts.cat(PRELUDE, *parts)


def test_of(k, made):
    return (
        f"fn all{k}() -> usize needs Alloc {{ var all = 0usize; for i in 0..5usize {{ all = all *% 31 +% {made} }}; all }}\n"
        f'test "{k}"\n{{\nlet a = {{\nprovide Alloc = Arena {{}}\nall{k}()\n}}\nlet b = {{\nprovide Alloc = Heap {{}}\nall{k}()\n}}\nlet c = {{\nprovide Alloc = Guard {{}}\nall{k}()\n}}\nexpect a == b\nexpect a == c\n}}\n'
    )


def r_depth(r):
    return r.choice([1, 2, 2, 3, 3, 4])


def judge(seed, gen, keep):
    home = keep / str(seed)
    home.mkdir(parents=True, exist_ok=True)
    (home / "guard.dream").write_text(GUARD)
    path = home / "main.dream"
    tree = gen(seed).program()
    for _ in range(REPAIRS):
        path.write_text(facts.shown(tree)[0])
        said = leaves.said_of(path)
        wrong = [d for d in said if d["severity"] == "error"]
        if not wrong:
            break
        places = [f"error {d['message']}\n --> case.dream:{d['location']['line']}:{d['location']['column']}\n" for d in wrong if d.get("location")]
        if not facts.repaired(tree, "".join(places)):
            return seed, "rejected", " ".join(places)[:300]
    else:
        return seed, "rejected", "too often"
    lines, lines_of = {d["location"]["line"] for d in said if d["code"] == "W0526"}, leaves.reached(facts.shown(tree)[0])
    told = "agreed"
    ran = subprocess.run([leaves.DREAM, "test", "--interp", str(path)], capture_output=True, text=True, timeout=300)
    if DAMAGE.search(ran.stdout + ran.stderr) or " passed, " not in ran.stdout + ran.stderr:
        return seed, "failed", "test --interp: " + (ran.stdout + ran.stderr)[:600]
    for how in [["test"], ["test", "-O"]]:
        ran = subprocess.run([leaves.DREAM, *how, str(path)], capture_output=True, text=True, timeout=120)
        said = ran.stdout + ran.stderr
        if ran.returncode == 0 and "0 failed" in said:
            continue
        shown = " ".join(how) + ": " + "\n".join(x for x in said.split("\n") if "warning" not in x and "also at" not in x)[:600]
        leaks = leaves.left(said)
        if DAMAGE.search(said) or not leaks:
            return seed, "failed", shown
        silent = [t for t in leaks if not lines & lines_of(t)]
        if silent:
            return seed, "silent", f"test {silent[0]}: {leaks[silent[0]][0]}"
        told = "told"
    return seed, told, ""


def looked_at(seed, gen, keep):
    found = judge(seed, gen, keep)
    shutil.rmtree(keep / str(seed) / ".dream", ignore_errors=True)
    return found


def main(gen=Gen, keep=KEEP, tests=TESTS):
    if len(sys.argv) < 3:
        sys.exit(f"usage: {pathlib.Path(sys.argv[0]).name} FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        results = list(pool.map(lambda seed: looked_at(seed, gen, keep), range(first, first + count)))
    of = collections.Counter(how for _, how, _ in results)
    print(f"{count} programs of {tests} tests: {of['agreed']} agreed, {of['rejected']} rejected, {of['told']} leave what they tell of, {of['silent']} leave more, {of['failed']} failed")
    for said, n in collections.Counter(re.sub(r"\d+", "#", said)[:200] for _, how, said in results if how == "rejected").most_common(5):
        print(f"{n} times {said}")
    bad = [x for how in ("failed", "silent") for x in results if x[1] == how]
    for seed, how, said in bad[:12]:
        print(f"{keep / str(seed)}/main.dream {how}: {said[:300]}")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
