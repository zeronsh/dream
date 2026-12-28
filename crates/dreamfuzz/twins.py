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

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-twins-"))
SITES = int(os.environ.get("SITES_IN_A_PROGRAM") or 24)
WIDTHS = [6, 8, 16, 24, 50]

HEAD = """use std.lock.Lock
use std.refs.{Cells, Ref}

struct Big { a: [u32; WIDTH], k: u32 }
struct Pair { left: Big, right: Big }
struct Store { bigs: Vec<Big>, rows: Vec<[Big; 2]>, pairs: Vec<Pair>, one: Big, n: u32 }
struct Look { all: [Big], first: view Big }
struct Held { store: Store, cells: Cells<u32>, gate: Lock<Vec<u32>>, cell: Ref<u32> }
struct Handles { cells: Cells<u32>, cell: Ref<u32> }
struct Plain { numbers: Vec<u32>, name: String, big: Big, rows: Vec<Vec<Big>> }

fn big(k: u32) -> Big { var b = Big { a: [k; WIDTH], k }; b.a[1] = k +% 1; b }

fn store(k: u32) -> Store
    needs Alloc
{
    Store {
        bigs: [big(k), big(k + 1), big(k + 2)],
        rows: [[big(k + 3), big(k + 4)], [big(k + 5), big(k + 6)], [big(k + 7), big(k + 8)]],
        pairs: [Pair { left: big(k + 9), right: big(k + 10) }, Pair { left: big(k + 11), right: big(k + 12) }, Pair { left: big(k + 13), right: big(k + 14) }],
        one: big(k + 17),
        n: 1,
    }
}

fn held(k: u32) -> Held
    needs Alloc
{
    Held { store: store(k), cells: Cells.new(3, k), gate: Lock.new([k, k + 1]), cell: Ref.new(k) }
}

fn plain(k: u32) -> Plain
    needs Alloc
{
    Plain { numbers: [k, k + 1], name: "ab".to_string(), big: big(k), rows: [[big(k)], [big(k + 1), big(k + 2)]] }
}

@noinline
fn seen(b: Big) -> u32 { b.k *% 7 +% b.a[1] *% 31 +% b.a[WIDTH - 1] }

@noinline
fn summed(s: Store) -> u32 {
    var t = s.n +% seen(s.one)
    for b in s.bigs { t = t *% 3 +% seen(b) }
    for r in s.rows { t = t *% 3 +% seen(r[0]) +% seen(r[1]) }
    for p in s.pairs { t = t *% 3 +% seen(p.left) +% seen(p.right) }
    t
}

@noinline
fn look_of(s: Store) -> Look { Look { all: s.bigs[..], first: s.one } }
@noinline
fn list_of(s: Store) -> [Big] { s.bigs[..] }
@noinline
fn store_of(w: (Store, u32)) -> view Store { w.0 }
fn near_of(w: (Store, u32)) -> view Store { w.0 }

@noinline
fn row_of(b: Big) -> [u32] { b.a[..] }
@noinline
fn seen_row(b: [u32]) -> u32 { b[0] *% 7 +% b[1] *% 31 +% b[WIDTH - 1] }
@noinline
fn seen_tail(b: [u32]) -> u32 { b[0] *% 7 +% b[WIDTH - 2] }

@noinline
fn overwrites(n: u32) -> u32 {
    var a = [n; 700]
    for mut x in mut a { x += n }
    a[7]
}
"""

LEAVES = {
    "Store": ["S.bigs[I]", "S.rows[I][1]", "S.pairs[I].left", "S.pairs[I].right", "S.one", "S.bigs[I + 1]", "S.rows[2 - I][0]"],
    "Look": ["S.all[I]", "S.all[1]"],
    "Held": ["S.store.bigs[I]", "S.store.one", "S.store.rows[I][0]"],
    "Plain": ["S.big", "S.rows[I][0]"],
    "[Big]": ["S[I]", "S[I + 1]"],
}
MAKES = {"Store": "store(K)", "Held": "held(K)", "Plain": "plain(K)"}

OUTS = {
    "Vec<u32>": ("[K, K + 1, K + 2]", ["o[0] = b.k", "o.push(n)", "o.clear()", "o = [n; 90]", "for mut x in mut o { x +%= n }"], "for x in O { t = t *% 5 +% x }"),
    "Vec<Big>": ("[big(K), big(K + 1), big(K + 2)]", ["for mut x in mut o { x.k +%= 7 }", "o.push(b)", "o.clear()", "o = [big(n); 5]", "o.truncate(1)"], "for x in O { t = t *% 5 +% seen(x) }"),
    "Big": ("big(K)", ["o.k +%= 9", "o = big(n)", "o.a[1] +%= b.k", "o = b"], "t = t *% 5 +% seen(O)"),
    "u32": ("K", ["o +%= n + 1", "o = b.k", "o = 0"], "t = t *% 5 +% O"),
    "String": ("\"K\".to_string()", ["o.push('x')", "o = \"{n}{n}\"", "o.clear()"], "t = t *% 5 +% O.len as u32"),
    "Store": ("store(K)", ["for mut x in mut o.bigs { x.k +%= 5 }", "o.one.a[1] +%= 5", "for mut x in mut o.rows { x[1].k +%= 5; x[0].a[1] = 3 }", "for mut x in mut o.pairs { x.left.k +%= 5; x.right.k = n }", "o = store(n + 90)", "o.bigs = []", "o.pairs[0].left = b", "o.rows[1][1].k = 0"], "t = t *% 5 +% summed(O)"),
    "Plain": ("plain(K)", ["o.big.k +%= 5", "o = plain(n + 7)", "for mut x in mut o.rows { x[0].a[1] +%= 3 }", "o.rows = []", "o.numbers.push(b.k)"], "t = t *% 5 +% seen(O.big) +% O.numbers.len as u32"),
    "Held": ("held(K)", ["for mut x in mut o.store.bigs { x.k +%= 5 }", "o.store.one.k +%= 5", "o.store = store(n + 3)", "o.cells.at(0).set(n)", "o.gate.change(|mut v| { v.push(n); 0u32 })", "o.cell.set(b.k)"], "t = t *% 5 +% summed(O.store) +% O.cells.at(0).get() +% O.cell.get()"),
    "Vec<Big?>": ("[Some(big(K)), None]", ["o[0] = Some(b)", "o.push(None)", "o.clear()"], "for x in O { if x is Some(y) { t = t *% 5 +% seen(y) } }"),
    "Handles": ("Handles { cells: Cells.new(3, K), cell: Ref.new(K) }", ["o.cells.at(1).set(n + 4)", "o.cell.set(b.k)", "o.cell = Ref.new(n)"], "t = t *% 5 +% O.cells.at(1).get() +% O.cell.get()"),
    "Cells<u32>": ("Cells.new(3, K)", ["o.at(0).set(n + 4)", "o.at(2).set(b.k)", "o = Cells.new(4, n)"], "t = t *% 5 +% O.at(0).get()"),
    "Lock<Vec<u32>>": ("Lock.new([K])", ["o.change(|mut v| { v.push(n); 0u32 })", "o = Lock.new([n])"], "t = t *% 5 +% O.read(|v| v.len as u32)"),
    "(Store, u32)": (None, ["for mut x in mut o.0.bigs { x.k +%= 5; x.a[1] = 6 }", "o.0.one.k +%= 5", "for mut x in mut o.0.rows { x[1].k +%= 5; x[0].k = 3 }", "o = (store(n + 90), 1u32)"], "t = t *% 5 +% summed(O.0)"),
    "Vec<Store>": (None, ["for mut s in mut o { for mut x in mut s.bigs { x.k +%= 5; x.a[1] = 6 } }", "for mut s in mut o { s.one.k +%= 5 }", "o.push(store(n))", "o.clear()"], "for x in O { t = t *% 5 +% summed(x) }"),
    "Store?": (None, ["if o is Some(mut s) { for mut x in mut s.bigs { x.k +%= 5 } }", "if o is Some(mut s) { s.one.k +%= 5 }", "o = Some(store(n + 90))"], "if O is Some(x) { t = t *% 5 +% summed(x) }"),
    "[Big]": (None, ["o[0].k +%= n", "o[1].a[1] = b.k", "o[0] = b", "for mut x in mut o { x.k +%= 3 }", "for mut x in mut o { x.a[1] = 4 }"], "for x in O { t = t *% 5 +% seen(x) }"),
    "Vec<view Big>": (None, ["o.push(o[0])", "o.clear()", "o.truncate(1)"], "for x in O { t = t *% 5 +% seen(x) }"),
    "Look": (None, ["o.all = o.all[1..]", "o.first = o.all[0]"], "t = t *% 5 +% seen(O.first)"),
}
PARTS = {
    "Store": [("Vec<Big>", "S.bigs"), ("Big", "S.one"), ("Big", "S.bigs[0]"), ("Big", "S.pairs[1].left"), ("u32", "S.n"), ("u32", "S.one.k"), ("Store", "S"), ("[Big]", "S.bigs[..]")],
    "Held": [("Store", "S.store"), ("Vec<Big>", "S.store.bigs"), ("Big", "S.store.one"), ("Held", "S"), ("Cells<u32>", "S.cells"), ("Lock<Vec<u32>>", "S.gate")],
    "Plain": [("Big", "S.big"), ("Vec<u32>", "S.numbers"), ("String", "S.name"), ("Plain", "S")],
    "Look": [("Look", "S")],
}
VIEWS = {
    "Store": {"Vec<view Big>": "[S.bigs[0], S.one]", "Look": "Look { all: S.bigs[..], first: S.one }"},
    "Held": {"Vec<view Big>": "[S.store.one]", "Look": "Look { all: S.store.bigs[..], first: S.store.one }", "Cells<u32>": "S.cells", "Handles": "Handles { cells: S.cells, cell: S.cell }"},
    "Plain": {"Vec<view Big>": "[S.big]"},
    "Look": {"Look": "Look { all: S.all, first: S.first }"},
    "[Big]": {"Vec<view Big>": "[S[0]]"},
}
CHANGES = {
    "Store": "for mut x in mut S.bigs { x.k = 77; x.a[1] = 78 }\nfor mut x in mut S.rows { x[0].k = 79; x[1].k = 80 }\nfor mut x in mut S.pairs { x.left.k = 81; x.right.a[1] = 82 }\nS.one.k = 83",
    "Held": "for mut x in mut S.store.bigs { x.k = 77; x.a[1] = 78 }\nfor mut x in mut S.store.rows { x[0].k = 79 }\nS.store.one.k = 83",
    "Plain": "for mut x in mut S.rows { x[0].k = 79 }\nS.big.k = 83",
}
OWNERS = {
    "own": ("Store", "store(K)", PARTS["Store"]),
    "w": ("(Store, u32)", "(store(K), 3u32)", [("(Store, u32)", "S"), ("Store", "S.0"), ("Vec<Big>", "S.0.bigs"), ("Big", "S.0.one"), ("Big", "S.0.bigs[1]")]),
    "many": ("Vec<Store>", "[store(K), store(K + 20)]", [("Vec<Store>", "S"), ("Store", "S[0]"), ("Vec<Big>", "S[0].bigs"), ("Big", "S[0].one")]),
    "maybe": ("Store?", "Some(store(K))", [("Store?", "S")]),
}
HIDDEN = [
    ("[Big]", "own", "let s = own.bigs[..]", ""),
    ("[Big]", "own", "var s = own.bigs[..]", ""),
    ("[Big]", "own", "let t = own.bigs[..]\nlet s = t[..]", ""),
    ("[Big]", "own", "let s = list_of(own)", ""),
    ("Look", "own", "let s = Look { all: own.bigs[..], first: own.one }", ""),
    ("Look", "own", "var s = Look { all: own.bigs[..], first: own.one }", ""),
    ("Look", "own", "let s = look_of(own)", ""),
    ("Look", "own", "let t = own.bigs[..]\nlet s = Look { all: t, first: t[2] }", ""),
    ("Store", "w", "let s = w.0", ""),
    ("Store", "w", "let s = store_of(w)", ""),
    ("Store", "w", "let s = near_of(w)", ""),
    ("Store", "w", "", "match w { (s, _) => { <> } }"),
    ("Store", "own", "", "match own { s => { <> } }"),
    ("Look", "own", "", "match own { Store { bigs, one, .. } => { let s = Look { all: bigs[..], first: one } <> } }"),
    ("Store", "many", "", "for s in many { <> }"),
    ("Store", "many", "let s = many[0]", ""),
    ("Store", "maybe", "", "if maybe is Some(s) { <> }"),
]
NAMED = [
    ("let c = own.bigs[0]", ""),
    ("let c = own.one", ""),
    ("var c = own.bigs[1]", ""),
    ("let d = own.one\nlet c = d", ""),
    ("let c = list_of(own)[1]", ""),
    ("let c = own.pairs[0].left", ""),
    ("", "for c in own.bigs { <> }"),
    ("", "match own.one { c => { <> } }"),
    ("", "match own { Store { one: c, .. } => { <> } }"),
    ("", "let go = |c: Big| { <> }\ngo(own.one)"),
    ("", "let go = |c: Big| { <> }\ngo(own.bigs[1])"),
    ("let e = own.one", "let go = |c: Big| { <> }\ngo(e)"),
    ("", "let go = |p: Pair| {\nlet c = p.left <> }\ngo(own.pairs[0])"),
    ("", "let go = |p: Pair| { match p { Pair { right: c, .. } => { <> } } }\ngo(own.pairs[1])"),
    ("", "let go = |all: [Big; 2]| {\nlet c = all[1] <> }\ngo(own.rows[0])"),
]
ENDS = ["clear", "truncate", "= []", "all[1..]", "o = "]
ORDERS = [("b: Big", "mut o: OUT", "n: u32"), ("mut o: OUT", "b: Big", "n: u32"), ("n: u32", "b: Big", "mut o: OUT")]


class Giver:
    def __init__(self, r, k, root):
        self.root, self.leaves, self.name = root, [r.choice(LEAVES[root])], f"g{k}"
        shape = r.randrange(5)
        self.takes = shape == 4
        i = "i"
        first = self.leaves[0].replace("S", "s").replace("I", i)
        if shape in (2, 3):
            self.leaves.append(r.choice(LEAVES[root]))
        second = self.leaves[-1].replace("S", "s").replace("I", i)
        body = {
            0: first,
            1: f"return {first}",
            2: f"if i == 1 {{ {first} }} else {{ {second} }}",
            3: f"match i {{ 0 => {first}, _ => {second} }}",
            4: f"if i == 1 {{ {first} }} else {{ c }}",
        }[shape]
        if self.takes:
            self.leaves.append("C")
        self.far = r.random() < 0.3
        near = r.choice(["@noinline\n", "@noinline\n", "@noinline\n", ""])
        more, given = (", c: Big", ", c") if self.takes else ("", "")
        self.text = f"{near}fn {self.name}{'n' * self.far}(s: {root}, i: usize{more}) -> view Big {{ {body} }}\n"
        if self.far:
            self.text += f"@noinline\nfn {self.name}(s: {root}, i: usize{more}) -> view Big {{ {self.name}n(s, i{given}) }}\n"


class Site:
    def __init__(self, r, k):
        self.r, self.k, self.lines = r, k, []
        self.open, self.shown = "", None
        if r.random() < 0.35:
            self.hidden()
        else:
            self.root = r.choice(["Store", "Store", "Held", "Plain", "Look", "[Big]"])
            self.giver = Giver(r, k, self.root)
            self.setting()
            self.changed()
        self.user()

    def hidden(self):
        r, k = self.r, self.k * 40 + 10
        self.params, self.given, self.before, self.main, self.later = [], [], [], [], []
        self.keeps, self.each, self.place, self.index, self.other = False, None, "s", r.choice(["i", "i", "1", "n"]), None
        of_what_is_changed, of_what_is_passed_on = r.random() < 0.15, r.random() < 0.4
        if of_what_is_changed:
            self.root, owner, line, self.place = "Store", "own", "", "own"
            self.giver = Giver(r, self.k, self.root)
            if self.giver.takes:
                self.other, line = "c", "let c = own.one"
        elif of_what_is_passed_on:
            line, self.open = r.choice(NAMED)
            self.root, owner = r.choice(["Store", "Look"]), "own"
            while True:
                self.giver = Giver(r, self.k, self.root)
                if self.giver.takes:
                    break
            line = "let far = store(5)\nlet s = " + {"Store": "store(7)", "Look": "Look { all: far.bigs[..], first: far.one }"}[self.root] + "\n" + line
            self.other, self.index = "c", r.choice(["0", "0", "i"])
        else:
            self.root, owner, line, self.open = r.choice(HIDDEN)
            self.giver = Giver(r, self.k, self.root)
            if self.giver.takes:
                self.other = "c"
                line += f"\nvar c = big({k + 30})"
        kind, start, parts = OWNERS[owner]
        start = start.replace("K", str(k))
        how = r.choice(["var", "var", "mut"])
        if how == "var":
            self.before.append(f"var {owner}: {kind} = {start}")
        else:
            self.params.append(f"mut {owner}: {kind}")
            self.main.append(f"var {owner}: {kind} = {start}")
            self.given.append(f"mut {owner}")
        self.before += [x for x in line.split("\n") if x]
        self.out, target = r.choice(parts)
        self.target = self.shown = target.replace("S", owner)
        if of_what_is_changed:
            self.open, self.target = f"let go = |mut o: {self.out}| {{ <> }}\ngo(mut {self.shown})", "o"

    def setting(self):
        r, k = self.r, self.k * 40 + 10
        makes = MAKES.get(self.root)
        self.params, self.given, self.before = [], [], []
        if makes is None:
            self.before.append(f"let own = store({k})")
            value = "own.bigs[..]" if self.root == "[Big]" else "Look { all: own.bigs[..], first: own.one }"
            how = r.choice(["param", "let", "var"])
        else:
            value, how = makes.replace("K", str(k)), r.choice(["param", "mut", "mut", "move", "let", "var", "var", "within"])
        self.main = []
        self.may_change = how in ("mut", "var", "within")
        self.place = "s"
        if how == "param":
            self.params.append(f"s: {self.root}")
            self.main += [*self.before, f"let s = {value}"]
            self.before = []
            self.given.append("s")
        elif how in ("mut", "move"):
            self.params.append(f"{how} s: {self.root}")
            self.main.append(f"{'var' if how == 'mut' else 'let'} s = {value}")
            self.given.append(f"{how} s")
        elif how == "within":
            self.before.append(f"var w = ({value}, 3u32)")
            self.place = "w.0"
        else:
            self.before.append(f"{how} s = {value}")
        self.index = r.choice(["i", "i", "i", "1", "n"])
        self.other = "c" if self.giver.takes else None
        if self.other:
            self.before.append(f"var c = big({k + 30})")

    def changed(self):
        r, s = self.r, self.place
        way = r.randrange(10)
        self.keeps, self.later = False, []
        if self.may_change and self.root in CHANGES and r.random() < 0.4:
            self.later = CHANGES[self.root].replace("S", s).split("\n")
        k = self.k * 40 + 35
        self.each = None
        if way < 3:
            self.out = r.choice([x for x in OUTS if OUTS[x][0]])
            start = OUTS[self.out][0].replace("K", str(k))
            if way == 0:
                self.params.append(f"mut o: {self.out}")
                self.main.append(f"var o: {self.out} = {start}")
                self.given.append("mut o")
            else:
                self.before.append(f"var o: {self.out} = {start}")
            self.target = "o"
            if way == 2 and self.out in ("Vec<u32>", "Vec<Big>"):
                self.before.append("let several = 3")
        elif way == 3 and r.random() < 0.4 and "Look" != self.root:
            inside = self.may_change and self.root in ("Store", "Held") and r.random() < 0.5
            self.out, self.target = "Big", "o"
            if not inside:
                self.before.append(f"var several: Vec<Big> = [big({k}), big({k + 1})]")
            self.each = {"Store": f"{s}.bigs", "Held": f"{s}.store.bigs"}[self.root] if inside else "several"
        elif way < 5 and self.may_change and self.root in PARTS:
            self.out, self.target = r.choice(PARTS[self.root])
            self.target = self.target.replace("S", s)
        elif way == 9:
            self.before.append(f"let far = store({k})")
            self.before.append("var o: Look = Look { all: far.bigs[..], first: far.one }")
            self.out, self.target, self.keeps = "Look", "o", True
        elif way < 7:
            choices = VIEWS[self.root]
            self.out = r.choice(list(choices))
            self.before.append(f"var o: {self.out} = {choices[self.out].replace('S', s)}")
            self.target = "o"
        elif way == 7 and self.other:
            self.out, self.target = "Big", "c"
        else:
            self.out, self.target = "u32", "n"
            self.index = r.choice(["n", "i"])

    def user(self):
        r = self.r
        start, writes, look = OUTS[self.out]
        chosen = ["o.first = b"] if self.keeps else r.sample(writes, r.randrange(1, min(4, len(writes) + 1)))
        ends = [w for w in chosen if any(x in w for x in ENDS)]
        chosen = [w for w in chosen if w not in ends] + ends[:1]
        order = r.choice(ORDERS)
        self.order = order
        self.double = r.random() < 0.15 and not self.keeps
        generic = r.random() < 0.1
        self.row = "" if self.keeps or self.double or any("b" in re.findall(r"\w+", w) for w in chosen) else r.choice(["", "", "", "row_of(X)", "row_of(X)", "X.a[..]", "X.a[1..]"])
        more = ", d: Big" if self.double else ""
        also = " +% seen(d)" if self.double else ""
        body = "".join(f"    {w}\n" for w in chosen)
        near = r.choice(["@noinline\n", "@noinline\n", ""])
        late = " +% overwrites(3)" if r.random() < 0.4 else ""
        seen = "seen_row" if self.row and "[1..]" not in self.row else "seen_tail" if self.row else "seen"
        self.uses = f"{near}fn u{self.k}{'<T: Copy>' if generic else ''}({', '.join(order).replace('OUT', self.out + ' from b' * self.keeps).replace('b: Big', 'b: [u32]' if self.row else 'b: Big')}{more}{', e: T' if generic else ''}) -> u32\n    needs Alloc\n{{\n    var t = {seen}(b){late}\n{body}    t = t *% 5 +% {seen}(b){also}\n    {look.replace('O', 'o')}\n    t\n}}\n"
        self.extra = ", 1u8" if generic else ""
        self.shape = r.choices(["plain", "closure", "loop", "within", "branch"], [6, 1, 1, 1, 1])[0]
        self.look = look.replace("O", self.shown or self.target) if self.target != "n" else "t = t *% 5 +% n"
        if self.open:
            self.shape = "opened"
        if self.each:
            self.shape, self.look = "each", f"for x in {self.each} {{ t = t *% 5 +% seen(x) }}"

    def call(self, given):
        given = self.row.replace("X", given) if self.row else given
        named = {"b": given, "mut o": f"mut {self.target}", "n": "2"}
        args = ", ".join(named[x.split(":")[0]] for x in self.order)
        return f"u{self.k}({args}{', ' + given if self.double else ''}{self.extra})"

    def index_text(self):
        return "n as usize" if self.index == "n" else self.index

    def lent(self):
        return f"{self.giver.name}({self.place}, {self.index_text()}{', c' if self.other else ''})"

    def twin(self, leaf):
        text = self.giver.leaves[leaf].replace("S", self.place)
        return text.replace("I", f"({self.index_text()})" if self.index == "n" else self.index) if leaf < len(self.giver.leaves) and text != "C" else "c"

    def function(self, name, value, named=False):
        call = self.call("held" if named else value) if value else "0"
        body = [*self.before]
        first = [f"let held = {value}"] if named else []
        if self.shape == "plain":
            body += [*first, f"t = t *% 11 +% {call}"]
        elif self.shape == "closure":
            body += ["let go = || {", *first, call, "}", "t = t *% 11 +% go()"]
        elif self.shape == "loop":
            body += ["for _ in 0..1 {", *first, f"t = t *% 11 +% {call}", "}"]
        elif self.shape == "each":
            body += [f"for mut o in mut {self.each} {{", *first, f"t = t *% 11 +% {call}", "}"]
        elif self.shape == "opened":
            before, after = self.open.split(" <> ")
            body += [*before.split("\n"), *first, f"t = t *% 11 +% {call}", *after.split("\n")]
        elif self.shape == "within":
            body += [*first, f"t = seen(big(3)) +% ({call} ^ 5)"]
        else:
            body += ["if i < 9 {", *first, f"t = t *% 11 +% {call}", "}"]
        body += [*self.later, self.look]
        params = ", ".join([*self.params, "i: usize", "start: u32"])
        lines = "".join(f"    {x}\n" for x in ["var (t, n) = (0u32, start)", *body, "t"])
        return f"@noinline\nfn {name}({params}) -> u32\n    needs Alloc\n{{\n{lines}}}\n"

    def asked(self, name, tells):
        text = "".join(f"        {x}\n" for x in self.main)
        given = ", ".join([*self.given, "1", "1"])
        return f"    {{\n{text}        Out.println(\"{self.k if tells else '-'} {{{name}({given})}}\")\n    }}\n"


def written(sites, form, width, apart=False):
    text, owner = [HEAD], []
    count = lambda: sum(x.count("\n") for x in text)
    main = "fn main()\n    needs Alloc, Out\n{\n"
    for s in sites:
        begin = count()
        text += [s.giver.text, "@noinline\n" * (apart and not s.uses.startswith("@")) + s.uses]
        for name, body, tells in form(s):
            text.append(body)
            main += s.asked(name, tells)
        owner.append((begin, count(), s))
    begin = count()
    text.append(main + "}\n")
    return "".join(text).replace("WIDTH", str(width)), owner


def ran(words):
    done = subprocess.run([str(w) for w in words], capture_output=True, text=True, timeout=300)
    return done.returncode, done.stdout, done.stderr


def refused(said, path, owner):
    lines = {int(x) for x in re.findall(re.escape(path.name) + r":(\d+):\d+: error", said)}
    blocks = [x for x in re.split(r"^(?=\S)", said, flags=re.M) if ": error" in x]
    lines |= {int(x) for block in blocks for more in re.findall(r"^  also at (.*)$", block, re.M) for x in re.findall(r"(\d+):\d+", more)}
    return [s for a, b, s in owner if any(a < x <= b for x in lines)]


def functions(ir, module):
    found = collections.defaultdict(str)
    for part in re.split(r"^func ", ir, flags=re.M)[1:]:
        named = re.match(rf'@"?{module}\.([a-z]\d+(?:x\d+)?)(?:\.closure[^(]*)?"?\(', part)
        if named:
            found[named[1]] += part.split("\n}", 1)[0]
    return found


def copies(text):
    return text.count("memcopy") + text.count("memmove")


def both(s):
    return [(f"f{s.k}", s.function(f"f{s.k}", s.lent()), True), (f"n{s.k}", s.function(f"n{s.k}", s.lent(), True), True)]


def judge(seed):
    KEEP.mkdir(parents=True, exist_ok=True)
    r = random.Random(seed)
    width = r.choice(WIDTHS)
    sites = [Site(r, k) for k in range(SITES)]
    path, out = KEEP / f"t{seed}.dream", KEEP / f"t{seed}.out"
    bad = lambda what: (0, 0, [], f"{path}: {what}")
    try:
        for _ in range(12):
            text, owner = written(sites, both, width)
            path.write_text(text)
            code, ir, err = ran([DREAM, "build", "--no-cache", "--emit=ir", path, "-o", out])
            if not code:
                break
            gone = refused(err, path, owner)
            if "internal compiler error" in err or not gone:
                return bad(err[:700])
            sites = [s for s in sites if s not in gone]
        if code:
            return bad("no program is left")
        lent = {int(name[1:]) for name, text in functions(ir, path.stem).items() if name[0] == "f" and re.search(r"\.lent\"?\(", text)}
        code, said, err = ran([out])
        if code:
            return bad(f"ends with {code}: {err[:300]}")
        lines = said.splitlines()
        wrong = [a for a, b in zip(lines[::2], lines[1::2]) if a != b]
        if wrong or len(lines) != 2 * len(sites):
            return bad(f"a copy with a name says something else: {wrong[:3]}")
        for mode in [["-O"], ["-O", "--small"], ["--interp"]]:
            code, now, err = ran([DREAM, "run", "--no-cache", *mode, path])
            if code or now != said:
                return bad(f"{mode}: {next((f'{a} is {b}' for a, b in zip(lines, now.splitlines()) if a != b), err[:300])}")
        chosen = [s for s in sites if s.k in lent]
        named = lambda s: [f"f{s.k}" if k == 0 else f"f{s.k}x{k}" for k in range(len(s.giver.leaves))]
        twin = lambda s: [(name, s.function(name, s.twin(k)), len(s.giver.leaves) == 1) for k, name in enumerate(named(s))]
        path = KEEP / f"t{seed}w.dream"
        text, owner = written(chosen, lambda s: [*twin(s), (f"e{s.k}", s.function(f"e{s.k}", None), False)], width, True)
        path.write_text(text)
        code, ir, err = ran([DREAM, "build", "--no-cache", "--emit=ir", path, "-o", out])
        if code:
            return bad(f"a call is lent, but the place written out is refused: {err[:900]}")
        made = functions(ir, path.stem)
        for s in chosen:
            kept_while_it_runs = (s.open or "").startswith("let go = |")
            for name in named(s):
                if copies(made[name]) > copies(made[f"e{s.k}"]) + kept_while_it_runs:
                    return bad(f"a call is lent, but the place written out is copied: {name}")
        code, now, err = ran([DREAM, "run", "--no-cache", "-O", path])
        if code:
            return bad(f"ends with {code}: {err[:300]}")
        expected = dict(x.split() for x in lines[::2])
        wrong = [x for x in now.splitlines() if x[0] != "-" and expected[x.split()[0]] != x.split()[1]]
        if wrong:
            return bad(f"the place written out says something else: {wrong[:3]}")
        for x in KEEP.glob(f"t{seed}*"):
            if re.match(rf"t{seed}(w?\.|w$)", x.name):
                x.unlink()
        return len(sites), len(chosen), [(s.out, "beside" if s.target == "o" else "within") for s in chosen], None
    except subprocess.TimeoutExpired:
        return bad("never ends")


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: twins.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        all = list(pool.map(judge, range(first, first + count)))
    bad = [x[3] for x in all if x[3]]
    print(f"{count} programs, {sum(x[0] for x in all)} calls, {sum(x[1] for x in all)} of them lent: {len(bad)} programs wrong")
    kinds = collections.Counter(k for x in all for k in x[2])
    print("lent beside a changed " + ", ".join(f"{out} ({where}) {n}" for (out, where), n in kinds.most_common()))
    print("\n".join(bad[:12]))
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
