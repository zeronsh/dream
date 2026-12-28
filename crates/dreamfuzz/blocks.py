import concurrent.futures
import copy
import os
import pathlib
import random
import shutil
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-blocks-"))
FUNCTIONS = int(os.environ.get("FUNCTIONS_IN_A_PROGRAM") or 24)
NODE = shutil.which("node")
WASM = "--target=wasm32-wasi"
MODES = [[], ["-O"], ["-O", "--small"], ["--interp"]] + ([["-O", WASM]] if NODE else [])
WIDTHS = [2, 3, 6, 8, 16, 24, 40]
MASK = 0xFFFFFFFF

HEAD = """struct Big { a: [u32; WIDTH], k: u32 }
struct Pair { left: Big, right: Big }
struct Store { bigs: Vec<Big>, opts: Vec<Big?>, tried: Vec<Result<Big, u32>>, pairs: Vec<Pair>, rows: Vec<[Big; 2]>, one: Big }

fn big(k: u32) -> Big { var b = Big { a: [k; WIDTH], k }; b.a[MIDDLE] = k +% 1; b }
fn store() -> Store
    needs Alloc
{
    Store {
        bigs: [big(10), big(20), big(30)],
        opts: [Some(big(40)), Some(big(50)), None],
        tried: [Ok(big(60)), Err(7), Ok(big(70))],
        pairs: [Pair { left: big(80), right: big(90) }, Pair { left: big(100), right: big(110) }, Pair { left: big(120), right: big(130) }],
        rows: [[big(140), big(150)], [big(160), big(170)], [big(180), big(190)]],
        one: big(200),
    }
}
fn seen(b: Big) -> u32 { b.k *% 7 +% b.a[MIDDLE] *% 31 +% b.a[LAST] }

impl Store {
    @noinline
    fn change(mut self, d: u32) -> u32 {
        for mut b in mut self.bigs { b.k +%= d; b.a[MIDDLE] +%= d }
        for mut o in mut self.opts { if o is Some(mut b) { b.k +%= d; b.a[MIDDLE] +%= d } }
        for mut o in mut self.tried { if o is Ok(mut b) { b.k +%= d; b.a[MIDDLE] +%= d } }
        for mut p in mut self.pairs { p.left.k +%= d; p.right.a[MIDDLE] +%= d }
        for mut r in mut self.rows { r[1].k +%= d; r[0].a[MIDDLE] +%= d }
        self.one.k +%= d
        self.one.a[MIDDLE] +%= d
        d
    }
    @noinline
    fn renew(mut self, d: u32) -> u32
        needs Alloc
    {
        self.bigs = []
        self.opts = []
        self.tried = []
        self.pairs = []
        self.rows = []
        let over: Vec<[u32; WIDER]> = [[d; WIDER]; 40]
        self.bigs = [big(d), big(d + 1), big(d + 2)]
        self.opts = [None, Some(big(d + 3)), Some(big(d + 4))]
        self.tried = [Err(d), Ok(big(d + 5)), Err(1)]
        self.pairs = [Pair { left: big(d + 6), right: big(d + 7) }; 3]
        self.rows = [[big(d + 8), big(d + 9)]; 3]
        self.one = big(d + 10)
        over[7][1]
    }
    @noinline
    fn grow(mut self, d: u32) -> u32
        needs Alloc
    {
        for i in 0..60u32 { self.bigs.push(big(d + i)) }
        self.change(d)
    }
    @noinline
    fn at(self, i: usize) -> view Big { self.bigs[i] }
    fn near_at(self, i: usize) -> view Big { if i == 1 { self.one } else { self.rows[i][1] } }
    @noinline
    fn sides(self, i: usize) -> view Pair { self.pairs[i] }
    @noinline
    fn far_at(self, i: usize) -> view Big { self.sides(i).left }
    @noinline
    fn some_at(self, i: usize) -> view Big { match self.opts[i] { Some(b) => b, None => self.at(0) } }
    @noinline
    fn whole(self) -> u32 {
        var all = 0u32
        for b in self.bigs { all = all *% 3 +% seen(b) }
        for o in self.opts { all = all *% 3 +% (match o { Some(b) => seen(b), None => 5 }) }
        for o in self.tried { all = all *% 3 +% (match o { Ok(b) => seen(b), Err(n) => n }) }
        for p in self.pairs { all = all *% 3 +% seen(p.left) *% 5 +% seen(p.right) }
        for r in self.rows { all = all *% 3 +% seen(r[0]) *% 5 +% seen(r[1]) }
        all *% 3 +% seen(self.one)
    }
}
impl Big {
    @noinline
    fn sum(self, n: u32) -> u32 { seen(self) *% 3 +% n }
    @inline
    fn near(self, n: u32) -> u32 { seen(self) *% 3 +% n }
}
trait Shows { fn show(self, b: Big, n: u32) -> u32 }
struct By { n: u32 }
impl Shows for By { @noinline fn show(self, b: Big, n: u32) -> u32 { seen(b) *% 3 +% n +% self.n } }
struct Bare {}
impl Shows for Bare { @noinline fn show(self, b: Big, n: u32) -> u32 { seen(b) *% 3 +% n } }

trait Gives { fn give(self, i: usize) -> view Big }
impl Gives for Store { fn give(self, i: usize) -> view Big { self.bigs[i] } }
struct Fresh { k: u32 }
impl Gives for Fresh { fn give(self, i: usize) -> view Big { big(self.k + i as u32) } }
@noinline
fn given(from: any Gives, i: usize, n: u32) -> u32 { let b = from.give(i); shown(from.give(0), n) *% 5 +% seen(b) }
@noinline
fn item<T>(list: Vec<T>, i: usize) -> view T { list[i] }
@noinline
fn ended(move s: Store) -> u32 { s.bigs[1].k }
fn walked(s: Store, i: usize) -> Iter<u32> {
    let b = s.at(i)
    yield seen(b)
    yield seen(s.far_at(i))
    let p = s.sides(i)
    yield b.a[MIDDLE]
    yield seen(p.right)
}

@noinline
fn shown(b: Big, n: u32) -> u32 { seen(b) *% 3 +% n }
fn near(b: Big, n: u32) -> u32 { seen(b) *% 3 +% n }
@noinline
fn moved(move b: Big, n: u32) -> u32 { seen(b) *% 3 +% n }
@noinline
fn changed(mut b: Big, n: u32) -> u32 { b.k +%= 9; b.a[MIDDLE] +%= 4; seen(b) *% 3 +% n }
@noinline
fn part(a: [u32; WIDTH], n: u32) -> u32 { a[MIDDLE] *% 3 +% a[LAST] +% n }
@noinline
fn list(a: [u32], n: u32) -> u32 { a[MIDDLE] *% 3 +% a[LAST] +% n }
@noinline
fn both(x: Big, y: Big, n: u32) -> u32 { seen(x) *% 5 +% seen(y) *% 3 +% n }
@noinline
fn after(b: Big, mut s: Store, d: u32) -> u32 { s.change(d); seen(b) *% 3 }
fn near_after(b: Big, mut s: Store, d: u32) -> u32 { s.change(d); seen(b) *% 3 }
@noinline
fn freed(b: Big, mut s: Store, d: u32) -> u32
    needs Alloc
{
    s.renew(d)
    seen(b) *% 3
}
@noinline
fn turned(b: Big, n: u32) -> Big { var r = Big { a: [b.a[MIDDLE]; WIDTH], k: b.a[LAST] }; r.a[MIDDLE] = b.k +% n; r }
fn near_turned(b: Big, n: u32) -> Big { var r = Big { a: [b.a[MIDDLE]; WIDTH], k: b.a[LAST] }; r.a[MIDDLE] = b.k +% n; r }
fn through(b: Big, n: u32, f: fn(Big, u32) -> u32) -> u32 { f(b, n) }
@noinline
fn same<T: Copy>(x: T, n: u32) -> (T, u32) { (x, n) }
"""


def big(k):
    return [k, k + 1, k]


def seen(b):
    return (b[0] * 7 + b[1] * 31 + b[2]) & MASK


class Store:
    def __init__(self):
        self.bigs = [big(10), big(20), big(30)]
        self.opts = [big(40), big(50), None]
        self.tried = [big(60), 7, big(70)]
        self.pairs = [[big(80), big(90)], [big(100), big(110)], [big(120), big(130)]]
        self.rows = [[big(140), big(150)], [big(160), big(170)], [big(180), big(190)]]
        self.one = big(200)
        self.v = big(210)

    def change(self, d):
        for b in self.bigs + [x for x in self.opts + self.tried if isinstance(x, list)] + [self.one]:
            b[0] += d
            b[1] += d
        for left, right in self.pairs:
            left[0] += d
            right[1] += d
        for row in self.rows:
            row[1][0] += d
            row[0][1] += d
        return d

    def renew(self, d):
        self.bigs = [big(d), big(d + 1), big(d + 2)]
        self.opts = [None, big(d + 3), big(d + 4)]
        self.tried = [d, big(d + 5), 1]
        self.pairs = [[big(d + 6), big(d + 7)] for _ in range(3)]
        self.rows = [[big(d + 8), big(d + 9)] for _ in range(3)]
        self.one = big(d + 10)
        return d

    def grow(self, d):
        self.bigs += [big(d + i) for i in range(60)]
        return self.change(d)

    def whole(self):
        n = 0
        for b in self.bigs:
            n = n * 3 + seen(b)
        for o in self.opts:
            n = n * 3 + (seen(o) if o else 5)
        for o in self.tried:
            n = n * 3 + (seen(o) if isinstance(o, list) else o)
        for x, y in self.pairs + self.rows:
            n = n * 3 + seen(x) * 5 + seen(y)
        return (n * 3 + seen(self.one)) & MASK


VIEWS = ["s.at", "s.near_at", "s.sides", "s.far_at", "s.some_at", "item"]


class Gives:
    def __init__(self, text, value, asks=False):
        self.text, self.value, self.asks = text, value, asks


class Function:
    def __init__(self, r, width, reads):
        self.r, self.width, self.reads = r, width, reads

    def place(self, index=None):
        r = self.r
        i = r.randrange(3)
        at = index or f"{i}"
        kind = r.randrange(8)
        if kind < 2:
            return Gives(f"s.bigs[{at}]", lambda s: s.bigs[i]), i
        if kind == 2:
            side = r.randrange(2)
            return Gives(f"s.pairs[{at}].{('left', 'right')[side]}", lambda s: s.pairs[i][side]), i
        if kind == 3:
            j = r.randrange(2)
            return Gives(f"s.rows[{at}][{j}]", lambda s: s.rows[i][j]), i
        if kind == 4:
            return Gives("s.one", lambda s: s.one), i
        if kind < 7:
            return Gives("v", lambda s: s.v), i
        return Gives(f"s.bigs[{at}]", lambda s: s.bigs[i]), i

    def value(self, depth=2):
        r = self.r
        kind = r.choice([k for k in range(24) if not self.reads or k != 14])
        p, i = self.place()
        q, _ = self.place()
        if depth and r.random() < 0.3:
            p = self.value(depth - 1)
        hands = lambda text, asks=False: Gives(text, lambda s: copy.copy(p.value(s)), asks or p.asks)
        if kind < 2:
            return hands(f"{{ {p.text} }}")
        if kind < 5:
            p, i = self.place("i")
            return hands(f"{{ let i = {i}usize; {p.text} }}")
        if kind == 5:
            return Gives(f"{{ let l = s.bigs[..]; l[{i}] }}", lambda s: copy.copy(s.bigs[i]))
        if kind == 6:
            d = r.randrange(1, 9)

            def raised(s):
                k, *others = p.value(s)
                return [k + d, *others]

            return Gives(f"{{ var own = {p.text}; own.k +%= {d}; own }}", raised, p.asks)
        if kind in (7, 8):
            first = r.random() < 0.5
            asks = r.choice(["s.bigs.len >= 3", "1 == 1"]) if first else r.choice(["s.bigs.len < 3", "1 == 2"])
            return Gives(f"(if {asks} {{ {p.text} }} else {{ {q.text} }})", lambda s: copy.copy((p if first else q).value(s)), p.asks)
        if kind == 9:
            return hands(f"(match s.rows.len {{ 3 => {p.text}, _ => {q.text} }})")
        if kind == 10:
            return hands(f"(loop {{ break {p.text} }})")
        if kind == 11:
            return hands(f"('out: loop {{ loop {{ break 'out {p.text} }} }})")
        if kind == 12:
            return Gives(f"(s.opts[{i}] else {{ {p.text} }})", lambda s: copy.copy(s.opts[i] or p.value(s)), p.asks)
        if kind == 13:
            return Gives(f"(s.tried[{i}] catch {{ _ => {p.text} }})", lambda s: copy.copy(s.tried[i] if isinstance(s.tried[i], list) else p.value(s)), p.asks)
        if kind == 14:
            d = r.randrange(1, 99)

            def then_changed(s):
                try:
                    return copy.copy(p.value(s))
                finally:
                    s.change(d)

            return Gives(f"{{ defer {{ s.change({d}) }}; {p.text} }}", then_changed, p.asks)

        if kind == 17:
            side = r.randrange(2)
            way = r.choice([f"{{ s.pairs[{i}] }}", f"{{ let i = {i}usize; s.pairs[i] }}", f"(if s.rows.len == 3 {{ s.pairs[{i}] }} else {{ s.pairs[1] }})"])
            return Gives(f"{way}.{('left', 'right')[side]}", lambda s: copy.copy(s.pairs[i][side]))
        if kind == 18:
            side = r.randrange(2)
            way = r.choice([f"{{ s.rows[{i}] }}", f"{{ let i = {i}usize; s.rows[i] }}"])
            return Gives(f"{way}[{side}]", lambda s: copy.copy(s.rows[i][side]))
        if kind >= 20:
            side = r.randrange(2)
            return r.choice(
                [
                    Gives(f"s.at({i})", lambda s: copy.copy(s.bigs[i])),
                    Gives(f"s.near_at({i})", lambda s: copy.copy(s.one if i == 1 else s.rows[i][1])),
                    Gives(f"s.sides({i}).{('left', 'right')[side]}", lambda s: copy.copy(s.pairs[i][side])),
                    Gives(f"s.far_at({i})", lambda s: copy.copy(s.pairs[i][0])),
                    Gives(f"s.some_at({i})", lambda s: copy.copy(s.opts[i] or s.bigs[0])),
                    Gives(f"item(s.bigs, {i})", lambda s: copy.copy(s.bigs[i])),
                    Gives(f"{{ s.at({i}) }}", lambda s: copy.copy(s.bigs[i])),
                ]
            )

        def asked(s):
            if s.opts[i] is None:
                raise LookupError
            return copy.copy(s.opts[i])

        return Gives(f"(s.opts[{i}]?)" if kind == 15 else f"{{ let i = {i}usize; s.opts[i]? }}", asked, True)

    def later(self):
        r = self.r
        d = r.randrange(1, 999)
        kind = r.randrange(6 if self.reads else 0, 12)
        if kind < 3:
            return Gives(f"s.change({d})", lambda s: s.change(d))
        if kind == 3:
            return Gives(f"s.grow({d})", lambda s: s.grow(d))
        if kind == 4:
            return Gives(f"s.renew({d})", lambda s: s.renew(d))
        if kind == 5:

            def written(s):
                s.bigs[1] = big(d)
                s.one = big(d)
                return 1

            return Gives(f"{{ s.bigs[1] = big({d}); s.one = big({d}); 1 }}", written)
        if kind == 6:

            def local(s):
                s.v[0] += d
                s.v[1] += d
                return 1

            return Gives(f"{{ v.k +%= {d}; v.a[MIDDLE] +%= {d}; 1 }}", local)
        if kind == 7:

            def other(s):
                s.v = big(d)
                return 1

            return Gives(f"{{ v = big({d}); 1 }}", other)
        if kind == 8:
            v = self.value(1)
            n = self.later()

            def nested(s):
                b = v.value(s)
                return (seen(b) * 3 + n.value(s)) & MASK

            return Gives(f"shown({v.text}, {n.text})", nested, v.asks or n.asks)
        if kind == 9:
            return Gives("v.k", lambda s: s.v[0])
        return Gives(str(d), lambda s: d)

    def use(self):
        r = self.r
        v, n = self.value(), self.later()
        w = self.value(1)
        asks = v.asks or n.asks
        kind = r.choice([k for k in range(34) if not self.reads or k not in (11, 12, 17, 23, 24, 26)])
        d = r.randrange(1, 99)

        def shows(s, more=0):
            b = v.value(s)
            return (seen(b) * 3 + n.value(s) + more) & MASK

        def parts(s):
            b = v.value(s)
            return (b[1] * 3 + b[2] + n.value(s)) & MASK

        def then(s):
            b = v.value(s)
            n.value(s)
            return seen(b)

        simple = [
            f"shown({v.text}, {n.text})",
            f"near({v.text}, {n.text})",
            f"moved({v.text}, {n.text})",
            f"({v.text}).sum({n.text})",
            f"({v.text}).near({n.text})",
            f"through({v.text}, {n.text}, |b, n| seen(b) *% 3 +% n)",
            f"(|b: Big, n: u32| seen(b) *% 3 +% n)({v.text}, {n.text})",
            f"(if s.rows.len > 90 {{ hidden = By {{ n: 1 }}; 0 }} else {{ hidden.show({v.text}, {n.text}) }})",
        ]
        if kind < 7:
            return Gives(simple[kind], shows, asks)
        if kind == 7:
            return Gives(f"{{ let hidden: any Shows = By {{ n: 3 }}; hidden.show({v.text}, {n.text}) }}", lambda s: shows(s, 3), asks)
        if kind == 8:

            def on_a_copy(s):
                b = v.value(s)
                return (seen([b[0] + 9, b[1] + 4, b[2]]) * 3 + n.value(s)) & MASK

            if any(f"{view}(" in v.text for view in VIEWS):
                return Gives(f"{{ var copied = {v.text}; changed(mut copied, {n.text}) }}", on_a_copy, asks)
            return Gives(f"changed(mut ({v.text}), {n.text})", on_a_copy, asks)
        if kind == 9:
            return Gives(f"{r.choice(['part', 'list'])}(({v.text}).a, {n.text})", parts, asks)
        if kind == 10:

            def two(s):
                x, y = v.value(s), w.value(s)
                return (seen(x) * 5 + seen(y) * 3 + n.value(s)) & MASK

            return Gives(f"both({v.text}, {w.text}, {n.text})", two, asks or w.asks)
        if kind in (11, 12):

            def callee_changes(s):
                b = v.value(s)
                s.renew(d) if kind == 12 else s.change(d)
                return (seen(b) * 3) & MASK

            name = "freed" if kind == 12 else r.choice(["after", "near_after"])
            return Gives(f"{name}({v.text}, mut s, {d})", callee_changes, v.asks)
        if kind == 13:
            return Gives(f"(match {v.text} {{ b => {{ {n.text}; seen(b) }} }})", then, asks)
        if kind == 14:
            return Gives(f"(match {v.text} {{ Big {{ a, k }} => {{ {n.text}; k *% 7 +% a[MIDDLE] *% 31 +% a[LAST] }} }})", then, asks)
        if kind == 15:
            return Gives(f"(if {v.text} is Big {{ a, k }} {{ {n.text}; k *% 7 +% a[MIDDLE] *% 31 +% a[LAST] }} else {{ 0 }})", then, asks)
        if kind == 16:
            return Gives(f"{{ {r.choice(['let', 'var'])} b = {v.text}; {n.text}; seen(b) }}".replace("var b", "let b"), then, asks)
        if kind == 17:

            def each(s):
                b = v.value(s)
                t = 0
                for x in [b[2]] * (self.width // 2) + [b[1]] + [b[2]] * ((self.width - 1) // 2):
                    s.change(d)
                    t = (t * 3 + x) & MASK
                return t

            over = r.choice([".a", ".a", ".a.iter()"])
            if over != ".a":
                return Gives(f"{{ var t = 0u32; let b = {v.text}; for x in b.a.iter() {{ s.change({d}); t = t *% 3 +% x }}; t }}", each, v.asks)
            return Gives(f"{{ var t = 0u32; for x in ({v.text}).a {{ s.change({d}); let u = {{ s.one.a }}; t = t *% 3 +% x +% u[0] *% 0 }}; t }}", each, v.asks)
        if kind in (18, 19, 20):

            def in_a_whole(s):
                x = v.value(s)
                m = n.value(s)
                y = w.value(s)
                return (seen(x) * 5 + m * 3 + seen(y)) & MASK

            made = [f"let t = ({v.text}, {n.text}, {w.text}); seen(t.0) *% 5 +% t.1 *% 3 +% seen(t.2)", f"var m = 0u32; let t = Pair {{ left: {v.text}, right: {{ m = {n.text}; {w.text} }} }}; seen(t.left) *% 5 +% m *% 3 +% seen(t.right)", f"var m = 0u32; let t{r.choice(['', ': Vec<Big>'])} = [{v.text}, {{ m = {n.text}; {w.text} }}]; seen(t[0]) *% 5 +% m *% 3 +% seen(t[1])"]
            return Gives(f"{{ {made[kind - 18]} }}", in_a_whole, asks or w.asks)
        if kind == 21:

            def twice(s):
                x, y = [[s.bigs[k][0] + k + 1, *s.bigs[k][1:]] for k in (1, 2)]
                return (seen(x) * 5 + seen(y) * 3 + d) & MASK

            return Gives(f"{{ let g = |i: usize| {{ var own = s.bigs[i]; own.k +%= i as u32 + 1; own }}; both(g(1), g(2), {d}) }}", twice)
        if kind == 22:

            def collected(s):
                got = []
                for _ in range(3):
                    got.append(v.value(s))
                    n.value(s)
                t = 0
                for b in got:
                    t = (t * 3 + seen(b)) & MASK
                return t

            return Gives(f"{{ var got: Vec<Big> = []; for _ in 0..3 {{ got.push({v.text}); {n.text} }}; var t = 0u32; for b in got {{ t = t *% 3 +% seen(b) }}; t }}", collected, asks)
        if kind == 23:
            i = r.randrange(3)

            def assigned(s):
                b = copy.copy(v.value(s))
                m = n.value(s)
                s.bigs[i] = b
                return m & MASK

            return Gives(f"{{ var m = 0u32; let i = {i}usize; let b = {v.text}; m = {n.text}; s.bigs[i] = {{ b }}; m }}", assigned, asks)

        if kind in (24, 25, 26):
            i = r.randrange(3)
            to = [f"s.bigs[{i}]", "v", "s.one"][kind - 24]

            def turned(s):
                b = v.value(s)
                m = n.value(s)
                b = [b[2], b[0] + m, b[1]]
                if kind == 24:
                    s.bigs[i] = b
                elif kind == 25:
                    s.v = b
                else:
                    s.one = b
                return 1

            return Gives(f"{{ {to} = {r.choice(['turned', 'near_turned'])}({v.text}, {n.text}); 1 }}", turned, asks)

        i = r.randrange(3)
        j = r.randrange(3)
        of = [("at", lambda s, i: s.bigs[i]), ("far_at", lambda s, i: s.pairs[i][0]), ("some_at", lambda s, i: s.opts[i] or s.bigs[0]), ("near_at", lambda s, i: s.one if i == 1 else s.rows[i][1])]
        name, part = r.choice(of)
        if kind == 27:
            way, more = r.choice([(f"let b = t.{name}({i}); let n = ended(move t); seen(b) *% 3 +% n", 20), (f"shown(t.{name}({i}), ended(move t))", 20), (f"shown(t.{name}({i}), {d})", d), (f"let b = t.{name}({i}); let c = {{ let u = store(); u.{name}({i}) }}; shown(b, seen(c))", None)])
            return Gives(f"{{ let t = store(); {way} }}", lambda s: (seen(part(Store(), i)) * 3 + (seen(part(Store(), i)) if more is None else more)) & MASK)
        if kind == 28:
            way = r.choice([f"shown(t.{name}({i}), t.change({d}))", f"let b = t.{name}({i}); t.change({d}); shown(b, {d})", f"let b = t.{name}({i}); t.renew({d}); shown(b, {d})", f"let r = {{ let b = t.{name}({i}); let n = t.change({d}); shown(b, n) }}; t.renew(1); r"])
            return Gives(f"{{ var t = store(); {way} }}", lambda s: (seen(part(Store(), i)) * 3 + d) & MASK)
        if kind == 29:
            way = r.choice([f"s.{name}(i)", f"{{ let k = i; s.{name}(k) }}", f"if i == 9 {{ big(1) }} else {{ s.{name}(i) }}"])
            use = r.choice([f"both(g({i}), g({j}), {d})", f"let x = g({i}); let y = g({j}); both(x, y, {d})"])
            return Gives(f"{{ let g = |i: usize| {way}; {use} }}", lambda s: (seen(part(s, i)) * 5 + seen(part(s, j)) * 3 + d) & MASK)
        if kind == 30:
            return Gives(f"given(s, {i}, {d})", lambda s: ((seen(s.bigs[0]) * 3 + d) * 5 + seen(s.bigs[i])) & MASK)
        if kind == 31:
            return Gives(f"given(Fresh {{ k: {d} }}, {i}, {j})", lambda s: ((seen(big(d)) * 3 + j) * 5 + seen(big(d + i))) & MASK)
        if kind == 32:

            def summed(s):
                t = 0
                for x in (seen(s.bigs[i]), seen(s.pairs[i][0]), s.bigs[i][1], seen(s.pairs[i][1])):
                    t = (t * 3 + x) & MASK
                return t

            return Gives(f"{{ var t = 0u32; for x in walked(s, {i}) {{ let own = big(x); t = t *% 3 +% own.k }}; t }}", summed)

        def captured(s):
            b = v.value(s)
            n.value(s)
            return (seen(b) * 3 + d) & MASK

        return Gives(f"{{ let b = {v.text}; let f = |x: u32| seen(b) *% 3 +% x; {n.text}; f({d}) }}", captured, asks)


def program(seed):
    r = random.Random(seed)
    width = r.choice(WIDTHS)
    text, calls, expected = [HEAD], [], []
    for k in range(FUNCTIONS):
        reads = r.random() < 0.3
        uses = [Function(r, width, reads).use() for _ in range(r.randrange(1, 4))]
        body = "".join(f"    all = all *% 31 +% {u.text}\n" for u in uses)
        asks = any(u.asks for u in uses)
        text.append(f"@noinline\nfn f{k}({'' if reads else 'mut '}s: Store) -> u32{'?' * asks}\n    needs Alloc\n{{\n    var v = big(210)\n    var all = s.one.k\n{body}    all = all *% 31 +% seen(v)\n    {'Some(all)' if asks else 'all'}\n}}\n")
        calls.append(f"    s = store()\n    Out.println(\"{k} {{f{k}({'' if reads else 'mut '}s){' else { 0 }' * asks}}} {{s.whole()}}\")\n")
        s = Store()
        got = s.one[0]
        try:
            for u in uses:
                got = (got * 31 + u.value(s)) & MASK
            got = (got * 31 + seen(s.v)) & MASK
        except LookupError:
            got = 0
        expected.append(f"{k} {got} {s.whole()}")
    text.append(f"fn main()\n    needs Alloc, Out\n{{\n    var s = store()\n{''.join(calls)}}}\n")
    text = "\n".join(text)
    for name, n in (("WIDTH", width), ("WIDER", width + 1), ("MIDDLE", width // 2), ("LAST", 0 if width == 2 else width - 1)):
        text = text.replace(name, str(n))
    return text, expected


def ran(path, mode):
    if mode == ["--interp"]:
        words = [DREAM, "run", "--interp", path]
    elif WASM in mode:
        out = path.with_suffix(".wasm")
        made = subprocess.run([DREAM, "build", *mode, path, "-o", out], capture_output=True, text=True, timeout=300)
        if made.returncode:
            return made.returncode, made.stdout + made.stderr
        words = [NODE, "--no-warnings", pathlib.Path(__file__).with_name("wasi.mjs"), out]
    else:
        words = [DREAM, "run", *mode, path]
    done = subprocess.run(words, capture_output=True, text=True, timeout=300)
    return done.returncode, done.stdout + (done.stderr if done.returncode else "")


def judge(seed):
    KEEP.mkdir(parents=True, exist_ok=True)
    text, expected = program(seed)
    path = KEEP / f"{seed}.dream"
    path.write_text(text)
    for mode in MODES:
        try:
            code, said = ran(path, mode)
        except subprocess.TimeoutExpired:
            return f"{path} {' '.join(mode)}: never ends"
        lines = said.splitlines()
        if code or lines != expected:
            first = next((f"got `{a}`, expected `{b}`" for a, b in zip(lines, expected) if a != b), said[:600])
            return f"{path} {' '.join(mode)}: {first}"
    path.unlink()
    path.with_suffix(".wasm").unlink(missing_ok=True)
    return None


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: blocks.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        bad = [x for x in pool.map(judge, range(first, first + count)) if x]
    print(f"{count} programs of {FUNCTIONS} functions: {len(bad)} wrong")
    print("\n".join(bad[:12]))
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
