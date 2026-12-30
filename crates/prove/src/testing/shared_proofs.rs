use super::cache::{Memory, OPTIMIZE, is_fresh, told_beside};
use super::fuzz::Rand;
use super::program::ANOTHER_FILE;
use crate::keys::left_out::{self, Part};
use crate::keys::{self, Of, Settled, beyond_the_key};
use crate::shared::{Several, Shared};
use crate::{Kept, Prover};
use dream_base::FxHashSet;
use dream_thir::reads::What;
use dream_thir::*;
use dream_base::par::par_map;
use std::sync::atomic::{AtomicBool, Ordering};

const SLOTS: &[&[&str]] = &[
    &["trait P {\n    fn size(self) -> usize\n        ensures {BOUND}\n    fn twice(self) -> usize { {TWICE} }\n    const LIMIT: usize{LIMIT}\n    ghost fn g(self, x: usize) -> usize\n    ghost fn small(self, x: usize)\n        ensures self.g(x) < 9\n}\n"],
    &["trait Q {\n    type Item: Eq + Copy\n    fn item(self) -> Self.Item\n    fn step(self, n: u32) -> u32\n}\n"],
    &["trait R {\n    fn deep(self) -> usize{DEEP}\n}\n"],
    &["trait S {\n    fn far(self) -> usize\n}\n"],
    &["struct A { n: usize, m: u32{INV} }\n", "@derive(Clone)\nstruct A { n: usize, m: u32{INV} }\n", "struct A { m: u32, n: usize }\n"],
    &["struct B { k: u32, at: Atomic<u32> }\n", "struct B { at: Atomic<u32>, k: u32 }\n"],
    &["", "struct C { c: u32 }\n", "struct C { c: u32, d: u32 }\n", "struct Before {}\nstruct C { c: u32 }\n"],
    &["impl P for A {\n    fn size(self) -> usize { {SIZE} }\n{MORE}    const LIMIT: usize = {CONST}\n    ghost fn g(self, x: usize) -> usize { {CONST} }\n    ghost fn small(self, x: usize) {}\n}\n"],
    &["", "impl P for B {\n    fn size(self) -> usize { {SIZEB} }\n    const LIMIT: usize = {CONST}\n    ghost fn g(self, x: usize) -> usize { {CONST} }\n    ghost fn small(self, x: usize) {}\n}\n"],
    &["", "impl P for u32 {\n    fn size(self) -> usize { {CONST} }\n    const LIMIT: usize = {CONST}\n    ghost fn g(self, x: usize) -> usize { {CONST} }\n    ghost fn small(self, x: usize) {}\n}\n"],
    &["impl Q for A {\n    type Item = {ITEM}\n    fn item(self) -> {ITEM} { {CONST} }\n    fn step(self, n: u32) -> u32 { n / 3 }\n}\n"],
    &["", "impl Q for B {\n    type Item = u8\n    fn item(self) -> u8 { 1 }\n    fn step(self, n: u32) -> u32 { {STEPB} }\n}\n", "impl Q for u64 {\n    type Item = u8\n    fn item(self) -> u8 { 1 }\n    fn step(self, n: u32) -> u32 { n }\n}\n"],
    &["", "impl<T: P> R for T {\n    fn deep(self) -> usize { self.size(){PLUS} }\n}\nfn of_deep(a: A, xs: [u32; 9]) -> u32 { xs[a.deep()] }\n", "impl R for A {\n    fn deep(self) -> usize { {SIZE} }\n}\nfn of_deep(a: A, xs: [u32; 9]) -> u32 { xs[a.deep()] }\n", "impl<T: Q> R for T {\n    fn deep(self) -> usize { {CONST} }\n}\nfn of_deep(a: A, xs: [u32; 9]) -> u32 { xs[a.deep()] }\n"],
    &["", "impl S for A {\n    fn far(self) -> usize { {SIZE} }\n}\nfn of_far(a: A, xs: [u32; 9]) -> u32 { xs[a.far()] }\n", "impl S for B {\n    fn far(self) -> usize { {SIZEB} }\n}\nfn b_twice(b: B) {\n    let x = b.far()\n    let y = b.far()\n    assert x == y\n}\n", "impl S for [A] {\n    fn far(self) -> usize { self.len{PLUS} }\n}\nfn of_far(a: [A], xs: [u32; 9]) -> u32\n    requires a.len < 9\n{\n    xs[a.far()]\n}\n"],
    &["", "impl S for u8 {\n    fn far(self) -> usize { {CONST} }\n}\nfn of_u8(a: u8, xs: [u32; 9]) -> u32 { xs[a.far()] }\n", "impl<T: P> S for Vec<T> {\n    fn far(self) -> usize { self.len{PLUS} }\n}\n", "impl S for [A; 3] {\n    fn far(self) -> usize { self[0].n }\n}\nfn of_three(a: [A; 3], xs: [u32; 9]) -> u32 { if a.far() < 9 { xs[a.far()] } else { 0 } }\n"],
    &["", "impl Eq for A {\n    fn eq(self, other: Self) -> bool { {EQ} }\n}\nfn equal(a: A, b: A) -> bool {\n    if a == b { assert b == a }\n    a == b\n}\n", "impl Eq for A {\n    fn eq(self, other: Self) -> bool { {EQ} }\n}\nfn has(all: [A], a: A) -> bool {\n    if all.contains(a) { assert all.contains(a) }\n    true\n}\n", "impl Eq for A {\n    fn eq(self, other: Self) -> bool { {EQ} }\n}\nimpl Ord for A {\n    fn cmp(self, other: Self) -> Ordering { {CMP} }\n}\nfn sorts(mut all: Vec<A>)\n    needs Alloc\n{\n    all.sort()\n    if all.len > 1 { assert all[0] <= all[1] }\n}\nfn most(a: A, b: A) -> A\n    ensures result == a || result == b\n{\n    max(a, b)\n}\n"],
    &["", "impl Eq for B {\n    fn eq(self, other: Self) -> bool { {EQB} }\n}\n"],
    &["", "impl Display for A {\n    fn fmt(self, mut out: Fmt) { {SHOWN} }\n}\nfn shown(a: A, xs: [u32; 9]) -> u32\n    needs Alloc\n{\n    let s = \"{a}\"\n    if s.len < 9 { xs[s.len] } else { 0 }\n}\n"],
    &["", "impl Display for B {\n    fn fmt(self, mut out: Fmt) { {SHOWNB} }\n}\n", "impl Default for A {\n    fn default() -> Self { {MADE} }\n}\nfn fresh(xs: [u32; 9]) -> u32 { xs[A.default().n] }\n"],
    &["", "impl Add<A> for A {\n    type Output = usize\n    fn add(self, other: A) -> usize { {SIZE} }\n}\nfn added(a: A, xs: [u32; 9]) -> u32 { xs[a + a] }\n"],
    &["", "struct Few { n: usize }\nimpl Iter<usize> for Few {\n    fn next(mut self) -> usize? {\n        if self.n == 0 { return None }\n        self.n -= 1\n        Some({ITEMS})\n    }\n}\nfn few(xs: [u32; 9]) -> u32 {\n    var s = 0u32\n    for x in (Few { n: 3 }) { s ^= xs[x] }\n    s\n}\n", "struct Many { at: Atomic<u32> }\nimpl Iter<u32> for Many {\n    fn next(mut self) -> u32? {\n        {NEXT}\n        Some(self.at.load())\n    }\n}\n"],
    &["", "impl A {\n    fn nobody(self) -> u32 { 0 }\n}\n", "impl A {\n    fn nobody(self) -> u32 { 0 }\n    fn someone(self, xs: [u32; 9]) -> u32 { xs[self.own()] }\n}\n", "impl B {\n    fn own(self) -> usize { 50 }\n}\n"],
    &["impl A {\n    fn own(self) -> usize\n        ensures {BOUND}\n    { {SIZE} }\n    fn short(self) -> usize { {SIZE} }\n    ghost fn is_low(self) -> bool { {LOW} }\n}\n", "impl A {\n    fn short(self) -> usize { {SIZE} }\n    ghost fn is_low(self) -> bool { {LOW} }\n    fn own(self) -> usize { {SIZE} }\n}\n"],
    &["", "impl A {\n    fn last(self, xs: [u32]) -> u32\n        requires xs.len > {CONST}\n    { xs[xs.len - 1] }\n}\nfn ended(a: A) -> u32 { a.last([1, 2, 3]) }\n"],
    &["const TOP: usize = {CONST}\n", "const TOP: usize = {CONST} + {CONST}\n"],
    &["const ROW: [usize; 3] = [{CONST}, 1, {CONST}]\n"],
    &["trait Told {\n    ghost fn low(self, x: usize) -> usize\n    ghost fn lowly(self, x: usize)\n        ensures self.low(x) < 5\n}\nghost fn told<G: Told>(g: G, x: usize)\n    ensures g.low(x) < 5\n{\n    g.lowly(x)\n}\n"],
    &["", "struct D {}\nimpl Told for D {\n    ghost fn low(self, x: usize) -> usize { {CONST} }\n    ghost fn lowly(self, x: usize) { {LEMMA} }\n}\nghost fn of_d(d: D, x: usize) { assert d.low(x) < 5 by told(d, x) }\n"],
    &["", "impl Told for A {\n    ghost fn low(self, x: usize) -> usize { x }\n    ghost fn lowly(self, x: usize) { {LEMMA} }\n}\nghost fn of_told(a: A, x: usize) { assert a.low(x) < 5 by a.lowly(x) }\n", "impl Told for A {\n    ghost fn low(self, x: usize) -> usize { 2 }\n    ghost fn lowly(self, x: usize) {}\n}\nghost fn of_told(a: A, x: usize) { assert a.low(x) < 5 by a.lowly(x) }\n"],
    &["service Net {\n    fn ask(n: usize) -> usize\n        ensures {BOUND}\n}\n"],
    &["", "struct Fake { n: usize }\nimpl Net for Fake {\n    fn ask(self, n: usize) -> usize { {ASKED} }\n}\nfn faked(xs: [u32; 9]) -> u32 {\n    provide Net = Fake { n: 1 }\n    asks(xs)\n}\n"],
    &["fn asks(xs: [u32; 9]) -> u32\n    needs Net\n{\n    xs[Net.ask(1)]\n}\n"],
    &["fn picks<T: P>(t: T, xs: [u32; 9]) -> u32 { xs[t.size()] }\n"],
    &["fn picks_twice<T: P>(t: T, xs: [u32; 9]) -> u32 { if t.twice() < 9 { xs[t.twice()] } else { 0 } }\n"],
    &["fn picks_limit<T: P>(t: T, xs: [u32; 9]) -> u32 { if T.LIMIT < 9 { xs[T.LIMIT] } else { 0 } }\n"],
    &["fn picks_deep<T: R>(t: T, xs: [u32; 9]) -> u32 { if t.deep() < 9 { xs[t.deep()] } else { 0 } }\n"],
    &["fn picks_far<T: S>(t: T, xs: [u32; 9]) -> u32 { if t.far() < 9 { xs[t.far()] } else { 0 } }\n"],
    &["fn steps<T: Q>(t: T, n: u32) {\n    let a = t.step(n)\n    let b = t.step(n)\n    assert a == b\n}\n"],
    &["fn items<T: Q>(t: T, xs: [u32; 9]) -> bool { t.item() == t.item() }\n"],
    &["fn shows<T: Display>(t: T, xs: [u32; 9]) -> u32\n    needs Alloc\n{\n    let n = t.to_string().len\n    if t.to_string().len < 9 { xs[n] } else { 0 }\n}\n"],
    &["fn finds<T: Eq>(all: [T], t: T, xs: [u32; 9]) -> bool { if all.contains(t) { all.contains(t) } else { all.contains(t) } }\n"],
    &["fn of_a(a: A, xs: [u32; 9]) -> u32 { xs[a.own()] }\n"],
    &["fn of_short(a: A, xs: [u32; 9]) -> u32 { if a.short() < 9 { xs[a.short()] } else { 0 } }\n"],
    &["fn of_low(a: A, xs: [u32; 9]) -> u32\n    requires a.is_low()\n{\n    xs[a.n]\n}\n"],
    &["fn sized(a: A, xs: [u32; 9]) -> u32 { xs[a.size()] }\n"],
    &["fn sized_twice(a: A, xs: [u32; 9]) -> u32 { xs[a.twice()] }\n"],
    &["fn of_limit(xs: [u32; 9]) -> u32 { xs[A.LIMIT] }\n"],
    &["fn of_item(a: A, xs: [u32; 9]) -> u32 { xs[a.item() as usize] }\n"],
    &["fn of_step(a: A, n: u32, xs: [u32; 9]) -> u32 { if n < 27 { xs[a.step(n) as usize] } else { 0 } }\n"],
    &["fn table(i: usize, xs: [u32; 9]) -> u32 { if i < 3 { xs[ROW[i]] } else { xs[TOP] } }\n"],
    &["fn beyond(xs: [u32; 9], ys: [u32]) -> u32 { far.sum(ys, 1) +% xs[far.kept(4)] +% far.last(ys) }\n", "impl Sort for A {\n    fn at(self) -> usize { {SIZE} }\n}\nfn beyond(xs: [u32; 9], a: A) -> u32 { xs[far.low(a)] }\n", "fn beyond(xs: [u32; 9]) -> u32 { xs[far.low(1u32)] }\n"],
    &["fn all_low(a: A, xs: [u32; 9]) -> u32 {\n    var i = 0usize\n    while i < a.short() && i < 9\n        invariant i <= 9\n        decreases 9 - i\n    { i += 1 }\n    if i < 9 { xs[i] } else { 0 }\n}\n"],
    &["", "impl Neg for bool {\n    type Output = usize\n    fn neg(self) -> usize { {CONST} }\n}\nfn minus(b: bool, xs: [u32; 9]) -> u32 { xs[-b] }\n", "impl Neg for bool {\n    type Output = bool\n    fn neg(self) -> bool { {TRUE} }\n}\nfn minus(b: bool, xs: [u32; 9]) -> u32 { xs[if less_of(b) { 1 } else { 30 }] }\n"],
    &["fn less_of<T: Neg>(t: T) -> T { -t }\n"],
    &["fn far_of<T: S>(t: T) -> usize { t.far() }\nfn far_twice<T: S>(b: T) {\n    let x = far_of(b)\n    let y = far_of(b)\n    assert x == y\n}\n"],
    &["fn deep_twice<T: R>(t: T) {\n    let x = t.deep()\n    let y = t.deep()\n    assert x == y\n}\n"],
    &["fn shown_twice<T: Display>(t: T)\n    needs Alloc\n{\n    let x = t.to_string().len\n    let y = t.to_string().len\n    assert x == y\n}\n"],
    &["comptime fn made(n: usize) -> [usize; 3] { [n / 2, {CONST}, n] }\nconst MADE: [usize; 3] = made({CONST})\nfn of_made(i: usize, xs: [u32; 9]) -> u32 { if i < 3 { xs[MADE[i]] } else { 0 } }\n"],
    &["struct W<T: Q> { x: T.Item }\nfn of_w(w: W<A>, xs: [u32; 256]) -> u32 { xs[w.x as usize] }\n"],
    &["", "impl Hash for A {\n    fn hash(self, mut into: Hasher) { {HASHED} }\n}\n", "impl Hash for B {\n    fn hash(self, mut into: Hasher) { self.at.store(3) }\n}\n"],
    &["fn unwrapped(r: Result<usize, u32>) {\n    let x = r.unwrap()\n    let y = r.unwrap()\n    assert x == y\n}\n"],
    &["fn kept_in<K: Hash + Eq, V>(m: Map<K, V>, k: K, xs: [u32; 9]) {\n    let x = m.contains(k)\n    let y = m.contains(k)\n    assert x == y\n}\n"],
    &["", "fn next_twice<I: Iter<usize>>(move i: I) -> usize {\n    var i = move i\n    var n = 0usize\n    while i.next() is Some(x) && n < 9\n        invariant n <= 9\n    { n += 1 }\n    n\n}\n"],
];

const MADE: usize = 32;

const FAR: &[&[&str]] = &[
    &["use std.sync.Atomic\n"],
    &["pub fn sum(all: [u32], k: usize) -> u32 {\n    var s = 0u32\n    for i in 0..all.len { if i +% k < all.len { s = s +% all[i +% k] } }\n    s\n}\npub fn last(all: [u32]) -> u32 { if all.len > 0 { all[all.len - 1] } else { 0 } }\n"],
    &["pub fn kept(n: usize) -> usize\n    ensures {BOUND}\n{\n    {FAR}\n}\n"],
    &["pub trait Sort {\n    fn at(self) -> usize\n        ensures {BOUND}\n}\npub fn low<T: Sort>(t: T) -> usize { t.at() }\npub fn low_twice<T: Sort>(t: T, xs: [u32; 9]) -> u32 { if t.at() < 9 { xs[t.at()] } else { 0 } }\n"],
    &["impl Sort for u32 {\n    fn at(self) -> usize { {CONST} }\n}\n", ""],
    &["", "struct Own { at: Atomic<u32> }\nimpl Sort for Own {\n    fn at(self) -> usize { {OWN} }\n}\n"],
];


const HOLES: &[(&str, &[&str])] = &[
    ("{BOUND}", &["result < 9", "result <= 9", "result < 8"]),
    ("{TWICE}", &["self.size()", "self.size() * 2", "3", "4 + self.size() / 2"]),
    ("{LIMIT}", &["", " = 3", " = 30"]),
    ("{DEEP}", &["", " { 4 }", " { 40 }"]),
    ("{INV}", &["", "\n    invariant n < 9", "\n    invariant n < 90"]),
    ("{MORE}", &["", "    fn twice(self) -> usize { 5 }\n", "    fn twice(self) -> usize { self.n }\n"]),
    ("{SIZE}", &["3", "self.n % 9", "self.n & 7", "self.n % 10", "self.n", "7 + self.n / 100", "if self.n < 8 { self.n } else { 8 }"]),
    ("{SIZEB}", &["3", "(self.k % 9) as usize", "2", "(self.at.load() % 8) as usize"]),
    ("{ASKED}", &["3", "n", "self.n % 9", "n % 9"]),
    ("{STEPB}", &["n", "n / 2", "self.at.load()"]),
    ("{SHOWN}", &["out.write(\"a\")", "out.write(\"{self.n}\")", "self.n.fmt(mut out)"]),
    ("{SHOWNB}", &["out.write(\"b\")", "out.write(\"{self.k}\")", "out.write(\"{self.at.load()}\")"]),
    ("{NEXT}", &["self.at.store(1)", ""]),
    ("{HASHED}", &["", "self.m.hash(mut into)"]),
    ("{MADE}", &["A { n: 3, m: 1 }", "A { n: 30, m: 1 }"]),
    ("{ITEMS}", &["self.n", "self.n * 5", "2"]),
    ("{ITEM}", &["u32", "usize", "u8"]),
    ("{EQ}", &["self.n == other.n && self.m == other.m", "self.n == other.n", "self.n <= other.n", "true"]),
    ("{EQB}", &["self.k == other.k", "self.k <= other.k"]),
    ("{CMP}", &["self.n.cmp(other.n)", "other.n.cmp(self.n)", "Less"]),
    ("{PLUS}", &["", " + 1", " / 2"]),
    ("{LOW}", &["self.n < 9", "self.n < 90", "self.m < 9"]),
    ("{LEMMA}", &["", "told(self, x)"]),
    ("{TRUE}", &["true", "self", "false", "!self"]),
    ("{OWN}", &["3", "(self.at.load() % 8) as usize"]),
    ("{FAR}", &["3", "n % 9", "n"]),
    ("{CONST}", &["1", "3", "8", "2", "4", "30"]),
];

fn slots() -> usize {
    SLOTS.len() + FAR.len()
}
fn slot(at: usize) -> &'static [&'static str] {
    SLOTS.get(at).unwrap_or_else(|| &FAR[at - SLOTS.len()])
}

#[derive(Clone)]
struct Made {
    chosen: Vec<usize>,
    filled: Vec<Vec<usize>>,
    is_there: Vec<bool>,
    focus: Vec<usize>,
    order: Vec<usize>,
}
impl Made {
    fn new(r: &mut Rand) -> Made {
        let first = |r: &mut Rand, n: usize| if r.below(2) == 0 { r.below(n as u64) as usize } else { 0 };
        let chosen = (0..slots()).map(|s| first(r, slot(s).len())).collect();
        let filled = (0..slots()).map(|_| (0..8).map(|_| if r.below(3) == 0 { r.below(60) as usize } else { 0 }).collect()).collect();
        let is_there = (0..slots()).map(|s| s < MADE || s >= SLOTS.len() || r.below(2) == 0).collect();
        let focus = (0..6).map(|_| r.below(slots() as u64) as usize).collect();
        Made { focus, chosen, filled, is_there, order: (0..slots()).collect() }
    }
    fn edit(&mut self, r: &mut Rand) {
        let at = if r.below(4) == 0 { r.below(slots() as u64) as usize } else { self.focus[r.below(6) as usize] };
        match r.below(8) {
            0 => {
                let to = r.below(slots() as u64) as usize;
                if (at < SLOTS.len()) == (to < SLOTS.len()) && at != SLOTS.len() && to != SLOTS.len() {
                    self.order.swap(at, to);
                }
            }
            1 if at >= MADE && at < SLOTS.len() => self.is_there[at] = !self.is_there[at],
            2..4 if slot(at).len() > 1 => self.chosen[at] = r.below(slot(at).len() as u64) as usize,
            _ => {
                let holes: Vec<usize> = (0..slots()).filter(|s| self.is_there[*s] && slot(*s)[self.chosen[*s]].contains('{') && HOLES.iter().any(|h| slot(*s)[self.chosen[*s]].contains(h.0))).collect();
                let at = if holes.contains(&at) { at } else { holes[r.below(holes.len() as u64) as usize] };
                let count = HOLES.iter().map(|h| slot(at)[self.chosen[at]].matches(h.0).count()).sum::<usize>();
                self.filled[at][r.below(count.min(8) as u64) as usize] = r.below(60) as usize;
            }
        }
    }
    fn text(&self) -> String {
        let (mut all, mut far) = (String::from("use far\nuse far.Sort\nuse std.sync.Atomic\n"), String::new());
        for at in self.order.iter().filter(|at| self.is_there[**at]) {
            let mut own = slot(*at)[self.chosen[*at]].to_string();
            let mut next = 0;
            while let Some((start, hole)) = HOLES.iter().filter_map(|h| Some((own.find(h.0)?, h))).min_by_key(|h| h.0) {
                let by = hole.1[self.filled[*at][next % 8] % hole.1.len()];
                own.replace_range(start..start + hole.0.len(), by);
                next += 1;
            }
            if *at < SLOTS.len() { all += &own } else { far += &own }
        }
        format!("{all}fn main() {{}}\n{ANOTHER_FILE}far\n{far}")
    }
}

struct Judged {
    programs: usize,
    refused: usize,
    compared: usize,
    found: usize,
    wrong: Vec<String>,
}
fn campaign(seeds: std::ops::Range<u64>, edits: usize, stops: bool) -> Judged {
    let has_seen = AtomicBool::new(false);
    let each = par_map((seeds.end - seeds.start) as usize, 1, |i| {
        let mut r = Rand((seeds.start + i as u64).wrapping_mul(0x9e37_79b9));
        let mut made = Made::new(&mut r);
        let cache = Memory::default();
        let mut all = Judged { programs: 0, refused: 0, compared: 0, found: 0, wrong: vec![] };
        let mut last = String::new();
        for _ in 0..edits {
            if stops && has_seen.load(Ordering::Relaxed) {
                break;
            }
            let text = made.text();
            let before = made.clone();
            for _ in 0..1 + r.below(2) {
                made.edit(&mut r);
            }
            let Some((p, told)) = told_beside(&cache, &text, true) else {
                all.refused += 1;
                if all.programs > 0 && r.below(4) != 0 {
                    made = before;
                }
                continue;
            };
            all.programs += 1;
            match is_fresh(&p, told, &text) {
                Ok(n) => all.compared += n,
                Err(e) => {
                    all.wrong.push(format!("seed {} after {} programs: {e}\nbefore it:\n{last}", seeds.start + i as u64, all.programs));
                    has_seen.store(true, Ordering::Relaxed);
                }
            }
            last = text;
        }
        all.found = cache.counts().0;
        all
    });
    each.into_iter().fold(Judged { programs: 0, refused: 0, compared: 0, found: 0, wrong: vec![] }, |a, b| Judged { programs: a.programs + b.programs, refused: a.refused + b.refused, compared: a.compared + b.compared, found: a.found + b.found, wrong: [a.wrong, b.wrong].concat() })
}
fn from_env(name: &str, or: u64) -> u64 {
    std::env::var(name).map_or(or, |n| n.parse().unwrap())
}

#[test]
fn proofs_found_in_the_store_are_the_proofs_made_without_one() {
    let (first, count, edits) = (from_env("PROVE_SEED", 0), from_env("PROVE_PROGRAMS", 24), from_env("PROVE_EDITS", 12));
    let all = campaign(first..first + count, edits as usize, std::env::var_os(left_out::NAME).is_some());
    eprintln!("{} programs, {} refused, {} proofs compared, {} found, {} wrong", all.programs, all.refused, all.compared, all.found, all.wrong.len());
    all.wrong.iter().take(8).for_each(|w| eprintln!("{}", w.lines().next().unwrap()));
    assert!(all.wrong.is_empty(), "{}", all.wrong[0]);
    assert!(all.compared > 1000 && all.found * 2 > all.compared, "{} compared, {} found", all.compared, all.found);
}

const PAIRS: &[(&str, &str, &str, &str)] = &[
    ("an impl of a type of std, met by a generic function", "impl Neg for bool {\n    type Output = bool\n    fn neg(self) -> bool { @@ }\n}\nfn less_of<T: Neg>(t: T) -> T { -t }\nfn minus(b: bool, xs: [u32; 9]) -> u32 { xs[if less_of(b) { 1 } else { 30 }] }\n", "true", "false"),
    ("an impl of a type of the user", "struct A { n: usize }\ntrait P {\n    fn size(self) -> usize\n}\nimpl P for A {\n    fn size(self) -> usize { @@ }\n}\nfn of<T: P>(t: T) -> usize { t.size() }\nfn sized(a: A, xs: [u32; 9]) -> u32 { xs[of(a)] }\n", "1", "30"),
    ("a promise for a type that breaks the laws", "struct A { n: usize }\nimpl Eq for A {\n    fn eq(self, other: Self) -> bool { self.n != other.n }\n}\nfn low<T: Eq>(a: T, b: T, c: T) -> usize\n    ensures result < 2\n{ @@ }\nfn mid<T: Eq>(a: T, b: T, c: T) -> usize\n    ensures result < 2\n{ low(a, b, c) }\nfn at(a: A, b: A, c: A, xs: [u32]) -> u32\n    requires xs.len == 2\n{ xs[mid(a, b, c)] }\n", "1", "if a == b && b == c && !(a == c) { 7 } else { 1 }"),
    ("equality that is lawful", "struct A { n: usize, m: usize }\nimpl Eq for A {\n    fn eq(self, other: Self) -> bool { @@ }\n}\nfn has(all: [A], a: A) {\n    if all.contains(a) { assert all.contains(a) }\n    if a == all[0] { assert all[0] == a }\n}\n", "self.n == other.n", "self.n <= other.n"),
    ("somebody whose method gives another value each time", "trait Q {\n    fn step(self, n: u32) -> u32\n}\nstruct A {}\nimpl Q for A {\n    fn step(self, n: u32) -> u32 { n }\n}\nstruct B { at: Atomic<u32> }\nimpl Q for B {\n    fn step(self, n: u32) -> u32 { @@ }\n}\n@noinline\nfn steps<T: Q>(t: T, n: u32, z: Atomic<u32>) {\n    _ = z.load()\n    let a = t.step(n)\n    let b = t.step(n)\n    assert a == b\n}\n", "n", "self.at.load()"),
    ("somebody new who gives another value each time", "trait Q {\n    fn step(self, n: u32) -> u32\n}\nstruct B { at: Atomic<u32> }\n@@@noinline\nfn steps<T: Q>(t: T, n: u32, z: Atomic<u32>) {\n    _ = z.load()\n    let a = t.step(n)\n    let b = t.step(n)\n    assert a == b\n}\n", "", "impl Q for B {\n    fn step(self, n: u32) -> u32 { self.at.load() }\n}\n"),
    ("somebody new who looks at what others change", "trait Q {\n    fn step(self, n: u32) -> u32\n        needs Alloc\n}\nstruct B { at: Atomic<u32> }\n@@@noinline\nfn steps<T: Q>(t: T, n: u32)\n    needs Alloc\n{\n    if t.step(n) == 3 { assert t.step(n) == 3 }\n}\n", "", "impl Q for B {\n    fn step(self, n: u32) -> u32\n        needs Alloc\n    {\n        self.at.load()\n    }\n}\n"),
    ("what a function of std reaches, in a text", "struct Many { at: Atomic<u32> }\nimpl Iter<u32> for Many {\n    fn next(mut self) -> u32? {\n        @@\n        Some(3)\n    }\n}\n@noinline\nfn ended(s: str) {\n    assert s.ends_with(\"x\") || s.len >= 0\n}\n", "", "self.at.store(1)"),
    ("what a function of std reaches, in a map", "struct Many { at: Atomic<u32> }\nimpl Hash for Many {\n    fn hash(self, mut into: Hasher) { @@ }\n}\n@noinline\nfn kept(m: Map<u32, u32>, k: u32) {\n    assert m.contains(k) || k >= 0\n}\n", "", "self.at.store(3)"),
    ("what a function does", "struct B { at: Atomic<u32> }\n@noinline\nfn asked(b: B) -> u32 { @@ }\nfn between(b: B) -> u32 { asked(b) }\n@noinline\nfn twice(b: B, z: Atomic<u32>) {\n    _ = z.load()\n    let x = between(b)\n    let y = between(b)\n    assert x == y\n}\n", "3", "b.at.load()"),
    ("what a callee promises", "@noinline\nfn low(n: usize) -> usize\n    ensures @@\n{\n    var k = n\n    while k > 8 { k /= 2 }\n    k\n}\nfn picked(xs: [u32; 9], n: usize) -> u32 { xs[low(n)] }\n", "result < 9", "result < 90"),
    ("the numbers of a table", "comptime fn made(n: usize) -> [usize; 3] { [n / 2, @@, n] }\nconst MADE: [usize; 3] = made(4)\nfn of_made(i: usize, xs: [u32; 9]) -> u32 { if i < 3 { xs[MADE[i]] } else { 0 } }\n", "4", "40"),
    ("the type an impl gives", "trait Q {\n    type Item\n    fn item(self) -> Self.Item\n}\nstruct A {}\nimpl Q for A {\n    type Item = @@\n    fn item(self) -> @@ { 1 }\n}\nstruct W<T: Q> { x: T.Item }\nfn of_w(w: W<A>, xs: [u32; 256]) -> u32 { xs[w.x as usize] }\n", "u8", "u32"),
    ("a method that hides that of the trait", "struct A { n: usize }\ntrait P {\n    fn twice(self) -> usize { 3 }\n}\nimpl P for A {@@}\nfn of<T: P>(t: T) -> usize { t.twice() }\nfn picked(a: A, xs: [u32; 9]) -> u32 { xs[of(a)] }\n", "", " fn twice(self) -> usize { self.n } "),
];

#[test]
fn a_proof_of_one_text_is_not_taken_for_the_other() {
    let is_judged = std::env::var_os(left_out::NAME).is_none();
    let mut alike: Vec<&str> = vec![];
    for (what, text, before, after) in PAIRS {
        let cache = Memory::default();
        let texts = [before, after].map(|part| format!("use std.sync.Atomic\n{}\nfn main() {{}}\n", text.replace("@@", part)));
        let mut facts = std::collections::BTreeSet::new();
        let mut wrong = None;
        for step in [0, 1, 0, 1] {
            let (p, told) = told_beside(&cache, &texts[step], true).unwrap_or_else(|| panic!("{what}: refused\n{}", texts[step]));
            let main = p.with_bodies().find(|d| !p.is_std(*d) && p.defs[*d].name.as_str() == "main" && p.fns.contains_key(d)).unwrap();
            let last = p.with_bodies().filter(|d| *d < main && p.fns.contains_key(d)).max().unwrap();
            facts.insert(p.body(last).unwrap().facts.clone());
            wrong = wrong.or(is_fresh(&p, told, &texts[step]).err());
        }
        if is_judged {
            assert!(wrong.is_none(), "{what}: {}", wrong.unwrap());
            alike.extend((facts.len() < 2).then_some(what));
        } else if let Some(wrong) = wrong {
            eprintln!("NOTICED {what}: {}", wrong.lines().next().unwrap());
        }
    }
    assert!(alike.is_empty(), "both texts are proven alike: {alike:?}");
}

#[test]
fn a_key_that_lacks_one_of_its_parts_takes_the_proof_of_another_text() {
    let without = |parts: &[Part]| {
        let mut child = std::process::Command::new(std::env::current_exe().unwrap());
        let parts: Vec<String> = parts.iter().map(|p| (*p as u32).to_string()).collect();
        child.args(["--exact", "testing::shared_proofs::a_proof_of_one_text_is_not_taken_for_the_other", "--nocapture"]).env(left_out::NAME, parts.join(","));
        let out = child.output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8_lossy(&out.stderr).lines().filter_map(|l| Some(l.strip_prefix("NOTICED ")?.split(':').next()?.to_owned())).collect::<Vec<_>>()
    };
    for part in [Part::ImplsOfATypeOrTrait, Part::ImplsForAnyType, Part::FactsOfFunctions, Part::Contracts, Part::Tables, Part::MethodsOfImpls] {
        assert!(!without(&[part]).is_empty(), "nobody notices that {part:?} is missing from the key");
    }
    let facts = without(&[Part::FactsOfFunctions]);
    for question in [Part::AllWhoImplement, Part::FactsOfStd] {
        let more = without(&[question, Part::FactsOfFunctions]);
        assert!(more.iter().any(|m| !facts.contains(m)), "nobody notices that the question {question:?} is not asked");
    }
}

#[test]
fn every_kind_of_text_is_taken() {
    let mut r = Rand(1);
    let (mut taken, mut why) = (std::collections::BTreeSet::new(), std::collections::BTreeMap::new());
    for _ in 0..from_env("PROVE_TEXTS", 400) {
        let made = Made::new(&mut r);
        let (_, sm, diags) = super::program::load("main", &made.text(), false);
        match diags.first() {
            None => taken.extend(made.chosen.iter().copied().enumerate().filter(|c| made.is_there[c.0])),
            Some(d) => _ = why.entry(d.render(&sm, false).lines().take(3).collect::<Vec<_>>().join(" | ")).and_modify(|n| *n += 1).or_insert(1),
        }
    }
    let all: Vec<(usize, usize)> = (0..slots()).flat_map(|i| (0..slot(i).len()).map(move |k| (i, k))).filter(|c| !taken.contains(c)).collect();
    let mut why: Vec<(String, i32)> = why.into_iter().collect();
    why.sort_by_key(|w| -w.1);
    assert!(all.is_empty(), "never taken: {all:?}\n{}", why.iter().take(12).map(|w| format!("{} {}\n", w.1, w.0)).collect::<String>());
}

#[test]
fn a_proof_reads_nothing_that_is_not_in_its_key() {
    let (first, count) = (from_env("PROVE_SEED", 0), from_env("PROVE_PROGRAMS", 40));
    let looked = par_map(count as usize, 1, |i| {
        let mut r = Rand((first + i as u64).wrapping_mul(0x9e37_79b9));
        let mut made = Made::new(&mut r);
        let mut looked = 0;
        for _ in 0..6 {
            made.edit(&mut r);
            let text = made.text();
            let (mut p, _, diags) = super::program::load("main", &text, false);
            if diags.is_empty() {
                looked += reads_within(&mut p, &text, &mut |_| r.below(3) == 0).0;
            }
        }
        looked
    });
    let looked: usize = looked.into_iter().sum();
    eprintln!("{looked} proofs looked at");
    assert!(looked > 300);
}

#[test]
fn whoever_is_skipped_for_a_faulty_function_is_found_when_that_is_repaired() {
    let (first, count) = (from_env("PROVE_SEED", 0), from_env("PROVE_PROGRAMS", 40));
    let looked = par_map(count as usize, 1, |i| {
        let mut r = Rand((first + i as u64).wrapping_mul(0x9e37_79b9));
        let mut made = Made::new(&mut r);
        let (mut skipped, mut others) = (0, 0);
        for _ in 0..6 {
            made.edit(&mut r);
            let text = made.text();
            let (mut p, _, diags) = super::program::load("main", &text, false);
            if !diags.is_empty() {
                continue;
            }
            p.std_is_built_in = true;
            p.changeable.first = DefId(p.library.defs as u32);
            let own: Vec<DefId> = p.with_bodies().filter(|d| d.0 as usize >= p.library.defs).collect();
            let faulty: FxHashSet<DefId> = (0..1 + r.below(2)).map(|_| own[r.below(own.len() as u64) as usize]).collect();
            faulty.iter().for_each(|d| std::mem::forget(p.bodies[*d].take()));
            let work: Vec<DefId> = own.into_iter().filter(|d| !faulty.contains(d)).collect();
            let sh = Shared::new(&p);
            let (keys, closures) = keys::keys(&Several::around(&sh), &work, 0, Of { proofs: true, courses: false }, &faulty);
            let known = keys.iter().zip(&work).map(|(key, d)| (key.node, *d)).collect();
            let kept = Kept { settled: Settled::new(&p, closures), known, ..Kept::default() };
            let found: FxHashSet<DefId> = kept.not_looked_at_for(&faulty.iter().copied().collect::<Vec<_>>()).into_iter().collect();
            let paths = |of: &mut dyn Iterator<Item = DefId>| of.map(|d| p.path(d)).collect::<Vec<_>>();
            let lost = paths(&mut work.iter().zip(&keys).filter(|(d, key)| key.leads_there && !found.contains(d)).map(|(d, _)| *d));
            assert!(lost.is_empty(), "{lost:?} are skipped for {:?} and not looked at again, in\n{text}", paths(&mut faulty.iter().copied()));
            let of_program = keys.iter().filter(|key| key.leads_there).count();
            skipped += of_program;
            others += keys.len() - of_program;
        }
        (skipped, others)
    });
    let (skipped, others) = looked.into_iter().fold((0, 0), |a, b| (a.0 + b.0, a.1 + b.1));
    eprintln!("{skipped} skipped, {others} not");
    assert!(skipped > 300 && others > 300);
}

fn reads_within(p: &mut Program, text: &str, chosen: &mut dyn FnMut(DefId) -> bool) -> (usize, usize) {
    p.std_is_built_in = true;
    p.changeable.first = DefId(p.library.defs as u32);
    let sh = Shared::new(p);
    let several = Several::around(&sh);
    let own: Vec<DefId> = p.with_bodies().filter(|d| !sh.is_std(*d) && sh.may_owe_proof(*d) && chosen(*d)).collect();
    let (mut wrong, mut by_value) = (0, 0);
    for d in &own {
        let (_, reads) = dream_thir::reads::separately(|| Prover::new(&sh, OPTIMIZE).prove(*d));
        let (beyond, known) = beyond_the_key(&several, *d, &reads);
        by_value += known;
        let beyond: Vec<String> = beyond.iter().map(|r| format!("{r:?} {:?}", if let What::Body(d) | What::Summary(d) | What::Around(d) = r.what() { p.path(d) } else { String::new() })).collect();
        if !beyond.is_empty() {
            let place = if text.contains('\n') { "" } else { text };
            eprintln!("BEYOND {place} the proof of {} reads {beyond:?}", p.path(*d));
            wrong += 1;
        }
    }
    assert_eq!(wrong, 0, "keys that lack something, in\n{text}");
    (own.len(), by_value)
}

fn files() -> Vec<(String, String)> {
    let folders = std::env::var("PROVE_FOLDERS").unwrap_or("tests/prove".into());
    let mut files: Vec<_> = folders.split(',').flat_map(|f| std::fs::read_dir(super::program::root().join(f)).unwrap()).map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "dream")).collect();
    files.sort();
    let (of, all) = std::env::var("PROVE_PART").map_or((0, 1), |p| p.split_once('/').map(|(a, b)| (a.parse().unwrap(), b.parse().unwrap())).unwrap());
    files.into_iter().skip(of).step_by(all).map(|f| (f.display().to_string(), std::fs::read_to_string(f).unwrap())).collect()
}

#[test]
fn the_proofs_of_our_own_programs_read_nothing_that_is_not_in_their_keys() {
    let files = files();
    let looked = par_map(files.len(), 1, |i| {
        let (mut p, _, diags) = super::program::load("main", &files[i].1, false);
        let looks = || if diags.is_empty() { reads_within(&mut p, &files[i].0, &mut |_| true) } else { (0, 0) };
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(looks)).ok()
    });
    assert!(looked.iter().all(Option::is_some));
    let (looked, by_value) = looked.into_iter().flatten().fold((0, 0), |a, b| (a.0 + b.0, a.1 + b.1));
    eprintln!("{looked} proofs of {} files looked at, {by_value} times something that the key holds by value", files.len());
    assert!(by_value > 0, "the look at what is held by value sees nothing");
    assert!(looked > files.len());
}

fn items_of(text: &str) -> Vec<(usize, usize)> {
    let begins = |l: &str| ["fn ", "ghost ", "impl", "struct ", "enum ", "trait ", "pub ", "const ", "service ", "@", "test "].iter().any(|w| l.starts_with(w));
    let (mut starts, mut at, mut is_marked) = (vec![], 0, false);
    for l in text.split_inclusive('\n') {
        if begins(l) && !is_marked && !l.starts_with("@trusted") {
            starts.push(at);
        }
        is_marked = l.starts_with('@') && !l.contains("fn ");
        at += l.len();
    }
    starts.iter().enumerate().map(|(i, s)| (*s, starts.get(i + 1).copied().unwrap_or(text.len()))).collect()
}
const NEW: &[&str] = &[
    "struct Unseen { n: Atomic<u32> }\nimpl Iter<u32> for Unseen {\n    fn next(mut self) -> u32? {\n        self.n.store(1)\n        Some(self.n.load())\n    }\n}\n",
    "struct Unseen { n: Atomic<u32> }\nimpl Eq for Unseen {\n    fn eq(self, other: Self) -> bool { self.n.load() < 4 }\n}\nimpl Display for Unseen {\n    fn fmt(self, mut out: Fmt) { self.n.store(3) }\n}\n",
    "impl Neg for bool {\n    type Output = u32\n    fn neg(self) -> u32 { 1 }\n}\n",
];

#[test]
fn proofs_from_the_store_are_the_same_after_whole_items_came_and_went() {
    let (files, count, start) = (files(), from_env("PROVE_EDITS", 4) as usize, from_env("PROVE_SEED", 0));
    let judged = par_map(files.len(), 1, |i| {
        let (name, text) = &files[i];
        let mut r = Rand(start.wrapping_mul(977).wrapping_add(i as u64));
        let cache = Memory::default();
        let mut compared = 0;
        let mut judge = |text: &str, what: &str| {
            if let Some((p, told)) = told_beside(&cache, text, true) {
                compared += is_fresh(&p, told, text).unwrap_or_else(|e| panic!("{name}, {what}: {e}"));
            }
        };
        judge(text, "as it is");
        let items = items_of(text);
        for _ in 0..count.min(items.len()) {
            let (from, to) = items[r.below(items.len() as u64) as usize];
            let (before, own, after) = (&text[..from], &text[from..to], &text[to..]);
            let new = NEW[r.below(NEW.len() as u64) as usize];
            let is_moved = r.below(2) == 0;
            judge(&format!("{before}{after}"), "less one item");
            judge(&format!("use std.sync.Atomic\n{before}{new}{own}{after}").replacen("use std.sync.Atomic\n", if text.contains("Atomic") { "" } else { "use std.sync.Atomic\n" }, 1), "with one more item");
            if is_moved && from > 0 {
                judge(&format!("{before}{after}\n{own}"), "with one item at its end");
            }
        }
        compared
    });
    let compared: usize = judged.iter().sum();
    eprintln!("{} files, {compared} proofs compared", files.len());
    assert!(compared > 100);
}

#[test]
fn whether_a_function_comes_to_an_end_belongs_to_the_proofs_that_trust_its_word() {
    let text = |next: &str, claim: &str| format!("fn away(n: u32) -> u32\n    ensures result == 7\n{{\n    for _ in 0..1u32 {{ if n == 0 {{ return 7 }} }}\n    {next}\n}}\nfn other(n: u32) -> u32\n    ensures result == 7\n{{\n    for _ in 0..1u32 {{ if n == 0 {{ return 7 }} }}\n    if n > 0 {{ away(n - 1) }} else {{ 7 }}\n}}\n{claim}\nfn main() {{}}\n");
    let (mut told_apart, mut facts) = (0, std::collections::BTreeSet::new());
    for claim in ["fn eight(n: u32) { assert away(n) == 7 }", "ghost fn eight(n: u32)\n    ensures away(n) == 7\n{}", "fn eight(n: u32)\n    requires away(n) == 8\n{ assert n == 3 && n == 4 }"] {
        let nexts = ["7", "if n > 0 { away(n - 1) } else { 7 }", "away(n)", "if n > 0 { other(n - 1) } else { 7 }", "other(n)", "other(n +% 1)"];
        let cache = Memory::default();
        for next in nexts.iter().chain(nexts.iter().rev()) {
            let text = text(next, claim);
            let (p, told) = told_beside(&cache, &text, true).unwrap_or_else(|| panic!("refused:\n{text}"));
            let eight = p.defs.iter_enumerated().find(|(_, d)| d.name.as_str() == "eight").unwrap().0;
            facts.insert(told.len());
            facts.extend(p.body(eight).unwrap().facts.iter().map(|f| *f as usize + 100));
            is_fresh(&p, told, &text).unwrap();
        }
        told_apart += (facts.len() > 1) as usize;
        facts.clear();
    }
    assert!(told_apart > 0, "nothing depends on whether the function comes to an end");
}

#[test]
fn what_is_proven_aside_is_certified_in_every_world() {
    let of_one = |name: &str| format!("trait {name} {{ fn n(self) -> u32 }}\nstruct Of{name} {{ x: u32 }}\nimpl {name} for Of{name} {{ fn n(self) -> u32 {{ self.x }} }}\nfn same{name}<T: Eq>(a: T, b: T) -> usize {{\n    let all = [1usize, 2]\n    all[if a == b && !(b == a) {{ 100 }} else {{ 1 }}]\n}}\n");
    let text = [of_one("Here"), "fn main() {}\n".into(), super::program::ANOTHER_FILE.into(), "other\n".into(), of_one("There")].concat();
    let (mut p, _, diags) = super::program::load("main", &text, false);
    assert!(diags.is_empty(), "{diags:?}");
    let modules: Vec<DefId> = ["main", "other"].map(|name| p.defs.iter_enumerated().find(|d| d.1.kind == DefKind::Module && p.path(d.0) == name).unwrap().0).into();
    p.homes = modules.into_iter().zip(0..).collect();
    p.worlds = std::sync::Arc::new(dream_base::packages::Worlds::new(2, Default::default(), &Default::default()));
    for certifies in [false, true] {
        let wide = Shared::that_certifies(&p, certifies);
        let several = Several::around(&wide);
        assert_eq!(several.narrow.len(), 2);
        assert!(several.all().all(|sh| Prover::aside(sh).engine.certify == certifies));
        for name in ["main.sameHere", "other.sameThere"] {
            let d = p.with_bodies().find(|d| p.path(*d) == name).unwrap();
            let sh = several.of(d);
            assert!(several.number_of(d) != 0 && Prover::aside(sh.as_wide_as_possible(d)).engine.certify == certifies);
        }
    }
}
