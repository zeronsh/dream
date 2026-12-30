use super::program::{load, load_with, root};
use crate::shared::Shared;
use crate::{Options, ProofCache, Prover, prove_all};
use dream_base::{Diag, FxHashMap, Hash128, StableHasher, par::par_map};
use dream_thir::*;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

#[test]
fn the_paths_of_std_are_the_same_beside_every_program() {
    for text in ["fn main() {}\n", "mod std {\n    pub fn f() {}\n    pub fn f() {}\n}\nstruct Vec { n: i64 }\nimpl Vec {\n    fn len(self) -> i64 { self.n }\n}\nfn main() {}\n"] {
        let (mut p, ..) = load("main", text, false);
        p.std_is_built_in = true;
        let (known, all) = (p.library.paths.clone(), crate::keys::paths_after(&p, &[], true));
        assert!(!known.is_empty() && known.len() == p.library.defs && p.defs.len() > known.len());
        assert_eq!([&known[..], &crate::keys::paths_after(&p, &known, true)].concat(), all);
    }
}

#[test]
fn a_program_that_does_not_say_what_is_read_leaves_no_proof() {
    let cache = Memory::default();
    let text = "fn at() -> usize { 2 }\nfn picked(xs: [u32; 3]) -> u32 { xs[at()] }\nfn main() {}\n";
    let (mut p, ..) = load("main", text, false);
    p.std_is_built_in = true;
    prove_all(&mut p, OPTIMIZE, Some(&cache));
    assert_eq!(cache.counts(), (0, 0));
    proven(&cache, text).unwrap();
    assert!(cache.counts().1 > 0);
}

#[derive(Default)]
pub struct Memory {
    proofs: Mutex<FxHashMap<Hash128, Vec<u8>>>,
    found: AtomicUsize,
}
impl ProofCache for Memory {
    fn get(&self, key: Hash128) -> Option<Vec<u8>> {
        let r = self.proofs.lock().unwrap().get(&key).cloned();
        self.found.fetch_add(r.is_some() as usize, Ordering::Relaxed);
        r
    }
    fn put(&self, key: Hash128, proof: &[u8]) {
        self.proofs.lock().unwrap().insert(key, proof.to_vec());
    }
}
impl Memory {
    pub fn counts(&self) -> (usize, usize) {
        (self.found.swap(0, Ordering::Relaxed), self.proofs.lock().unwrap().len())
    }
}

pub const OPTIMIZE: Options = Options { optimize: true, check_proofs: false, first: 0, asks: false, std_when_asked: false };

fn proven(cache: &Memory, text: &str) -> Option<Program> {
    proven_beside(cache, text, true)
}

fn proven_beside(cache: &Memory, text: &str, std_is_built_in: bool) -> Option<Program> {
    told_beside(cache, text, std_is_built_in).map(|x| x.0)
}

pub fn told_beside(cache: &Memory, text: &str, std_is_built_in: bool) -> Option<(Program, Vec<String>)> {
    let (mut p, sm, diags) = if std_is_built_in { load("main", text, false) } else { load_with("main", text, false, |_, text| text) };
    p.std_is_built_in = std_is_built_in;
    p.changeable.first = DefId(p.library.defs as u32);
    let options = Options { std_when_asked: std_is_built_in, ..OPTIMIZE };
    diags.is_empty().then(|| {
        let own = |d: &Diag| sm.loc(d.span.lo).is_some_and(|l| !l.file.module.starts_with("std."));
        let told = prove_all(&mut p, options, Some(cache)).0.iter().filter(|d| own(d)).map(told).collect();
        (p, told)
    })
}

#[test]
fn a_proof_that_rests_on_what_was_not_looked_at_in_std_is_not_kept() {
    let programs = [
        "fn low(xs: [u32], n: usize) -> u32 { if xs.len > 0 { xs[n.min(xs.len - 1)] } else { 0 } }\nfn odd(n: usize) -> usize {\n    var s = 0usize\n    for i in 0..n { s = s ^ i.min(9) }\n    s\n}\nfn twice(xs: [u32], n: usize) -> u32 { if odd(n) < xs.len { xs[odd(n)] } else { 0 } }\nfn near(n: usize) -> usize { n.min(7) }\nfn picked(xs: [u32; 8], n: usize) -> u32 { xs[near(n)] }\nfn main() {}\n",
        "fn count(xs: [u32]) -> usize\n    ensures result <= xs.len\n{\n    xs.iter().filter(move |x| x > 3).count().min(xs.len)\n}\nfn at(xs: [u32], text: str) -> u32 {\n    let i = text.len % 7\n    if i < xs.len && !text.starts_with(\"a\") { xs[i] } else { 0 }\n}\nfn main() {}\n",
        "struct Pile {\n    all: [u32; 8]\n    many: usize\n    invariant many <= 8\n}\nimpl Pile {\n    fn last(self) -> Option<u32> { if self.many > 0 { Some(self.all[self.many - 1]) } else { None } }\n    fn put(mut self, x: u32) { if self.many < 8 { self.all[self.many] = x.max(3); self.many += 1 } }\n}\nfn sum(p: Pile) -> u32 { p.last().or(0) }\nfn main() {}\n",
        "fn grow(n: usize) needs Alloc {\n    var xs = Vec.new()\n    for i in 0..n { xs.push(i as u32) }\n    xs.sort()\n    if xs.len > 2 { let _ = (xs[1], xs[2]) }\n}\nfn main() {}\n",
    ];
    let (mut kept, mut left) = (0, 0);
    for text in programs {
        let load = || {
            let (mut p, _, diags) = load("main", text, false);
            assert!(diags.iter().all(|d| !d.is_error()), "{:?} in\n{text}", diags.iter().map(told).collect::<Vec<_>>());
            p.std_is_built_in = true;
            p.changeable.first = DefId(p.library.defs as u32);
            p
        };
        let options = Options { std_when_asked: true, ..OPTIMIZE };
        let whole = Memory::default();
        prove_all(&mut load(), options, Some(&whole));
        let all = whole.counts().1;
        let cases = std::env::var("DREAM_FUZZ").map_or(24, |n| n.parse().expect("a number"));
        let found = par_map(cases, 1, |case| {
            let cache = Memory::default();
            let mut p = load();
            let one_of = [2, 6, 30, 200][case % 4];
            let is_taken: Vec<bool> = (0..p.library.defs).map(|d| StableHasher::default().u32(case as u32).u32(d as u32).finish().0.is_multiple_of(one_of)).collect();
            for d in p.defs.ids().take(p.library.defs) {
                p.bodies[d] = p.packed.get(d).filter(|_| !is_taken[d.0 as usize]).map(|b| OwnBody::Open(b.clone().into()));
            }
            p.packed = Default::default();
            prove_all(&mut p, options, Some(&cache));
            let stored = cache.counts().1;
            as_fresh(&cache, text, true).expect("it has no errors").unwrap_or_else(|e| panic!("case {case}: {e}"));
            stored
        });
        kept += found.iter().sum::<usize>();
        left += found.iter().map(|n| all - n).sum::<usize>();
    }
    assert!(kept > 0 && left > 0, "{kept} {left}");
}

fn told(d: &Diag) -> String {
    format!("{:?} {} {}", d.span, d.code, d.msg)
}

fn as_fresh(cache: &Memory, text: &str, std_is_built_in: bool) -> Option<Result<usize, String>> {
    told_beside(cache, text, std_is_built_in).map(|(p, before)| is_fresh(&p, before, text))
}

pub fn is_fresh(p: &Program, mut before: Vec<String>, text: &str) -> Result<usize, String> {
    let sh = Shared::new(p);
    let mut prover = Prover::new(&sh, OPTIMIZE);
    let (mut compared, mut now) = (0, vec![]);
    for (d, b) in p.bodies.iter_enumerated() {
        let Some(b) = b.as_ref().filter(|_| !sh.is_std(d)) else { continue };
        let fresh = prover.prove(d);
        if !sh.may_owe_proof(d) {
            if !fresh.diags.is_empty() || !fresh.assumptions.is_empty() {
                return Err(format!("{} owes a proof, but is mere data in\n{text}", p.path(d)));
            }
            continue;
        }
        if fresh.facts != b.facts {
            return Err(format!("facts of {} differ in\n{text}", p.path(d)));
        }
        now.extend(fresh.diags.iter().map(told));
        compared += 1;
    }
    before.sort();
    now.sort();
    if before == now { Ok(compared) } else { Err(format!("{before:?} was told, {now:?} is told without a cache, of\n{text}")) }
}

#[test]
fn claims_about_a_loop_and_a_table_are_proven_again_when_what_makes_them_changes() {
    let text = |ends: &str, made: &str| {
        format!("fn count(n: usize) -> usize\n    ensures result <= n\n{{\n    var i = 0usize\n    while i < n\n        invariant i <= n\n        {ends}\n    {{ i += 1 }}\n    i\n}}\nfn twice(n: usize) -> usize {{ count(n) / 2 }}\nghost fn half(n: usize)\n    ensures twice(n) <= n / 2\n{{}}\nfn run(n: usize) {{ assert count(n) <= n }}\ncomptime fn made() -> [u32; 40] {{ [{made}; 40] }}\nconst MADE: [u32; 40] = made()\nfn small(i: usize) -> u32\n    requires i < 40\n    ensures result < 9\n{{ MADE[i] }}\nfn main() {{\n    run(4)\n    _ = small(3)\n}}\n")
    };
    let cache = Memory::default();
    for (ends, made, errors) in [("decreases n - i", "5", 0), ("", "5", 1), ("decreases n - i", "50", 1), ("", "50", 2), ("decreases n - i", "5", 0)] {
        let text = text(ends, made);
        let (p, told) = told_beside(&cache, &text, true).expect("it has no errors before it is proven");
        assert_eq!(told.len(), errors, "{told:?} of\n{text}");
        is_fresh(&p, told, &text).unwrap();
    }
}

#[test]
fn only_changed_functions_are_proven_again() {
    let text = |helper: &str, promise: &str, small: &str| {
        format!("fn helper(n: usize) -> usize\n    requires n < 100\n    ensures result {promise}\n{{\n    var s = 0usize\n    for i in 0..n {{ s = {helper} }}\n    s.min(5)\n}}\nfn small(n: usize) -> usize {{ {small} }}\nfn caller(xs: [usize; 9], n: usize) -> usize {{ if n < 100 {{ xs[helper(n)] }} else {{ small(n) }} }}\nfn other() -> u32 {{ 7 }}\nfn main() {{ let _ = (caller([0usize; 9], 1), other()) }}\n")
    };
    let cache = Memory::default();
    let proven = |t: String| {
        proven(&cache, &t).unwrap();
        cache.counts()
    };
    let (_, all) = proven(text("s +% i", "<= 5", "n ^ 1"));
    assert_eq!(proven(text("s +% i", "<= 5", "n ^ 1")), (all, all));
    assert_eq!(proven(format!("\n\n{}", text("s +% i", "<= 5", "n ^ 1"))), (all, all));
    assert_eq!(proven(text("s ^ i", "<= 5", "n ^ 1")), (all - 1, all + 1));
    assert_eq!(proven(text("s +% i", "<= 6", "n ^ 1")), (all - 3, all + 4));
    assert_eq!(proven(text("s +% i", "<= 5", "n ^ 2")), (all - 3, all + 7));
}

#[test]
fn a_method_is_no_part_of_what_its_neighbours_say() {
    let text = |step: &str, left: &str| {
        format!("struct Shelf {{\n    items: [usize; 9]\n    at: usize\n}}\nimpl Shelf {{\n    ghost fn has_room(self) -> bool {{ {left} }}\n    fn step(self) -> usize {{ {step} }}\n    fn pick(self) -> usize\n        requires self.has_room()\n    {{\n        self.items[self.at]\n    }}\n}}\nfn main() {{ let _ = Shelf {{ items: [0; 9], at: 1 }}.pick() }}\n")
    };
    let cache = Memory::default();
    let proven = |t: String| {
        proven(&cache, &t).unwrap();
        cache.counts()
    };
    let (_, all) = proven(text("self.at ^ 1", "self.at < 9"));
    assert_eq!(proven(text("self.at ^ 2", "self.at < 9")), (all - 1, all + 1));
    assert_eq!(proven(text("self.at ^ 1", "self.at < 8")), (all - 3, all + 4));
}

#[test]
fn what_a_program_adds_to_a_trait_of_std_belongs_to_the_proofs_beside_std() {
    let text = |eq: &str| format!("struct Card {{ rank: i32, suit: i32 }}\nimpl Eq for Card {{\n    fn eq(self, other: Self) -> bool {{ {eq} }}\n}}\nfn has(all: [Card], c: Card) -> bool {{ all.contains(c) }}\nfn twice(n: u32) -> u32 {{ n +% n }}\nfn main() {{}}\n");
    let cache = Memory::default();
    let proven = |eq: &str| {
        proven(&cache, &text(eq)).unwrap();
        cache.counts()
    };
    let whole = "self.rank == other.rank && self.suit == other.suit";
    let (_, all) = proven(whole);
    assert_eq!(proven(whole), (all, all));
    let (found, _) = proven("self.rank == other.rank");
    assert!(found < all - 1, "{found} of {all}");
}

const COMPARED: &str = "struct Card { rank: i32, suit: i32 }\nimpl Eq for Card {\n    fn eq(self, other: Self) -> bool { {EQ} }\n}\ntrait Shelf {\n    type Item: Eq\n    fn first(self) -> Self.Item\n}\nstruct Deck { top: Card }\nimpl Shelf for Deck {\n    type Item = Card\n    fn first(self) -> Card { Card { rank: self.top.rank, suit: self.top.suit } }\n}\nfn has(all: [Card], c: Card) -> bool { all.contains(c) }\nfn same<T: Eq>(a: T, b: T) -> bool\n    ensures result == (a == b)\n{\n    a == b\n}\nfn alike(a: Card, b: Card) -> u32\n    requires a == b\n    ensures result == 1\n{\n    if same(b, a) { 1 } else { 2 }\n}\nfn both(a: (Card, u32), b: (Card, u32)) -> u32\n    requires a == b\n    ensures result == 1\n{\n    if b == a { 1 } else { 2 }\n}\nfn few(a: Option<Card>, b: Option<Card>) -> u32\n    requires a == b\n    ensures result == 1\n{\n    if b == a { 1 } else { 2 }\n}\nfn on_top<S: Shelf>(a: S, b: S) -> bool { a.first() == b.first() }\nfn tops(a: Deck, b: Deck) -> bool { on_top(a, b) }\nfn twice(n: u32) -> u32 { n +% n }\n{MORE}fn main() {}\n";

#[test]
fn a_type_that_compares_belongs_to_the_proofs_that_speak_of_it() {
    let equal = "self.rank == other.rank && self.suit == other.suit";
    let mores = [
        "",
        "struct Added { a: u32 }\nimpl Eq for Added {\n    fn eq(self, other: Self) -> bool { self.a == other.a }\n}\n",
        "struct Added { a: u32 }\nimpl Eq for Added {\n    fn eq(self, other: Self) -> bool { self.a <= other.a }\n}\nimpl Ord for Added {\n    fn cmp(self, other: Self) -> Ordering { self.a.cmp(other.a) }\n}\n",
    ];
    let cache = Memory::default();
    let mut texts = vec![];
    for more in mores {
        for eq in [equal, "self.rank == other.rank", "self.rank <= other.rank", "self.rank != other.rank", "true"] {
            texts.push(COMPARED.replace("{EQ}", eq).replace("{MORE}", more));
        }
    }
    let own = |text: &str| {
        let (p, told) = told_beside(&cache, text, true).expect("it has no errors before it is proven");
        let is_well = told.is_empty();
        is_fresh(&p, told, text).unwrap();
        is_well
    };
    assert!(own(&texts[0]));
    let (_, all) = cache.counts();
    assert!(!own(&texts[2]), "a comparison that is no equality proves nothing");
    cache.counts();
    let with = |more: &str| COMPARED.replace("{EQ}", equal).replace("{MORE}", more);
    for more in &mores[1..] {
        assert!(own(&with(more)));
        let (found, _) = cache.counts();
        assert_eq!(found, all, "a type that nothing speaks of is no part of any other proof");
    }
    texts.iter().chain(texts.iter().rev()).for_each(|t| _ = own(t));
}

#[test]
fn clauses_of_an_endless_loop_belong_to_its_proof() {
    let text = |bound: &str| format!("fn main() {{\n    var i = 0u32\n    loop\n        invariant i <= {bound}\n        decreases 9 - i\n    {{\n        if i == 9 {{ break }}\n        i += 1\n    }}\n}}\n");
    let cache = Memory::default();
    let proven = |bound: &str| {
        proven(&cache, &text(bound)).unwrap();
        cache.counts()
    };
    let (_, all) = proven("9");
    assert_eq!(proven("9"), (all, all));
    assert_eq!(proven("3 + 6 * 1"), (all - 1, all + 1));
}

const EDITS: [(&str, &str); 24] =
    [(" <= ", " < "), (" < ", " <= "), (" + 1", " + 2"), (" - 1", ""), (" == ", " != "), (" && ", " || "), ("requires ", "ensures "), (" 0", " 1"), ("u32", "u8"), (" > ", " >= "), ("+", "-"), ("mut ", ""), ("@trusted\n", ""), ("@checked\n", ""), ("i64", "i32"), ("usize", "u64"), ("i32", "u32"), ("ensures ", "requires "), (" / ", " % "), (" 1", " 2"), ("struct ", "linear struct "), ("true", "false"), ("invariant ", "decreases "), ("*", "+")];

pub(super) fn edits_of(text: &str) -> Vec<String> {
    EDITS.iter().flat_map(|(from, to)| text.match_indices(from).map(|(at, _)| format!("{}{to}{}", &text[..at], &text[at + from.len()..])).collect::<Vec<_>>()).collect()
}

#[test]
fn cached_proofs_agree_with_fresh_ones_after_edits() {
    let count: usize = std::env::var("PROVE_EDITS").map_or(10, |n| n.parse().unwrap());
    let start: usize = std::env::var("PROVE_SEED").map_or(0, |n| n.parse().unwrap());
    let folders = std::env::var("PROVE_FOLDERS").unwrap_or("tests/prove".into());
    let mut files: Vec<_> = folders.split(',').flat_map(|f| std::fs::read_dir(root().join(f)).unwrap()).map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "dream")).collect();
    files.sort();
    let texts: Vec<String> = files.iter().map(|f| std::fs::read_to_string(f).unwrap()).collect();
    let mut edited: Vec<(usize, String)> = vec![];
    for (i, text) in texts.iter().enumerate() {
        let mut edits: Vec<String> = edits_of(text);
        let step = edits.len().div_ceil(count).max(1);
        edits.truncate(edits.len() - start % step);
        edited.extend(edits.into_iter().rev().step_by(step).map(|t| (i, t)));
    }
    let cache = Memory::default();
    let agree = |i: usize, t: &str| as_fresh(&cache, t, i % 4 != 0).map_or(0, |r| r.unwrap_or_else(|e| panic!("{}: {e}", files[i].display())));
    let whole = par_map(texts.len(), 1, |i| agree(i, &texts[i]));
    let after_edits = par_map(edited.len(), 1, |k| agree(edited[k].0, &edited[k].1));
    let compared: usize = whole.iter().chain(&after_edits).sum();
    eprintln!("{} edits, {compared} compared", edited.len());
    let (found, all) = cache.counts();
    assert!(compared > 100 && found > all, "{compared} compared, {found} found of {all}");
}

#[test]
fn what_makes_a_type_copyable_belongs_to_the_proofs_that_repeat_it() {
    let own = "impl Clone for X {\n    fn clone(self) -> X { X { a: self.a ^ 1 } }\n}\n";
    let text = |of: &str, clone: &str| format!("@trusted\n\n{of}\nfn some(move v: X, n: usize) -> Vec<X>\n    needs Alloc\n    requires n > 2\n    ensures result[1].a == result[0].a\n{{\n    let r: Vec<X> = [move v; n]\n    r\n}}\n{clone}fn main() {{}}\n");
    let is_c = (text("foreign \"c\" {\n    struct X { a: u32 }\n}", own), text("@ordered\nstruct X { a: u32 }", own));
    let is_sealed = (text("@derive(Clone)\nstruct X { a: u32 }", ""), text("@derive(Clone)\n@sealed\nstruct X { a: u32 }", ""));
    for (copied, cloned) in [is_c, is_sealed] {
        let cache = Memory::default();
        assert_eq!(told_beside(&cache, &copied, true).unwrap().1, [""; 0]);
        let (p, told) = told_beside(&cache, &cloned, true).unwrap();
        assert!(told.iter().any(|t| t.contains("E0701")), "{told:?} of\n{cloned}");
        is_fresh(&p, told, &cloned).unwrap();
    }
}

#[test]
fn what_a_raw_function_says_of_a_lent_place_is_not_kept() {
    let text = "@trusted\n\nstruct Pair { a: usize, b: usize }\nimpl Pair {\n    fn first(mut self) -> mut usize\n        ensures self.b == old(self.b)\n    {\n        self.a\n    }\n}\nfn set(mut x: usize) { x = 9 }\nfn of(xs: [u32; 5]) -> u32 {\n    var p = Pair { a: 1, b: 3 }\n    set(mut p.first())\n    xs[p.b]\n}\nfn main() {}\n";
    let cache = Memory::default();
    let facts = [false, true].map(|is_raw| {
        let (mut p, _, diags) = load("main", text, false);
        assert!(diags.is_empty(), "{diags:?}");
        p.std_is_built_in = true;
        let named = |p: &Program, name: &str| p.defs.iter_enumerated().find(|(d, x)| x.name.as_str() == name && x.kind == DefKind::Fn && !p.is_std(*d)).unwrap().0;
        let (first, of) = (named(&p, "first"), named(&p, "of"));
        p.defs[first].raw = is_raw;
        prove_all(&mut p, OPTIMIZE, Some(&cache));
        let kept = p.body(of).unwrap().facts.clone();
        assert_eq!(Prover::new(&Shared::new(&p), OPTIMIZE).prove(of).facts, kept, "raw: {is_raw}");
        kept
    });
    assert_ne!(facts[0], facts[1]);
}
