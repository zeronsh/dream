use super::program::{load, root};
use crate::shared::Shared;
use crate::{Options, ProofCache, Prover, prove_all};
use dream_base::{FxHashMap, Hash128, par::par_map};
use dream_thir::*;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

#[derive(Default)]
struct Memory {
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
    fn counts(&self) -> (usize, usize) {
        (self.found.swap(0, Ordering::Relaxed), self.proofs.lock().unwrap().len())
    }
}

const OPTIMIZE: Options = Options { optimize: true, check_proofs: false, first: 0, asks: false, std_when_asked: false };

fn proven(cache: &Memory, text: &str) -> Option<Program> {
    proven_beside(cache, text, true)
}

fn proven_beside(cache: &Memory, text: &str, std_is_built_in: bool) -> Option<Program> {
    let (mut p, _, diags) = load("main", text, false);
    p.std_is_built_in = std_is_built_in;
    diags.is_empty().then(|| {
        prove_all(&mut p, OPTIMIZE, Some(cache));
        p
    })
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

#[test]
fn cached_proofs_agree_with_fresh_ones_after_edits() {
    const EDITS: [(&str, &str); 12] =
        [(" <= ", " < "), (" < ", " <= "), (" + 1", " + 2"), (" - 1", ""), (" == ", " != "), (" && ", " || "), ("requires ", "ensures "), (" 0", " 1"), ("u32", "u8"), (" > ", " >= "), ("+", "-"), ("mut ", "")];
    let count: usize = std::env::var("PROVE_EDITS").map_or(10, |n| n.parse().unwrap());
    let start: usize = std::env::var("PROVE_SEED").map_or(0, |n| n.parse().unwrap());
    let mut files: Vec<_> = std::fs::read_dir(root().join("tests/prove")).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "dream")).collect();
    files.sort();
    let texts: Vec<String> = files.iter().map(|f| std::fs::read_to_string(f).unwrap()).collect();
    let mut edited: Vec<(usize, String)> = vec![];
    for (i, text) in texts.iter().enumerate() {
        let mut edits: Vec<String> = EDITS.iter().flat_map(|(from, to)| text.match_indices(from).map(|(at, _)| format!("{}{to}{}", &text[..at], &text[at + from.len()..])).collect::<Vec<_>>()).collect();
        let step = edits.len().div_ceil(count).max(1);
        edits.truncate(edits.len() - start % step);
        edited.extend(edits.into_iter().rev().step_by(step).map(|t| (i, t)));
    }
    let cache = Memory::default();
    let agree = |i: usize, t: &str| {
        let Some(p) = proven_beside(&cache, t, i % 4 != 0) else { return 0 };
        let sh = Shared::new(&p);
        let mut prover = Prover::new(&sh, OPTIMIZE);
        let mut compared = 0;
        for (d, b) in p.bodies.iter_enumerated() {
            let Some(b) = b.as_ref().filter(|_| !sh.is_std(d)) else { continue };
            let fresh = prover.prove(d);
            assert!(fresh.facts == b.facts, "{}: facts of {} differ in\n{t}", files[i].display(), p.path(d));
            compared += 1;
        }
        compared
    };
    let whole = par_map(texts.len(), 1, |i| agree(i, &texts[i]));
    let after_edits = par_map(edited.len(), 1, |k| agree(edited[k].0, &edited[k].1));
    let compared: usize = whole.iter().chain(&after_edits).sum();
    eprintln!("{} edits, {compared} compared", edited.len());
    let (found, all) = cache.counts();
    assert!(compared > 100 && found > all, "{compared} compared, {found} found of {all}");
}
