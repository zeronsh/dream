use super::program::{load, root};
use crate::judge::{Judge, Tally};
use crate::shared::Shared;
use crate::term::{Arena, K, Made, Op, T};
use crate::{Conditions, Options, Prover};
use dream_thir::{DefId, FnFlavor};
use std::path::PathBuf;

fn judged(name: &str, text: &str, of_std: bool) -> (Vec<String>, Tally) {
    let (p, sm, diags) = load(name, text, of_std);
    if !diags.is_empty() {
        return (vec![format!("{name}: {}", diags[0].render(&sm, false))], Tally::default());
    }
    let sh = Shared::that_certifies(&p, true);
    let only = std::env::var("PROVE_ONLY").unwrap_or_default();
    let work: Vec<DefId> = p.with_bodies().filter(|d| sh.is_std(*d) == of_std && p.path(*d).contains(&only)).collect();
    let parts = dream_base::par::par_map(work.len().div_ceil(8), 1, |i| {
        let mut prover = Prover::new(&sh, Options { check_proofs: true, optimize: true, first: 0, asks: false, std_when_asked: false });
        let mut wrong = vec![];
        for (d, raw) in work[i * 8..work.len().min(i * 8 + 8)].iter().flat_map(|d| [(d, false), (d, true)]) {
            if !raw {
                prover.reason(*d);
            } else if of_std && p.fns.get(d).is_some_and(|s| s.flavor == FnFlavor::Normal) && p.body(*d).is_some_and(|b| b.value.0.is_some()) && sh.touches_memory(*d, p.body(*d).unwrap()) {
                prover.conditions(*d, p.body(*d).unwrap(), &mut Conditions::default());
            } else {
                continue;
            }
            for t in &prover.engine.trusted {
                let show = |t: T| crate::show::raw(&prover.ops.ar, t).chars().take(300).collect::<String>();
                let facts: Vec<String> = t.facts.iter().map(|f| show(*f)).collect();
                wrong.push(format!("{name}: `{}`: only the quick tier proves {}, {} from {}", p.path(*d), t.what, show(t.goal), facts[..facts.len().min(12)].join("; ")));
            }
            if let Err(e) = prover.engine.judge.decide(&mut prover.ops.ar, d.0 as u64) {
                wrong.push(format!("{name}: `{}`: {e}", p.path(*d)));
            }
        }
        (wrong, prover.engine.judge.tally)
    });
    parts.into_iter().fold((vec![], Tally::default()), |(mut w, mut t), x| {
        w.extend(x.0);
        t.add(&x.1);
        (w, t)
    })
}

fn files(dir: &str) -> Vec<PathBuf> {
    let mut files: Vec<PathBuf> = std::fs::read_dir(root().join(dir)).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "dream")).collect();
    files.sort();
    files
}

#[test]
fn every_step_of_every_proof_is_true_in_every_model() {
    let files = files("tests/prove");
    let mut all = dream_base::par::par_map(files.len() + 1, 1, |i| match files.get(i) {
        Some(f) => judged(f.file_name().unwrap().to_str().unwrap(), &std::fs::read_to_string(f).unwrap(), false),
        None => judged("empty", "fn main() {}", true),
    });
    let mut tally = Tally::default();
    all.iter().for_each(|x| tally.add(&x.1));
    tally.show();
    assert_eq!(tally.unheard, 0, "calls were unfolded to what the judge cannot read");
    assert_eq!(tally.without_a_call, 0, "models that do not hold what calls were unfolded to");
    let wrong: Vec<String> = all.iter_mut().flat_map(|x| std::mem::take(&mut x.0)).collect();
    assert!(wrong.is_empty(), "{} proofs are wrong\n{}", wrong.len(), wrong.join("\n"));
}

#[test]
fn calls_that_contradict_each_other_have_no_model() {
    for ends in [true, false] {
        let mut ar = Arena::new();
        let x = ar.sym(K::MATH, dream_base::Symbol::intern("x"));
        let (one, other) = (ar.app(1, &[x], K::MATH), ar.app(2, &[x], K::MATH));
        let next = ar.add_k(if ends { x } else { one }, 1);
        let mut judge = Judge::default();
        for (call, is) in [(one, other), (other, next)] {
            let fact = ar.eq(call, is);
            judge.hear_unfolded(&mut ar, call, fact);
        }
        assert_eq!(judge.decide(&mut ar, 1).is_ok(), ends, "the second call is one more than {}", if ends { "x" } else { "the first" });
    }
}

#[test]
fn a_call_that_ends_only_by_what_a_type_keeps_is_judged_where_it_ends() {
    for is_wrong in [false, true] {
        let mut ar = Arena::new();
        ar.made = Some(Default::default());
        let x = ar.sym(K::MATH, dream_base::Symbol::intern("x"));
        let never = ar.sym(K::BOOL, dream_base::Symbol::intern("never"));
        let (one, other) = (ar.app(1, &[x], K::MATH), ar.app(2, &[x], K::MATH));
        let mut judge = Judge::default();
        for (call, by) in [(one, other), (other, one)] {
            let next = ar.add_k(by, 1);
            let is = ar.ite(never, next, x);
            let fact = ar.eq(call, is);
            judge.hear_unfolded(&mut ar, call, fact);
        }
        if is_wrong {
            let made = ar.made.as_mut().unwrap();
            made.insert((Made::Of(Op::Not, K::BOOL, 0, vec![never]), never));
        }
        assert_eq!(judge.decide(&mut ar, 1).is_err(), is_wrong);
        assert!(is_wrong || (1..24).contains(&judge.tally.without_a_call), "{} of 24 models", judge.tally.without_a_call);
    }
}

#[test]
fn what_a_call_was_while_its_condition_still_held_does_not_stay() {
    for holds in [true, false] {
        let mut ar = Arena::new();
        let x = ar.sym(K::MATH, dream_base::Symbol::intern("x"));
        let asked: Vec<T> = (0..12).map(|i| ar.app(10 + i, &[x], K::BOOL)).collect();
        let mut judge = Judge::default();
        let call = ar.app(9, &[x], K::CHAR);
        let far = ar.add_k(x, 1 << 40);
        let (no, is) = (ar.not(asked[0]), ar.eq(call, far));
        let fact = ar.or(&[no, is]);
        judge.hear_unfolded(&mut ar, call, fact);
        for i in 0..asked.len() {
            let is = asked.get(i + 1).copied().unwrap_or(if holds { Arena::TRUE } else { Arena::FALSE });
            judge.hear_told(asked[i], is);
        }
        for seed in 0..40 {
            assert_eq!(judge.clone().decide(&mut ar, seed).is_ok(), !holds, "a character beyond all characters, seed {seed}");
        }
    }
}

#[test]
fn what_is_noted_of_a_large_value_grows_with_its_changes() {
    const FIELDS: u32 = 200;
    for is_wrong in [false, true] {
        let mut ar = Arena::new();
        ar.made = Some(Default::default());
        let k = ar.shaped();
        ar.give_shape(k, vec![vec![K::MATH; FIELDS as usize]]);
        let mut x = ar.sym(k, dream_base::Symbol::intern("x"));
        let news: Vec<T> = (0..FIELDS).map(|i| ar.sym(K::MATH, dream_base::Symbol::intern(&format!("v{i}")))).collect();
        for i in (0..FIELDS).rev() {
            x = ar.upd(i, x, news[i as usize]);
        }
        for i in 0..FIELDS {
            assert_eq!(ar.fld(0, i, x, K::MATH), news[i as usize]);
        }
        let made = ar.made.as_mut().unwrap();
        assert!(made.len() <= 2 * FIELDS as usize, "{} notes of {FIELDS} changes and as many looks", made.len());
        if is_wrong {
            made.insert((Made::Of(Op::Fld, K::MATH, 7, vec![x]), news[8]));
        }
        assert_eq!(Judge::default().decide(&mut ar, 1).is_err(), is_wrong);
    }
}
