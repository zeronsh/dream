use super::graph::Components;
use dream_base::BitSet;
use dream_base::par::{Queue, WORTH_HELPERS, set_urgency, threads};
use dream_ir::FuncId;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};

const URGENT: usize = 8;
const BEGINNING: usize = 4;

struct Ahead {
    longest: Vec<usize>,
    urgent: usize,
    is_large: bool,
}
impl Ahead {
    fn none() -> Ahead {
        Ahead { longest: vec![], urgent: 0, is_large: false }
    }
    fn is_urgent(&self, c: u32) -> bool {
        self.longest.get(c as usize).is_some_and(|l| *l > self.urgent)
    }
    fn of(comps: &Components, weight: impl Fn(FuncId) -> usize) -> Ahead {
        if threads() == 1 {
            return Ahead::none();
        }
        let mut longest = vec![0; comps.len()];
        let mut all = 0;
        for c in (0..comps.len()).rev() {
            let own: usize = comps.members(c).iter().map(|f| weight(*f)).sum();
            all += own;
            longest[c] = own + comps.dependents[c].iter().map(|d| longest[*d as usize]).max().unwrap_or(0);
        }
        Ahead { longest, urgent: all / (URGENT * threads()), is_large: all >= WORTH_HELPERS }
    }
    fn push(&self, ready: &Queue<u32>, c: u32) {
        if self.is_urgent(c) { ready.push_urgent(self.longest[c as usize], c) } else { ready.push(c) }
    }
    fn begin(&self, c: u32) {
        set_urgency(self.longest.get(c as usize).copied().unwrap_or(0));
    }
    fn is_before(&self, a: u32, b: u32) -> bool {
        self.longest.get(a as usize) > self.longest.get(b as usize)
    }
}

pub fn bottom_up_begun(comps: &Components, weight: impl Fn(FuncId) -> usize, begin: impl Fn(usize) + Sync, run: impl Fn(usize, &(dyn Fn() + Sync)) + Sync) {
    let own: Vec<usize> = (0..comps.len()).map(|c| comps.members(c).iter().map(|f| weight(*f)).sum()).collect();
    let mut ahead = Ahead::of(comps, weight);
    let may_begin = |c: usize| comps.pending[c] > 0 && comps.members(c).len() == 1 && ahead.is_large && ahead.is_urgent(c as u32);
    let pending: Vec<AtomicU32> = (0..comps.len()).map(|c| AtomicU32::new(comps.pending[c] + may_begin(c) as u32)).collect();
    let begun = comps.len() as u32;
    let ready = Queue::default();
    let is_ready = |c: &u32| comps.pending[*c as usize] == 0;
    let mut at_once = (0..begun).filter(|c| is_ready(c) && ahead.is_large && ahead.is_urgent(*c)).count();
    for c in (0..comps.len()).filter(|c| may_begin(*c)) {
        ready.push_urgent(ahead.longest[c] + own[c] / BEGINNING, begun + c as u32);
        at_once += 1;
    }
    ahead.urgent = 0;
    (0..begun).rev().filter(is_ready).for_each(|c| ahead.push(&ready, c));
    ready.run_large(at_once, || (), |_, first: u32| {
        let mut next = Some(first);
        while let Some(c) = next.take() {
            if c >= begun {
                begin((c - begun) as usize);
                next = Some(c - begun).filter(|c| pending[*c as usize].fetch_sub(1, Ordering::AcqRel) == 1);
                continue;
            }
            ahead.begin(c);
            let is_told = AtomicBool::new(false);
            let freed = || {
                let of = if is_told.swap(true, Ordering::Relaxed) { &[][..] } else { &comps.dependents[c as usize][..] };
                of.iter().copied().filter(|d| pending[*d as usize].fetch_sub(1, Ordering::AcqRel) == 1)
            };
            run(c as usize, &|| freed().for_each(|d| ahead.push(&ready, d)));
            for d in freed() {
                match next {
                    Some(n) if ahead.is_before(n, d) => ahead.push(&ready, d),
                    _ => next.replace(d).into_iter().for_each(|other| ahead.push(&ready, other)),
                }
            }
        }
    });
}

pub fn bottom_up(comps: &Components, weight: impl Fn(FuncId) -> usize, run: impl Fn(usize) + Sync) {
    let pending = comps.pending.iter().map(|p| AtomicU32::new(*p)).collect();
    let ahead = Ahead::of(comps, weight);
    let at_once = if ahead.is_large { (0..comps.len()).filter(|c| comps.pending[*c] == 0 && ahead.is_urgent(*c as u32)).count() } else { 0 };
    in_order(comps, pending, (0..comps.len() as u32).collect(), at_once, &ahead, run);
}

pub fn bottom_up_some(comps: &Components, wanted: &BitSet, run: impl Fn(usize) + Sync) {
    let mut above = wanted.clone();
    let mut pending = vec![0; comps.len()];
    for c in 0..comps.len() {
        if above.contains(c) {
            for d in &comps.dependents[c] {
                above.insert(*d as usize);
                pending[*d as usize] += 1;
            }
        }
    }
    let which = above.iter().map(|c| c as u32).collect();
    let at_once = wanted.iter().filter(|c| pending[*c] == 0).count();
    in_order(comps, pending.into_iter().map(AtomicU32::new).collect(), which, at_once.saturating_sub(1), &Ahead::none(), |c| {
        if wanted.contains(c) {
            run(c);
        }
    });
}

fn in_order(comps: &Components, pending: Vec<AtomicU32>, which: Vec<u32>, helpers: usize, ahead: &Ahead, run: impl Fn(usize) + Sync) {
    let ready = Queue::default();
    which.into_iter().rev().filter(|c| pending[*c as usize].load(Ordering::Relaxed) == 0).for_each(|c| ahead.push(&ready, c));
    ready.run_large(helpers, || (), |_, first| {
        let mut next = Some(first);
        while let Some(c) = next.take() {
            run(c as usize);
            for &d in &comps.dependents[c as usize] {
                if pending[d as usize].fetch_sub(1, Ordering::AcqRel) != 1 {
                    continue;
                }
                match next {
                    Some(n) if ahead.is_before(n, d) => ahead.push(&ready, d),
                    _ => {
                        if let Some(other) = next.replace(d) {
                            ahead.push(&ready, other);
                        }
                    }
                }
            }
        }
    });
}
