use super::graph::Components;
use dream_base::BitSet;
use dream_base::par::{Queue, WORTH_HELPERS, threads};
use dream_ir::FuncId;
use std::sync::atomic::{AtomicU32, Ordering};

const URGENT: usize = 8;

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
    fn is_before(&self, a: u32, b: u32) -> bool {
        self.longest.get(a as usize) > self.longest.get(b as usize)
    }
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
