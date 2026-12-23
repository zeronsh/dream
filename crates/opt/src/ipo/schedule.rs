use super::graph::Components;
use dream_base::BitSet;
use dream_base::par::Queue;
use std::sync::atomic::{AtomicU32, Ordering};

pub fn bottom_up(comps: &Components, run: impl Fn(usize) + Sync) {
    let pending = comps.pending.iter().map(|p| AtomicU32::new(*p)).collect();
    in_order(comps, pending, (0..comps.len() as u32).collect(), 0, run);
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
    in_order(comps, pending.into_iter().map(AtomicU32::new).collect(), which, at_once.saturating_sub(1), |c| {
        if wanted.contains(c) {
            run(c);
        }
    });
}

fn in_order(comps: &Components, pending: Vec<AtomicU32>, which: Vec<u32>, helpers: usize, run: impl Fn(usize) + Sync) {
    let ready = Queue::default();
    which.into_iter().rev().filter(|c| pending[*c as usize].load(Ordering::Relaxed) == 0).for_each(|c| ready.push(c));
    ready.run_large(helpers, || (), |_, first| {
        let mut next = Some(first);
        while let Some(c) = next.take() {
            run(c as usize);
            for &d in &comps.dependents[c as usize] {
                if pending[d as usize].fetch_sub(1, Ordering::AcqRel) == 1
                    && let Some(other) = next.replace(d)
                {
                    ready.push(other);
                }
            }
        }
    });
}
