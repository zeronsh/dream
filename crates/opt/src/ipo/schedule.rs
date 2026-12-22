use super::graph::Components;
use dream_base::par::Queue;
use std::sync::atomic::{AtomicU32, Ordering};

pub fn bottom_up(comps: &Components, run: impl Fn(usize) + Sync) {
    let pending: Vec<AtomicU32> = comps.pending.iter().map(|p| AtomicU32::new(*p)).collect();
    let ready = Queue::default();
    (0..comps.len() as u32).rev().filter(|c| comps.pending[*c as usize] == 0).for_each(|c| ready.push(c));
    ready.run(|| (), |_, first| {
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
