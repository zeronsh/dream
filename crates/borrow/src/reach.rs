use dream_base::{FxHashMap, FxHashSet};
use dream_thir::reads::{Reads, replay, tracked};
use std::hash::Hash;
use std::sync::Arc;

pub type Found<V> = Arc<(V, Reads)>;

pub trait Ways {
    type Node: Copy + Eq + Hash;
    type Value: Copy;
    fn known(&self, node: Self::Node) -> Option<Found<Self::Value>>;
    fn keep(&self, node: Self::Node, found: Found<Self::Value>);
    fn steps(&mut self, node: Self::Node) -> (Self::Value, Vec<Self::Node>);
    fn with(one: Self::Value, other: Self::Value) -> Self::Value;
    fn is_all(found: Self::Value) -> bool;
}

struct Met<W: Ways> {
    node: W::Node,
    to: Vec<W::Node>,
    at: usize,
    low: usize,
    found: W::Value,
    reads: Reads,
    rests_on: Vec<Found<W::Value>>,
}

pub fn reach<W: Ways>(ways: &mut W, of: W::Node) -> W::Value {
    if let Some(known) = ways.known(of) {
        replay(&known.1);
        return known.0;
    }
    let mut met: Vec<Met<W>> = vec![];
    let mut place: FxHashMap<W::Node, usize> = FxHashMap::default();
    let (mut open, mut waiting) = (vec![], vec![]);
    let mut next = Some(of);
    loop {
        if let Some(node) = next.take() {
            let ((found, to), reads) = tracked(|| ways.steps(node));
            let i = met.len();
            place.insert(node, i);
            open.push(i);
            waiting.push(i);
            met.push(Met { node, to, at: 0, low: i, found, reads, rests_on: vec![] });
        }
        let i = *open.last().unwrap();
        let m = &mut met[i];
        if let Some(to) = m.to.get(m.at).copied().filter(|_| !W::is_all(m.found)) {
            m.at += 1;
            match (ways.known(to), place.get(&to)) {
                (Some(known), _) => {
                    m.found = W::with(m.found, known.0);
                    m.rests_on.push(known);
                }
                (None, Some(j)) => m.low = m.low.min(*j),
                (None, None) => next = Some(to),
            }
            continue;
        }
        open.pop();
        let around = open.last().copied();
        if m.low < i {
            let low = m.low;
            let o = &mut met[around.unwrap()];
            o.low = o.low.min(low);
            continue;
        }
        let all = waiting.split_off(waiting.iter().rposition(|w| *w == i).unwrap());
        let found = all.iter().skip(1).fold(met[i].found, |found, w| W::with(found, met[*w].found));
        let (_, reads) = tracked(|| {
            let mut seen = FxHashSet::default();
            for w in &all {
                replay(&met[*w].reads);
                met[*w].rests_on.iter().filter(|r| seen.insert(Arc::as_ptr(r))).for_each(|r| replay(&r.1));
            }
        });
        let kept = Arc::new((found, reads));
        all.iter().for_each(|w| ways.keep(met[*w].node, kept.clone()));
        let Some(o) = around else { return found };
        met[o].found = W::with(met[o].found, found);
        met[o].rests_on.push(kept);
    }
}
