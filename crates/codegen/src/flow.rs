use crate::mir::*;
use dream_base::IndexVec;

#[derive(Clone, Copy, Debug)]
pub struct LoopSpan {
    pub start: u32,
    pub end: u32,
    pub parent: u32,
    pub depth: u32,
}

#[derive(Default)]
pub struct Flow {
    pub pred_start: Vec<u32>,
    pub pred_list: Vec<(MBlock, u32)>,
    pub idom: IndexVec<MBlock, MBlock>,
    within: IndexVec<MBlock, (u32, u32)>,
    pub loops: Vec<LoopSpan>,
    pub loop_of: IndexVec<MBlock, u32>,
    pub is_tangled: bool,
}
pub const NO_LOOP: u32 = u32::MAX;

impl Flow {
    pub fn preds(&self, b: MBlock) -> &[(MBlock, u32)] {
        &self.pred_list[self.pred_start[b.0 as usize] as usize..self.pred_start[b.0 as usize + 1] as usize]
    }
    pub fn edge_source(&self, edge: u32) -> MBlock {
        self.pred_list.iter().find(|p| p.1 == edge).unwrap().0
    }
    pub fn depth(&self, b: MBlock) -> u32 {
        match self.loop_of[b] {
            NO_LOOP => 0,
            l => self.loops[l as usize].depth,
        }
    }
    pub fn is_header(&self, b: MBlock) -> bool {
        self.loop_of[b] != NO_LOOP && self.loops[self.loop_of[b] as usize].start == b.0
    }
    pub fn intersect(&self, mut a: MBlock, mut b: MBlock) -> MBlock {
        while a != b {
            if a > b {
                a = self.idom[a];
            } else {
                b = self.idom[b];
            }
        }
        a
    }
    pub fn dominates(&self, a: MBlock, b: MBlock) -> bool {
        let (first, end) = self.within[a];
        (first..end).contains(&self.within[b].0)
    }
    pub fn rank(&self, b: MBlock) -> u32 {
        self.within[b].0
    }

    pub fn compute<M: Machine>(f: &mut MFunc<M>) -> Flow {
        let n = f.blocks.len();
        let mut fl = Flow { pred_start: vec![0; n + 1], idom: IndexVec::from_elem(MBlock::NONE, n), loop_of: IndexVec::from_elem(NO_LOOP, n), ..Default::default() };
        for b in f.blocks.iter() {
            for s in &f.succs[b.succs] {
                fl.pred_start[s.block.0 as usize + 1] += 1;
            }
        }
        for i in 0..n {
            fl.pred_start[i + 1] += fl.pred_start[i];
        }
        fl.pred_list = vec![(MBlock::NONE, 0); fl.pred_start[n] as usize];
        let mut at = fl.pred_start.clone();
        for (b, d) in f.blocks.iter_enumerated() {
            for k in d.succs.range() {
                let t = &mut at[f.succs.raw[k].block.0 as usize];
                fl.pred_list[*t as usize] = (b, k as u32);
                *t += 1;
            }
        }
        fl.dominators(n);
        fl.number_dominated(n);
        fl.find_loops(n);
        fl.frequencies(f);
        for i in 0..n as u32 {
            f.blocks[MBlock(i)].depth = fl.depth(MBlock(i));
        }
        fl
    }

    fn dominators(&mut self, n: usize) {
        self.idom[MBlock(0)] = MBlock(0);
        let (mut met, mut stamp) = (vec![0u32; n], 0);
        let mut changed = true;
        while changed {
            changed = false;
            for b in (1..n as u32).map(MBlock) {
                let mut new = MBlock::NONE;
                stamp += 1;
                for k in self.pred_start[b.0 as usize]..self.pred_start[b.0 as usize + 1] {
                    let mut p = self.pred_list[k as usize].0;
                    if self.idom[p].is_none() {
                        continue;
                    }
                    if new.is_none() {
                        new = p;
                        met[p.0 as usize] = stamp;
                    }
                    while met[p.0 as usize] != stamp {
                        if p > new {
                            met[p.0 as usize] = stamp;
                            p = self.idom[p];
                        } else {
                            new = self.idom[new];
                            met[new.0 as usize] = stamp;
                        }
                    }
                }
                changed |= self.idom[b] != new;
                self.idom[b] = new;
            }
        }
    }

    fn number_dominated(&mut self, n: usize) {
        let mut below = vec![(MBlock::NONE, MBlock::NONE); n];
        for b in (1..n as u32).map(MBlock) {
            let above = self.idom[b];
            if above.is_some() {
                below[b.0 as usize].1 = std::mem::replace(&mut below[above.0 as usize].0, b);
            }
        }
        self.within = IndexVec::from_elem((0, n as u32), n);
        let mut order = Vec::with_capacity(n);
        let mut open = vec![MBlock(0)];
        while let Some(b) = open.pop() {
            let at = order.len() as u32;
            self.within[b] = (at, at + 1);
            order.push(b);
            let mut next = below[b.0 as usize].0;
            while next.is_some() {
                open.push(next);
                next = below[next.0 as usize].1;
            }
        }
        for &b in order[1..].iter().rev() {
            let above = self.idom[b];
            self.within[above].1 = self.within[above].1.max(self.within[b].1);
        }
    }

    fn find_loops(&mut self, n: usize) {
        let mut stack: Vec<u32> = vec![];
        for i in 0..n as u32 {
            while stack.last().is_some_and(|l| self.loops[*l as usize].end < i) {
                stack.pop();
            }
            let header = MBlock(i);
            let back = self.pred_list[self.pred_start[i as usize] as usize..self.pred_start[i as usize + 1] as usize].iter().map(|p| p.0).filter(|p| *p >= header);
            self.is_tangled |= back.clone().any(|p| !self.dominates(header, p));
            let end = back.map(|p| p.0).max();
            if let Some(mut end) = end {
                let parent = stack.last().copied().unwrap_or(NO_LOOP);
                if parent != NO_LOOP && self.loops[parent as usize].end < end {
                    let mut p = parent;
                    while p != NO_LOOP {
                        self.loops[p as usize].end = self.loops[p as usize].end.max(end);
                        p = self.loops[p as usize].parent;
                    }
                }
                if parent != NO_LOOP {
                    end = end.min(self.loops[parent as usize].end);
                }
                stack.push(self.loops.len() as u32);
                self.loops.push(LoopSpan { start: i, end, parent, depth: stack.len() as u32 });
            }
            self.loop_of[MBlock(i)] = stack.last().copied().unwrap_or(NO_LOOP);
        }
    }

    fn frequencies<M: Machine>(&self, f: &mut MFunc<M>) {
        const MAX_TRIPS: f32 = 64.0;
        let n = f.blocks.len();
        let mut factor = vec![1.0f32; n];
        let mut freq = vec![0.0f32; n];
        for l in self.loops.iter().rev() {
            let (s, e) = (l.start as usize, l.end as usize);
            freq[s..=e].fill(0.0);
            freq[s] = 1.0;
            let mut back = 0.0;
            for i in s..=e {
                let q = if i == s { 1.0 } else { freq[i] * factor[i] };
                freq[i] = q;
                for k in f.blocks.raw[i].succs.range() {
                    let t = f.succs.raw[k];
                    let j = t.block.0 as usize;
                    if j == s {
                        back += q * t.prob;
                    } else if j > i && j <= e {
                        freq[j] += q * t.prob;
                    }
                }
            }
            factor[s] = 1.0 / (1.0 - back.min(1.0 - 1.0 / MAX_TRIPS));
        }
        freq.fill(0.0);
        freq[0] = 1.0;
        for i in 0..n {
            let q = (freq[i] * factor[i]).clamp(1e-6, 1e9);
            f.blocks.raw[i].freq = q;
            for k in f.blocks.raw[i].succs.range() {
                let t = f.succs.raw[k];
                if t.block.0 as usize > i {
                    freq[t.block.0 as usize] += q * t.prob;
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::x64::X64;
    use dream_base::List;

    #[test]
    fn what_stands_above_a_block_may_be_numbered_behind_it() {
        let mut seed = 1u64;
        let mut below = |n: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % n
        };
        let (mut behind, mut tangled) = (0, 0);
        for _ in 0..4000 {
            let n = 2 + below(24) as u32;
            let mut order: Vec<u32> = (0..n).collect();
            (2..n as usize).for_each(|k| order.swap(k, 1 + below(k as u64) as usize));
            let mut to = vec![vec![]; n as usize];
            for k in 1..n as usize {
                to[order[below(k as u64) as usize] as usize].push(order[k]);
            }
            for _ in 0..below(n as u64) {
                to[below(n as u64) as usize].push(1 + below(n as u64 - 1) as u32);
            }
            let mut f = MFunc::<X64>::default();
            for all in &to {
                let succs = f.succs.extend(all.iter().map(|b| Succ { block: MBlock(*b), args: List::default(), prob: 1.0 / all.len() as f32 }));
                f.blocks.push(MBlockData { insts: 0..0, params: List::default(), succs, preds: 0, freq: 1.0, depth: 0 });
            }
            let fl = Flow::compute(&mut f);
            let above = |mut b: MBlock| {
                let mut all = vec![b];
                while b != MBlock(0) {
                    b = fl.idom[b];
                    all.push(b);
                }
                all
            };
            let blocks = || (0..n).map(MBlock);
            let mut left: Vec<Vec<u32>> = blocks().map(|b| fl.preds(b).iter().map(|p| p.0.0).collect()).collect();
            while let Some(b) = (1..n as usize).find(|b| left[*b].contains(&(*b as u32)) || left[*b].first().is_some_and(|p| left[*b].iter().all(|q| q == p))) {
                if left[b].contains(&(b as u32)) {
                    left[b].retain(|p| *p != b as u32);
                } else {
                    let above = left[b][0];
                    left[b].clear();
                    left.iter_mut().flatten().filter(|p| **p == b as u32).for_each(|p| *p = above);
                }
            }
            let is_nested = left[1..].iter().all(|p| p.is_empty());
            assert!(is_nested || fl.is_tangled, "{to:?}");
            tangled += !is_nested as usize;
            behind += blocks().skip(1).filter(|b| fl.idom[*b] > *b).count();
            for b in blocks() {
                let known = above(b);
                blocks().for_each(|a| assert_eq!(fl.dominates(a, b), known.contains(&a), "{a:?} above {b:?} in {to:?}"));
            }
            let some: Vec<MBlock> = blocks().filter(|_| below(3) == 0).collect();
            if let (Some(first), Some(last)) = (some.iter().min_by_key(|b| fl.rank(**b)), some.iter().max_by_key(|b| fl.rank(**b))) {
                let shared = fl.intersect(*first, *last);
                some.iter().for_each(|b| assert!(fl.dominates(shared, *b), "{shared:?} above {some:?} in {to:?}"));
            }
        }
        assert!(behind > 1000 && (1000..3000).contains(&tangled), "{behind} {tangled}");
    }
}
