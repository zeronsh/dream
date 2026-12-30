
use crate::*;

pub fn reverse_postorder(f: &Function) -> Vec<Block> {
    if f.blocks.is_empty() {
        return vec![];
    }
    let n = f.blocks.len();
    explore(f, &mut vec![u32::MAX; n], &mut vec![0; n + 2]).0
}

#[derive(Clone, Debug, Default)]
pub struct Edges {
    start: Vec<u32>,
    list: Vec<Block>,
}
impl std::ops::Index<Block> for Edges {
    type Output = [Block];
    #[inline]
    fn index(&self, b: Block) -> &[Block] {
        &self.list[self.start[b.0 as usize] as usize..self.start[b.0 as usize + 1] as usize]
    }
}

fn nearest(idom: &[u32], mut a: u32, mut b: u32) -> u32 {
    while a != b {
        if a > b {
            a = idom[a as usize];
        } else {
            b = idom[b as usize];
        }
    }
    a
}

#[derive(Clone, Debug, Default)]
pub struct Cfg {
    pub rpo: Vec<Block>,
    pub order: IndexVec<Block, u32>,
    pub preds: Edges,
    pub idom: IndexVec<Block, Block>,
    pub(crate) below: IndexVec<Block, (u32, u32)>,
    ways: Ways,
    is_whole: bool,
    pub(crate) turns: bool,
}

#[derive(Clone, Debug, Default)]
struct Ways {
    list: Vec<Block>,
    of: Vec<(u32, u32)>,
}
impl Ways {
    fn of(&self, b: Block) -> &[Block] {
        let (from, to) = self.of[b.0 as usize];
        &self.list[from as usize..to as usize]
    }
}

fn explore(f: &Function, order: &mut [u32], into: &mut [u32]) -> (Vec<Block>, Ways) {
    const DONE: u32 = 1 << 31;
    const SEEN: u32 = 0;
    let n = f.blocks.len();
    let mut rpo = Vec::with_capacity(n);
    let mut ways = Ways { list: Vec::with_capacity(2 * n), of: vec![(0, 0); n] };
    let mut stack: Vec<u32> = Vec::with_capacity(32);
    stack.push(Function::ENTRY.0);
    while let Some(top) = stack.pop() {
        if top & DONE != 0 {
            rpo.push(Block(top & !DONE));
            continue;
        }
        if std::mem::replace(&mut order[top as usize], SEEN) == SEEN {
            continue;
        }
        let from = ways.list.len();
        let list = &mut ways.list;
        match &f.blocks[Block(top)].term {
            Term::Jump(t) => list.push(t.block),
            Term::Br { then: a, els: b, .. } | Term::Invoke { ok: a, err: b, .. } => list.extend_from_slice(&[a.block, b.block]),
            Term::Switch { cases, default, .. } => {
                list.extend(f.cases[*cases].iter().map(|c| c.1.block));
                list.push(default.block);
            }
            _ => {
                rpo.push(Block(top));
                ways.of[top as usize] = (from as u32, from as u32);
                continue;
            }
        }
        ways.of[top as usize] = (from as u32, list.len() as u32);
        stack.push(top | DONE);
        for t in &list[from..] {
            into[t.0 as usize + 2] += 1;
            if order[t.0 as usize] != SEEN {
                stack.push(t.0);
            }
        }
    }
    rpo.reverse();
    (rpo, ways)
}

impl Cfg {
    pub fn compute(f: &Function) -> Cfg {
        let n = f.blocks.len();
        let mut c = Cfg { rpo: vec![], order: IndexVec::from_elem(u32::MAX, n), preds: Edges::default(), idom: IndexVec::from_elem(Block::NONE, n), below: IndexVec::from_elem((0, 0), n), ways: Ways::default(), is_whole: true, turns: false };
        if n == 0 {
            c.preds.start = vec![0];
            return c;
        }
        let mut into = vec![0u32; n + 2];
        let ways;
        (c.rpo, ways) = explore(f, &mut c.order.raw, &mut into);
        let mut edges = 0;
        for k in &mut into[2..] {
            edges += *k;
            *k = edges;
        }
        c.preds.list = vec![Block::NONE; edges as usize];
        for (i, &b) in c.rpo.iter().enumerate() {
            c.order[b] = i as u32;
        }
        let mut back = vec![];
        for (i, &b) in c.rpo.iter().enumerate() {
            for t in ways.of(b) {
                let k = &mut into[t.0 as usize + 1];
                c.preds.list[*k as usize] = b;
                *k += 1;
                let to = c.order[*t];
                if to <= i as u32 {
                    back.push((i as u32, to));
                }
            }
        }
        into.truncate(n + 1);
        c.preds.start = into;
        c.ways = ways;
        c.turns = !back.is_empty();
        c.dominators(&back);
        c
    }
    fn dominators(&mut self, back: &[(u32, u32)]) {
        let count = self.rpo.len();
        let mut room = vec![0u32; 3 * count];
        let (idom, room) = room.split_at_mut(count);
        let (met, size) = room.split_at_mut(count);
        idom[1..].fill(u32::MAX);
        let mut stamp = 0;
        loop {
            let mut changed = false;
            for (i, &b) in self.rpo.iter().enumerate().skip(1) {
                let mut new = u32::MAX;
                if let [p] = self.preds[b] {
                    new = self.order[p];
                } else {
                    stamp += 1;
                    for p in &self.preds[b] {
                        let mut p = self.order[*p];
                        if idom[p as usize] == u32::MAX {
                            continue;
                        }
                        if new == u32::MAX {
                            new = p;
                            met[p as usize] = stamp;
                        }
                        while met[p as usize] != stamp {
                            if p > new {
                                met[p as usize] = stamp;
                                p = idom[p as usize];
                            } else {
                                new = idom[new as usize];
                                met[new as usize] = stamp;
                            }
                        }
                    }
                }
                changed |= idom[i] != new;
                idom[i] = new;
            }
            if !changed || back.iter().all(|&(p, to)| nearest(idom, p, to) == to) {
                break;
            }
        }
        let next = met;
        size.fill(1);
        next.fill(1);
        for i in (1..count).rev() {
            size[idom[i] as usize] += size[i];
        }
        self.idom[Function::ENTRY] = Function::ENTRY;
        self.below[Function::ENTRY] = (0, size[0]);
        for (i, &b) in self.rpo.iter().enumerate().skip(1) {
            let k = idom[i] as usize;
            let p = self.rpo[k];
            let start = self.below[p].0 + next[k];
            next[k] += size[i];
            self.idom[b] = p;
            self.below[b] = (start, start + size[i]);
        }
    }
    pub fn is_still_of(&self, f: &Function) -> bool {
        self.is_whole && self.has_ways_of(f)
    }
    pub fn has_ways_of(&self, f: &Function) -> bool {
        self.ways.of.len() == f.blocks.len()
            && self.rpo.iter().all(|&b| {
                let ways = self.ways.of(b);
                match &f.blocks[b].term {
                    Term::Jump(t) => ways == [t.block],
                    Term::Br { then: a, els: b, .. } | Term::Invoke { ok: a, err: b, .. } => ways == [a.block, b.block],
                    Term::Switch { cases, default, .. } => ways.split_last().is_some_and(|(last, ways)| *last == default.block && f.cases[*cases].iter().map(|c| &c.1.block).eq(ways)),
                    _ => ways.is_empty(),
                }
            })
    }
    fn intersect(&self, mut a: Block, mut b: Block) -> Block {
        while a != b {
            while self.order[a] > self.order[b] {
                a = self.idom[a];
            }
            while self.order[b] > self.order[a] {
                b = self.idom[b];
            }
        }
        a
    }
    pub fn common_dominator(&self, a: Block, b: Block) -> Block {
        self.intersect(a, b)
    }
    pub fn reachable(&self, b: Block) -> bool {
        self.order[b] != u32::MAX
    }
    pub fn has_loops_with_several_entries(&self) -> bool {
        self.rpo.iter().any(|&b| self.closes_a_loop_with_several_entries(b))
    }
    pub fn closes_a_loop_with_several_entries(&self, b: Block) -> bool {
        self.preds[b].iter().any(|&p| self.order[p] >= self.order[b] && !self.dominates(b, p))
    }
    pub fn rank(&self, b: Block) -> u32 {
        self.below[b].0
    }
    #[inline]
    pub fn dominates(&self, a: Block, b: Block) -> bool {
        let ((from, to), (at, _)) = (self.below[a], self.below[b]);
        from <= at && at < to
    }
    pub fn absorb(&mut self, into: &[Block]) {
        let gone = |b: Block| into[b.0 as usize] != b;
        let mut before = vec![0u32; self.rpo.len() + 1];
        self.rpo.iter().filter(|b| gone(**b)).for_each(|b| before[self.below[*b].0 as usize + 1] = 1);
        for k in 1..before.len() {
            before[k] += before[k - 1];
        }
        let (mut from, mut edges) = (0, 0);
        for b in 0..into.len() {
            let to = self.preds.start[b + 1] as usize;
            self.preds.start[b] = edges as u32;
            if !gone(Block(b as u32)) {
                for k in from..to {
                    self.preds.list[edges] = into[self.preds.list[k].0 as usize];
                    edges += 1;
                }
            }
            from = to;
        }
        self.preds.start[into.len()] = edges as u32;
        self.preds.list.truncate(edges);
        self.is_whole = false;
        let Cfg { rpo, order, idom, below, ways, .. } = self;
        rpo.iter().filter(|b| gone(**b)).for_each(|b| ways.of[into[b.0 as usize].0 as usize] = ways.of[b.0 as usize]);
        let mut at = 0;
        rpo.retain(|&b| {
            if gone(b) {
                (order[b], idom[b], below[b]) = (u32::MAX, Block::NONE, (0, 0));
                return false;
            }
            let (from, to) = below[b];
            below[b] = (from - before[from as usize], to - before[to as usize]);
            order[b] = at;
            idom[b] = into[idom[b].0 as usize];
            at += 1;
            true
        });
    }
    pub fn fits(&self, f: &Function) -> bool {
        let now = Cfg::compute(f);
        let sorted = |list: &[Block]| {
            let mut list = list.to_vec();
            list.sort_unstable();
            list
        };
        let same = |a: &[Block], b: &[Block]| a == b || a.len() == b.len() && sorted(a) == sorted(b);
        let mut met = vec![false; self.rpo.len()];
        let mut is_a_place = |b: Block| met.get_mut(self.place(b) as usize).is_some_and(|met| !std::mem::replace(met, true));
        let forward = |p: Block, b: Block| self.order[p] < self.order[b] || self.dominates(b, p) || now.order[p] >= now.order[b];
        self.idom.raw == now.idom.raw
            && self.rpo.len() == now.rpo.len()
            && self.rpo.iter().enumerate().all(|(k, b)| self.order[*b] == k as u32)
            && f.blocks.ids().all(|b| self.reachable(b) == now.reachable(b) && same(&self.preds[b], &now.preds[b]) && self.preds[b].iter().all(|p| forward(*p, b)))
            && now.rpo.iter().all(|b| self.holds_below(*b, &now))
            && self.rpo.iter().all(|b| is_a_place(*b))
    }
    fn holds_below(&self, b: Block, now: &Cfg) -> bool {
        let ((from, to), (first, end)) = (self.below[b], now.below[b]);
        let (above, last) = if b == Function::ENTRY { (0, self.rpo.len() as u32) } else { (self.below[self.idom[b]].0 + 1, self.below[self.idom[b]].1) };
        above <= from && to <= last && to.wrapping_sub(from) == end - first
    }
    #[inline]
    pub fn place(&self, b: Block) -> u32 {
        self.below[b].0
    }
    pub fn dominator_order(&self) -> Vec<Block> {
        let mut out = vec![Function::ENTRY; self.rpo.len()];
        self.rpo.iter().for_each(|b| out[self.place(*b) as usize] = *b);
        out
    }
    pub fn dom_children(&self) -> IndexVec<Block, Vec<Block>> {
        let mut ch = IndexVec::from_elem(vec![], self.idom.len());
        for &b in self.rpo.iter().skip(1) {
            ch[self.idom[b]].push(b);
        }
        ch
    }
}

newtype_index!(pub struct LoopId, "L");
#[derive(Clone, Debug)]
pub struct Loop {
    pub header: Block,
    pub parent: LoopId,
    pub depth: u32,
    pub latches: Vec<Block>,
    pub blocks: Vec<Block>,
}
#[derive(Clone, Debug, Default)]
pub struct Loops {
    pub loops: IndexVec<LoopId, Loop>,
    pub of: IndexVec<Block, LoopId>,
}
const WORTH_A_SCAN: usize = 8;

impl Loops {
    pub fn compute(f: &Function, c: &Cfg) -> Loops {
        let mut l = Loops { loops: IndexVec::new(), of: IndexVec::from_elem(LoopId::NONE, f.blocks.len()) };
        if !c.turns {
            return l;
        }
        let mut inside: IndexVec<Block, Block> = IndexVec::from_elem(Block::NONE, f.blocks.len());
        let (mut work, mut met): (Vec<Block>, Vec<Block>) = (vec![], vec![]);
        for (first, &h) in c.rpo.iter().enumerate() {
            let mut latches: Vec<Block> = c.preds[h].iter().copied().filter(|&p| c.dominates(h, p)).collect();
            if latches.is_empty() {
                continue;
            }
            latches.dedup();
            inside[h] = h;
            met.clear();
            met.push(h);
            let mut last = first;
            work.extend_from_slice(&latches);
            while let Some(b) = work.pop() {
                if inside[b] != h {
                    inside[b] = h;
                    met.push(b);
                    last = last.max(c.order[b] as usize);
                    work.extend_from_slice(&c.preds[b]);
                }
            }
            let mut blocks = Vec::with_capacity(met.len());
            if last - first <= WORTH_A_SCAN * met.len() {
                blocks.extend(c.rpo[first..=last].iter().copied().filter(|b| inside[*b] == h));
            } else {
                blocks.extend_from_slice(&met);
                blocks.sort_unstable_by_key(|b| c.order[*b]);
            }
            let parent = l.of[h];
            let depth = if parent.is_some() { l.loops[parent].depth + 1 } else { 1 };
            let id = l.loops.next_id();
            for &b in &blocks {
                l.of[b] = id;
            }
            l.loops.push(Loop { header: h, parent, depth, latches, blocks });
        }
        l
    }
    pub fn is_header(&self, b: Block) -> bool {
        self.of.get(b).and_then(|l| l.some()).is_some_and(|l| self.loops[l].header == b)
    }
    pub fn inside(&self, l: LoopId) -> impl Iterator<Item = LoopId> + '_ {
        self.loops[l].blocks.iter().filter(|b| self.is_header(**b)).map(|b| self.of[*b]).filter(move |c| *c != l)
    }
    pub fn children(&self, l: LoopId) -> impl Iterator<Item = LoopId> + '_ {
        self.inside(l).filter(move |c| self.loops[*c].parent == l)
    }
    pub fn with_loops_inside(&self) -> BitSet {
        let mut all = BitSet::new(self.loops.len());
        self.loops.iter().filter(|l| l.parent.is_some()).for_each(|l| _ = all.insert(l.parent.0 as usize));
        all
    }
    pub fn absorb(&mut self, into: &[Block]) {
        for l in self.loops.iter_mut() {
            l.latches.iter_mut().for_each(|b| *b = into[b.0 as usize]);
            l.blocks.retain(|b| into[b.0 as usize] == *b);
        }
        for (b, l) in self.of.raw.iter_mut().enumerate() {
            if into[b].0 as usize != b {
                *l = LoopId::NONE;
            }
        }
    }
    pub fn fits(&self, f: &Function, cfg: &Cfg) -> bool {
        let now = Loops::compute(f, cfg);
        let of = |l: &Loops, b: Block| l.of[b].some().map(|l_| (l.loops[l_].header, l.loops[l_].depth, l.loops[l_].blocks.len(), l.loops[l_].latches.len()));
        self.loops.len() == now.loops.len() && f.blocks.ids().all(|b| of(self, b) == of(&now, b))
    }
    pub fn depth(&self, b: Block) -> u32 {
        self.of[b].some().map_or(0, |l| self.loops[l].depth)
    }
    pub fn contains(&self, l: LoopId, b: Block) -> bool {
        let mut x = self.of[b];
        while x.is_some() {
            if x == l {
                return true;
            }
            x = self.loops[x].parent;
        }
        false
    }
}
