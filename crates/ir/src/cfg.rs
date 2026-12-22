
use crate::*;
use dream_base::BitSet;

pub fn reverse_postorder(f: &Function) -> Vec<Block> {
    search(f, |_| {})
}

fn search(f: &Function, mut edge: impl FnMut(Block)) -> Vec<Block> {
    let n = f.blocks.len();
    let mut rpo = Vec::with_capacity(n);
    if n == 0 {
        return rpo;
    }
    const DONE: u32 = 1 << 31;
    let mut seen = BitSet::new(n);
    let mut stack: Vec<u32> = Vec::with_capacity(32);
    stack.push(Function::ENTRY.0);
    while let Some(top) = stack.pop() {
        if top & DONE != 0 {
            rpo.push(Block(top & !DONE));
            continue;
        }
        if !seen.insert(top as usize) {
            continue;
        }
        stack.push(top | DONE);
        f.successors(Block(top), |t| {
            edge(t.block);
            if !seen.contains(t.block.0 as usize) {
                stack.push(t.block.0);
            }
        });
    }
    rpo.reverse();
    rpo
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
    pub dom_in: IndexVec<Block, u32>,
    pub dom_out: IndexVec<Block, u32>,
}

impl Cfg {
    pub fn compute(f: &Function) -> Cfg {
        let n = f.blocks.len();
        let mut c = Cfg {
            rpo: vec![],
            order: IndexVec::from_elem(u32::MAX, n),
            preds: Edges::default(),
            idom: IndexVec::from_elem(Block::NONE, n),
            dom_in: IndexVec::from_elem(0, n),
            dom_out: IndexVec::from_elem(0, n),
        };
        if n == 0 {
            c.preds.start = vec![0];
            return c;
        }
        let mut into = vec![0u32; n + 2];
        c.rpo = search(f, |t| into[t.0 as usize + 2] += 1);
        for i in 2..n + 2 {
            into[i] += into[i - 1];
        }
        let edges = into[n + 1] as usize;
        c.preds.list = vec![Block::NONE; edges];
        let count = c.rpo.len();
        let mut room = vec![0u32; edges + 4 * count];
        let (from, room) = room.split_at_mut(edges);
        let (idom, room) = room.split_at_mut(count);
        let (met, room) = room.split_at_mut(count);
        let (size, next) = room.split_at_mut(count);
        for (i, &b) in c.rpo.iter().enumerate() {
            c.order[b] = i as u32;
        }
        let mut back = vec![];
        for (i, &b) in c.rpo.iter().enumerate() {
            f.successors(b, |t| {
                let k = &mut into[t.block.0 as usize + 1];
                c.preds.list[*k as usize] = b;
                from[*k as usize] = i as u32;
                *k += 1;
                let to = c.order[t.block];
                if to <= i as u32 {
                    back.push((i as u32, to));
                }
            });
        }
        into.truncate(n + 1);
        idom[1..].fill(u32::MAX);
        let mut stamp = 0;
        loop {
            let mut changed = false;
            for (i, &b) in c.rpo.iter().enumerate().skip(1) {
                let from = &from[into[b.0 as usize] as usize..into[b.0 as usize + 1] as usize];
                let mut new = u32::MAX;
                if let [p] = *from {
                    new = p;
                } else {
                    stamp += 1;
                    for &p in from {
                        let mut p = p;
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
        c.preds.start = into;
        size.fill(1);
        next.fill(1);
        for i in (1..count).rev() {
            size[idom[i] as usize] += size[i];
        }
        c.idom[Function::ENTRY] = Function::ENTRY;
        c.dom_out[Function::ENTRY] = size[0];
        for (i, &b) in c.rpo.iter().enumerate().skip(1) {
            let k = idom[i] as usize;
            let p = c.rpo[k];
            let start = c.dom_in[p] + next[k];
            next[k] += size[i];
            c.idom[b] = p;
            c.dom_in[b] = start;
            c.dom_out[b] = start + size[i];
        }
        c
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
    #[inline]
    pub fn dominates(&self, a: Block, b: Block) -> bool {
        self.dom_in[a] <= self.dom_in[b] && self.dom_in[b] < self.dom_out[a]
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
impl Loops {
    pub fn compute(f: &Function, c: &Cfg) -> Loops {
        let mut l = Loops { loops: IndexVec::new(), of: IndexVec::from_elem(LoopId::NONE, f.blocks.len()) };
        let mut inside: IndexVec<Block, Block> = IndexVec::from_elem(Block::NONE, f.blocks.len());
        for &h in &c.rpo {
            let mut latches: Vec<Block> = c.preds[h].iter().copied().filter(|&p| c.dominates(h, p)).collect();
            if latches.is_empty() {
                continue;
            }
            latches.dedup();
            inside[h] = h;
            let mut blocks = vec![h];
            let mut work = latches.clone();
            while let Some(b) = work.pop() {
                if inside[b] != h {
                    inside[b] = h;
                    blocks.push(b);
                    work.extend_from_slice(&c.preds[b]);
                }
            }
            blocks.sort_unstable_by_key(|b| c.order[*b]);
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
