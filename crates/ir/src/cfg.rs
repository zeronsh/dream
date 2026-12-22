
use crate::*;
use dream_base::BitSet;

pub fn reverse_postorder(f: &Function) -> Vec<Block> {
    let n = f.blocks.len();
    let mut rpo = Vec::with_capacity(n);
    if n == 0 {
        return rpo;
    }
    let mut seen = BitSet::new(n);
    let mut stack: Vec<(Block, bool)> = Vec::with_capacity(32);
    stack.push((Function::ENTRY, false));
    while let Some((b, done)) = stack.pop() {
        if done {
            rpo.push(b);
            continue;
        }
        if !seen.insert(b.0 as usize) {
            continue;
        }
        stack.push((b, true));
        f.successors(b, |t| {
            if !seen.contains(t.block.0 as usize) {
                stack.push((t.block, false));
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
            preds: Edges { start: vec![0; n + 1], list: vec![] },
            idom: IndexVec::from_elem(Block::NONE, n),
            dom_in: IndexVec::from_elem(0, n),
            dom_out: IndexVec::from_elem(0, n),
        };
        if n == 0 {
            return c;
        }
        c.rpo = reverse_postorder(f);
        let mut edges = 0;
        for (i, &b) in c.rpo.iter().enumerate() {
            c.order[b] = i as u32;
            f.successors(b, |t| {
                c.preds.start[t.block.0 as usize + 1] += 1;
                edges += 1;
            });
        }
        for i in 0..n {
            c.preds.start[i + 1] += c.preds.start[i];
        }
        c.preds.list = vec![Block::NONE; edges];
        let mut at = c.preds.start.clone();
        for &b in &c.rpo {
            f.successors(b, |t| {
                let k = &mut at[t.block.0 as usize];
                c.preds.list[*k as usize] = b;
                *k += 1;
            });
        }
        c.idom[Function::ENTRY] = Function::ENTRY;
        let mut changed = true;
        while changed {
            changed = false;
            for &b in &c.rpo[1..] {
                let mut new = Block::NONE;
                for &p in &c.preds[b] {
                    if c.idom[p].is_none() {
                        continue;
                    }
                    new = if new.is_none() { p } else { c.intersect(p, new) };
                }
                if c.idom[b] != new {
                    c.idom[b] = new;
                    changed = true;
                }
            }
        }
        let mut size: IndexVec<Block, u32> = IndexVec::from_elem(1, n);
        for &b in c.rpo[1..].iter().rev() {
            size[c.idom[b]] += size[b];
        }
        let mut next: IndexVec<Block, u32> = IndexVec::from_elem(1, n);
        c.dom_out[Function::ENTRY] = size[Function::ENTRY];
        for &b in &c.rpo[1..] {
            let p = c.idom[b];
            c.dom_in[b] = c.dom_in[p] + next[p];
            next[p] += size[b];
            c.dom_out[b] = c.dom_in[b] + size[b];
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
