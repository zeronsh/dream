//! Control-flow analyses shared by the optimizer and the backends.

use crate::*;
use dream_base::BitSet;

/// Reverse postorder, predecessors, dominators and natural loops, computed in one go.
#[derive(Clone, Debug, Default)]
pub struct Cfg {
    /// Reachable blocks in reverse postorder; entry first.
    pub rpo: Vec<Block>,
    /// Position in `rpo`, or `u32::MAX` if unreachable.
    pub order: IndexVec<Block, u32>,
    /// One entry per edge (a block branching twice to the same target appears twice).
    pub preds: IndexVec<Block, Vec<Block>>,
    /// Immediate dominator; the entry's is itself; `NONE` if unreachable.
    pub idom: IndexVec<Block, Block>,
}

impl Cfg {
    pub fn compute(f: &Function) -> Cfg {
        let n = f.blocks.len();
        let mut c = Cfg {
            rpo: Vec::with_capacity(n),
            order: IndexVec::from_elem(u32::MAX, n),
            preds: IndexVec::from_elem(vec![], n),
            idom: IndexVec::from_elem(Block::NONE, n),
        };
        if n == 0 {
            return c;
        }
        // Iterative DFS; successors are pushed so the first successor ends up first in RPO.
        let mut seen = BitSet::new(n);
        let mut stack: Vec<(Block, bool)> = vec![(Function::ENTRY, false)];
        while let Some((b, done)) = stack.pop() {
            if done {
                c.rpo.push(b);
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
        c.rpo.reverse();
        for (i, &b) in c.rpo.iter().enumerate() {
            c.order[b] = i as u32;
        }
        for &b in &c.rpo {
            f.successors(b, |t| c.preds[t.block].push(b));
        }
        // Cooper-Harvey-Kennedy.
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
    pub fn reachable(&self, b: Block) -> bool {
        self.order[b] != u32::MAX
    }
    /// Does `a` dominate `b`? Both must be reachable.
    pub fn dominates(&self, a: Block, mut b: Block) -> bool {
        while self.order[b] > self.order[a] {
            b = self.idom[b];
        }
        a == b
    }
    /// Children lists of the dominator tree.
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
    /// Sources of back edges.
    pub latches: Vec<Block>,
    /// All blocks, header first, including nested loops' blocks, in RPO.
    pub blocks: Vec<Block>,
}
/// Natural loops (irreducible cycles are ignored; lowering never makes them).
#[derive(Clone, Debug, Default)]
pub struct Loops {
    /// Outer loops come before the loops they contain.
    pub loops: IndexVec<LoopId, Loop>,
    /// Innermost loop of each block, or `NONE`.
    pub of: IndexVec<Block, LoopId>,
}
impl Loops {
    pub fn compute(f: &Function, c: &Cfg) -> Loops {
        let mut l = Loops { loops: IndexVec::new(), of: IndexVec::from_elem(LoopId::NONE, f.blocks.len()) };
        for &h in &c.rpo {
            let latches: Vec<Block> = c.preds[h].iter().copied().filter(|&p| c.dominates(h, p)).collect();
            if latches.is_empty() {
                continue;
            }
            let mut inside = BitSet::new(f.blocks.len());
            inside.insert(h.0 as usize);
            let mut work = latches.clone();
            while let Some(b) = work.pop() {
                if inside.insert(b.0 as usize) {
                    work.extend(c.preds[b].iter().copied());
                }
            }
            let mut blocks: Vec<Block> = inside.iter().map(|b| Block(b as u32)).collect();
            blocks.sort_by_key(|b| c.order[*b]);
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
