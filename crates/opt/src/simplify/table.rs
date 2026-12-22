use dream_base::{IndexVec, hash::FxHasher};
use dream_ir::{Block, Inst, InstId, InstNode};
use std::hash::{Hash, Hasher};

#[derive(Clone, Copy)]
struct Entry {
    hash: u32,
    inst: InstId,
    block: Block,
}

pub struct Table {
    slots: Vec<Entry>,
    len: usize,
}

const FREE: Entry = Entry { hash: 0, inst: InstId::NONE, block: Block::NONE };

fn hash(op: &Inst) -> u32 {
    let mut h = FxHasher::default();
    op.hash(&mut h);
    (h.finish() >> 16) as u32
}

impl Table {
    pub fn new(expected: usize) -> Table {
        Table { slots: vec![FREE; (expected * 2).next_power_of_two().max(32)], len: 0 }
    }
    fn probe(&self, h: u32, op: &Inst, insts: &IndexVec<InstId, InstNode>) -> usize {
        let m = self.slots.len() - 1;
        let mut k = h as usize & m;
        loop {
            let e = &self.slots[k];
            if e.inst.is_none() || e.hash == h && insts[e.inst].op == *op {
                return k;
            }
            k = (k + 1) & m;
        }
    }
    pub fn get(&self, op: &Inst, insts: &IndexVec<InstId, InstNode>) -> Option<(InstId, Block)> {
        let e = self.slots[self.probe(hash(op), op, insts)];
        e.inst.is_some().then_some((e.inst, e.block))
    }
    pub fn insert(&mut self, op: &Inst, inst: InstId, block: Block, insts: &IndexVec<InstId, InstNode>) {
        if self.len * 4 > self.slots.len() * 3 {
            let old = std::mem::take(&mut self.slots);
            self.slots = vec![FREE; old.len() * 2];
            let m = self.slots.len() - 1;
            for e in old.into_iter().filter(|e| e.inst.is_some()) {
                let mut k = e.hash as usize & m;
                while self.slots[k].inst.is_some() {
                    k = (k + 1) & m;
                }
                self.slots[k] = e;
            }
        }
        let h = hash(op);
        let k = self.probe(h, op, insts);
        self.len += self.slots[k].inst.is_none() as usize;
        self.slots[k] = Entry { hash: h, inst, block };
    }
}
