use dream_base::BitSet;
use dream_ir::*;

pub fn slot_of(f: &Function, mut v: Value) -> Option<Slot> {
    loop {
        match f.def_inst(v)? {
            Inst::SlotAddr(s, _) => return Some(s),
            Inst::Addr { base, .. } => v = base,
            _ => return None,
        }
    }
}

pub struct Unseen {
    values: usize,
    group: Vec<u32>,
    told: BitSet,
}

impl Unseen {
    pub fn of(m: &Module, f: &Function) -> Unseen {
        let count = f.values.len() + f.slots.len();
        let mut u = Unseen { values: f.values.len(), group: (0..count as u32).collect(), told: BitSet::new(count) };
        let mut told = vec![];
        for (at, b) in f.blocks.iter().enumerate() {
            for i in &b.insts {
                let first = f.insts[*i].first;
                match f.insts[*i].op {
                    Inst::SlotAddr(s, _) => u.join(first.0, f.values.len() as u32 + s.0),
                    Inst::Addr { base, .. } => u.join(first.0, base.0),
                    Inst::Select(_, x, y) if f.ty(x).is_ptr() => {
                        u.join(first.0, x.0);
                        u.join(first.0, y.0);
                    }
                    Inst::Store(v, ..) | Inst::MaskStore(v, ..) => told.push(v),
                    Inst::Load(..) | Inst::MaskLoad(..) | Inst::MemCopy(..) | Inst::MemMove(..) | Inst::MemSet(..) | Inst::MemEq(..) | Inst::MemCmp(..) | Inst::Prefetch(..) | Inst::Cmp(..) => {}
                    Inst::Call(Callee::Func(g), _) if m.decls[g].attrs.block.is_some() => {}
                    ref op => f.operands(op, |v| told.push(v)),
                }
            }
            match b.term {
                Term::Jump(_) | Term::Br { .. } | Term::Switch { .. } => f.successors(Block(at as u32), |t| {
                    f.blocks[t.block].params.iter().zip(&f.vals[t.args]).for_each(|(p, v)| u.join(p.0, v.0));
                }),
                ref term => f.term_operands(term, |v| told.push(v)),
            }
        }
        for v in told {
            let g = u.find(v.0);
            u.told.insert(g as usize);
        }
        u
    }
    pub fn holds(&self, s: Slot) -> bool {
        (self.values + s.0 as usize) < self.group.len() && !self.told.contains(self.find((self.values + s.0 as usize) as u32) as usize)
    }

    fn find(&self, mut x: u32) -> u32 {
        while self.group[x as usize] != x {
            x = self.group[x as usize];
        }
        x
    }
    fn join(&mut self, x: u32, y: u32) {
        let (x, y) = (self.find(x), self.find(y));
        self.group[x.max(y) as usize] = x.min(y);
    }
}
