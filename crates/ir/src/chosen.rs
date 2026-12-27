use crate::*;
use crate::build::Builder;

impl Module {
    pub fn choose_in_loops(&mut self) {
        self.bodies.iter_mut().flatten().for_each(|f| f.choose_in_loops(|_| true));
    }
}

impl Function {
    pub fn choose_in_loops(&mut self, wanted: impl Fn(RmwOp) -> bool) {
        let is_one = |f: &Function, i: InstId| matches!(f.insts[i].op, Inst::AtomicRmw(o, ..) if o.chooses().is_some() && wanted(o));
        if !self.insts.ids().any(|i| is_one(self, i)) {
            return;
        }
        let mut k = 0;
        while k < self.blocks.len() {
            let b = Block(k as u32);
            k += 1;
            let Some(at) = self.blocks[b].insts.iter().position(|i| is_one(self, *i)) else { continue };
            let rest = self.blocks[b].insts.split_off(at + 1);
            let i = self.blocks[b].insts.pop().unwrap();
            let Inst::AtomicRmw(op, p, v, order) = self.insts[i].op else { unreachable!() };
            let (old, span, ty) = (self.insts[i].first, self.spans[i], self.ty(v));
            let BlockData { term, term_span, cold, .. } = self.blocks[b];
            self.blocks[b].term = Term::None;
            let (turn, on) = (self.add_block(), self.add_block());
            self.blocks[turn].cold = cold;
            self.blocks[on] = BlockData { params: vec![old], insts: rest, term, term_span, cold };
            self.values[old].def = Def::Param(on, 0);
            let seen = self.add_param(turn, ty);
            let mut x = Builder::at(self, b);
            x.span = span;
            let first = x.ins(Inst::AtomicLoad(ty, p, Order::Relaxed));
            x.jump(turn, &[first]);
            x.switch_to(turn);
            let new = x.bin(op.chooses().unwrap(), seen, v);
            let (now, done) = x.ins2(Inst::CmpXchg(p, seen, new, order));
            x.br(done, on, &[seen], turn, &[now]);
        }
    }
}
