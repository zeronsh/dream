use crate::cfg::reverse_postorder;
use crate::claims::Claims;
use crate::*;

impl Function {
    pub fn has_more_than(&self, most: usize) -> bool {
        self.blocks.iter().map(|b| b.insts.len() + 1).sum::<usize>() > most && self.live_insts() > most
    }
    pub fn live_insts(&self) -> usize {
        Claims::of(self).live(self)
    }

    pub fn map_targets(&mut self, b: Block, mut f: impl FnMut(Target) -> Target) {
        let Function { blocks, cases, .. } = self;
        match &mut blocks[b].term {
            Term::Jump(t) => *t = f(*t),
            Term::Br { then, els, .. } => {
                *then = f(*then);
                *els = f(*els);
            }
            Term::Switch { cases: c, default, .. } => {
                cases[*c].iter_mut().for_each(|(_, t)| *t = f(*t));
                *default = f(*default);
            }
            Term::Invoke { ok, err, .. } => {
                *ok = f(*ok);
                *err = f(*err);
            }
            Term::None | Term::Ret(_) | Term::Fail(_) | Term::TailCall(..) | Term::Trap(_) | Term::Unreachable => {}
        }
    }

    pub fn compact(&mut self) {
        let rpo = reverse_postorder(self);
        let old = std::mem::take(self);
        let mut bmap: IndexVec<Block, Block> = IndexVec::from_elem(Block::NONE, old.blocks.len());
        let mut vmap: IndexVec<Value, Value> = IndexVec::from_elem(Value::NONE, old.values.len());
        let mut smap: IndexVec<Slot, Slot> = IndexVec::from_elem(Slot::NONE, old.slots.len());
        let live: usize = rpo.iter().map(|b| old.blocks[*b].insts.len()).sum();
        let mut amap: IndexVec<AliasId, AliasId> = IndexVec::from_elem(AliasId::NONE, old.alias.len());
        let mut new = Function { sig: old.sig, attrs: old.attrs, ..Function::default() };
        new.blocks = IndexVec::with_capacity(rpo.len());
        new.insts = IndexVec::with_capacity(live);
        new.spans = IndexVec::with_capacity(live);
        new.values = IndexVec::with_capacity(live + rpo.len());
        new.vals.raw.reserve(live);
        for (n, &b) in rpo.iter().enumerate() {
            let nb = Block(n as u32);
            bmap[b] = nb;
            let bd = &old.blocks[b];
            let params = bd.params.iter().enumerate().map(|(k, &p)| {
                vmap[p] = new.values.push(ValueData { ty: old.values[p].ty, def: Def::Param(nb, k as u32) });
                vmap[p]
            });
            let params = params.collect();
            let mut insts = Vec::with_capacity(bd.insts.len());
            for &i in &bd.insts {
                let node = old.insts[i];
                if node.op == Inst::Nop {
                    continue;
                }
                let id = new.insts.next_id();
                let first = if node.count == 0 { Value::NONE } else { new.values.next_id() };
                for (k, r) in node.results().enumerate() {
                    vmap[r] = new.values.push(ValueData { ty: old.values[r].ty, def: Def::Inst(id, k as u32) });
                }
                new.insts.push(InstNode { op: node.op, first, count: node.count });
                new.spans.push(old.spans[i]);
                insts.push(id);
            }
            new.blocks.push(BlockData { params, insts, term: bd.term, term_span: bd.term_span, cold: bd.cold });
        }
        let val = |v: Value| {
            debug_assert!(vmap[v].is_some(), "{v} is used but not defined in a reachable block");
            vmap[v]
        };
        if !old.alias.is_empty() {
            for &b in &rpo {
                for &i in &old.blocks[b].insts {
                    if let Inst::Load(.., m) | Inst::Store(.., m) | Inst::MaskLoad(.., m) | Inst::MaskStore(.., m) = old.insts[i].op {
                        let mut a = m.alias;
                        while a.is_some() && amap[a].is_none() {
                            amap[a] = a;
                            a = old.alias[a].parent;
                        }
                    }
                }
            }
            for a in old.alias.ids().filter(|a| amap[*a].is_some()).collect::<Vec<_>>() {
                let c = old.alias[a];
                amap[a] = new.alias.push(AliasClass { parent: if c.parent.is_some() { amap[c.parent] } else { c.parent }, ..c });
            }
        }
        let Function { insts, vals, cases, blocks, consts, slots, .. } = &mut new;
        let copy = |l: List<Value>, vals: &mut Pool<Value>| vals.extend(old.vals[l].iter().map(|v| val(*v)));
        for node in insts.iter_mut() {
            let list = visit_direct(&mut node.op, |v| *v = val(*v));
            match &mut node.op {
                Inst::Call(_, l) | Inst::Syscall(l) => *l = copy(list.unwrap(), vals),
                Inst::Vconst(_, c) | Inst::Shuffle(_, _, c) => *c = consts.push(old.consts[*c].clone()),
                Inst::Load(.., m) | Inst::Store(.., m) | Inst::MaskLoad(.., m) | Inst::MaskStore(.., m) if m.alias.is_some() => m.alias = amap[m.alias],
                Inst::SlotAddr(s, _) => {
                    if smap[*s].is_none() {
                        smap[*s] = slots.push(old.slots[*s]);
                    }
                    *s = smap[*s];
                }
                _ => {}
            }
        }
        for b in blocks.iter_mut() {
            let target = |t: Target, vals: &mut Pool<Value>| Target { block: bmap[t.block], args: copy(t.args, vals) };
            match &mut b.term {
                Term::Jump(t) => *t = target(*t, vals),
                Term::Br { cond, then, els, .. } => {
                    *cond = val(*cond);
                    *then = target(*then, vals);
                    *els = target(*els, vals);
                }
                Term::Switch { val: v, cases: c, default } => {
                    *v = val(*v);
                    let mapped: Vec<_> = old.cases[*c].iter().map(|(k, t)| (*k, target(*t, vals))).collect();
                    *c = cases.extend(mapped);
                    *default = target(*default, vals);
                }
                Term::Ret(l) | Term::Fail(l) => *l = copy(*l, vals),
                Term::Invoke { callee, args, ok, err } => {
                    if let Callee::Indirect(v, _) = callee {
                        *v = val(*v);
                    }
                    *args = copy(*args, vals);
                    *ok = target(*ok, vals);
                    *err = target(*err, vals);
                }
                Term::TailCall(c, l) => {
                    if let Callee::Indirect(v, _) = c {
                        *v = val(*v);
                    }
                    *l = copy(*l, vals);
                }
                Term::None | Term::Trap(_) | Term::Unreachable => {}
            }
        }
        *self = new;
    }
}
