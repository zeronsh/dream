use crate::x64::emit::{Tie, tie};
use crate::flow::Flow;
use crate::mir::*;
use crate::resolve::{Allocation, Loc, Step};
use dream_x64::abi::{CALLEE_SAVED, Reg, RegSet};
use std::collections::BTreeMap;

type Names = Vec<u32>;
type State = BTreeMap<Loc, Names>;
const REMAT: u32 = 1 << 31;

struct Checker<'a> {
    f: &'a MFunc,
    a: &'a Allocation,
}

pub fn check(f: &MFunc, fl: &Flow, a: &Allocation, avail: RegSet) -> Result<(), String> {
    let c = Checker { f, a };
    let nb = f.blocks.len();
    let mut entry: Vec<Option<State>> = vec![None; nb];
    let mut start = State::new();
    for &(v, o) in &f.in_homes {
        start.entry(Loc::In(o)).or_default().push(c.name(v));
    }
    entry[0] = Some(start);
    let mut changed = true;
    while changed {
        changed = false;
        for (b, d) in f.blocks.iter_enumerated() {
            let Some(mut s) = entry[b.0 as usize].clone() else { continue };
            c.block(b, &mut s, None)?;
            for k in d.succs.range() {
                let succ = f.succs.raw[k];
                let mut t = s.clone();
                c.steps(&mut t, a.edge(k as u32));
                let params = &f.regs[f.blocks[succ.block].params];
                let args: Vec<u32> = f.regs[succ.args].iter().map(|v| c.name(*v)).collect();
                for names in t.values_mut() {
                    let old = std::mem::take(names);
                    *names = old.iter().copied().filter(|n| !params.iter().any(|p| p.0 == *n)).collect();
                    for (p, a) in params.iter().zip(&args) {
                        if old.contains(a) {
                            names.push(p.0);
                        }
                    }
                    names.sort();
                }
                t.retain(|_, n| !n.is_empty());
                match &mut entry[succ.block.0 as usize] {
                    Some(e) => {
                        let before: usize = e.values().map(|n| n.len()).sum();
                        e.retain(|l, n| {
                            let other = t.get(l);
                            n.retain(|x| other.is_some_and(|o| o.contains(x)));
                            !n.is_empty()
                        });
                        changed |= before != e.values().map(|n| n.len()).sum::<usize>();
                    }
                    e => {
                        *e = Some(t);
                        changed = true;
                    }
                }
            }
        }
    }
    for b in f.blocks.ids() {
        let mut s = entry[b.0 as usize].clone().ok_or_else(|| format!("{b} is never entered"))?;
        c.block(b, &mut s, Some(avail))?;
    }
    if fl.preds(MBlock(0)).iter().any(|_| true) {
        return Err("the entry block has predecessors".into());
    }
    Ok(())
}

impl Checker<'_> {
    fn name(&self, v: VReg) -> u32 {
        let d = &self.f.vregs[v];
        if d.is_remat() { REMAT | d.remat } else { v.0 }
    }
    fn holds(&self, s: &State, l: Loc, v: VReg) -> bool {
        match l {
            Loc::Remat(k) => self.f.vregs[v].remat == k,
            l => s.get(&l).is_some_and(|n| n.contains(&self.name(v))),
        }
    }
    fn read(&self, s: &State, l: Loc) -> Names {
        match l {
            Loc::Remat(k) => vec![REMAT | k],
            l => s.get(&l).cloned().unwrap_or_default(),
        }
    }
    fn steps(&self, s: &mut State, steps: &[Step]) {
        for m in steps {
            let v = self.read(s, m.src);
            if m.swap {
                let d = self.read(s, m.dst);
                s.insert(m.src, d);
            }
            s.insert(m.dst, v);
        }
    }

    fn block(&self, b: MBlock, s: &mut State, verify: Option<RegSet>) -> Result<(), String> {
        let (f, a) = (self.f, self.a);
        let d = &f.blocks[b];
        let mut at = a.before.partition_point(|x| x.0 < d.insts.start);
        for i in d.insts.clone() {
            while at < a.before.len() && a.before[at].0 == i {
                self.steps(s, &a.steps[a.before[at].1 as usize..a.before[at].2 as usize]);
                at += 1;
            }
            let ins = &f.insts[i as usize];
            let ops = f.opnds(ins);
            let locs = &a.loc[ins.range()];
            let nd = ins.ndefs as usize;
            let clobbers = f.clobbers(ins);
            if let Some(avail) = verify {
                self.verify(i, ins, ops, locs, s, clobbers, avail).map_err(|e| format!("{b} instruction {i} {:?}: {e}", ins.op))?;
            }
            if nd > 0 && ops[0].con == Con::Tied {
                match tie(ins, ops, locs) {
                    Tie::Exchange(k) => drop(s.remove(&locs[nd + k])),
                    Tie::Same(_) | Tie::Move(_) => {}
                }
            }
            for r in clobbers.iter() {
                s.remove(&Loc::Reg(r));
            }
            for (o, l) in ops[..nd].iter().zip(locs) {
                for n in s.values_mut() {
                    n.retain(|x| *x != o.v.0);
                }
                s.insert(*l, vec![o.v.0]);
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn verify(&self, i: u32, ins: &MInst, ops: &[Opnd], locs: &[Loc], s: &State, clobbers: RegSet, avail: RegSet) -> Result<(), String> {
        let nd = ins.ndefs as usize;
        let f = self.f;
        let mut memory = ins.has(MInst::HAS_MEM) as u32;
        for (k, (o, l)) in ops.iter().zip(locs).enumerate() {
            if let Loc::Reg(r) = *l {
                if r == Reg::RSP || r.is_vec() != (f.class(o.v) == Class::Vec) {
                    return Err(format!("operand {k} of the wrong class in {l:?}"));
                }
                if o.con == Con::Fixed && o.preg() != r {
                    return Err(format!("operand {k} must be in {:?}, is in {r:?}", o.preg()));
                }
                if o.con != Con::Fixed && !avail.has(r) {
                    return Err(format!("operand {k} uses the reserved register {r:?}"));
                }
            } else if k < nd || !o.has(Opnd::MEM_OK) {
                return Err(format!("operand {k} must be in a register, is in {l:?}"));
            } else {
                memory += 1;
            }
            if k >= nd && !self.holds(s, *l, o.v) {
                return Err(format!("operand {k} should hold {} but {l:?} holds {:?}", o.v, self.read(s, *l)));
            }
        }
        if memory > 1 {
            return Err("two memory operands".into());
        }
        let tied = nd > 0 && ops[0].con == Con::Tied;
        for (k, o) in ops[..nd].iter().enumerate() {
            if (0..k).any(|j| locs[j] == locs[k]) {
                return Err(format!("results share {:?}", locs[k]));
            }
            for (u, l) in ops[nd..].iter().zip(&locs[nd..]) {
                if *l == locs[k] && (u.has(Opnd::LATE) || o.has(Opnd::EARLY)) {
                    return Err(format!("result and operand {} share {l:?}", u.v));
                }
            }
            if tied && ins.nuses > 1 && f.class(o.v) == Class::Vec && matches!(tie(ins, ops, locs), Tie::Exchange(_)) {
                return Err("vector tie needs an exchange".into());
            }
        }
        for (u, l) in ops[nd..].iter().zip(&locs[nd..]) {
            if u.has(Opnd::LATE)
                && let Loc::Reg(r) = *l
                && clobbers.has(r)
            {
                return Err(format!("operand {} is clobbered while in use", u.v));
            }
        }
        if clobbers.inter(CALLEE_SAVED).0 != 0 {
            return Err(format!("instruction {i} clobbers callee-saved registers"));
        }
        Ok(())
    }
}
