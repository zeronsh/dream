use super::{A64, ALWAYS, Cond, MInst, Op, SETS, TESTS};
use crate::flow::Flow;
use crate::mir::*;

const FAILED: u8 = 2;
const FLAG_STANDS: u8 = 3;

pub fn flags_that_stand(f: &mut MFunc<A64>, fl: &Flow) {
    if !f.fallible || f.own_stack {
        return;
    }
    for b in (0..f.blocks.len()).map(|b| MBlock(b as u32)) {
        let insts = f.blocks[b].insts.clone();
        let Some(last) = insts.clone().last().map(|k| k as usize).filter(|k| f.insts[*k].op == Op::Ret && matches!(f.insts[*k].sub, 1 | FAILED)) else { continue };
        if carry_at(f, fl, b) == Some(f.insts[last].sub == FAILED) {
            f.insts[last].sub = FLAG_STANDS;
        }
    }
}

fn carry_at(f: &MFunc<A64>, fl: &Flow, b: MBlock) -> Option<bool> {
    let &[(p, edge)] = fl.preds(b) else { return None };
    let code = |b: MBlock| f.blocks[b].insts.clone().map(|k| &f.insts[k as usize]);
    if p == b || code(b).any(|i| i.writes_flags()) {
        return None;
    }
    let jump = code(p).last().filter(|i| i.op == Op::Jcc && i.nuses == 0 && i.sub != ALWAYS)?;
    let ways = f.blocks[p].succs.range();
    let taken = edge as usize == ways.start as usize;
    let holds = |c: Cond| jump.sub == if taken { c as u8 } else { c.negate() as u8 };
    let compared = || code(p).rfind(|i| i.writes_flags()).is_some_and(subtracts);
    if holds(Cond::Hs) || holds(Cond::Hi) || holds(Cond::Eq) && compared() {
        return Some(true);
    }
    holds(Cond::Lo).then_some(false)
}

fn subtracts(i: &MInst) -> bool {
    i.op == Op::Plain && i.has(SETS) && !i.has(TESTS) && matches!(i.vop.0 >> 24 & 0x7f, 0x6b | 0x71)
}
