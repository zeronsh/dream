use super::{A64, ALWAYS, Cond, MInst, Op, SETS, TESTS};
use crate::flow::Flow;
use crate::mir::*;

const WORKED: u8 = 1;
const FAILED: u8 = 2;
const AS_THE_CALL_LEFT_IT: u8 = 3;
const IS_CLEAR: u8 = 4;
const IS_SET: u8 = 5;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Carry {
    Unreached,
    Is(bool),
    Unknown,
}
impl Carry {
    fn or(self, other: Carry) -> Carry {
        match (self, other) {
            (Carry::Unreached, x) | (x, Carry::Unreached) => x,
            (x, y) if x == y => x,
            _ => Carry::Unknown,
        }
    }
}

pub fn flags_that_stand(f: &mut MFunc<A64>, fl: &Flow) {
    if !f.fallible || f.own_stack {
        return;
    }
    let mut ends = vec![(Carry::Unreached, None); f.blocks.len()];
    let mut starts = vec![Carry::Unreached; f.blocks.len()];
    loop {
        let mut changed = false;
        for b in (0..f.blocks.len()).map(|b| MBlock(b as u32)) {
            let entered = if b.0 == 0 { Carry::Unknown } else { Carry::Unreached };
            let start = fl.preds(b).iter().map(|&(p, edge)| over(f, p, edge, ends[p.0 as usize])).fold(entered, Carry::or);
            let end = insts(f, b).fold((start, None), |known, i| after(i).map_or(known, |carry| (carry, Some(subtracts(i)))));
            changed |= ends[b.0 as usize] != end;
            (starts[b.0 as usize], ends[b.0 as usize]) = (start, end);
        }
        if !changed {
            break;
        }
    }
    for b in 0..f.blocks.len() {
        let Some(last) = f.blocks[MBlock(b as u32)].insts.clone().last().map(|k| k as usize) else { continue };
        let i = &mut f.insts[last];
        if i.op == Op::Ret {
            i.sub = match (i.sub, ends[b].0) {
                (WORKED, Carry::Is(false)) => IS_CLEAR,
                (FAILED, Carry::Is(true)) => IS_SET,
                (as_before, _) => as_before,
            };
        }
    }
}

fn insts(f: &MFunc<A64>, b: MBlock) -> impl DoubleEndedIterator<Item = &MInst> {
    f.blocks[b].insts.clone().map(|k| &f.insts[k as usize])
}

fn over(f: &MFunc<A64>, p: MBlock, edge: u32, (carry, compared): (Carry, Option<bool>)) -> Carry {
    let Some(jump) = insts(f, p).next_back().filter(|i| i.op == Op::Jcc && i.nuses == 0 && i.sub != ALWAYS && carry != Carry::Unreached) else { return carry };
    let ways = f.blocks[p].succs.range();
    if ways.len() != 2 {
        return carry;
    }
    after_jump(jump, edge as usize == ways.start as usize, compared == Some(true)).map_or(carry, Carry::Is)
}

fn after_jump(jump: &MInst, taken: bool, subtracted: bool) -> Option<bool> {
    let holds = |c: Cond| jump.sub == if taken { c as u8 } else { c.negate() as u8 };
    if holds(Cond::Hs) || holds(Cond::Hi) || holds(Cond::Eq) && subtracted {
        Some(true)
    } else if holds(Cond::Lo) {
        Some(false)
    } else {
        None
    }
}

fn after(i: &MInst) -> Option<Carry> {
    let tests = i.op == Op::Plain && i.has(SETS) && !i.has(TESTS) && matches!(i.vop.0 >> 24 & 0x7f, 0x6a | 0x72);
    i.writes_flags().then_some(if tests { Carry::Is(false) } else { Carry::Unknown })
}

fn subtracts(i: &MInst) -> bool {
    i.op == Op::Plain && i.has(SETS) && !i.has(TESTS) && matches!(i.vop.0 >> 24 & 0x7f, 0x6b | 0x71)
}

pub fn carry_of_return(i: &MInst) -> Option<bool> {
    (i.op == Op::Ret && matches!(i.sub, IS_CLEAR | IS_SET)).then_some(i.sub == IS_SET)
}
pub fn carry_of(i: &MInst) -> Option<bool> {
    after(i).and_then(|c| if let Carry::Is(is_set) = c { Some(is_set) } else { None })
}
pub fn carry_after(f: &MFunc<A64>, b: MBlock, made: u32, taken: bool) -> Option<bool> {
    let jump = insts(f, b).next_back().filter(|i| i.op == Op::Jcc && i.nuses == 0 && i.sub != ALWAYS)?;
    after_jump(jump, taken, f.insts.get(made as usize).is_some_and(subtracts))
}
pub fn returns_flag_that_stands(i: &MInst) -> bool {
    i.op == Op::Ret && matches!(i.sub, AS_THE_CALL_LEFT_IT | IS_CLEAR | IS_SET)
}
