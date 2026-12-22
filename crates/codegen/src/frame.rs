use crate::x64::emit::{Tie, tie};
use crate::mir::*;
use crate::resolve::{Allocation, Loc, Step};
use dream_x64::abi::{CALLEE_SAVED, Reg, RegSet};

pub const SAVE_ORDER: [Reg; 6] = [Reg::RBX, Reg::RBP, Reg::R12, Reg::R13, Reg::R14, Reg::R15];
pub const COPY_TEMP: Reg = Reg::v(15);
const TAIL_LIMIT: usize = 8;

pub struct Frame {
    pub spills: Vec<u32>,
    pub slots: Vec<Option<u32>>,
    pub size: u32,
    pub saved: Vec<Reg>,
}

pub struct Needs {
    pub blocks: Vec<bool>,
    pub edges: Vec<bool>,
}

pub fn is_short_tail(f: &MFunc, b: MBlock) -> bool {
    let d = &f.blocks[b];
    d.succs.is_empty() && d.insts.len() <= TAIL_LIMIT
}

fn enters_callee(op: Op) -> bool {
    matches!(op, Op::Call | Op::CallInd | Op::SwitchStack)
}

pub fn quiet_blocks(f: &MFunc) -> Option<Vec<bool>> {
    let mut quiet = vec![true; f.blocks.len()];
    let mut work = vec![];
    for (b, d) in f.blocks.iter_enumerated() {
        if f.insts[d.insts.start as usize..d.insts.end as usize].iter().any(|i| enters_callee(i.op) || i.msym == MSym::Slot) {
            quiet[b.0 as usize] = false;
            work.push(b);
        }
    }
    if work.is_empty() {
        return None;
    }
    while let Some(b) = work.pop() {
        for s in &f.succs[f.blocks[b].succs] {
            if quiet[s.block.0 as usize] && !is_short_tail(f, s.block) {
                quiet[s.block.0 as usize] = false;
                work.push(s.block);
            }
        }
    }
    quiet[0].then_some(quiet)
}

fn writes(f: &MFunc, a: &Allocation, ins: &MInst) -> RegSet {
    let mut w = RegSet::default();
    if ins.op == Op::Args {
        return w;
    }
    let mut add = |l: Loc| {
        if let Loc::Reg(r) = l {
            w.add(r);
        }
    };
    let r = ins.range();
    a.loc[r.start..r.start + ins.ndefs as usize].iter().for_each(|l| add(*l));
    let ops = f.opnds(ins);
    if ops.first().is_some_and(|o| o.con == Con::Tied)
        && let Tie::Exchange(k) = tie(ins, ops, &a.loc[r.clone()])
    {
        add(a.loc[r.start + ins.ndefs as usize + k]);
    }
    if matches!(ins.op, Op::TailCall | Op::TailCallInd) {
        if ins.disp > 0 {
            add(Loc::Reg(COPY_TEMP));
        }
        w = w.union(f.calls[ins.imm as usize].clobbers);
    }
    w.union(f.clobbers(ins))
}

fn framed(f: &MFunc, l: Loc) -> bool {
    match l {
        Loc::Spill(_) => true,
        Loc::Remat(k) => matches!(f.remats[k as usize], Remat::Slot(..)),
        _ => false,
    }
}

fn step_demands(f: &MFunc, steps: &[Step], written: &mut RegSet) -> bool {
    let mut need = false;
    let mut w = RegSet::default();
    for s in steps {
        need |= framed(f, s.dst) || framed(f, s.src);
        for l in [Some(s.dst), s.swap.then_some(s.src)].into_iter().flatten() {
            if let Loc::Reg(r) = l {
                w.add(r);
            }
        }
    }
    *written = written.union(w);
    need || w.inter(CALLEE_SAVED).0 != 0
}

pub fn demands(f: &MFunc, a: &Allocation) -> (RegSet, Needs) {
    let mut written = RegSet::default();
    let mut blocks = Vec::with_capacity(f.blocks.len());
    let mut at = 0;
    for d in f.blocks.iter() {
        let mut need = false;
        while at < a.before.len() && a.before[at].0 < d.insts.end {
            let (_, from, to) = a.before[at];
            need |= step_demands(f, &a.steps[from as usize..to as usize], &mut written);
            at += 1;
        }
        for ins in &f.insts[d.insts.start as usize..d.insts.end as usize] {
            let w = writes(f, a, ins);
            written = written.union(w);
            need |= enters_callee(ins.op) || matches!(ins.msym, MSym::Slot | MSym::Out) || w.inter(CALLEE_SAVED).0 != 0 || a.loc[ins.range()].iter().any(|l| framed(f, *l));
        }
        blocks.push(need);
    }
    let edges = (0..f.succs.raw.len()).map(|k| step_demands(f, a.edge(k as u32), &mut written)).collect();
    (written, Needs { blocks, edges })
}

impl Frame {
    pub fn plan(f: &MFunc, a: &Allocation, written: RegSet) -> Frame {
        let mut used = vec![false; f.slots.len()];
        let mut calls = false;
        for i in &f.insts {
            if i.msym == MSym::Slot {
                used[i.mtarget as usize] = true;
            }
            calls |= enters_callee(i.op);
        }
        let mut remat = |l: Loc| {
            if let Loc::Remat(k) = l
                && let Remat::Slot(s, _) = f.remats[k as usize]
            {
                used[s as usize] = true;
            }
        };
        a.steps.iter().for_each(|s| remat(s.src));
        a.loc.iter().for_each(|l| remat(*l));
        let mut at = f.out_args;
        let mut align = if calls || f.out_args > 0 { 16 } else { 8 };
        let mut spills = vec![0; a.slots.len()];
        for size in [8u8, 16, 32] {
            for (k, &s) in a.slots.iter().enumerate() {
                if s == size {
                    let al = size.min(16) as u32;
                    align = align.max(al);
                    at = at.next_multiple_of(al);
                    spills[k] = at;
                    at += size as u32;
                }
            }
        }
        let mut slots = vec![None; f.slots.len()];
        for (k, &(size, log2)) in f.slots.iter().enumerate() {
            if used[k] {
                let al = (1u32 << log2).clamp(1, 16);
                align = align.max(al);
                at = at.next_multiple_of(al);
                slots[k] = Some(at);
                at += size + (1u32 << log2).max(16) - 16;
            }
        }
        let saved: Vec<Reg> = SAVE_ORDER.into_iter().filter(|r| written.inter(CALLEE_SAVED).has(*r)).collect();
        let mut size = at.next_multiple_of(8);
        if align == 16 && (size + 8 * saved.len() as u32) % 16 != 8 {
            size += 8;
        }
        Frame { spills, slots, size, saved }
    }
}
