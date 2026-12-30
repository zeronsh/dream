use super::{Op, X64};
use crate::flow::Flow;
use crate::mir::{MFunc, MInst};
use dream_base::BitSet;

const SELDOM: f32 = 0.02;
const WORTH: f32 = 1.2;
const SEVERAL: usize = 3;

fn after(f: &MFunc<X64>, i: &MInst<X64>, are_used: bool) -> bool {
    match i.op {
        Op::Call | Op::CallInd => !f.calls[i.imm as usize].clears_upper_halves,
        Op::Machine | Op::MachineOnStack | Op::RepMovs | Op::RepStos | Op::SwitchStack => true,
        _ => are_used || i.size > 16 || f.opnds(i).iter().any(|o| f.vregs[o.v].bytes > 16),
    }
}

fn clean(f: &MFunc<X64>, fl: &Flow, are_used_before: bool) -> Vec<(i32, f32)> {
    let mut used = BitSet::new(f.blocks.len());
    let mut ends = BitSet::new(f.blocks.len());
    if are_used_before {
        used.insert(0);
    }
    let mut changed = true;
    while changed {
        changed = false;
        for (b, d) in f.blocks.iter_enumerated() {
            let n = b.0 as usize;
            if fl.preds(b).iter().any(|p| ends.contains(p.0.0 as usize)) {
                used.insert(n);
            }
            let left = f.insts[d.insts.start as usize..d.insts.end as usize].iter().fold(used.contains(n), |are_used, i| after(f, i, are_used));
            changed |= left && ends.insert(n);
        }
    }
    let mut clean = vec![];
    for (b, d) in f.blocks.iter_enumerated() {
        let mut are_used = used.contains(b.0 as usize);
        for i in &f.insts[d.insts.start as usize..d.insts.end as usize] {
            if !are_used && matches!(i.op, Op::Call | Op::CallInd) && f.calls[i.imm as usize].clears_upper_halves {
                clean.push((i.imm, d.freq));
            }
            are_used = after(f, i, are_used);
        }
    }
    clean
}

pub fn clear_once(f: &mut MFunc<X64>, fl: &Flow) {
    let is_own = f.conv.is_own();
    if f.calls.iter().filter(|c| c.clears_upper_halves).count() < 1 + is_own as usize {
        return;
    }
    let mut found = clean(f, fl, is_own);
    if is_own && !f.own_stack && f.arrivals.iter().all(|(v, _)| f.vregs[*v].bytes <= 16) {
        let first = clean(f, fl, false);
        let entry = f.blocks.raw[0].freq;
        let more: Vec<f32> = first.iter().filter(|c| !found.iter().any(|o| o.0 == c.0)).map(|c| c.1 / entry).filter(|often| *often > SELDOM).collect();
        if more.len() >= SEVERAL || more.iter().sum::<f32>() > WORTH {
            f.clears_first = true;
            found = first;
        }
    }
    found.into_iter().for_each(|(c, _)| f.calls[c as usize].clears_upper_halves = false);
}
