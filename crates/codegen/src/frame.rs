use crate::mir::*;
use crate::resolve::{Allocation, Loc, Step, Tie, tie};

const TAIL_LIMIT: usize = 8;

pub struct Frame {
    pub spills: Vec<u32>,
    pub slots: Vec<Option<u32>>,
    pub size: u32,
    pub saved: Vec<Reg>,
    pub saved_vectors: Vec<(Reg, u32)>,
    pub calls: bool,
}

pub struct Needs {
    pub blocks: Vec<bool>,
    pub edges: Vec<bool>,
}

pub fn is_short_tail<M: Machine>(f: &MFunc<M>, b: MBlock) -> bool {
    let d = &f.blocks[b];
    d.succs.is_empty() && d.insts.len() <= TAIL_LIMIT
}

pub fn quiet_blocks<M: Machine>(f: &MFunc<M>) -> Option<Vec<bool>> {
    let mut quiet = vec![true; f.blocks.len()];
    let mut work = vec![];
    for (b, d) in f.blocks.iter_enumerated() {
        if f.insts[d.insts.start as usize..d.insts.end as usize].iter().any(|i| i.op.enters_callee() || i.msym == MSym::Slot) {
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

fn writes<M: Machine>(f: &MFunc<M>, a: &Allocation, ins: &MInst<M>) -> RegSet {
    let mut w = RegSet::default();
    if ins.op == M::Op::ARGS {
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
    if ins.op.is_tail_call() {
        if ins.disp > 0 {
            add(Loc::Reg(M::COPY_TEMP));
        }
        w = w.union(f.calls[ins.imm as usize].clobbers.minus(M::HALF_SAVED));
    }
    w.union(f.clobbers(ins).minus(M::HALF_SAVED))
}

fn framed<M: Machine>(f: &MFunc<M>, l: Loc) -> bool {
    match l {
        Loc::Spill(_) => true,
        Loc::Remat(k) => matches!(f.remats[k as usize], Remat::Slot(..)),
        _ => false,
    }
}

fn step_demands<M: Machine>(f: &MFunc<M>, steps: &[Step], written: &mut RegSet) -> bool {
    let mut need = false;
    let mut w = RegSet::default();
    for s in steps {
        need |= framed(f, s.dst) || framed(f, s.src);
        for l in [Some(s.dst), s.swap.then_some(s.src)].into_iter().flatten() {
            if let Loc::Reg(r) = l {
                w.add(r);
            }
        }
        if s.swap && s.class == Class::Mask {
            w = w.union(M::MASK_TEMP);
        }
    }
    *written = written.union(w);
    need || w.inter(f.saved()).0 != 0
}

pub fn demands<M: Machine>(f: &MFunc<M>, a: &Allocation) -> (RegSet, RegSet, Needs) {
    let mut written = f.also_saved.inter(M::SET_ON_ENTRY);
    let mut halves_lost = RegSet::default();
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
            let lost = if ins.op.is_tail_call() { f.calls[ins.imm as usize].clobbers } else { f.clobbers(ins) };
            halves_lost = halves_lost.union(lost.inter(M::HALF_SAVED));
            need |= ins.op.enters_callee() || matches!(ins.msym, MSym::Slot | MSym::Out) || w.inter(f.saved()).0 != 0 || a.loc[ins.range()].iter().any(|l| framed(f, *l));
        }
        blocks.push(need);
    }
    blocks[0] |= f.also_saved.inter(M::SET_ON_ENTRY).0 != 0;
    let edges = (0..f.succs.raw.len()).map(|k| step_demands(f, a.edge(k as u32), &mut written)).collect();
    (M::restored(written), halves_lost, Needs { blocks, edges })
}

impl Frame {
    pub fn plan<M: Machine>(f: &MFunc<M>, a: &Allocation, written: RegSet) -> Frame {
        let mut used = vec![false; f.slots.len()];
        let mut calls = false;
        for i in &f.insts {
            if i.msym == MSym::Slot {
                used[i.mtarget as usize] = true;
            }
            calls |= i.op.enters_callee();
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
        for size in [8u8, 16, 32, 64] {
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
        let also_saved = f.also_saved.inter(written);
        let mut saved: Vec<Reg> = M::SAVE_ORDER.iter().copied().filter(|r| written.inter(M::CALLEE_SAVED).has(*r)).collect();
        saved.extend(also_saved.inter(M::GPRS).iter());
        let mut saved_vectors = vec![];
        for r in also_saved.inter(M::VECS).iter() {
            align = 16;
            at = at.next_multiple_of(16);
            saved_vectors.push((r, at));
            at += 16;
        }
        let size = M::frame_size(at, align, saved.len() as u32);
        Frame { spills, slots, size, saved, saved_vectors, calls }
    }
}
