use crate::flow::Flow;
use crate::frame::writes;
use crate::layout::{FrameState, Layout, Terminal};
use crate::mir::*;
use crate::resolve::{Allocation, Loc, Step};
use dream_base::BitSet;

fn registers(a: &Allocation, ops: std::ops::Range<usize>) -> RegSet {
    let mut all = RegSet::default();
    a.loc[ops].iter().for_each(|l| if let Loc::Reg(r) = l { all.add(*r) });
    all
}

fn moved(steps: &[Step]) -> RegSet {
    let mut all = RegSet::default();
    for l in steps.iter().flat_map(|s| [Some(s.dst), s.swap.then_some(s.src)]).flatten() {
        if let Loc::Reg(r) = l {
            all.add(r);
        }
    }
    all
}

fn compares_registers<M: Machine>(a: &Allocation, i: &MInst<M>) -> bool {
    M::only_compares(i) && i.ndefs == 0 && !i.has(MInst::<M>::HAS_MEM) && a.loc[i.range()].iter().all(|l| matches!(l, Loc::Reg(_) | Loc::Remat(_)))
}

fn asks_the_same<M: Machine>(a: &Allocation, i: &MInst<M>, j: &MInst<M>) -> bool {
    let shape = |i: &MInst<M>| (i.op, i.size, i.sub, i.flags, i.imm, i.disp, i.vop);
    shape(i) == shape(j) && a.loc[i.range()] == a.loc[j.range()]
}

pub fn repeated<M: Machine>(f: &MFunc<M>, fl: &Flow, a: &Allocation, lay: &Layout) -> BitSet {
    let mut again = BitSet::new(f.insts.len());
    let mut builds = BitSet::new(f.blocks.len());
    for n in lay.nodes.iter().filter(|n| n.frame == FrameState::Starts) {
        n.block.iter().for_each(|b| _ = builds.insert(b.0 as usize));
    }
    for n in lay.nodes.iter().filter(|n| n.block.is_none() && matches!(n.frame, FrameState::Starts | FrameState::Ends)) {
        if let Terminal::Jump(t) = n.term {
            builds.insert(t as usize);
        }
    }
    let mut ends: Vec<Option<u32>> = vec![None; f.blocks.len()];
    let mut at = 0;
    for (b, d) in f.blocks.iter_enumerated() {
        let mut held = match *fl.preds(b) {
            [(p, edge)] if p < b && a.edge(edge).is_empty() && !builds.contains(b.0 as usize) => ends[p.0 as usize],
            _ => None,
        };
        for i in d.insts.clone() {
            let ins = &f.insts[i as usize];
            let mut lost = RegSet::default();
            while at < a.before.len() && a.before[at].0 <= i {
                let (_, from, to) = a.before[at];
                lost = lost.union(moved(&a.steps[from as usize..to as usize]));
                at += 1;
            }
            let keeps = |lost: RegSet, j: &u32| registers(a, f.insts[*j as usize].range()).inter(lost).0 == 0;
            held = held.filter(|j| keeps(lost, j));
            let compares = compares_registers(a, ins);
            if compares && held.is_some_and(|j| asks_the_same(a, ins, &f.insts[j as usize])) {
                again.insert(i as usize);
                continue;
            }
            let written = writes(f, a, ins);
            held = if compares { Some(i) } else { held.filter(|j| !M::spoils_flags(ins) && keeps(written, j)) };
        }
        let last = &f.insts[d.insts.end as usize - 1];
        ends[b.0 as usize] = held.filter(|_| last.op == M::Op::JCC && last.reads_flags());
    }
    again
}
