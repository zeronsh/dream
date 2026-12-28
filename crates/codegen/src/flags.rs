use crate::flow::Flow;
use crate::frame::writes;
use crate::layout::{FrameState, Layout, Terminal, each_next};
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
    #[cfg(test)]
    crate::tests::leave_one_out(f, &mut again);
    again
}

pub const NOBODY: u32 = u32::MAX;
const AS_BEFORE: u32 = u32::MAX - 1;
const NOT_LAID: u32 = u32::MAX - 2;

#[derive(Clone, Copy, PartialEq, Debug)]
enum Want {
    Nothing,
    Answer(u32),
    Carry(bool),
}

pub struct Flags {
    now: u32,
    node: usize,
    wanted: Vec<Want>,
    left: Vec<u32>,
}

fn first_name<M: Machine>(f: &MFunc<M>, fl: &Flow, inst: u32, mut v: VReg) -> VReg {
    let mut at = f.blocks.iter_enumerated().find(|b| b.1.insts.contains(&inst)).map(|b| b.0);
    while let Some(b) = at {
        let [(from, edge)] = *fl.preds(b) else { break };
        if let Some(k) = f.regs[f.blocks[b].params].iter().position(|p| *p == v) {
            v = f.regs[f.succs.raw[edge as usize].args][k];
        }
        at = Some(from).filter(|p| *p < b);
    }
    v
}

fn is_same_question<M: Machine>(f: &MFunc<M>, fl: &Flow, i: u32, j: u32) -> bool {
    let shape = |i: &MInst<M>| (i.op, i.size, i.sub, i.flags, i.imm, i.disp, i.vop);
    let names = |a: VReg, b: VReg| a == b || f.vregs[a].is_remat() && f.vregs[b].is_remat() && f.vregs[a].remat == f.vregs[b].remat;
    let is_same = |a: VReg, b: VReg| names(a, b) || names(first_name(f, fl, i, a), first_name(f, fl, j, b));
    let (i, j) = (&f.insts[i as usize], &f.insts[j as usize]);
    M::only_compares(i) && shape(i) == shape(j) && i.n() == j.n() && f.opnds(i).iter().zip(f.opnds(j)).all(|(a, b)| is_same(a.v, b.v))
}

fn must_give<M: Machine>(f: &MFunc<M>, fl: &Flow, made: u32, want: Want) {
    let gives = made < NOT_LAID
        && match want {
            Want::Nothing => true,
            Want::Answer(inst) => is_same_question(f, fl, made, inst),
            Want::Carry(is_set) => M::carry_of(&f.insts[made as usize]) == Some(is_set),
        };
    assert!(gives, "the flags should be {want:?}, but they are of {made}");
}

fn must_agree<M: Machine>(f: &MFunc<M>, fl: &Flow, one: Want, other: Want) {
    let agree = one == other || matches!((one, other), (Want::Answer(i), Want::Answer(j)) if is_same_question(f, fl, i, j));
    assert!(agree, "the flags should be {one:?} and {other:?} at once");
}

impl Flags {
    pub fn new(nodes: usize) -> Flags {
        Flags { now: NOBODY, node: 0, wanted: vec![Want::Nothing; nodes], left: vec![NOT_LAID; nodes] }
    }
    pub fn enter(&mut self, node: u32) {
        (self.now, self.node) = (AS_BEFORE, node as usize);
    }
    pub fn leave(&mut self, node: u32) {
        self.left[node as usize] = self.now;
    }
    pub fn are_of(&mut self, inst: u32) {
        self.now = inst;
    }
    pub fn are_not_of(&self, inst: u32) {
        assert!(self.now != inst, "the way out changes the flags that are returned");
    }
    pub fn are_read<M: Machine>(&mut self, f: &MFunc<M>, fl: &Flow, first: u32, inst: u32) {
        if let Some(is_set) = M::returns_carry(&f.insts[inst as usize]) {
            return self.want(f, fl, Want::Carry(is_set));
        }
        let made = (first..inst).rev().find(|k| M::spoils_flags(&f.insts[*k as usize]));
        assert!(made == Some(self.now), "instruction {inst} reads the flags of {made:?}, but they are of {}", self.now);
    }
    pub fn are_as_if_by<M: Machine>(&mut self, f: &MFunc<M>, fl: &Flow, inst: u32) {
        self.want(f, fl, Want::Answer(inst));
        self.now = inst;
    }
    fn want<M: Machine>(&mut self, f: &MFunc<M>, fl: &Flow, want: Want) {
        if self.now != AS_BEFORE {
            must_give(f, fl, self.now, want);
        } else if self.wanted[self.node] == Want::Nothing {
            self.wanted[self.node] = want;
        } else {
            must_agree(f, fl, self.wanted[self.node], want);
        }
    }
    pub fn agree<M: Machine>(&mut self, f: &MFunc<M>, fl: &Flow, lay: &Layout) {
        let mut again = self.wanted.iter().any(|w| *w != Want::Nothing);
        while std::mem::take(&mut again) {
            for (n, node) in lay.nodes.iter().enumerate() {
                let left = self.left[n];
                if left == NOT_LAID {
                    continue;
                }
                let mut leads = |t: u32, taken: Option<bool>| {
                    let wanted = self.wanted[t as usize];
                    if wanted == Want::Nothing || matches!((wanted, taken), (Want::Carry(c), Some(taken)) if M::carry_after(f, node.block.unwrap(), left, taken) == Some(c)) {
                        return;
                    }
                    if left != AS_BEFORE {
                        must_give(f, fl, left, wanted);
                    } else if self.wanted[n] == Want::Nothing {
                        self.wanted[n] = wanted;
                        again = true;
                    } else {
                        must_agree(f, fl, self.wanted[n], wanted);
                    }
                };
                if let Terminal::Branch(t, e) = node.term {
                    leads(t, Some(true));
                    leads(e, Some(false));
                } else {
                    each_next(node, f, &lay.target, |t| leads(t, None));
                }
            }
        }
        let first = self.wanted[lay.order[0] as usize];
        assert!(first == Want::Nothing, "the flags should be {first:?} where the function starts");
    }
}
