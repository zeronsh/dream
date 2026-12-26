use crate::mir::*;
use crate::resolve::{Allocation, Loc, Step, Tie, tie};

const TAIL_LIMIT: usize = 8;
const WORTH_WAITING: f32 = 0.1;
pub const RARELY: f32 = 0.5;
const MOSTLY_FROM_ELSEWHERE: f32 = 4.0;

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

pub fn may_come_and_go<M: Machine>(f: &MFunc<M>, small: bool) -> bool {
    M::FRAMES_COME_AND_GO && !small && f.conv == dream_ir::Conv::Dream && !f.own_stack && f.also_saved.0 == 0 && f.insts.iter().all(|i| i.msym != MSym::Slot)
}

pub fn quiet_blocks<M: Machine>(f: &MFunc<M>, small: bool) -> Option<Vec<bool>> {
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
    let rare = work.iter().map(|b| f.blocks[*b].freq).sum::<f32>() < RARELY && may_come_and_go(f, small);
    while let Some(b) = work.pop() {
        for s in &f.succs[f.blocks[b].succs] {
            if quiet[s.block.0 as usize] && !is_short_tail(f, s.block) && !(rare && f.blocks[s.block].freq > MOSTLY_FROM_ELSEWHERE * f.blocks[b].freq * s.prob) {
                quiet[s.block.0 as usize] = false;
                work.push(s.block);
            }
        }
    }
    let returns = |(b, d): (MBlock, &MBlockData)| if quiet[b.0 as usize] && f.succs[d.succs].is_empty() { d.freq } else { 0.0 };
    (quiet[0] && f.blocks.iter_enumerated().map(returns).sum::<f32>() >= WORTH_WAITING).then_some(quiet)
}

pub fn writes<M: Machine>(f: &MFunc<M>, a: &Allocation, ins: &MInst<M>) -> RegSet {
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
    let hidden = M::withheld(f.way).minus(M::withheld(0));
    if !hidden.is_empty() && f.vregs.iter().any(|v| v.class == Class::Vec) {
        written = written.union(hidden);
        blocks.iter_mut().for_each(|b| *b |= !hidden.inter(f.saved()).is_empty());
    }
    (M::restored(written), halves_lost, Needs { blocks, edges })
}

#[derive(Clone, Copy, Default, PartialEq)]
pub struct Places {
    kept: RegSet,
    spills: u128,
}
impl Places {
    pub fn with(self, o: Places) -> Places {
        Places { kept: self.kept.union(o.kept), spills: self.spills | o.spills }
    }
    pub fn meets(self, o: Places) -> bool {
        self.kept.inter(o.kept).0 != 0 || self.spills & o.spills != 0
    }
    fn add(&mut self, kept: RegSet, l: Loc) {
        match l {
            Loc::Reg(r) if kept.has(r) => self.kept.add(r),
            Loc::Spill(k) => self.spills |= 1 << k,
            _ => {}
        }
    }
}

#[derive(Clone, Copy, Default)]
pub struct Passage {
    read: Places,
    pub written: Places,
}
impl Passage {
    fn reads(&mut self, kept: RegSet, l: Loc) {
        let mut read = Places::default();
        read.add(kept, l);
        read.kept = read.kept.minus(self.written.kept);
        self.read = self.read.with(read);
    }
    fn step(&mut self, kept: RegSet, s: &Step) {
        self.reads(kept, s.src);
        self.written.add(kept, s.dst);
        if s.swap {
            self.reads(kept, s.dst);
            self.written.add(kept, s.src);
        }
    }
    fn steps(&mut self, kept: RegSet, steps: &[Step]) {
        steps.iter().for_each(|s| self.step(kept, s));
    }
    pub fn needed_before(&self, after: Places) -> Places {
        self.read.with(Places { kept: after.kept.minus(self.written.kept), ..after })
    }
}

const MOST_SPILLS: usize = 128;

pub fn passages<M: Machine>(f: &MFunc<M>, a: &Allocation) -> Option<(Vec<Passage>, Vec<Passage>)> {
    if a.slots.len() > MOST_SPILLS {
        return None;
    }
    let kept = f.saved();
    let mut at = 0;
    let blocks = f.blocks.iter().map(|d| {
        let mut p = Passage::default();
        for i in d.insts.clone() {
            while at < a.before.len() && a.before[at].0 <= i {
                let (_, from, to) = a.before[at];
                p.steps(kept, &a.steps[from as usize..to as usize]);
                at += 1;
            }
            let ins = &f.insts[i as usize];
            let (defs, uses) = a.loc[ins.range()].split_at(ins.ndefs as usize);
            uses.iter().for_each(|l| p.reads(kept, *l));
            defs.iter().for_each(|l| p.written.add(RegSet::default(), *l));
            p.written.kept = p.written.kept.union(writes(f, a, ins).inter(kept));
        }
        p
    });
    let blocks = blocks.collect();
    let edges = (0..f.succs.raw.len()).map(|k| {
        let mut p = Passage::default();
        p.steps(kept, a.edge(k as u32));
        p
    });
    Some((blocks, edges.collect()))
}

struct Place {
    size: u32,
    align: u32,
    uses: u32,
    at: u32,
}
impl Place {
    fn new(size: u32, align: u32) -> Place {
        Place { size: size.next_multiple_of(8), align: align.max(8), uses: 0, at: 0 }
    }
    fn arrange<'a>(places: impl Iterator<Item = &'a mut Place>, mut at: u32, align: &mut u32) -> u32 {
        let mut places: Vec<&mut Place> = places.collect();
        places.sort_by_key(|p| std::cmp::Reverse(((p.uses as u64) << 32) / p.size.max(1) as u64));
        let mut hole = None;
        at = at.next_multiple_of(8);
        for p in places {
            *align = p.align.max(*align);
            if p.size == 8 && p.align == 8 && let Some(h) = hole.take() {
                p.at = h;
                continue;
            }
            p.at = at.next_multiple_of(p.align);
            if p.at > at {
                hole = Some(at);
            }
            at = p.at + p.size;
        }
        at
    }
}

impl Frame {
    pub fn plan<M: Machine>(f: &MFunc<M>, a: &Allocation, written: RegSet) -> Frame {
        let mut calls = false;
        let mut spills: Vec<Place> = a.slots.iter().map(|&n| Place::new(n as u32, n.min(16) as u32)).collect();
        let mut slots: Vec<Place> = f.slots.iter().map(|&(size, log2)| Place::new(size + (1u32 << log2).max(16) - 16, (1u32 << log2).min(16))).collect();
        for i in &f.insts {
            if i.msym == MSym::Slot {
                slots[i.mtarget as usize].uses += 1;
            }
            calls |= i.op.enters_callee();
        }
        let mut read = |l: Loc| match l {
            Loc::Spill(k) => spills[k as usize].uses += 1,
            Loc::Remat(k) if let Remat::Slot(s, _) = f.remats[k as usize] => slots[s as usize].uses += 1,
            _ => {}
        };
        a.steps.iter().for_each(|s| [s.src, s.dst].into_iter().for_each(&mut read));
        a.loc.iter().for_each(|l| read(*l));
        let mut align = if calls || f.out_args > 0 { 16 } else { 8 };
        let mut at = Place::arrange(spills.iter_mut().chain(slots.iter_mut().filter(|s| s.uses > 0)), f.out_args, &mut align);
        let spills = spills.iter().map(|s| s.at).collect();
        let slots = slots.iter().map(|s| (s.uses > 0).then_some(s.at)).collect();
        let also_saved = f.also_saved.inter(written);
        let mut saved: Vec<Reg> = M::SAVE_ORDER.iter().copied().filter(|r| written.inter(f.kept()).has(*r)).collect();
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
