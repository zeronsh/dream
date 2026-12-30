use crate::color::Coloring;
use crate::live::Live;
use crate::machine::{Bits, Word};
use crate::mir::*;
use crate::spill::{MEM, Plan, StoreAt};
use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap};

#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord, Hash)]
pub enum Loc {
    None,
    Reg(Reg),
    Spill(u32),
    In(u32),
    Remat(u32),
}
impl Loc {
    pub fn is_reg(self) -> bool {
        matches!(self, Loc::Reg(_))
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Step {
    pub swap: bool,
    pub dst: Loc,
    pub src: Loc,
    pub class: Class,
    pub bytes: u8,
}

const MOSTLY: f32 = 0.6;
pub const FOLDED: f32 = 0.5;

struct EdgeMoves {
    succ: usize,
    steps: Vec<Step>,
    wanted: Vec<Step>,
}
impl EdgeMoves {
    fn needs(&self, moved: &[Step]) -> Bits {
        let place = |s: &Step| if moved.iter().any(|m| m.dst == s.dst) { s.dst } else { s.src };
        let places = self.wanted.iter().map(place).chain(self.steps.iter().map(|s| s.src));
        places.fold(0, |m, l| if let Loc::Reg(r) = l { m | 1 << r.0 } else { m })
    }
}

#[derive(Default)]
pub struct Allocation {
    pub loc: Vec<Loc>,
    pub steps: Vec<Step>,
    pub before: Vec<(u32, u32, u32)>,
    pub edges: Vec<(u32, u32)>,
    pub slots: Vec<u8>,
}
impl Allocation {
    pub fn edge(&self, succ: u32) -> &[Step] {
        let (a, b) = self.edges[succ as usize];
        &self.steps[a as usize..b as usize]
    }
    fn rounds<'a, M: Machine>(&'a self, f: &'a MFunc<M>) -> impl Iterator<Item = (&'a MBlockData, f32, &'a [Step])> {
        let mut at = 0;
        let inside = f.blocks.iter().flat_map(move |d| {
            let from = at;
            at += self.before[from..].partition_point(|b| b.0 < d.insts.end);
            self.before[from..at].iter().map(move |b| (d, d.freq, &self.steps[b.1 as usize..b.2 as usize]))
        });
        let between = f.blocks.iter().flat_map(move |d| f.succs[d.succs].iter().zip(d.succs.range()).map(move |(s, k)| (if f.blocks[s.block].depth < d.depth { &f.blocks[s.block] } else { d }, d.freq * s.prob, self.edge(k as u32))));
        inside.chain(between)
    }
    pub fn keeps_vectors<M: Machine>(&self, f: &MFunc<M>) -> bool {
        self.rounds(f).all(|(d, _, steps)| d.depth == 0 || steps.iter().all(|s| s.class != Class::Mask || s.dst.is_reg() && s.src.is_reg()))
    }
    pub fn moves_by_block<M: Machine>(&self, f: &MFunc<M>) -> Vec<f32> {
        let mut moved: Vec<f32> = f.blocks.iter().map(|d| {
            let places = d.insts.clone().flat_map(|i| f.insts[i as usize].range()).filter(|k| matches!(self.loc[*k], Loc::Spill(_)));
            d.freq * FOLDED * places.count() as f32
        }).collect();
        let mut at = 0;
        for (d, moved) in f.blocks.iter().zip(&mut moved) {
            while let Some(b) = self.before.get(at).filter(|b| b.0 < d.insts.end) {
                *moved += d.freq * (b.2 - b.1) as f32;
                at += 1;
            }
            *moved += f.succs[d.succs].iter().zip(d.succs.range()).map(|(s, k)| d.freq * s.prob * self.edge(k as u32).len() as f32).sum::<f32>();
        }
        moved
    }
    pub fn work<M: Machine>(&self, f: &MFunc<M>) -> f32 {
        let own = |d: &MBlockData| f.insts[d.insts.start as usize..d.insts.end as usize].iter().map(M::work_of).sum::<u32>();
        let moved = |s: &Step| if s.class == Class::Mask && !(s.dst.is_reg() && s.src.is_reg()) { 1 + s.bytes as u32 / 16 } else { 1 };
        let blocks: f32 = f.blocks.iter().map(|d| d.freq * own(d) as f32).sum();
        blocks + self.rounds(f).map(|(_, freq, steps)| freq * steps.iter().map(moved).sum::<u32>() as f32).sum::<f32>()
    }
}

fn without_returns(all: &[Step], read: Bits) -> Vec<bool> {
    let mut kept = vec![true; all.len()];
    let plain = |s: &Step| !s.swap && s.dst.is_reg() && s.src.is_reg();
    for k in 0..all.len() {
        let s = all[k];
        let same = |x: &Step| plain(x) && x.class == s.class && x.bytes >= s.bytes && ((x.dst, x.src) == (s.src, s.dst) || (x.dst, x.src) == (s.dst, s.src));
        let changes = |x: &Step| [s.dst, s.src].contains(&x.dst) || x.swap && [s.dst, s.src].contains(&x.src);
        if plain(&s) && let Some(j) = (0..k).rev().find(|j| kept[*j] && changes(&all[*j])) {
            kept[k] = !same(&all[j]);
        }
    }
    for k in (0..all.len()).rev() {
        let Loc::Reg(r) = all[k].dst else { continue };
        let later = || (k + 1..all.len()).filter(|j| kept[*j]).map(|j| &all[j]);
        let is_read = later().find_map(|x| if x.src == all[k].dst || x.swap && x.dst == all[k].dst { Some(true) } else if x.dst == all[k].dst { Some(false) } else { None });
        kept[k] &= !plain(&all[k]) || is_read.unwrap_or(read >> r.0 & 1 != 0);
    }
    kept
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Tie {
    Same(usize),
    Move(usize),
    Exchange(usize),
}
pub fn tie<M: Machine>(ins: &MInst<M>, ops: &[Opnd], locs: &[Loc]) -> Tie {
    let nd = ins.ndefs as usize;
    let d = locs[0];
    let mut first = None;
    for k in 0..ins.nuses as usize {
        if ops[0].arg >> k & 1 != 0 && locs[nd + k].is_reg() {
            if locs[nd + k] == d {
                return Tie::Same(k);
            }
            first = first.or(Some(k));
        }
    }
    let k = first.expect("a tied operand must have a source in a register");
    if locs[nd..].contains(&d) { Tie::Exchange(k) } else { Tie::Move(k) }
}

struct Resolver<'a, M: Machine> {
    f: &'a MFunc<M>,
    p: &'a mut Plan,
    c: &'a Coloring<M>,
    out: Allocation,
    slot: Vec<u32>,
    incoming: Vec<u32>,
    temp: Option<u32>,
}

pub fn resolve<M: Machine>(f: &MFunc<M>, live: &Live, p: &mut Plan, c: &Coloring<M>) -> Allocation {
    let mut r = Resolver { f, p, c, out: Allocation::default(), slot: vec![u32::MAX; f.vregs.len()], incoming: vec![u32::MAX; f.vregs.len()], temp: None };
    for &(v, o) in &f.in_homes {
        r.incoming[v.0 as usize] = o;
    }
    r.assign_slots(live);
    r.operands();
    r.block_moves();
    r.edge_moves();
    if M::LOOKS_BACK {
        r.leave_what_is_there();
    }
    r.out
}

#[derive(Clone, Copy, PartialEq)]
enum Content {
    Constant(u32, u8),
    Other(u32),
}

pub fn slot_bytes(b: u8) -> u8 {
    b.max(8).next_power_of_two()
}

impl<M: Machine> Resolver<'_, M> {
    fn assign_slots(&mut self, live: &Live) {
        let nv = self.f.vregs.len();
        let mut hull = vec![(u32::MAX, 0u32); nv];
        for (b, d) in self.f.blocks.iter_enumerated() {
            for l in live.at(b) {
                let h = &mut hull[l.v.0 as usize];
                h.0 = h.0.min(d.insts.start);
                h.1 = h.1.max(d.insts.end);
            }
        }
        let mut homes = std::mem::take(&mut self.p.homes);
        let housed = |v: VReg| self.p.spilled[v.0 as usize] && self.incoming[v.0 as usize] == u32::MAX && !self.f.vregs[v].is_remat();
        homes.share(self.f, live, &self.p.born_in_memory, housed);
        let mut list: Vec<(u32, u32, VReg)> = vec![];
        let spilled: Vec<VReg> = (0..nv as u32).map(VReg).filter(|v| housed(*v)).collect();
        let mut place = vec![u32::MAX; nv];
        for &v in &spilled {
            let i = v.0 as usize;
            let d = &self.f.blocks[live.def_block[i]].insts;
            let (start, end) = (hull[i].0.min(d.start), hull[i].1.max(d.end));
            let home = homes.of(v);
            let at = &mut place[home.0 as usize];
            match list.get_mut(*at as usize) {
                Some(l) => (l.0, l.1) = (l.0.min(start), l.1.max(end)),
                None => {
                    *at = list.len() as u32;
                    list.push((start, end, home));
                }
            }
        }
        list.sort();
        let mut busy: BinaryHeap<Reverse<(u32, u32)>> = BinaryHeap::new();
        let mut free: [BTreeSet<u32>; 8] = Default::default();
        for (start, end, v) in list {
            while let Some(&Reverse((until, k))) = busy.peek()
                && until <= start
            {
                busy.pop();
                free[self.out.slots[k as usize].ilog2() as usize].insert(k);
            }
            let size = slot_bytes(self.f.vregs[v].bytes);
            let k = free[size.ilog2() as usize].pop_first().unwrap_or_else(|| {
                self.out.slots.push(size);
                self.out.slots.len() as u32 - 1
            });
            busy.push(Reverse((end, k)));
            self.slot[v.0 as usize] = k;
        }
        for v in spilled {
            self.slot[v.0 as usize] = self.slot[homes.of(v).0 as usize];
        }
    }

    fn memory(&self, v: VReg) -> Loc {
        let d = &self.f.vregs[v];
        if d.is_remat() {
            Loc::Remat(d.remat)
        } else if self.incoming[v.0 as usize] != u32::MAX {
            Loc::In(self.incoming[v.0 as usize])
        } else {
            debug_assert!(self.slot[v.0 as usize] != u32::MAX, "{v} has no memory home");
            Loc::Spill(self.slot[v.0 as usize])
        }
    }

    fn operands(&mut self) {
        let f = self.f;
        self.out.loc = vec![Loc::None; f.ops.len()];
        for (i, ins) in f.insts.iter().enumerate() {
            for (k, j) in ins.range().enumerate() {
                let o = &f.ops[j];
                let frag = self.p.op_frag[j];
                self.out.loc[j] = if o.con == Con::Fixed {
                    Loc::Reg(o.preg())
                } else if frag == MEM {
                    self.memory(o.v)
                } else {
                    let late = k < ins.ndefs as usize;
                    Loc::Reg(self.c.at(frag, 2 * i as u32 + late as u32))
                };
            }
        }
    }

    fn leave_what_is_there(&mut self) {
        let f = self.f;
        let mut others = 0;
        let mut fresh = || {
            others += 1;
            Content::Other(others)
        };
        let mut at = 0;
        for d in f.blocks.iter() {
            let end = at + self.out.before[at..].partition_point(|b| b.0 < d.insts.end);
            if end - at < 2 {
                at = end;
                continue;
            }
            let mut held: [Content; Bits::BITS as usize] = std::array::from_fn(|_| fresh());
            for i in d.insts.clone() {
                while at < end && self.out.before[at].0 == i {
                    let (_, from, to) = self.out.before[at];
                    let mut kept = from;
                    for k in from..to {
                        let s = self.out.steps[k as usize];
                        let brought = match (s.src, s.dst) {
                            (Loc::Reg(r), Loc::Reg(d)) if s.swap => {
                                held.swap(r.0 as usize, d.0 as usize);
                                held[d.0 as usize]
                            }
                            (Loc::Reg(r), _) => held[r.0 as usize],
                            (Loc::Remat(c), _) => Content::Constant(c, s.bytes),
                            _ => fresh(),
                        };
                        if let (Loc::Reg(d), false) = (s.dst, s.swap) {
                            if held[d.0 as usize] == brought {
                                continue;
                            }
                            held[d.0 as usize] = brought;
                        }
                        self.out.steps[kept as usize] = s;
                        kept += 1;
                    }
                    self.out.before[at].2 = kept;
                    at += 1;
                }
                let ins = &f.insts[i as usize];
                let locs = &self.out.loc[ins.range()];
                let exchanged = (ins.ndefs > 0 && f.opnds(ins)[0].con == Con::Tied && locs[ins.ndefs as usize..].contains(&locs[0])).then_some(&locs[ins.ndefs as usize..]);
                let written = locs[..ins.ndefs as usize].iter().chain(exchanged.into_iter().flatten());
                let written = written.filter_map(|l| if let Loc::Reg(r) = l { Some(*r) } else { None });
                written.chain(f.clobbers(ins).iter()).for_each(|r| held[r.0 as usize] = fresh());
            }
            at = end;
        }
    }

    fn step(&self, v: VReg, dst: Loc, src: Loc) -> Step {
        let d = &self.f.vregs[v];
        Step { swap: false, dst, src, class: d.class, bytes: d.bytes }
    }

    fn block_moves(&mut self) {
        let f = self.f;
        let n = f.insts.len();
        let mut events: Vec<(u32, u8, Step)> = vec![];
        for &(v, at) in &self.p.stores {
            if let StoreAt::BlockStart(b) = at {
                let start = f.blocks[b].insts.start;
                let frag = self.p.entry[b.0 as usize].iter().find(|e| e.0 == v).unwrap().1;
                let src = Loc::Reg(self.c.at(frag, 2 * start));
                events.push((start, 0, self.step(v, self.memory(v), src)));
            }
        }
        let mut reloaded = vec![false; self.p.frags.len()];
        for &r in &self.p.reloads {
            reloaded[r as usize] = true;
        }
        let mut direct: Vec<Option<Reg>> = vec![None; self.p.frags.len()];
        let mut store_after_def = vec![false; f.vregs.len()];
        for &(v, at) in &self.p.stores {
            store_after_def[v.0 as usize] = matches!(at, StoreAt::AfterDef);
        }
        for (i, ins) in f.insts.iter().enumerate() {
            let i = i as u32;
            for (k, j) in ins.range().enumerate() {
                let o = &f.ops[j];
                let frag = self.p.op_frag[j];
                if k < ins.ndefs as usize {
                    let home = self.c.at(frag, 2 * i + 1);
                    let from = if o.con == Con::Fixed { o.preg() } else { home };
                    if from != home {
                        let live_on = self.p.frags[frag as usize].end > 2 * i + 2;
                        if live_on {
                            events.push((i + 1, 0, self.step(o.v, Loc::Reg(home), Loc::Reg(from))));
                        } else {
                            direct[frag as usize] = Some(from);
                        }
                    }
                    if store_after_def[o.v.0 as usize] {
                        events.push((i + 1, 0, self.step(o.v, self.memory(o.v), Loc::Reg(from))));
                    }
                } else if o.con == Con::Fixed {
                    let src = if frag == MEM {
                        self.memory(o.v)
                    } else {
                        let start = self.p.frags[frag as usize].start;
                        if let Some(r) = direct[frag as usize] {
                            Loc::Reg(r)
                        } else if start < 2 * i {
                            Loc::Reg(self.c.at(frag, 2 * i - 1))
                        } else if reloaded[frag as usize] {
                            self.memory(o.v)
                        } else {
                            Loc::Reg(self.c.at(frag, 2 * i))
                        }
                    };
                    events.push((i, 2, self.step(o.v, Loc::Reg(o.preg()), src)));
                }
            }
        }
        for &frag in &self.p.reloads {
            let fr = self.p.frags[frag as usize];
            let dst = Loc::Reg(self.c.at(frag, fr.start));
            events.push((fr.start / 2, 2, self.step(fr.v, dst, self.memory(fr.v))));
        }
        for w in self.c.pieces.windows(2) {
            if w[0].frag == w[1].frag && w[0].reg != w[1].reg {
                let v = self.p.frags[w[0].frag as usize].v;
                events.push((w[1].start / 2, 2, self.step(v, Loc::Reg(w[1].reg), Loc::Reg(w[0].reg))));
            }
        }
        events.sort_by_key(|e| (e.0, e.1));
        let mut k = 0;
        while k < events.len() {
            let (at, phase, _) = events[k];
            let mut group = vec![];
            while k < events.len() && (events[k].0, events[k].1) == (at, phase) {
                group.push(events[k].2);
                k += 1;
            }
            let mut busy = 0;
            if at > 0 {
                busy |= self.c.occ[2 * at as usize - 1].set().0;
            }
            if (at as usize) < n {
                busy |= self.c.occ[2 * at as usize].set().0;
            }
            let fixed = |i: usize| f.opnds(&f.insts[i]).iter().filter(|o| o.con == Con::Fixed).fold(0, |s, o| s | 1 << o.preg().0);
            busy |= if at > 0 { fixed(at as usize - 1) } else { 0 } | if (at as usize) < n { fixed(at as usize) } else { 0 };
            let from = self.out.steps.len() as u32;
            self.sequence(group, busy);
            let to = self.out.steps.len() as u32;
            match self.out.before.last_mut() {
                Some(l) if l.0 == at => l.2 = to,
                _ => self.out.before.push((at, from, to)),
            }
        }
    }

    fn edge_moves(&mut self) {
        let f = self.f;
        self.out.edges = vec![(0, 0); f.succs.raw.len()];
        let mut made: Vec<Vec<Step>> = vec![vec![]; f.succs.raw.len()];
        let mut hoisted: Vec<(u32, Vec<Step>)> = vec![];
        let mut leaving = vec![(MBlock::NONE, MEM); f.vregs.len()];
        let mut always_home = self.p.born_in_memory.clone();
        for (v, at) in &self.p.stores {
            always_home[v.0 as usize] |= matches!(at, StoreAt::AfterDef);
        }
        for (b, d) in f.blocks.iter_enumerated() {
            for &(v, frag) in &self.p.exit[b.0 as usize] {
                leaving[v.0 as usize] = (b, frag);
            }
            let mut edges: Vec<EdgeMoves> = d.succs.range().map(|k| self.edge(b, k, &leaving, &always_home)).collect();
            if d.succs.range().len() == 2 {
                self.hoist(b, &mut edges, &mut hoisted);
            }
            for e in edges {
                made[e.succ] = e.steps;
            }
        }
        self.join_passed(&mut made);
        for (e, steps) in made.into_iter().enumerate() {
            let from = self.out.steps.len() as u32;
            self.out.steps.extend(steps);
            self.out.edges[e] = (from, self.out.steps.len() as u32);
        }
        for (at, steps) in hoisted {
            let k = self.out.before.partition_point(|b| b.0 < at);
            let from = self.out.steps.len() as u32;
            if self.out.before.get(k).is_some_and(|b| b.0 == at) {
                let (_, a, b) = self.out.before[k];
                self.out.steps.extend_from_within(a as usize..b as usize);
                self.out.steps.extend(steps);
                self.out.before[k] = (at, from, self.out.steps.len() as u32);
            } else {
                self.out.steps.extend(steps);
                self.out.before.insert(k, (at, from, self.out.steps.len() as u32));
            }
        }
    }

    fn join_passed(&self, made: &mut [Vec<Step>]) {
        let f = self.f;
        for into in 0..f.succs.raw.len() {
            let d = &f.blocks[f.succs.raw[into].block];
            let only_passes = d.preds == 1 && d.insts.len() == 1 && f.insts[d.insts.start as usize].op == M::Op::JMP;
            if !only_passes || made[into].is_empty() {
                continue;
            }
            let from = d.succs.range().start;
            if from == into || made[from].is_empty() || self.out.before.binary_search_by_key(&d.insts.start, |b| b.0).is_ok() {
                continue;
            }
            let next = f.succs.raw[from].block;
            let start = 2 * f.blocks[next].insts.start;
            let read = self.p.entry[next.0 as usize].iter().fold(self.c.occ[start as usize].set().0, |m, e| m | 1 << self.c.at(e.1, start).0);
            let first = made[into].len();
            let mut all = std::mem::take(&mut made[into]);
            all.append(&mut made[from]);
            let kept = without_returns(&all, read);
            let mut rest = vec![];
            for (k, s) in all.into_iter().enumerate() {
                if kept[k] {
                    if k < first { &mut made[into] } else { &mut rest }.push(s);
                }
            }
            made[from] = rest;
        }
    }

    fn edge(&mut self, b: MBlock, k: usize, leaving: &[(MBlock, u32)], always_home: &[bool]) -> EdgeMoves {
        let f = self.f;
        let s = f.succs.raw[k];
        let t = &f.blocks[s.block];
        let (end, start) = (2 * f.blocks[b].insts.end - 1, 2 * t.insts.start);
        let params = &f.regs[t.params];
        let args = &f.regs[s.args];
        let locate = |v: VReg| match leaving[v.0 as usize] {
            (at, frag) if at == b => Loc::Reg(self.c.at(frag, end)),
            _ => self.memory(v),
        };
        let mut group = Vec::with_capacity(self.p.entry[s.block.0 as usize].len());
        for &(v, frag) in &self.p.entry[s.block.0 as usize] {
            let src = match params.iter().position(|p| *p == v) {
                Some(k) => args[k],
                None => v,
            };
            group.push(self.step(v, Loc::Reg(self.c.at(frag, start)), locate(src)));
        }
        for (&p, &a) in params.iter().zip(args) {
            if self.p.born_in_memory[p.0 as usize] && !(always_home[a.0 as usize] && self.memory(a) == self.memory(p)) {
                group.push(self.step(p, self.memory(p), locate(a)));
            }
        }
        let busy = (self.c.occ[end as usize] | self.c.occ[start as usize]).set().0;
        let from = self.out.steps.len();
        self.sequence(group.clone(), busy);
        EdgeMoves { succ: k, steps: self.out.steps.split_off(from), wanted: group }
    }

    fn restored(&self, r: Loc, steps: &[Step], other: &EdgeMoves, needed: Bits) -> Option<Step> {
        let bytes = other.wanted.iter().chain(&other.steps).filter(|s| s.src == r || s.dst == r).map(|s| s.bytes).max()?;
        let lost = steps.iter().position(|s| s.dst == r)?;
        let kept = steps[..lost].iter().find(|s| s.src == r && s.bytes >= bytes)?;
        let Loc::Reg(k) = kept.dst else { return None };
        let once = steps.iter().filter(|s| s.dst == kept.dst || s.dst == r).count() == 2;
        (once && needed >> k.0 & 1 == 0).then_some(Step { dst: r, src: kept.dst, ..*kept })
    }

    fn hoist(&self, b: MBlock, edges: &mut [EdgeMoves], out: &mut Vec<(u32, Vec<Step>)>) {
        let f = self.f;
        let d = &f.blocks[b];
        let branch = d.insts.end - 1;
        if f.insts[branch as usize].op != M::Op::JCC {
            return;
        }
        let read = f.insts[branch as usize].range().fold(0 as Bits, |m, j| if let Loc::Reg(r) = self.out.loc[j] { m | 1 << r.0 } else { m });
        let reads = |l: Loc| matches!(l, Loc::Reg(r) if read >> r.0 & 1 != 0);
        let mut moved = vec![];
        while let (Some(a), Some(b)) = (edges[0].steps.first(), edges[1].steps.first()) {
            if (a.swap, a.dst, a.src, a.class) != (b.swap, b.dst, b.src, b.class) || !a.dst.is_reg() || reads(a.dst) || a.swap && reads(a.src) {
                break;
            }
            let bytes = a.bytes.max(b.bytes);
            edges[1].steps.remove(0);
            moved.push(Step { bytes, ..edges[0].steps.remove(0) });
        }
        if !moved.iter().any(|s: &Step| s.swap) {
            let likely = if f.succs.raw[edges[0].succ].prob >= f.succs.raw[edges[1].succ].prob { 0 } else { 1 };
            let needed_elsewhere = edges[1 - likely].needs(&moved);
            let taken = |l: Loc, by: Bits| matches!(l, Loc::Reg(r) if by >> r.0 & 1 != 0);
            let steps = &edges[likely].steps;
            let calm = |x: MBlock| self.c.quiet.as_ref().is_some_and(|q| q[x.0 as usize]);
            let saved = |l: Loc| matches!(l, Loc::Reg(r) if self.f.kept().has(r));
            let costs_a_frame = calm(b) && calm(f.succs.raw[edges[1 - likely].succ].block) && steps.iter().any(|s| saved(s.dst));
            if !costs_a_frame && steps.iter().all(|s| !s.swap && s.dst.is_reg() && !taken(s.dst, read)) {
                let back: Option<Vec<Step>> = steps.iter().filter(|s| taken(s.dst, needed_elsewhere)).map(|s| self.restored(s.dst, steps, &edges[1 - likely], needed_elsewhere)).collect();
                if let Some(back) = back.filter(|b| b.is_empty() || f.succs.raw[edges[likely].succ].prob >= MOSTLY) {
                    edges[1 - likely].steps.splice(0..0, back);
                    moved.append(&mut edges[likely].steps);
                }
            }
        }
        if moved.is_empty() {
            return;
        }
        let mut at = branch;
        let first = d.insts.start;
        if branch > first && self.out.before.binary_search_by_key(&branch, |b| b.0).is_err() {
            let test = &f.insts[branch as usize - 1];
            let touched = test.range().fold(0 as Bits, |m, j| if let Loc::Reg(r) = self.out.loc[j] { m | 1 << r.0 } else { m });
            let clash = moved.iter().any(|s| matches!(s.dst, Loc::Reg(r) if touched >> r.0 & 1 != 0) || s.swap);
            if test.ndefs == 0 && M::only_compares(test) && !clash {
                at = branch - 1;
            }
        }
        out.push((at, moved));
    }

    fn sequence(&mut self, mut m: Vec<Step>, busy: Bits) {
        let touched = m.iter().flat_map(|s| [s.dst, s.src]).fold(0, |s, l| if let Loc::Reg(r) = l { s | 1 << r.0 } else { s });
        let unused = self.p.avail.0 & !busy & !touched;
        m.retain(|s| s.dst != s.src);
        while !m.is_empty() {
            let mut progress = false;
            let mut i = 0;
            while i < m.len() {
                let d = m[i].dst;
                if m.iter().enumerate().any(|(j, s)| j != i && s.src == d) {
                    i += 1;
                    continue;
                }
                let s = m.remove(i);
                self.out.steps.push(s);
                progress = true;
            }
            if progress {
                continue;
            }
            let s = m[0];
            let mut length = 1;
            let all_regs = {
                let mut at = s.src;
                let mut ok = s.dst.is_reg() && s.src.is_reg();
                while at != s.dst && ok {
                    let n = m.iter().find(|x| x.dst == at).unwrap();
                    at = n.src;
                    ok &= n.src.is_reg();
                    length += 1;
                }
                ok
            };
            let free = match s.class {
                Class::Vec => unused & M::VECS.0,
                Class::Gpr if length > 2 => unused & M::GPRS.0 & M::CALLER_SAVED.0,
                _ => 0,
            };
            if all_regs && free == 0 {
                let bytes = if M::MASKS && s.class == Class::Mask { s.bytes } else { m.iter().map(|s| s.bytes).max().unwrap().max(32) };
                self.out.steps.push(Step { swap: true, bytes, ..s });
                m.remove(0);
                for x in &mut m {
                    if x.src == s.dst {
                        x.src = s.src;
                    } else if x.src == s.src {
                        x.src = s.dst;
                    }
                }
                m.retain(|s| s.dst != s.src);
                continue;
            }
            let reader = *m.iter().find(|x| x.src == s.dst).unwrap();
            let temp = if all_regs {
                Loc::Reg(Reg(free.trailing_zeros() as u8))
            } else {
                let size = slot_bytes(reader.bytes).max(32);
                let t = *self.temp.get_or_insert_with(|| {
                    self.out.slots.push(size);
                    self.out.slots.len() as u32 - 1
                });
                let slot = &mut self.out.slots[t as usize];
                *slot = (*slot).max(size);
                Loc::Spill(t)
            };
            self.out.steps.push(Step { swap: false, dst: temp, src: s.dst, class: reader.class, bytes: reader.bytes });
            for x in &mut m {
                if x.src == s.dst {
                    x.src = temp;
                }
            }
        }
    }
}
