use crate::flow::{Flow, LoopSpan};
use crate::homes::Homes;
use crate::live::{CALL, FAR, LOOP_EXIT, Live, NEVER};
use crate::machine::Bits;
use crate::mir::*;
use crate::residents::{Limited, Residents};

pub const MEM: u32 = u32::MAX;

#[derive(Clone, Copy, Debug)]
pub struct Frag {
    pub v: VReg,
    pub block: MBlock,
    pub start: u32,
    pub end: u32,
}

#[derive(Clone, Copy, Debug)]
pub enum StoreAt {
    AfterDef,
    BlockStart(MBlock),
}

#[derive(Default)]
pub struct Plan {
    pub avail: RegSet,
    pub room: [u32; CLASSES],
    pub frags: Vec<Frag>,
    pub op_frag: Vec<u32>,
    pub entry: Vec<Vec<(VReg, u32)>>,
    pub exit: Vec<Vec<(VReg, u32)>>,
    pub reloads: Vec<u32>,
    pub spilled: Vec<bool>,
    pub born_in_memory: Vec<bool>,
    pub stores: Vec<(VReg, StoreAt)>,
    pub homes: Homes,
}

const BESIDE: u64 = 1 << 40;
const PUSH_AND_POP: f32 = 2.0;
const MANY_ARMS: usize = 4;
pub const SELDOM: f32 = 0.25;
const WORTH_IT: f32 = 1.05;
const LOOSE: usize = 8;
const WORTH_SPLITTING: f32 = 0.9;
const MOST_IDLE: usize = 32;
const MOST_WAYS: usize = 1024;
const MOST_LOOKED_AT: usize = 1 << 26;

pub fn is_too_much(l: &LoopSpan, values: usize, fl: &Flow) -> bool {
    (l.end - l.start + 1) as usize * values * fl.loops.len() > MOST_LOOKED_AT
}

impl Plan {
    fn let_go_early<M: Machine>(&mut self, f: &MFunc<M>, fl: &Flow) {
        let mut wanted: Vec<u32> = self.frags.iter().map(|x| x.start).collect();
        for &(v, at) in &self.stores {
            if let StoreAt::BlockStart(b) = at
                && let Some(e) = self.entry[b.0 as usize].iter().find(|e| e.0 == v)
            {
                let end = &mut wanted[e.1 as usize];
                *end = end.saturating_add(1);
            }
        }
        for (i, ins) in f.insts.iter().enumerate() {
            for (k, j) in ins.range().enumerate().filter(|(_, j)| self.op_frag[*j] != MEM) {
                let end = &mut wanted[self.op_frag[j] as usize];
                *end = (*end).max(2 * i as u32 + if k < ins.ndefs as usize || f.ops[j].has(Opnd::LATE) { 2 } else { 1 });
            }
        }
        self.pass_on(f, fl, &mut wanted);
        for exit in &mut self.exit {
            exit.retain(|e| wanted[e.1 as usize] == u32::MAX);
        }
        for (x, end) in self.frags.iter_mut().zip(wanted) {
            x.end = x.end.min(end);
        }
        for entry in &mut self.entry {
            entry.retain(|e| self.frags[e.1 as usize].start < self.frags[e.1 as usize].end);
        }
    }

    fn pass_on<M: Machine>(&self, f: &MFunc<M>, fl: &Flow, wanted: &mut [u32]) {
        let mut leaving = vec![(MBlock::NONE, MEM); f.vregs.len()];
        let mut look_at = |b: MBlock| {
            for &(v, x) in &self.exit[b.0 as usize] {
                leaving[v.0 as usize] = (b, x);
            }
            let mut found = false;
            let mut keep = |wanted: &mut [u32], v: VReg| {
                let (at, x) = leaving[v.0 as usize];
                if at == b && wanted[x as usize] != u32::MAX {
                    wanted[x as usize] = u32::MAX;
                    found = true;
                }
            };
            for s in &f.succs[f.blocks[b].succs] {
                f.regs[s.args].iter().for_each(|a| keep(wanted, *a));
                for &(v, x) in &self.entry[s.block.0 as usize] {
                    if wanted[x as usize] > self.frags[x as usize].start {
                        keep(wanted, v);
                    }
                }
            }
            found
        };
        let mut before = f.blocks.len() as u32;
        while before > 0 {
            (0..before).rev().for_each(|b| _ = look_at(MBlock(b)));
            let back = fl.loops.iter().flat_map(|l| fl.preds(MBlock(l.start)).iter().map(|p| p.0).filter(|p| p.0 >= l.start));
            before = back.filter(|p| look_at(*p)).map(|p| p.0).max().unwrap_or(0);
        }
    }

    fn leave_to_exits<M: Machine>(&mut self, f: &MFunc<M>, fl: &Flow, live: &Live) -> bool {
        let mut left = false;
        for b in f.blocks.ids() {
            let Some(l) = fl.loops.get(fl.loop_of[b] as usize) else { continue };
            let inside = |b: MBlock| (l.start..=l.end).contains(&b.0);
            for s in f.succs[f.blocks[b].succs].iter().filter(|s| !inside(s.block)) {
                for k in 0..self.entry[s.block.0 as usize].len() {
                    let v = self.entry[s.block.0 as usize][k].0;
                    let is_held = (self.spilled[v.0 as usize] || f.vregs[v].is_remat()) && self.holds(b, v);
                    if !is_held {
                        continue;
                    }
                    if let Some(idle) = self.only_for_exits(f, fl, live, l, v, b) {
                        for b in idle {
                            self.entry[b.0 as usize].retain(|e| e.0 != v);
                            self.exit[b.0 as usize].retain(|e| e.0 != v);
                        }
                        left = true;
                    }
                }
            }
        }
        left
    }

    fn holds(&self, b: MBlock, v: VReg) -> bool {
        self.exit[b.0 as usize].iter().any(|e| e.0 == v)
    }

    fn stores_of(&self, v: VReg) -> impl Iterator<Item = StoreAt> {
        self.stores[self.stores.partition_point(|s| s.0 < v)..].iter().take_while(move |s| s.0 == v).map(|s| s.1)
    }

    fn is_in_memory<M: Machine>(&self, f: &MFunc<M>, fl: &Flow, live: &Live, v: VReg, b: MBlock) -> bool {
        f.vregs[v].is_remat() || self.born_in_memory[v.0 as usize] || f.in_homes.iter().any(|h| h.0 == v) || self.stores_of(v).any(|at| {
            let from = if let StoreAt::BlockStart(from) = at { from } else { live.def_block[v.0 as usize] };
            from != b && fl.dominates(from, b)
        })
    }

    fn only_for_exits<M: Machine>(&self, f: &MFunc<M>, fl: &Flow, live: &Live, l: &LoopSpan, v: VReg, b: MBlock) -> Option<Vec<MBlock>> {
        let inside = |b: MBlock| (l.start..=l.end).contains(&b.0);
        let passes = |b: MBlock| {
            let Some(&(_, x)) = self.entry[b.0 as usize].iter().find(|e| e.0 == v) else { return false };
            let is_read = || f.blocks[b].insts.clone().any(|i| f.insts[i as usize].range().any(|k| self.op_frag[k] == x));
            let is_stored_here = || self.stores_of(v).any(|at| matches!(at, StoreAt::BlockStart(at) if at == b));
            self.exit[b.0 as usize].contains(&(v, x)) && !is_read() && !is_stored_here() && !f.succs[f.blocks[b].succs].iter().any(|s| f.regs[s.args].contains(&v)) && self.is_in_memory(f, fl, live, v, b)
        };
        let mut idle: Vec<MBlock> = vec![];
        let mut next = vec![b];
        while let Some(b) = next.pop() {
            if idle.contains(&b) || !passes(b) {
                continue;
            }
            if idle.len() == MOST_IDLE {
                return None;
            }
            idle.push(b);
            next.extend(fl.preds(b).iter().map(|p| p.0).filter(|p| inside(*p) && self.holds(*p, v)));
        }
        loop {
            let before = idle.len();
            let wants = |s: MBlock| inside(s) && self.entry[s.0 as usize].iter().any(|e| e.0 == v);
            let all = idle.clone();
            idle.retain(|b| f.succs[f.blocks[*b].succs].iter().all(|s| !wants(s.block) || all.contains(&s.block)));
            if idle.len() == before {
                break;
            }
        }
        let often = |p: MBlock, s: u32| f.blocks[p].freq * f.succs.raw[s as usize].prob;
        let brought: f32 = idle.iter().flat_map(|b| fl.preds(*b)).filter(|(p, _)| !self.holds(*p, v)).map(|&(p, s)| often(p, s)).sum();
        let leaves = idle.iter().flat_map(|b| f.blocks[*b].succs.range().map(move |s| (*b, s as u32)));
        let taken: f32 = leaves.filter(|(_, s)| {
            let to = f.succs.raw[*s as usize].block;
            !inside(to) && self.entry[to.0 as usize].iter().any(|e| e.0 == v)
        }).map(|(b, s)| often(b, s)).sum();
        (brought > taken * WORTH_IT).then_some(idle)
    }

    pub fn worth_more_registers<M: Machine>(&self, f: &MFunc<M>, left: usize) -> bool {
        let held = |v: VReg| f.class(v) == Class::Gpr && !f.vregs[v].is_remat();
        let reloads: f32 = self.reloads.iter().map(|r| &self.frags[*r as usize]).filter(|r| held(r.v)).map(|r| f.blocks[r.block].freq).sum();
        let spilled = f.vregs.ids().filter(|v| self.spilled[v.0 as usize] && held(*v)).count();
        reloads > PUSH_AND_POP * spilled.min(left) as f32
    }

    pub fn fetches<M: Machine>(&self, f: &MFunc<M>, fl: &Flow) -> f32 {
        self.fetches_by_block(f, fl).iter().sum()
    }

    pub fn fetches_by_block<M: Machine>(&self, f: &MFunc<M>, fl: &Flow) -> Vec<f32> {
        let mut of = vec![0.0; f.blocks.len()];
        for b in self.reloads.iter().map(|r| self.frags[*r as usize].block) {
            of[b.0 as usize] += f.blocks[b].freq;
        }
        for b in f.blocks.ids() {
            for e in self.entry[b.0 as usize].iter().filter(|e| !f.regs[f.blocks[b].params].contains(&e.0)) {
                for &(p, s) in fl.preds(b).iter().filter(|(p, _)| !self.exit[p.0 as usize].iter().any(|x| x.0 == e.0)) {
                    of[p.0 as usize] += f.blocks[p].freq * f.succs.raw[s as usize].prob;
                }
            }
        }
        of
    }

    pub fn idle_in_loops<M: Machine>(&self, f: &MFunc<M>, fl: &Flow) -> Vec<(MBlock, VReg)> {
        let mut idle = vec![];
        for l in &fl.loops {
            let header = MBlock(l.start);
            if is_too_much(l, self.entry[header.0 as usize].len(), fl) {
                continue;
            }
            let latches: Vec<(MBlock, f32)> = fl.preds(header).iter().filter(|(p, _)| *p >= header).map(|&(p, s)| (p, f.blocks[p].freq * f.succs.raw[s as usize].prob)).collect();
            let holds = |b: MBlock, v: VReg| self.exit[b.0 as usize].iter().any(|e| e.0 == v);
            for &(v, _) in &self.entry[header.0 as usize] {
                if f.regs[f.blocks[header].params].contains(&v) {
                    continue;
                }
                let brought: f32 = latches.iter().filter(|(p, _)| !holds(*p, v)).map(|(_, w)| w).sum();
                if brought > 0.0 && brought > self.saved_by_entry(f, fl, l.start, l.end, v) * WORTH_IT {
                    idle.push((header, v));
                }
            }
        }
        idle
    }

    fn saved_by_entry<M: Machine>(&self, f: &MFunc<M>, fl: &Flow, start: u32, end: u32, v: VReg) -> f32 {
        let mut waiting = vec![0.0f32; (end - start + 1) as usize];
        let mut saved = 0.0;
        for b in start..=end {
            let block = MBlock(b);
            let Some(&(_, frag)) = self.entry[b as usize].iter().find(|e| e.0 == v) else { continue };
            let arrives = match b == start {
                true => f.blocks[block].freq,
                false => fl.preds(block).iter().filter(|(p, _)| (start..b).contains(&p.0) && self.exit[p.0 as usize].iter().any(|e| e.0 == v)).map(|&(p, s)| waiting[(p.0 - start) as usize] * f.succs.raw[s as usize].prob).sum(),
            };
            let is_read = f.blocks[block].insts.clone().any(|i| {
                let ins = &f.insts[i as usize];
                ins.range().skip(ins.ndefs as usize).any(|k| self.op_frag[k] == frag)
            }) || f.succs[f.blocks[block].succs].iter().any(|s| f.regs[s.args].contains(&v));
            if is_read {
                saved += arrives;
            } else {
                waiting[(b - start) as usize] = arrives;
            }
        }
        saved
    }
}

impl Pressure {
    pub fn calls_in<M: Machine>(&self, f: &MFunc<M>, l: &LoopSpan) -> bool {
        let often = f.blocks[MBlock(l.start)].freq * SELDOM;
        (l.start..=l.end).any(|b| self.across[b as usize].is_some() && f.blocks[MBlock(b)].freq >= often)
    }
}

pub struct Pressure {
    pub block: Vec<[u32; CLASSES]>,
    held: Vec<(MBlock, i32, u32)>,
    calls: Vec<(f32, u32)>,
    across: Vec<Option<u32>>,
}
impl Pressure {
    pub fn count_calls<M: Machine>(&mut self, f: &MFunc<M>) {
        for (b, call, held) in std::mem::take(&mut self.held) {
            let kept = M::CALLER_SAVED.minus(f.calls[call as usize].clobbers).inter(M::GPRS).count();
            let across = held.saturating_sub(kept as u32);
            self.calls.push((f.blocks[b].freq, across));
            self.across[b.0 as usize] = self.across[b.0 as usize].max(Some(across));
        }
    }
}

fn class_mask<M: Machine>(c: usize) -> Bits {
    M::registers(Class::ALL[c]).0
}

pub fn pressure<M: Machine>(f: &MFunc<M>, live: &Live) -> Pressure {
    let mut stamp = vec![0u32; f.vregs.len()];
    let mut p = Pressure { block: vec![[0; CLASSES]; f.blocks.len()], held: vec![], calls: vec![], across: vec![None; f.blocks.len()] };
    let mut epoch = 0;
    for (b, d) in f.blocks.iter_enumerated() {
        epoch += 1;
        let mut n = [0u32; CLASSES];
        let mut max = [0u32; CLASSES];
        let enter = |v: VReg, n: &mut [u32; CLASSES], stamp: &mut [u32]| {
            let s = &mut stamp[v.0 as usize];
            let vd = f.vregs[v];
            if *s != epoch && !vd.is_remat() {
                *s = epoch;
                n[vd.class as usize] += 1;
            }
        };
        for s in &f.succs[d.succs] {
            for l in live.at(s.block) {
                enter(l.v, &mut n, &mut stamp);
            }
            for &a in &f.regs[s.args] {
                enter(a, &mut n, &mut stamp);
            }
        }
        for c in f.classes() {
            max[c] = max[c].max(n[c]);
        }
        for i in d.insts.clone().rev() {
            let ins = &f.insts[i as usize];
            let ops = f.opnds(ins);
            let (defs, uses) = ops.split_at(ins.ndefs as usize);
            let mut late = n;
            for o in defs {
                let s = &mut stamp[o.v.0 as usize];
                let c = f.class(o.v) as usize;
                if *s == epoch {
                    *s = 0;
                    n[c] -= 1;
                } else {
                    late[c] += 1;
                }
            }
            if ins.op.is_call() {
                p.held.push((b, ins.imm, n[0]));
            }
            for o in uses {
                enter(o.v, &mut n, &mut stamp);
            }
            for c in f.classes() {
                max[c] = max[c].max(n[c]).max(late[c]);
            }
        }
        p.block[b.0 as usize] = max;
    }
    p
}

pub fn callee_saved_wanted<M: Machine>(f: &MFunc<M>, p: &Pressure) -> usize {
    let most = M::CALLEE_ORDER.len();
    if f.chained() {
        return most;
    }
    let mut weight = [0.0f32; 12];
    for &(freq, across) in &p.calls {
        weight[across.min(most as u32) as usize] += freq;
    }
    let mut sum = 0.0;
    let mut n = 0;
    for k in (1..=most).rev() {
        sum += weight[k];
        if sum >= 0.99 {
            n = k;
            break;
        }
    }
    let base = M::CALLER_SAVED.inter(M::GPRS).count();
    for (b, m) in f.blocks.iter().zip(&p.block) {
        if b.freq >= 0.3 {
            n = n.max(m[0].saturating_sub(base).min(most as u32) as usize);
        }
    }
    n
}

pub fn available<M: Machine>(callee_saved: usize, ctx: bool, high: bool, way: u8) -> RegSet {
    let mut s = M::CALLER_SAVED.minus(M::withheld(way)).minus(if high { RegSet::default() } else { M::HIGH_VECS });
    for r in &M::CALLEE_ORDER[..callee_saved] {
        s.add(*r);
    }
    if ctx {
        s.add(M::CTX);
    }
    s
}

#[derive(Clone, Copy)]
struct Held {
    v: VReg,
    next: u32,
    frag: u32,
    used: u8,
}
const USED: u8 = 1;
const USED_LATE: u8 = 2;
const BORN_FIXED: u8 = 4;

struct Spiller<'a, M: Machine> {
    f: &'a MFunc<M>,
    fl: &'a Flow,
    live: &'a Live,
    plan: Plan,
    k: [u32; CLASSES],
    w: [Vec<Held>; CLASSES],
    evictions: Vec<(VReg, MBlock)>,
    after: Vec<u32>,
    next: Vec<u32>,
    in_home: Vec<bool>,
    entered: Vec<MBlock>,
    needed_each_turn: Vec<MBlock>,
    left: Vec<MBlock>,
    touched: [bool; CLASSES],
    homes_in_loops: bool,
    idle: &'a [(MBlock, VReg)],
    residents: &'a Residents,
    limited: Option<&'a Limited>,
    header: MBlock,
    across: Vec<Option<u32>>,
    cands: [Vec<(bool, u32, VReg)>; CLASSES],
    missing: Vec<VReg>,
}

pub fn plan<M: Machine>(f: &MFunc<M>, fl: &Flow, live: &Live, pressure: &Pressure, avail: RegSet, shrink: [u32; CLASSES], idle: &[(MBlock, VReg)], residents: &Residents) -> Option<Plan> {
    let nb = f.blocks.len();
    let nv = f.vregs.len();
    let mut in_home = vec![false; nv];
    let mut spilled = vec![false; nv];
    for &(v, _) in &f.in_homes {
        in_home[v.0 as usize] = true;
        spilled[v.0 as usize] = true;
    }
    let k = std::array::from_fn(|c| (avail.0 & class_mask::<M>(c)).count_ones().saturating_sub(shrink[c]));
    let mut s = Spiller {
        f,
        fl,
        live,
        plan: Plan {
            avail,
            room: k,
            op_frag: vec![MEM; f.ops.len()],
            entry: vec![vec![]; nb],
            exit: vec![vec![]; nb],
            spilled,
            born_in_memory: vec![false; nv],
            frags: Vec::with_capacity(f.ops.len()),
            ..Default::default()
        },
        k,
        w: Default::default(),
        evictions: vec![],
        after: vec![NEVER; f.ops.len()],
        next: vec![NEVER; nv],
        in_home,
        entered: vec![MBlock::NONE; nv],
        needed_each_turn: vec![MBlock::NONE; nv],
        left: vec![MBlock::NONE; nv],
        touched: [true; CLASSES],
        homes_in_loops: false,
        idle,
        residents,
        limited: None,
        header: MBlock(0),
        across: vec![],
        cands: Default::default(),
        missing: vec![],
    };
    let mut loop_max = vec![[0u32; CLASSES]; fl.loops.len()];
    for (l, m) in fl.loops.iter().zip(&mut loop_max) {
        for p in &pressure.block[l.start as usize..=l.end as usize] {
            for c in f.classes() {
                m[c] = m[c].max(p[c]);
            }
        }
    }
    s.across = fl.loops.iter().map(|l| {
        let often = f.blocks[MBlock(l.start)].freq * SELDOM;
        (l.start..=l.end).filter(|b| f.blocks[MBlock(*b)].freq >= often).filter_map(|b| pressure.across[b as usize]).max()
    }).collect();
    for i in 0..nb as u32 {
        s.block(MBlock(i), &loop_max)?;
    }
    s.place_stores();
    s.plan.let_go_early(f, fl);
    if s.plan.leave_to_exits(f, fl, live) {
        s.plan.let_go_early(f, fl);
    }
    Some(s.plan)
}

impl<M: Machine> Spiller<'_, M> {
    fn is_remat(&self, v: VReg) -> bool {
        self.f.vregs[v].is_remat()
    }

    fn annotate(&mut self, b: MBlock) {
        let d = &self.f.blocks[b];
        let len = d.insts.len() as u32;
        let next = &mut self.next;
        for s in &self.f.succs[d.succs] {
            let extra = LOOP_EXIT * self.fl.depth(b).saturating_sub(self.fl.depth(s.block));
            for e in self.live.at(s.block) {
                let x = &mut next[e.v.0 as usize];
                *x = (*x).min(e.dist.saturating_add(extra + len).min(NEVER - 1));
            }
            for &a in &self.f.regs[s.args] {
                next[a.0 as usize] = next[a.0 as usize].min(len);
            }
        }
        for (n, i) in d.insts.clone().enumerate().rev() {
            let ins = &self.f.insts[i as usize];
            let r = ins.range();
            for k in r.clone() {
                self.after[k] = next[self.f.ops[k].v.0 as usize];
            }
            for k in r.clone().take(ins.ndefs as usize) {
                next[self.f.ops[k].v.0 as usize] = NEVER;
            }
            for k in r.skip(ins.ndefs as usize) {
                next[self.f.ops[k].v.0 as usize] = n as u32;
            }
        }
    }
    fn clear_annotations(&mut self, b: MBlock) {
        let d = &self.f.blocks[b];
        for s in &self.f.succs[d.succs] {
            for e in self.live.at(s.block) {
                self.next[e.v.0 as usize] = NEVER;
            }
            for &a in &self.f.regs[s.args] {
                self.next[a.0 as usize] = NEVER;
            }
        }
        for i in d.insts.clone() {
            for o in self.f.opnds(&self.f.insts[i as usize]) {
                self.next[o.v.0 as usize] = NEVER;
            }
        }
    }

    fn seldom_used(&self, header: MBlock) -> Vec<VReg> {
        let f = self.f;
        let l = &self.fl.loops[self.fl.loop_of[header] as usize];
        let known: Vec<VReg> = self.live.at(header).iter().filter(|e| e.dist < LOOP_EXIT).map(|e| e.v).collect();
        let branches = (l.start..=l.end).map(|b| f.succs[f.blocks[MBlock(b)].succs].len()).max();
        if known.is_empty() || branches < Some(MANY_ARMS) {
            return vec![];
        }
        let blocks = (l.end - l.start + 1) as usize;
        if is_too_much(l, known.len(), self.fl) {
            return vec![];
        }
        let mut used = vec![0.0f32; blocks * known.len()];
        let mark = |row: &mut [f32], v: VReg, share: f32| {
            if let Ok(k) = known.binary_search(&v) {
                row[k] = (row[k] + share).min(1.0);
            }
        };
        for i in (0..blocks).rev() {
            let b = MBlock(l.start + i as u32);
            let (rest, later) = used.split_at_mut((i + 1) * known.len());
            let row = &mut rest[i * known.len()..];
            for s in &f.succs[f.blocks[b].succs] {
                for &a in &f.regs[s.args] {
                    mark(row, a, s.prob);
                }
                if s.block > b && s.block.0 <= l.end {
                    let from = (s.block.0 - b.0 - 1) as usize * known.len();
                    for (x, y) in row.iter_mut().zip(&later[from..]) {
                        *x = (*x + s.prob * y).min(1.0);
                    }
                }
            }
            for i in f.blocks[b].insts.clone() {
                let ins = &f.insts[i as usize];
                f.opnds(ins)[ins.ndefs as usize..].iter().for_each(|o| mark(row, o.v, 1.0));
            }
        }
        let first = &used[..known.len()];
        known.iter().zip(first).filter(|(_, share)| **share < SELDOM).map(|(v, _)| *v).collect()
    }

    fn choose_entry(&mut self, b: MBlock, loop_max: &[[u32; CLASSES]]) -> [Vec<(VReg, u32)>; CLASSES] {
        let f = self.f;
        let before = self.fl.preds(b).iter().filter(|(p, _)| *p < b);
        let mut have: Vec<(VReg, f32)> = Vec::with_capacity(before.map(|(p, _)| self.plan.exit[p.0 as usize].len()).sum());
        let mut total = 0.0;
        let header = self.fl.is_header(b);
        for &(p, s) in self.fl.preds(b) {
            if p >= b {
                continue;
            }
            let w = f.blocks[p].freq * f.succs.raw[s as usize].prob;
            total += w;
            for &(v, _) in &self.plan.exit[p.0 as usize] {
                have.push((v, w));
            }
        }
        have.sort_by_key(|h| h.0);
        let share = |v: VReg| {
            let i = have.partition_point(|h| h.0 < v);
            have[i..].iter().take_while(|h| h.0 == v).map(|h| h.1).sum::<f32>() / total.max(1e-12)
        };
        let params = &f.regs[f.blocks[b].params];
        let mut picks: [Vec<(VReg, u32)>; CLASSES] = Default::default();
        let live = self.live.at(b);
        let at_home: Vec<VReg> = if !self.homes_in_loops || params.is_empty() || self.fl.preds(b).iter().any(|(p, _)| *p >= b) {
            vec![]
        } else {
            let homes = &mut self.plan.homes;
            let used = params.iter().copied().filter(|p| self.next[p.0 as usize] != NEVER);
            used.filter(|p| homes.stays_home(f, self.fl, self.live, *p, b, &self.plan.born_in_memory)).collect()
        };
        let first_uses = params.iter().filter(|p| !at_home.contains(p)).map(|&p| (p, self.next[p.0 as usize], true)).chain(live.iter().map(|l| (l.v, l.dist, false)));
        if header {
            let lm = loop_max[self.fl.loop_of[b] as usize];
            let mut cands: [Vec<(u32, VReg, bool)>; CLASSES] = Default::default();
            let mut through: [Vec<(bool, u32, VReg)>; CLASSES] = Default::default();
            let seldom = self.seldom_used(b);
            for (v, dist, param) in first_uses {
                if dist == NEVER {
                    continue;
                }
                let c = f.class(v) as usize;
                if let Some(kept) = self.limited.and_then(|l| l[c].as_ref()) {
                    if kept.binary_search(&v).is_ok() {
                        picks[c].push((v, dist));
                    }
                    continue;
                }
                let remat = self.is_remat(v);
                if !param && seldom.binary_search(&v).is_ok() && (remat || lm[c] > self.k[c]) {
                    continue;
                }
                if dist < LOOP_EXIT {
                    cands[c].push((dist, v, remat));
                } else if (!remat || f.remat(v).is_some_and(M::worth_keeping)) && (param || share(v) > 0.5) {
                    through[c].push((remat, dist, v));
                }
            }
            for c in self.f.classes().filter(|c| self.limited.is_none_or(|l| l[*c].is_none())) {
                let k = self.k[c] as usize;
                let through_n = live.iter().filter(|l| l.dist >= LOOP_EXIT && !self.is_remat(l.v) && f.class(l.v) as usize == c).count();
                cands[c].sort_by_key(|x| (x.2, x.0, x.1));
                through[c].sort();
                let survivors = if c == 0 { self.plan.avail.inter(M::CALLEE_SAVED).inter(M::GPRS) } else { M::HALF_SAVED }.count() as usize;
                let across = self.across[self.fl.loop_of[b] as usize].map_or(0, |a| a as usize);
                let spare = (survivors + through_n).saturating_sub(across);
                let mut after_call = 0;
                let mut kept = 0;
                let peak = (lm[c] as usize).saturating_sub(through_n);
                let mut remats = 0;
                let idle = |v: VReg| self.idle.contains(&(b, v));
                let mut left_out = 0;
                for &(dist, v, remat) in &cands[c] {
                    if picks[c].len() + left_out >= k {
                        break;
                    }
                    if dist >= CALL {
                        if after_call >= survivors || remat && (c != 0 || kept >= spare || !f.remat(v).is_some_and(M::worth_keeping)) || c == 1 && f.is_wide(v) {
                            continue;
                        }
                        after_call += 1;
                        kept += remat as usize;
                    }
                    if remat {
                        if peak + remats >= k {
                            break;
                        }
                        remats += 1;
                    }
                    if idle(v) {
                        left_out += 1;
                    } else {
                        picks[c].push((v, dist));
                    }
                }
                let mut room = k.saturating_sub((peak + remats).max(picks[c].len() + left_out));
                if c == 0 && self.across[self.fl.loop_of[b] as usize].is_some() {
                    room = room.min(spare.saturating_sub(kept));
                }
                for &(remat, dist, v) in &through[c] {
                    if room <= if remat && c != 0 { k / LOOSE } else { 0 } {
                        break;
                    }
                    room -= 1;
                    if !idle(v) {
                        picks[c].push((v, dist));
                    }
                }
            }
            return picks;
        }
        let mut cands = std::mem::take(&mut self.cands);
        cands.iter_mut().for_each(Vec::clear);
        let header = self.fl.loops.get(self.fl.loop_of[b] as usize).map_or(MBlock::NONE, |l| MBlock(l.start));
        for (v, dist, param) in first_uses {
            if dist == NEVER {
                continue;
            }
            let each_turn = header.is_some() && self.needed_each_turn[v.0 as usize] == header;
            let s = if param { 1.0 } else { share(v) };
            let c = f.class(v) as usize;
            let far = dist > f.blocks[b].insts.len() as u32;
            let take = if self.is_remat(v) { s > 0.99 || s > 0.5 && (!far || each_turn) } else { s > 0.99 || s >= 0.5 || s > 0.0 && !far };
            if take {
                cands[c].push((self.is_remat(v), dist, v));
            }
        }
        for c in self.f.classes() {
            cands[c].sort();
            picks[c].extend(cands[c].iter().take(self.k[c] as usize).map(|x| (x.2, x.1)));
        }
        self.cands = cands;
        picks
    }

    fn new_frag(&mut self, v: VReg, block: MBlock, start: u32) -> u32 {
        self.plan.frags.push(Frag { v, block, start, end: start });
        self.plan.frags.len() as u32 - 1
    }

    fn evict(&mut self, h: Held, b: MBlock, pt: u32, late: bool) {
        let first = 2 * self.f.blocks[b].insts.start == pt && self.plan.frags[h.frag as usize].start == pt;
        let kept = late && first && self.live.def_block[h.v.0 as usize] != b && self.seldom(b);
        let end = if h.used & USED_LATE != 0 {
            pt + 2
        } else if h.used != 0 || kept {
            pt + 1
        } else {
            pt
        };
        let fr = &mut self.plan.frags[h.frag as usize];
        fr.end = end;
        let empty = fr.start == end;
        if !self.is_remat(h.v) {
            self.plan.spilled[h.v.0 as usize] = true;
            if !self.in_home[h.v.0 as usize] {
                let entry = 2 * self.f.blocks[b].insts.start;
                if empty && end == entry {
                    self.implicit_eviction(h.v, b);
                } else {
                    self.evictions.push((h.v, b));
                }
            }
        }
    }
    fn seldom(&self, b: MBlock) -> bool {
        self.f.blocks[b].freq < self.f.blocks[self.fl.idom[b]].freq * SELDOM
    }
    fn implicit_eviction(&mut self, v: VReg, b: MBlock) {
        self.plan.spilled[v.0 as usize] = true;
        if self.live.def_block[v.0 as usize] == b {
            self.homes_in_loops |= self.fl.is_header(b);
            self.plan.born_in_memory[v.0 as usize] = true;
        } else {
            self.evictions.push((v, self.fl.idom[b]));
        }
    }

    fn victim(&self, c: usize, late: bool, tied_down: &[VReg], among: impl Fn(VReg) -> bool) -> Option<usize> {
        let mut best: Option<(u64, usize)> = None;
        let limited = self.limited.and_then(|l| l[c].as_ref());
        for (i, h) in self.w[c].iter().enumerate() {
            if !late && h.used & (USED | USED_LATE) != 0 || h.next == NEVER || !among(h.v) {
                continue;
            }
            let remat = self.is_remat(h.v);
            let cheap = remat || self.plan.spilled[h.v.0 as usize];
            let kept = limited.map(|k| k.binary_search(&h.v).is_ok());
            let score = if tied_down.contains(&h.v) {
                0
            } else if kept == Some(true) {
                1 + h.next.min(FAR) as u64
            } else if kept.is_some() && self.live.def_block[h.v.0 as usize] <= self.header {
                BESIDE + h.next as u64
            } else if late && remat { u64::MAX / 2 + h.next as u64 } else { (h.next as u64 + 1) * if cheap { 3 } else { 2 } + if limited.is_some() { FAR as u64 } else { 0 } };
            if best.is_none_or(|b| score > b.0) {
                best = Some((score, i));
            }
        }
        best.map(|b| b.1)
    }

    fn block(&mut self, b: MBlock, loop_max: &[[u32; CLASSES]]) -> Option<()> {
        let f = self.f;
        let d = &f.blocks[b];
        self.annotate(b);
        let l = self.fl.loop_of[b];
        self.limited = self.residents.at(l);
        self.header = self.fl.loops.get(l as usize).map_or(MBlock(0), |l| MBlock(l.start));
        let start = 2 * d.insts.start;
        let picks = if b.0 == 0 { Default::default() } else { self.choose_entry(b, loop_max) };
        let mut entry = Vec::with_capacity(picks.iter().map(Vec::len).sum());
        for (c, ps) in picks.into_iter().enumerate() {
            self.w[c].clear();
            for (v, _) in ps {
                let frag = self.new_frag(v, b, start);
                let next = self.next[v.0 as usize];
                self.w[c].push(Held { v, next, frag, used: 0 });
                entry.push((v, frag));
            }
        }
        if b.0 != 0 {
            entry.iter().for_each(|(v, _)| self.entered[v.0 as usize] = b);
            self.missing.clear();
            let missing = f.regs[d.params]
                .iter()
                .copied()
                .filter(|p| self.next[p.0 as usize] != NEVER)
                .chain(self.live.at(b).iter().map(|l| l.v))
                .filter(|v| self.entered[v.0 as usize] != b && !f.vregs[*v].is_remat());
            self.missing.extend(missing);
            let repeats = self.fl.preds(b).iter().any(|(p, _)| *p >= b);
            if !self.missing.is_empty() && !repeats {
                for (p, _) in self.fl.preds(b) {
                    self.plan.exit[p.0 as usize].iter().for_each(|(v, _)| self.left[v.0 as usize] = b);
                }
            }
            for k in 0..self.missing.len() {
                let v = self.missing[k];
                let had = repeats || self.left[v.0 as usize] == b;
                if (had || self.live.def_block[v.0 as usize] == b) && !self.in_home[v.0 as usize] {
                    self.implicit_eviction(v, b);
                }
            }
        }
        for i in d.insts.clone() {
            self.inst(b, i)?;
        }
        let end = 2 * d.insts.end;
        let mut exit = Vec::with_capacity(self.w.iter().map(Vec::len).sum());
        for c in self.f.classes() {
            for h in &self.w[c] {
                self.plan.frags[h.frag as usize].end = end;
                exit.push((h.v, h.frag));
            }
        }
        entry.retain(|e| self.plan.frags[e.1 as usize].end > start);
        if self.fl.is_header(b) {
            entry.iter().for_each(|(v, _)| self.needed_each_turn[v.0 as usize] = b);
        }
        self.plan.entry[b.0 as usize] = entry;
        self.plan.exit[b.0 as usize] = exit;
        self.clear_annotations(b);
        Some(())
    }

    fn inst(&mut self, b: MBlock, i: u32) -> Option<()> {
        let f = self.f;
        let ins = &f.insts[i as usize];
        let pt = 2 * i;
        let base = ins.ops as usize;
        let ops = f.opnds(ins);
        let nd = ins.ndefs as usize;
        let mut fixed_early: Bits = 0;
        let (clobbers, halves_lost) = f.loses(ins);
        let mut fixed_late = clobbers.0;
        let mut passing: Bits = 0;
        let mut early = [0u32; CLASSES];
        let mut late = [0u32; CLASSES];
        for o in &ops[..nd] {
            let c = f.class(o.v) as usize;
            match o.con {
                Con::Fixed => {
                    fixed_late |= 1 << o.arg;
                    if o.has(Opnd::EARLY) {
                        fixed_early |= 1 << o.arg;
                    }
                }
                Con::Reg => {
                    late[c] += 1;
                    early[c] += o.has(Opnd::EARLY) as u32;
                }
                Con::Tied => late[c] += 1,
            }
        }
        for (w, touched) in self.w.iter_mut().zip(&mut self.touched).take(self.f.classes().end) {
            if std::mem::take(touched) {
                w.iter_mut().for_each(|h| h.used = 0);
            }
        }
        let mut dying = [false; CLASSES];
        let mut any_fixed = false;
        let mut can_fold = !ins.has(MInst::<M>::HAS_MEM);
        for k in nd..ops.len() {
            let o = ops[k];
            let c = f.class(o.v) as usize;
            let at = self.w[c].iter().position(|h| h.v == o.v);
            self.touched[c] = true;
            dying[c] |= self.after[base + k] == NEVER;
            any_fixed |= o.con == Con::Fixed;
            if o.con == Con::Fixed {
                fixed_early |= 1 << o.arg;
                if o.has(Opnd::LATE) {
                    fixed_late |= 1 << o.arg;
                }
                if let Some(p) = at {
                    let h = &mut self.w[c][p];
                    h.next = self.after[base + k];
                    if self.plan.frags[h.frag as usize].start == pt {
                        h.used |= BORN_FIXED;
                    }
                    self.plan.op_frag[base + k] = h.frag;
                }
                continue;
            }
            let used = if o.has(Opnd::LATE) { USED | USED_LATE } else { USED };
            let is_nothing = o.has(Opnd::ZERO) && f.is_zero(o.v);
            if let Some(p) = at {
                let h = &mut self.w[c][p];
                h.next = self.after[base + k];
                if !is_nothing {
                    h.used |= used;
                    self.plan.op_frag[base + k] = h.frag;
                }
                continue;
            }
            if is_nothing {
                continue;
            }
            let after = self.after[base + k];
            let again = ops[k + 1..].iter().any(|p| p.v == o.v && p.con != Con::Fixed);
            let foldable = o.has(Opnd::MEM_OK) && can_fold && !again && self.foldable(o.v);
            if foldable && (after == NEVER || after > (i - f.blocks[b].insts.start) + 12 || self.w[c].len() as u32 >= self.k[c]) {
                can_fold = false;
                continue;
            }
            let frag = self.new_frag(o.v, b, pt);
            self.plan.reloads.push(frag);
            self.plan.op_frag[base + k] = frag;
            self.w[c].push(Held { v: o.v, next: after, frag, used });
        }
        let mut separate = false;
        for o in ops[..nd].iter().filter(|o| o.con == Con::Tied) {
            separate = !(0..ins.nuses as usize).any(|k| o.arg >> k & 1 != 0 && self.after[base + nd + k] == NEVER && self.plan.op_frag[base + nd + k] != MEM);
            early[f.class(o.v) as usize] += separate as u32;
        }
        let avail = self.plan.avail.0;
        for c in self.f.classes() {
            let fixed = (fixed_early & avail & class_mask::<M>(c)).count_ones();
            while self.w[c].len() as u32 + fixed + early[c] > self.k[c] {
                let n = self.w[c].iter().filter(|h| h.used & (USED | USED_LATE) != 0 || h.next != NEVER).count() as u32;
                if n + fixed + early[c] <= self.k[c] {
                    break;
                }
                let v = self.victim(c, false, &[], |_| true)?;
                let mut h = self.w[c].swap_remove(v);
                if h.used & BORN_FIXED != 0 {
                    h.used = 0;
                    self.plan.op_frag[base + nd..base + ops.len()].iter_mut().filter(|f| **f == h.frag).for_each(|f| *f = MEM);
                }
                self.evict(h, b, pt, false);
            }
            let mut j = 0;
            let mut dying_late = 0;
            while dying[c] && j < self.w[c].len() {
                let h = self.w[c][j];
                if h.next == NEVER {
                    let end = if h.used & USED_LATE != 0 {
                        dying_late += 1;
                        pt + 2
                    } else if h.used != 0 {
                        pt + 1
                    } else {
                        pt
                    };
                    self.plan.frags[h.frag as usize].end = end;
                    self.w[c].swap_remove(j);
                } else {
                    j += 1;
                }
            }
            let forbidden = (fixed_late & avail & class_mask::<M>(c)).count_ones();
            loop {
                let last = if any_fixed { ops.len() } else { nd };
                for (k, o) in ops[..last].iter().enumerate().skip(nd).filter(|(_, o)| o.con == Con::Fixed && f.class(o.v) as usize == c) {
                    let housed = ops[nd..k].iter().any(|p| p.v == o.v && p.con == Con::Fixed && fixed_late >> p.arg & 1 == 0);
                    if housed || self.after[base + k] == NEVER || !self.w[c].iter().any(|h| h.v == o.v) {
                        passing |= 1 << o.arg;
                    }
                }
                let through = ((fixed_late | passing) & avail & class_mask::<M>(c)).count_ones();
                let room = self.k[c].saturating_sub(through.max(forbidden + late[c] + dying_late));
                let only_wide = c == 1 && !halves_lost.is_empty() && self.w[1].iter().filter(|h| f.is_wide(h.v)).count() as u32 > room.saturating_sub(halves_lost.count());
                if !only_wide && self.w[c].len() as u32 <= room {
                    break;
                }
                let tied_down: Vec<VReg> = ops[nd..].iter().filter(|o| o.con == Con::Fixed && fixed_late >> o.arg & 1 == 0).map(|o| o.v).collect();
                let v = self.victim(c, true, &tied_down, |v| !only_wide || f.is_wide(v))?;
                let h = self.w[c].swap_remove(v);
                self.evict(h, b, pt, true);
            }
        }
        for (k, o) in ops[..nd].iter().enumerate() {
            let c = f.class(o.v) as usize;
            let frag = self.new_frag(o.v, b, if o.has(Opnd::EARLY) || o.con == Con::Tied && separate { pt } else { pt + 1 });
            self.plan.op_frag[base + k] = frag;
            let next = self.after[base + k];
            if next == NEVER {
                self.plan.frags[frag as usize].end = pt + 2;
            } else {
                self.w[c].push(Held { v: o.v, next, frag, used: 0 });
            }
        }
        Some(())
    }
    fn foldable(&self, v: VReg) -> bool {
        match self.f.remat(v) {
            None => true,
            Some(Remat::Rodata { load, .. }) => matches!(load, ConstLoad::Full | ConstLoad::Scalar32 | ConstLoad::Scalar64),
            _ => false,
        }
    }

    fn place_stores(&mut self) {
        let mut ev = std::mem::take(&mut self.evictions);
        ev.sort();
        ev.dedup();
        let nb = self.f.blocks.len();
        let mut ways = Ways { below: vec![0.0; nb], seen: vec![VReg::NONE; nb], leaves: vec![VReg::NONE; nb], blocks: vec![] };
        for of in ev.chunk_by(|a, b| a.0 == b.0) {
            let v = of[0].0;
            if !self.plan.born_in_memory[v.0 as usize] {
                self.place_stores_of(v, of, &mut ways);
            }
        }
        debug_assert!(self.plan.stores.is_sorted_by_key(|s| s.0));
    }
    fn new_on_arrival(&self, v: VReg, header: MBlock, k: usize) -> f32 {
        let f = self.f;
        let new = self.fl.preds(header).iter().filter(|(_, s)| f.regs[f.succs.raw[*s as usize].args][k] != v);
        new.map(|&(p, s)| f.blocks[p].freq * f.succs.raw[s as usize].prob).sum()
    }
    fn place_stores_of(&mut self, v: VReg, evictions: &[(VReg, MBlock)], ways: &mut Ways) {
        let f = self.f;
        let def = self.live.def_block[v.0 as usize];
        let enters = |b: MBlock| self.plan.entry[b.0 as usize].iter().any(|e| e.0 == v);
        ways.blocks.clear();
        for &(_, at) in evictions {
            if at == def {
                ways.blocks.clear();
                break;
            }
            if !enters(at) {
                continue;
            }
            ways.leaves[at.0 as usize] = v;
            let mut b = at;
            while b != def && ways.seen[b.0 as usize] != v {
                ways.seen[b.0 as usize] = v;
                ways.below[b.0 as usize] = 0.0;
                ways.blocks.push(b);
                b = self.fl.idom[b];
            }
            if ways.blocks.len() > MOST_WAYS {
                ways.blocks.clear();
                break;
            }
        }
        ways.blocks.sort_unstable();
        let mut at_def = 0.0;
        for &b in ways.blocks.iter().rev() {
            let k = b.0 as usize;
            let here = f.blocks[b].freq;
            if ways.leaves[k] == v || here * WORTH_SPLITTING <= ways.below[k] && enters(b) {
                ways.below[k] = here;
                ways.leaves[k] = v;
            }
            let up = self.fl.idom[b];
            *if up == def { &mut at_def } else { &mut ways.below[up.0 as usize] } += ways.below[k];
        }
        let place = f.regs[f.blocks[def].params].iter().position(|p| *p == v);
        let arriving = place.filter(|_| self.fl.is_header(def)).map(|k| self.new_on_arrival(v, def, k));
        let once = arriving.unwrap_or(f32::MAX).min(f.blocks[def].freq);
        if ways.blocks.is_empty() || once * WORTH_SPLITTING <= at_def {
            if arriving.is_some_and(|new| new < f.blocks[def].freq * WORTH_SPLITTING) {
                self.plan.born_in_memory[v.0 as usize] = true;
            } else {
                self.plan.stores.push((v, if place.is_some() { StoreAt::BlockStart(def) } else { StoreAt::AfterDef }));
            }
            return;
        }
        for &b in &ways.blocks {
            let up = self.fl.idom[b];
            let covered = up != def && ways.seen[up.0 as usize] == VReg::NONE;
            if !covered && ways.leaves[b.0 as usize] == v {
                self.plan.stores.push((v, StoreAt::BlockStart(b)));
            }
            if covered || ways.leaves[b.0 as usize] == v {
                ways.seen[b.0 as usize] = VReg::NONE;
            }
        }
    }
}

struct Ways {
    below: Vec<f32>,
    seen: Vec<VReg>,
    leaves: Vec<VReg>,
    blocks: Vec<MBlock>,
}
