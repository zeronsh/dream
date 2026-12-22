use crate::flow::Flow;
use crate::live::Live;
use crate::mir::*;
use crate::spill::Pressure;

const LIMIT: [u32; 2] = [14, 16];
const LARGEST_BLOCK: usize = 4096;
const SINK_WINDOW: u32 = 48;

struct Effects {
    reads: bool,
    writes: bool,
    barrier: bool,
}
fn effects(i: &MInst) -> Effects {
    use Op::*;
    let locked = matches!(i.op, Xchg | Xadd | CmpXchg | LockAlu | LockAluImm | RmwLoop | Mfence | SwitchStack | Syscall | Call | CallInd);
    let writes = locked || i.has(MInst::WRITES) || matches!(i.op, Store | StoreImm | MAlu | MAluImm | VStore | RepMovs | RepStos);
    let reads = locked || i.has(MInst::READS) || i.has(MInst::HAS_MEM) && i.op != Lea || matches!(i.op, RepMovs | Div1);
    Effects { reads, writes, barrier: locked || i.has(MInst::EFFECT) || matches!(i.op, TrapIf | Args | Rdtsc | BlackBox | Prefetch) }
}

#[derive(Clone, Copy)]
struct Unit {
    from: u32,
    to: u32,
}

struct Scheduler {
    stamp: Vec<u32>,
    epoch: u32,
    def_unit: Vec<u32>,
    out: Vec<MInst>,
}

pub fn schedule(f: &mut MFunc, fl: &Flow, live: &mut Live, pressure: &Pressure) -> bool {
    let nv = f.vregs.len();
    let mut s = Scheduler { stamp: vec![0; nv], epoch: 0, def_unit: vec![u32::MAX; nv], out: vec![] };
    let mut changed = false;
    for b in f.blocks.ids() {
        let p = pressure.block[b.0 as usize];
        if p[0] > LIMIT[0] || p[1] > LIMIT[1] {
            changed |= s.relieve(f, live, b, p);
        }
        if fl.depth(b) > 0 {
            changed |= s.sink_steps(f, live, b);
        }
    }
    if changed {
        live.refresh(f, fl);
    }
    changed
}

fn live_out(f: &MFunc, live: &Live, b: MBlock, mut each: impl FnMut(VReg)) {
    for s in &f.succs[f.blocks[b].succs] {
        live.at(s.block).iter().for_each(|l| each(l.v));
        f.regs[s.args].iter().for_each(|a| each(*a));
    }
}

fn units(insts: &[MInst]) -> Vec<Unit> {
    let mut out: Vec<Unit> = Vec::with_capacity(insts.len());
    for (i, ins) in insts.iter().enumerate() {
        let i = i as u32;
        let mut from = i;
        if ins.reads_eflags() {
            let producer = (0..i).rev().find(|&j| insts[j as usize].writes_eflags()).unwrap_or(0);
            while let Some(u) = out.last().filter(|u| u.to > producer) {
                from = u.from;
                out.pop();
            }
        }
        out.push(Unit { from, to: i + 1 });
    }
    out
}

impl Scheduler {
    fn next_epoch(&mut self) -> u32 {
        self.epoch += 1;
        self.epoch
    }

    fn sink_steps(&mut self, f: &mut MFunc, live: &Live, b: MBlock) -> bool {
        let range = f.blocks[b].insts.clone();
        let alive = self.next_epoch();
        live_out(f, live, b, |v| self.stamp[v.0 as usize] = alive);
        let mut changed = false;
        for i in range.clone().rev() {
            let ins = f.insts[i as usize];
            let simple = matches!(ins.op, Op::AddImm) || ins.op == Op::Lea && ins.nuses == 1 && ins.msym == MSym::None;
            if !simple || ins.has(MInst::FLAGS_USED) {
                continue;
            }
            let (d, s) = (f.ops[ins.ops as usize].v, f.ops[ins.ops as usize + 1].v);
            if d == s || self.stamp[s.0 as usize] == alive || f.vregs[s].is_remat() {
                continue;
            }
            let mut last = None;
            let mut flags = false;
            let mut target = i;
            for j in i + 1..range.end.min(i + SINK_WINDOW) {
                let next = &f.insts[j as usize];
                let ops = f.opnds(next);
                if ops.iter().any(|o| o.v == d) || next.is_term() {
                    break;
                }
                if ops.iter().any(|o| o.v == s) {
                    last = Some(j);
                }
                flags = f.insts[j as usize + 1..range.end as usize].iter().find(|n| n.reads_eflags() || n.writes_eflags()).is_some_and(|n| n.reads_eflags());
                if last.is_some() && !flags {
                    target = j;
                    break;
                }
            }
            let remaining = f.insts[target as usize + 1..range.end as usize].iter().take(SINK_WINDOW as usize).any(|n| f.opnds(n).iter().any(|o| o.v == s));
            if last.is_none() || flags || remaining || target == i {
                continue;
            }
            f.insts[i as usize..=target as usize].rotate_left(1);
            changed = true;
        }
        changed
    }

    fn relieve(&mut self, f: &mut MFunc, live: &Live, b: MBlock, before: [u32; 2]) -> bool {
        let range = f.blocks[b].insts.clone();
        let insts = &f.insts[range.start as usize..range.end as usize];
        if insts.len() < 4 || insts.len() > LARGEST_BLOCK {
            return false;
        }
        let us = units(insts);
        let n = us.len();
        let mut preds: Vec<Vec<u32>> = vec![vec![]; n];
        let mut waiting = vec![0u32; n];
        let (mut last_write, mut last_barrier) = (u32::MAX, u32::MAX);
        let mut reads: Vec<u32> = vec![];
        let defs = self.next_epoch();
        for (u, unit) in us.iter().enumerate() {
            let me = u as u32;
            let mut e = Effects { reads: false, writes: false, barrier: false };
            let mut on = |p: u32| {
                if p != u32::MAX && p != me && !preds[u].contains(&p) {
                    preds[u].push(p);
                    waiting[p as usize] += 1;
                }
            };
            for ins in &insts[unit.from as usize..unit.to as usize] {
                let x = effects(ins);
                e = Effects { reads: e.reads | x.reads, writes: e.writes | x.writes, barrier: e.barrier | x.barrier || ins.is_term() };
                let ops = f.opnds(ins);
                for o in &ops[ins.ndefs as usize..] {
                    if self.stamp[o.v.0 as usize] == defs {
                        on(self.def_unit[o.v.0 as usize]);
                    }
                }
                for o in &ops[..ins.ndefs as usize] {
                    self.stamp[o.v.0 as usize] = defs;
                    self.def_unit[o.v.0 as usize] = me;
                }
            }
            if insts[0].op == Op::Args {
                on(0);
            }
            if e.reads || e.writes || e.barrier {
                on(last_write);
                on(last_barrier);
            }
            if e.writes || e.barrier {
                reads.drain(..).for_each(&mut on);
            }
            if e.writes {
                last_write = me;
            }
            if e.barrier {
                last_barrier = me;
            }
            if e.reads {
                reads.push(me);
            }
        }
        for u in 0..n - 1 {
            if waiting[u] == 0 && !preds[n - 1].contains(&(u as u32)) {
                preds[n - 1].push(u as u32);
                waiting[u] += 1;
            }
        }

        let alive = self.next_epoch();
        let mut now = [0u32; 2];
        live_out(f, live, b, |v| {
            if self.stamp[v.0 as usize] != alive && !f.vregs[v].is_remat() {
                self.stamp[v.0 as usize] = alive;
                now[f.class(v) as usize] += 1;
            }
        });
        let mut max = now;
        let mut ready = vec![n as u32 - 1];
        let mut order = Vec::with_capacity(n);
        let tight = [before[0] > LIMIT[0], before[1] > LIMIT[1]];
        let mut fresh: Vec<VReg> = vec![];
        while !ready.is_empty() {
            let mut best: Option<((i32, bool, i64), usize)> = None;
            for (k, &u) in ready.iter().enumerate() {
                let mut delta = [0i32; 2];
                let mut closes = false;
                fresh.clear();
                for ins in insts[us[u as usize].from as usize..us[u as usize].to as usize].iter().rev() {
                    for (j, o) in f.opnds(ins).iter().enumerate() {
                        let held = self.stamp[o.v.0 as usize] == alive;
                        let c = f.class(o.v) as usize;
                        if j < ins.ndefs as usize {
                            closes |= held;
                            delta[c] -= held as i32;
                        } else if !held && !f.vregs[o.v].is_remat() && !fresh.contains(&o.v) {
                            fresh.push(o.v);
                            delta[c] += 1;
                        }
                    }
                }
                let cost: i32 = (0..2).filter(|c| tight[*c]).map(|c| delta[c]).sum();
                let key = (cost, !closes, -(u as i64));
                if best.is_none_or(|b| key < b.0) {
                    best = Some((key, k));
                }
            }
            let u = ready.swap_remove(best.unwrap().1);
            order.push(u);
            for ins in insts[us[u as usize].from as usize..us[u as usize].to as usize].iter().rev() {
                let (d, uses) = f.opnds(ins).split_at(ins.ndefs as usize);
                let mut during = now;
                for o in d {
                    let c = f.class(o.v) as usize;
                    if self.stamp[o.v.0 as usize] == alive {
                        self.stamp[o.v.0 as usize] = 0;
                        now[c] -= 1;
                    } else {
                        during[c] += 1;
                    }
                }
                for o in uses {
                    if self.stamp[o.v.0 as usize] != alive && !f.vregs[o.v].is_remat() {
                        self.stamp[o.v.0 as usize] = alive;
                        now[f.class(o.v) as usize] += 1;
                    }
                }
                for c in 0..2 {
                    max[c] = max[c].max(now[c]).max(during[c]);
                }
            }
            for &p in &preds[u as usize] {
                waiting[p as usize] -= 1;
                if waiting[p as usize] == 0 {
                    ready.push(p);
                }
            }
        }
        let over = |p: [u32; 2]| p[0].saturating_sub(LIMIT[0]) + p[1].saturating_sub(LIMIT[1]);
        if over(max) >= over(before) {
            return false;
        }
        self.out.clear();
        for &u in order.iter().rev() {
            self.out.extend_from_slice(&insts[us[u as usize].from as usize..us[u as usize].to as usize]);
        }
        f.insts[range.start as usize..range.end as usize].copy_from_slice(&self.out);
        true
    }
}
