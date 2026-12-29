use crate::flow::{Flow, LoopSpan, NO_LOOP};
use crate::live::Live;
use crate::machine::Effects;
use crate::mir::*;
use crate::spill::Pressure;
use crate::timing::Timer;
use dream_base::FxHashMap;
use dream_cpu::{Cpu, Kind, Width};
use dream_cpu::pipeline::{cycles_once, cycles_per_iteration};
use dream_ir::{AliasId, classes_disjoint};
use std::cmp::Reverse;
use std::ops::Range;

const LARGEST_BLOCK: usize = 4096;
const MOST_CLASSES: usize = 16;
const WORTH_REGISTERS: f64 = 0.98;
const WORTH_SPILLS: f64 = 0.95;
const MOST_COMPARED: usize = 16;
const KIN_DEPTH: u32 = 4;
const SINK_WINDOW: u32 = 48;
const PAIR_WINDOW: usize = 24;
const SLOW_TURN: u32 = 4;
const LONGEST_TURN: usize = 8;
const TURNS_AHEAD: usize = 3;
const BALANCED_BLOCK: std::ops::RangeInclusive<usize> = 48..=1024;

#[derive(Clone, Copy)]
struct Unit {
    from: u32,
    to: u32,
}

impl Unit {
    fn defines<M: Machine>(&self, f: &MFunc<M>, insts: &[MInst<M>], v: VReg) -> bool {
        insts[self.from as usize..self.to as usize].iter().any(|i| f.opnds(i)[..i.ndefs as usize].iter().any(|o| o.v == v))
    }
    fn operands<'a, M: Machine>(&self, f: &'a MFunc<M>, insts: &'a [MInst<M>]) -> impl Iterator<Item = VReg> + 'a {
        insts[self.from as usize..self.to as usize].iter().flat_map(|i| f.opnds(i)[i.ndefs as usize..].iter().map(|o| o.v)).filter(|v| !f.vregs[*v].is_remat())
    }
}

struct Scheduler<M: Machine> {
    stamp: Vec<u32>,
    epoch: u32,
    def_unit: Vec<u32>,
    out: Vec<MInst<M>>,
}

pub fn schedule<M: Machine>(f: &mut MFunc<M>, fl: &Flow, live: &Live, pressure: &Pressure, cpu: &Cpu, small: bool) -> bool {
    let nv = f.vregs.len();
    let mut s = Scheduler { stamp: vec![0; nv], epoch: 0, def_unit: vec![u32::MAX; nv], out: vec![] };
    let mut changed = false;
    let most = f.pressure();
    for b in f.blocks.ids() {
        let p = pressure.block[b.0 as usize];
        let relieved = (0..CLASSES).any(|c| p[c] > most[c]) && s.relieve(f, live, b, p, fl.depth(b));
        changed |= relieved;
        if relieved && fl.depth(b) > 0 && !small {
            let p = s.pressure_of(f, live, b);
            changed |= s.balance(f, live, b, p, cpu, fl.depth(b), small);
        } else if !relieved && (fl.depth(b) > 0 || f.blocks[b].freq >= 0.9) {
            changed |= s.balance(f, live, b, p, cpu, fl.depth(b), small);
        }
        changed |= s.sink_steps(f, live, b);
    }
    let mut parents = vec![false; fl.loops.len()];
    fl.loops.iter().filter(|l| l.parent != NO_LOOP).for_each(|l| parents[l.parent as usize] = true);
    for (l, _) in fl.loops.iter().zip(&parents).filter(|(_, parent)| !**parent) {
        changed |= s.follow_recurrence(f, live, l, cpu);
    }
    for b in f.blocks.ids().filter(|_| M::PAIRS_ACCESSES) {
        changed |= s.draw_together(f, live, b, fl.depth(b));
    }
    changed
}

fn turn_of<M: Machine>(f: &MFunc<M>, l: &LoopSpan) -> Option<Vec<MBlock>> {
    let mut turn = vec![MBlock(l.start)];
    loop {
        let mut stays = f.succs[f.blocks[*turn.last().unwrap()].succs].iter().filter(|s| (l.start..=l.end).contains(&s.block.0));
        let (next, other) = (stays.next()?, stays.next());
        if other.is_some() {
            return None;
        }
        if next.block == turn[0] {
            return Some(turn);
        }
        if !next.args.is_empty() || turn.len() == LONGEST_TURN {
            return None;
        }
        turn.push(next.block);
    }
}

type Height = (u32, u32);

fn heights_around<M: Machine>(f: &MFunc<M>, insts: &[MInst<M>], us: &[Unit], carried: &[(VReg, VReg)], cpu: &Cpu) -> (Vec<Height>, u32) {
    let mut height = vec![(0, 0); us.len()];
    let mut needed: FxHashMap<VReg, Height> = FxHashMap::default();
    let (mut top, mut growth) = (0, 0);
    for _ in 0..TURNS_AHEAD {
        needed = carried.iter().filter_map(|(p, a)| needed.get(p).map(|h| (*a, *h))).collect();
        for (u, h) in us.iter().zip(&mut height).rev() {
            let own = &insts[u.from as usize..u.to as usize];
            let after = own.iter().flat_map(|i| &f.opnds(i)[..i.ndefs as usize]).filter_map(|o| needed.get(&o.v)).max();
            let (longest, waiting) = after.copied().unwrap_or_default();
            *h = (own.iter().map(|i| M::latency(i, cpu)).sum::<u32>().max(1) + longest, waiting);
            for v in u.operands(f, insts) {
                let n = needed.entry(v).or_default();
                *n = if n.0 == h.0 { (n.0, n.1 + 1) } else { (*n).max((h.0, 1)) };
            }
        }
        let now = height.iter().map(|h| h.0).max().unwrap_or(0);
        (growth, top) = (now - top, now);
    }
    (height, growth)
}

fn live_out<M: Machine>(f: &MFunc<M>, live: &Live, b: MBlock, mut each: impl FnMut(VReg)) {
    for s in &f.succs[f.blocks[b].succs] {
        live.at(s.block).iter().for_each(|l| each(l.v));
        f.regs[s.args].iter().for_each(|a| each(*a));
    }
}

fn units<M: Machine>(insts: &[MInst<M>]) -> Vec<Unit> {
    let mut out: Vec<Unit> = Vec::with_capacity(insts.len());
    for (i, ins) in insts.iter().enumerate() {
        let i = i as u32;
        let mut from = i;
        if ins.reads_flags() {
            let producer = (0..i).rev().find(|&j| insts[j as usize].writes_flags()).unwrap_or(0);
            while let Some(u) = out.last().filter(|u| u.to > producer) {
                from = u.from;
                out.pop();
            }
        }
        out.push(Unit { from, to: i + 1 });
    }
    out
}

struct Before {
    start: Vec<u32>,
    list: Vec<u32>,
}
impl std::ops::Index<usize> for Before {
    type Output = [u32];
    fn index(&self, u: usize) -> &[u32] {
        &self.list[self.start[u] as usize..self.start[u + 1] as usize]
    }
}

struct Memory {
    classes: Vec<(AliasId, usize)>,
    count: usize,
}
impl Memory {
    fn of<M: Machine>(f: &MFunc<M>, insts: &[MInst<M>], depth: u32) -> Memory {
        let mut classes: Vec<(AliasId, usize)> = vec![];
        for i in insts.iter().filter(|i| i.alias.is_some()) {
            if classes.iter().any(|c| c.0 == i.alias) {
                continue;
            }
            if classes.len() == MOST_CLASSES {
                return Memory { classes: vec![], count: 1 };
            }
            let own = classes.len();
            let met: Vec<usize> = classes.iter().filter(|c| !classes_disjoint(&f.alias, c.0, i.alias, depth)).map(|c| c.1).collect();
            classes.iter_mut().filter(|c| met.contains(&c.1)).for_each(|c| c.1 = own);
            classes.push((i.alias, own));
        }
        let count = classes.len().max(1);
        Memory { classes, count }
    }
    fn touched<M: Machine>(&self, i: &MInst<M>, e: &Effects) -> Range<usize> {
        match self.classes.iter().find(|c| c.0 == i.alias) {
            Some(&(_, k)) if !e.barrier => k..k + 1,
            _ => 0..self.count,
        }
    }
}

impl<M: Machine> Scheduler<M> {
    fn next_epoch(&mut self) -> u32 {
        self.epoch += 1;
        self.epoch
    }

    fn sink_steps(&mut self, f: &mut MFunc<M>, live: &Live, b: MBlock) -> bool {
        let range = f.blocks[b].insts.clone();
        let alive = self.next_epoch();
        live_out(f, live, b, |v| self.stamp[v.0 as usize] = alive);
        let mut changed = false;
        for i in range.clone().rev() {
            let ins = f.insts[i as usize];
            if !M::steps(&ins) || ins.has(MInst::<M>::FLAGS_USED) {
                continue;
            }
            let &[Opnd { v: d, .. }, Opnd { v: s, .. }, ..] = f.opnds(&ins) else { continue };
            if d == s || self.stamp[s.0 as usize] == alive || f.vregs[s].is_remat() {
                continue;
            }
            let mut last = None;
            let mut end = i + 1;
            while end < range.end.min(i + SINK_WINDOW) {
                let next = &f.insts[end as usize];
                let ops = f.opnds(next);
                if ops.iter().any(|o| o.v == d) || next.is_term() {
                    break;
                }
                if ops.iter().any(|o| o.v == s) {
                    last = Some(end);
                }
                end += 1;
            }
            let used_after = |j: u32| f.insts[j as usize..range.end as usize].iter().take(SINK_WINDOW as usize).any(|n| f.opnds(n).iter().any(|o| o.v == s));
            let flags_after = |j: u32| f.insts[j as usize + 1..range.end as usize].iter().find(|n| n.reads_flags() || n.writes_flags()).is_some_and(|n| n.reads_flags());
            let Some(target) = last.filter(|_| !used_after(end)).and_then(|last| (last..end).find(|j| !flags_after(*j))) else { continue };
            f.insts[i as usize..=target as usize].rotate_left(1);
            changed = true;
        }
        changed
    }

    fn draw_together(&mut self, f: &mut MFunc<M>, live: &Live, b: MBlock, depth: u32) -> bool {
        let range = f.blocks[b].insts.clone();
        let insts = &f.insts[range.start as usize..range.end as usize];
        let mut order: Vec<u32> = (0..insts.len() as u32).collect();
        let mut free: Vec<bool> = insts.iter().map(M::accesses_memory).collect();
        if free.iter().filter(|x| **x).count() < 2 {
            return false;
        }
        let memory = Memory::of(f, insts, depth);
        let place = |i: &MInst<M>| (i.mbase != NO_OPND && i.mindex == NO_OPND && i.msym == MSym::None).then(|| f.opnds(i)[i.mbase as usize].v);
        let defines = |a: &MInst<M>, b: &MInst<M>| f.opnds(a)[..a.ndefs as usize].iter().any(|d| f.opnds(b).iter().any(|o| o.v == d.v));
        let meet = |a: &MInst<M>, b: &MInst<M>| {
            let (x, y) = (M::effects(a), M::effects(b));
            let (m, n) = (memory.touched(a, &x), memory.touched(b, &y));
            let apart = || place(a).is_some_and(|p| place(b) == Some(p)) && !(-(b.size as i64) + 1..a.size as i64).contains(&(b.disp as i64 - a.disp as i64));
            let touch = (x.writes && (y.reads || y.writes) || x.reads && y.writes) && m.start < n.end && n.start < m.end && !apart();
            x.barrier || y.barrier || touch || defines(a, b) || defines(b, a)
        };
        let mut changed = false;
        for j in 1..insts.len() {
            let late = order[j] as usize;
            if !free[late] {
                continue;
            }
            let Some(i) = (j.saturating_sub(PAIR_WINDOW)..j).rev().find(|i| free[order[*i] as usize] && M::may_be_one(f, &insts[order[*i] as usize], &insts[late])) else { continue };
            let early = order[i] as usize;
            let between = || order[i + 1..j].iter().map(|k| &insts[*k as usize]);
            if meet(&insts[early], &insts[late]) {
                continue;
            }
            if !between().any(|k| meet(k, &insts[late])) {
                order[i + 1..=j].rotate_right(1);
            } else if !between().any(|k| meet(&insts[early], k)) {
                order[i..j].rotate_left(1);
            } else {
                continue;
            }
            (free[early], free[late]) = (false, false);
            changed |= i + 1 != j;
        }
        if !changed {
            return false;
        }
        let kept: Vec<u32> = (0..insts.len() as u32).collect();
        let most = f.pressure();
        let (after, before) = (self.peak(f, live, b, &order, range.start), self.peak(f, live, b, &kept, range.start));
        if (f.classes()).any(|c| after[c] > most[c].max(before[c])) {
            return false;
        }
        self.out.clear();
        self.out.extend(order.iter().map(|i| insts[*i as usize]));
        f.insts[range.start as usize..range.end as usize].copy_from_slice(&self.out);
        true
    }

    fn graph(&mut self, f: &MFunc<M>, insts: &[MInst<M>], us: &[Unit], depth: u32) -> (Before, Vec<u32>) {
        let n = us.len();
        let mut preds = Before { start: Vec::with_capacity(n + 1), list: Vec::with_capacity(2 * n) };
        let mut waiting = vec![0u32; n];
        let memory = Memory::of(f, insts, depth);
        let mut last_barrier = u32::MAX;
        let mut last_write = vec![u32::MAX; memory.count];
        let mut reads: Vec<Vec<u32>> = vec![vec![]; memory.count];
        let defs = self.next_epoch();
        for (u, unit) in us.iter().enumerate() {
            let me = u as u32;
            let own = preds.list.len();
            preds.start.push(own as u32);
            let mut e = Effects { reads: false, writes: false, barrier: false };
            let mut touched = memory.count..0;
            let mut on = |p: u32| {
                if p != u32::MAX && p != me && !preds.list[own..].contains(&p) {
                    preds.list.push(p);
                    waiting[p as usize] += 1;
                }
            };
            for ins in &insts[unit.from as usize..unit.to as usize] {
                let x = M::effects(ins);
                let x = Effects { barrier: x.barrier || ins.is_term(), ..x };
                if x.reads || x.writes || x.barrier {
                    let t = memory.touched(ins, &x);
                    touched = touched.start.min(t.start)..touched.end.max(t.end);
                }
                e = Effects { reads: e.reads | x.reads, writes: e.writes | x.writes, barrier: e.barrier | x.barrier };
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
            if insts[0].op == M::Op::ARGS {
                on(0);
            }
            if !touched.is_empty() {
                on(last_barrier);
            }
            for k in touched {
                on(last_write[k]);
                if e.writes || e.barrier {
                    reads[k].drain(..).for_each(&mut on);
                }
                if e.writes {
                    last_write[k] = me;
                }
                if e.reads {
                    reads[k].push(me);
                }
            }
            if e.barrier {
                last_barrier = me;
            }
        }
        for u in 0..n - 1 {
            if waiting[u] == 0 {
                preds.list.push(u as u32);
                waiting[u] += 1;
            }
        }
        preds.start.push(preds.list.len() as u32);
        (preds, waiting)
    }

    fn balance(&mut self, f: &mut MFunc<M>, live: &Live, b: MBlock, before: [u32; CLASSES], cpu: &Cpu, depth: u32, small: bool) -> bool {
        let most = f.pressure();
        let range = f.blocks[b].insts.clone();
        let insts = &f.insts[range.start as usize..range.end as usize];
        if !BALANCED_BLOCK.contains(&insts.len()) || insts.iter().any(|i| i.op.is_call() || i.op.is_machine() || i.op == M::Op::SYSCALL) {
            return false;
        }
        let mut timer = Timer::new(f, cpu);
        let carried = timer.loop_body(b);
        let time = |body: &_| if carried.is_some() { cycles_per_iteration(cpu, body) } else { cycles_once(cpu, body) as f64 };
        let us = units(insts);
        let n = us.len();
        let (preds, _) = self.graph(f, insts, &us, depth);
        let inside = |u: usize| us[u].from as usize..us[u].to as usize;
        let slow: Vec<u32> = (0..n).map(|u| insts[inside(u)].iter().map(|i| M::latency(i, cpu)).sum::<u32>().max(1)).collect();
        let mut height = slow.clone();
        let mut left = vec![0u32; n];
        let mut succs: Vec<Vec<u32>> = vec![vec![]; n];
        for u in (0..n).rev() {
            for &p in &preds[u] {
                height[p as usize] = height[p as usize].max(slow[p as usize] + height[u]);
                left[u] += 1;
                succs[p as usize].push(u as u32);
            }
        }
        let mut uses = vec![0u32; f.vregs.len()];
        let count = |v: VReg, uses: &mut Vec<u32>| uses[v.0 as usize] += 1;
        insts.iter().flat_map(|i| &f.opnds(i)[i.ndefs as usize..]).for_each(|o| count(o.v, &mut uses));
        live_out(f, live, b, |v| count(v, &mut uses));
        let mut now = [0i32; CLASSES];
        let entering = self.next_epoch();
        for l in live.at(b).iter().map(|l| l.v).chain(f.regs[f.blocks[b].params].iter().copied()) {
            if self.stamp[l.0 as usize] != entering && !f.vregs[l].is_remat() && uses[l.0 as usize] > 0 {
                self.stamp[l.0 as usize] = entering;
                now[f.class(l) as usize] += 1;
            }
        }
        let mut constants = [false; CLASSES];
        insts.iter().flat_map(|i| &f.opnds(i)[i.ndefs as usize..]).filter(|o| f.vregs[o.v].is_remat()).for_each(|o| constants[f.class(o.v) as usize] = true);
        let limit: [i32; CLASSES] = std::array::from_fn(|c| (most[c] - constants[c] as u32).max(before[c]) as i32);
        let arranged = |limit: [i32; CLASSES]| {
            let (mut uses, mut left, mut now, mut tight) = (uses.clone(), left.clone(), now, false);
            let mut starts = vec![0u32; n];
            let mut ready: Vec<u32> = (0..n as u32).filter(|u| left[*u as usize] == 0).collect();
            let (mut order, mut cycle, mut room) = (Vec::with_capacity(insts.len()), 0u32, cpu.dispatch);
            while !ready.is_empty() {
                let mut best: Option<((bool, i32, u32, u32, u32), usize, [i32; CLASSES])> = None;
                for (k, &u) in ready.iter().enumerate() {
                    let mut delta = [0i32; CLASSES];
                    for i in &insts[inside(u as usize)] {
                        let ops = f.opnds(i);
                        for (j, o) in ops.iter().enumerate() {
                            let c = f.class(o.v) as usize;
                            if j < i.ndefs as usize {
                                delta[c] += (uses[o.v.0 as usize] > 0) as i32;
                            } else if !f.vregs[o.v].is_remat() && uses[o.v.0 as usize] == 1 {
                                delta[c] -= 1;
                            }
                        }
                    }
                    let over: i32 = (f.classes()).map(|c| (now[c] + delta[c] - limit[c]).max(0)).sum();
                    let wait = starts[u as usize].saturating_sub(cycle);
                    let key = (over > 0, over, wait, u32::MAX - height[u as usize], u);
                    if best.as_ref().is_none_or(|b| key < b.0) {
                        best = Some((key, k, delta));
                    }
                }
                let (key, k, delta) = best.unwrap();
                tight |= key.0;
                let u = ready.swap_remove(k) as usize;
                (f.classes()).for_each(|c| now[c] += delta[c]);
                cycle = cycle.max(starts[u]);
                for i in inside(u) {
                    order.push(i as u32);
                    f.opnds(&insts[i])[insts[i].ndefs as usize..].iter().for_each(|o| uses[o.v.0 as usize] -= 1);
                    if room == 0 {
                        cycle += 1;
                        room = cpu.dispatch;
                    }
                    room -= 1;
                }
                for &s in &succs[u] {
                    starts[s as usize] = starts[s as usize].max(cycle + slow[u]);
                    left[s as usize] -= 1;
                    if left[s as usize] == 0 {
                        ready.push(s);
                    }
                }
            }
            debug_assert_eq!(order.len(), insts.len());
            (order, tight)
        };
        let kept: Vec<u32> = (0..insts.len() as u32).collect();
        let (first, tight) = arranged(limit);
        let mut orders = vec![first];
        if tight && !small && carried.is_some() {
            let mut any = [i32::MAX / 2; CLASSES];
            any[Class::Mask as usize] = limit[Class::Mask as usize];
            orders.push(arranged(any).0);
        }
        orders.retain(|o| *o != kept);
        if orders.is_empty() {
            return false;
        }
        let mut leaving = vec![];
        live_out(f, live, b, |v| leaving.push(v));
        let body = timer.body(insts, carried.as_deref().unwrap_or(&[]));
        let mut timed = |order: &[u32], spills: bool| if spills { time(&timer.with_spills(&body, insts, order, &leaving, most)) } else { time(&body.reordered(order)) };
        let short = (f.classes()).any(|c| before[c] > most[c]);
        let old = timed(&kept, short);
        let mut best: Option<(f64, Vec<u32>)> = None;
        for order in orders {
            let after = self.peak(f, live, b, &order, range.start);
            let tighter = (f.classes()).any(|c| after[c] > before[c].max(most[c] / 2));
            let spills = (f.classes()).any(|c| after[c] as i32 > limit[c]);
            if spills && (small || carried.is_none() || after[Class::Mask as usize] as i32 > limit[Class::Mask as usize]) {
                continue;
            }
            let new = timed(&order, (f.classes()).any(|c| after[c] > most[c]));
            let worse = new > old || tighter && new > old * WORTH_REGISTERS || (spills || short) && new > old * WORTH_SPILLS;
            if !worse && best.as_ref().is_none_or(|b| new < b.0) {
                best = Some((new, order));
            }
        }
        let Some((_, order)) = best else { return false };
        self.out.clear();
        self.out.extend(order.iter().map(|i| insts[*i as usize]));
        f.insts[range.start as usize..range.end as usize].copy_from_slice(&self.out);
        true
    }

    fn follow_recurrence(&mut self, f: &mut MFunc<M>, live: &Live, l: &LoopSpan, cpu: &Cpu) -> bool {
        let size: u32 = (l.start..=l.end).map(|b| f.blocks[MBlock(b)].insts.len() as u32).sum();
        if size as usize >= *BALANCED_BLOCK.start() {
            return false;
        }
        let Some(turn) = turn_of(f, l) else { return false };
        let ranges: Vec<Range<u32>> = turn.iter().map(|b| f.blocks[*b].insts.clone()).collect();
        let insts: Vec<MInst<M>> = ranges.iter().flat_map(|r| f.insts[r.start as usize..r.end as usize].iter().copied()).collect();
        let slow = |i: &MInst<M>| f.opnds(i).iter().any(|o| f.class(o.v) == Class::Vec) && M::latency(i, cpu) > 1;
        let busy = insts.iter().filter(|i| slow(i)).count() as u32;
        if busy < SLOW_TURN || insts.iter().any(|i| i.op.is_call() || i.op.is_machine() || i.op == M::Op::SYSCALL) {
            return false;
        }
        let latch = *turn.last().unwrap();
        let back = f.succs[f.blocks[latch].succs].iter().find(|s| s.block == turn[0]).unwrap();
        let carried: Vec<(VReg, VReg)> = f.regs[f.blocks[turn[0]].params].iter().copied().zip(f.regs[back.args].iter().copied()).collect();
        let (mut us, mut firsts, mut at) = (vec![], vec![0], 0);
        for r in &ranges {
            us.extend(units(&insts[at..at + r.len()]).iter().map(|u| Unit { from: u.from + at as u32, to: u.to + at as u32 }));
            firsts.push(us.len());
            at += r.len();
        }
        let (height, growth) = heights_around(f, &insts, &us, &carried, cpu);
        let ports = |k: Kind| cpu.cost(k, Width::B16).uses().iter().fold(0, |p, u| p | u.ports);
        let ports = (ports(Kind::FMul) | ports(Kind::FAdd)).count_ones();
        if growth < SLOW_TURN || growth * ports > busy * 4 || growth * cpu.dispatch < 2 * size {
            return false;
        }
        let most = f.pressure();
        let mut order: Vec<u32> = Vec::with_capacity(insts.len());
        let mut at = 0;
        for (k, r) in ranges.iter().enumerate() {
            let own: Vec<Unit> = us[firsts[k]..firsts[k + 1]].iter().map(|u| Unit { from: u.from - at, to: u.to - at }).collect();
            let block = &insts[at as usize..at as usize + r.len()];
            let (preds, _) = self.graph(f, block, &own, 1);
            let mut placed = vec![false; own.len()];
            for _ in 0..own.len() {
                let ready = (0..own.len()).filter(|u| !placed[*u] && preds[*u].iter().all(|p| placed[*p as usize]));
                let u = ready.max_by_key(|u| (height[firsts[k] + u], Reverse(*u))).unwrap();
                placed[u] = true;
                order.extend((own[u].from..own[u].to).map(|i| i + at));
            }
            let mine: Vec<u32> = order[at as usize..].iter().map(|i| i - at).collect();
            let kept: Vec<u32> = (0..r.len() as u32).collect();
            let (after, before) = (self.peak(f, live, turn[k], &mine, r.start), self.peak(f, live, turn[k], &kept, r.start));
            if (f.classes()).any(|c| after[c] > most[c].max(before[c])) {
                return false;
            }
            at += r.len() as u32;
        }
        let body = Timer::new(f, cpu).body(&insts, &carried);
        if order.iter().enumerate().all(|(k, i)| k as u32 == *i) || cycles_per_iteration(cpu, &body.reordered(&order)) > cycles_per_iteration(cpu, &body) {
            return false;
        }
        let places = ranges.into_iter().flatten();
        places.zip(&order).for_each(|(to, i)| f.insts[to as usize] = insts[*i as usize]);
        true
    }

    fn pressure_of(&mut self, f: &MFunc<M>, live: &Live, b: MBlock) -> [u32; CLASSES] {
        let range = f.blocks[b].insts.clone();
        let kept: Vec<u32> = (0..range.end - range.start).collect();
        self.peak(f, live, b, &kept, range.start)
    }

    fn peak(&mut self, f: &MFunc<M>, live: &Live, b: MBlock, order: &[u32], first: u32) -> [u32; CLASSES] {
        let alive = self.next_epoch();
        let mut now = [0u32; CLASSES];
        live_out(f, live, b, |v| {
            if self.stamp[v.0 as usize] != alive && !f.vregs[v].is_remat() {
                self.stamp[v.0 as usize] = alive;
                now[f.class(v) as usize] += 1;
            }
        });
        let mut max = now;
        for &i in order.iter().rev() {
            let ins = &f.insts[(first + i) as usize];
            self.step_back(f, ins, alive, &mut now, &mut max);
        }
        max
    }

    fn step_back(&mut self, f: &MFunc<M>, ins: &MInst<M>, alive: u32, now: &mut [u32; CLASSES], max: &mut [u32; CLASSES]) {
        let (d, uses) = f.opnds(ins).split_at(ins.ndefs as usize);
        let mut during = *now;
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
        for c in f.classes() {
            max[c] = max[c].max(now[c]).max(during[c]);
        }
    }

    fn distance_to_live(&self, f: &MFunc<M>, insts: &[MInst<M>], us: &[Unit], v: VReg, alive: u32, most: u32) -> u32 {
        let def = self.def_unit[v.0 as usize];
        if most == 0 || def == u32::MAX || def as usize >= us.len() || !us[def as usize].defines(f, insts, v) {
            return most;
        }
        let mut least = most;
        for x in us[def as usize].operands(f, insts) {
            if self.stamp[x.0 as usize] == alive {
                return 0;
            }
            least = least.min(1 + self.distance_to_live(f, insts, us, x, alive, most - 1));
        }
        least
    }

    fn relieve(&mut self, f: &mut MFunc<M>, live: &Live, b: MBlock, before: [u32; CLASSES], depth: u32) -> bool {
        let most = f.pressure();
        let range = f.blocks[b].insts.clone();
        let insts = &f.insts[range.start as usize..range.end as usize];
        if insts.len() < 4 || insts.len() > LARGEST_BLOCK {
            return false;
        }
        let us = units(insts);
        let n = us.len();
        let (preds, mut waiting) = self.graph(f, insts, &us, depth);

        let alive = self.next_epoch();
        let mut now = [0u32; CLASSES];
        live_out(f, live, b, |v| {
            if self.stamp[v.0 as usize] != alive && !f.vregs[v].is_remat() {
                self.stamp[v.0 as usize] = alive;
                now[f.class(v) as usize] += 1;
            }
        });
        let mut max = now;
        let mut ready = vec![n as u32 - 1];
        let mut order = Vec::with_capacity(n);
        let tight: [bool; CLASSES] = std::array::from_fn(|c| before[c] > most[c]);
        let mut fresh: Vec<VReg> = vec![];
        let mut equals: Vec<usize> = vec![];
        while !ready.is_empty() {
            let mut best: Option<((i32, bool, i64), usize)> = None;
            equals.clear();
            for (k, &u) in ready.iter().enumerate() {
                let mut delta = [0i32; CLASSES];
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
                let cost: i32 = (f.classes()).filter(|c| tight[*c]).map(|c| delta[c]).sum();
                let key = (cost, !closes, -(u as i64));
                if key.0 > 0 && key.1 && best.is_none_or(|b| (key.0, key.1) <= (b.0.0, b.0.1)) {
                    if best.is_some_and(|b| key.0 < b.0.0) {
                        equals.clear();
                    }
                    equals.push(k);
                }
                if best.is_none_or(|b| key < b.0) {
                    best = Some((key, k));
                }
            }
            let (key, mut chosen) = best.unwrap();
            if key.0 > 0 && key.1 && equals.len() > 1 {
                equals.sort_unstable_by_key(|k| std::cmp::Reverse(ready[*k]));
                equals.truncate(MOST_COMPARED);
                let near = |k: &usize| {
                    let operands = us[ready[*k] as usize].operands(f, insts).filter(|v| self.stamp[v.0 as usize] != alive);
                    operands.map(|v| self.distance_to_live(f, insts, &us, v, alive, KIN_DEPTH)).min().unwrap_or(KIN_DEPTH)
                };
                chosen = *equals.iter().min_by_key(|k| near(k)).unwrap();
            }
            let u = ready.swap_remove(chosen);
            order.push(u);
            for ins in insts[us[u as usize].from as usize..us[u as usize].to as usize].iter().rev() {
                self.step_back(f, ins, alive, &mut now, &mut max);
            }
            for &p in &preds[u as usize] {
                waiting[p as usize] -= 1;
                if waiting[p as usize] == 0 {
                    ready.push(p);
                }
            }
        }
        let over = |p: [u32; CLASSES]| (f.classes()).map(|c| p[c].saturating_sub(most[c])).sum::<u32>();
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
