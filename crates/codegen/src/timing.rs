use crate::flow::Flow;
use crate::mir::*;
use dream_base::{FxHashMap, FxHashSet};
use dream_cpu::pipeline::{Body, NO_CELL, cycles_per_iteration};
use dream_cpu::{Cpu, Kind, Width};

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct LoopEstimate {
    pub block: u32,
    pub cycles: f64,
    pub instructions: u32,
}

pub struct Timer<'a, M: Machine> {
    pub f: &'a MFunc<M>,
    pub cpu: &'a Cpu,
    names: Vec<u32>,
    used: Vec<VReg>,
    told: FxHashMap<VReg, u32>,
}

impl<'a, M: Machine> Timer<'a, M> {
    pub fn new(f: &'a MFunc<M>, cpu: &'a Cpu) -> Timer<'a, M> {
        Timer { f, cpu, names: vec![], used: vec![], told: FxHashMap::default() }
    }
    fn name(&mut self, v: VReg) -> u32 {
        if self.names.is_empty() {
            self.names = vec![0; self.f.vregs.len()];
        }
        let n = &mut self.names[v.0 as usize];
        if *n == 0 {
            self.used.push(v);
            *n = self.used.len() as u32;
        }
        *n
    }

    pub fn body(&mut self, insts: &[MInst<M>], carried: &[(VReg, VReg)]) -> Body {
        const FLAGS: u32 = 0;
        let mut b = Body::default();
        let defined: FxHashSet<VReg> = insts.iter().flat_map(|i| &self.f.opnds(i)[..i.ndefs as usize]).map(|o| o.v).chain(carried.iter().map(|c| c.0)).collect();
        let mut last: FxHashMap<VReg, usize> = FxHashMap::default();
        for (n, i) in insts.iter().enumerate() {
            let ops = self.f.opnds(i);
            for o in &ops[..i.ndefs as usize] {
                last.insert(o.v, n);
            }
            for o in &ops[i.ndefs as usize..] {
                last.insert(o.v, n);
            }
        }
        let ends = |v: VReg, at: usize| last.get(&v) == Some(&at) && !self.f.vregs[v].is_remat() && !carried.iter().any(|c| c.1 == v) && defined.contains(&v);
        let copied: Vec<bool> = insts
            .iter()
            .enumerate()
            .map(|(n, i)| {
                let ops = self.f.opnds(i);
                let nd = i.ndefs as usize;
                nd > 0 && ops[0].con == Con::Tied && !(0..i.nuses as usize).any(|k| ops[0].arg >> k & 1 != 0 && ends(ops[nd + k].v, n))
            })
            .collect();
        let mut cells: Vec<(VReg, VReg, i32, u8, u32, MSym)> = vec![];
        for (n, i) in insts.iter().enumerate() {
            let ops = self.f.opnds(i);
            let nd = i.ndefs as usize;
            let (mut address, mut reads, mut writes) = (vec![], vec![], vec![]);
            for (k, o) in ops.iter().enumerate() {
                let remat = self.f.vregs[o.v].is_remat();
                if k < nd {
                    writes.push(self.name(o.v));
                } else if !remat {
                    let name = self.name(o.v);
                    if k == i.mbase as usize || k == i.mindex as usize { address.push(name) } else { reads.push(name) }
                }
            }
            if i.reads_flags() {
                reads.push(FLAGS);
            }
            if i.writes_flags() {
                writes.push(FLAGS);
            }
            let fused = n > 0 && M::fuses(&insts[n - 1], i, self.cpu);
            let leads = insts.get(n + 1).is_some_and(|next| M::fuses(i, next, self.cpu));
            let (execute, load, store) = (M::cost(i, self.cpu), M::load(i, self.cpu), M::store(i, self.cpu));
            let indexed = i.mindex != NO_OPND && self.cpu.unlaminates_indexed && load.is_some() && execute.is_some_and(|c| !c.uses().is_empty());
            let own = execute.map_or(1, |c| c.slots as u32);
            let memory = if store.is_some() && load.is_some() { self.cpu.rmw_slots } else { indexed as u32 };
            let slots = if fused { 0 } else { own.max(1) + memory + copied[n] as u32 };
            let execute = if leads { execute.map(|c| self.cpu.cost(Kind::Move, Width::B16).delayed(c.latency)) } else { execute };
            b.push(execute, load, store, slots, &address, &reads, &writes);
            b.ops.last_mut().unwrap().vector = ops.iter().any(|o| self.f.class(o.v) == Class::Vec);
            if M::accesses_memory(i) {
                let place = |k: u8| if k == NO_OPND { VReg::NONE } else { ops[k as usize].v };
                let key = (place(i.mbase), place(i.mindex), i.disp, i.mscale, i.mtarget, i.msym);
                let cell = cells.iter().position(|c| *c == key).unwrap_or_else(|| {
                    cells.push(key);
                    cells.len() - 1
                });
                let op = b.ops.last_mut().unwrap();
                op.cell = cell as u32;
                op.forward = self.cpu.store_forward[M::accesses_vector(i) as usize];
            }
        }
        for (cell, key) in cells.iter().enumerate() {
            let moves = [key.0, key.1].iter().any(|v| carried.iter().any(|c| c.0 == *v) || insts.iter().any(|i| self.f.opnds(i)[..i.ndefs as usize].iter().any(|o| o.v == *v)));
            if moves {
                b.ops.iter_mut().filter(|o| o.cell == cell as u32).for_each(|o| o.cell = NO_CELL);
            }
        }
        b.cells = cells.len() as u32;
        b.carried = carried.iter().filter(|c| !self.f.vregs[c.1].is_remat()).map(|c| (self.name(c.0), self.name(c.1))).collect();
        b.names = self.used.len() as u32 + 1;
        self.told = self.used.iter().map(|v| (*v, self.names[v.0 as usize])).collect();
        self.used.drain(..).for_each(|v| self.names[v.0 as usize] = 0);
        b
    }

    pub fn with_spills(&mut self, body: &Body, insts: &[MInst<M>], order: &[u32], leaving: &[VReg], most: [u32; CLASSES]) -> Body {
        const AFTER: u32 = u32::MAX - 1;
        const NEVER: u32 = u32::MAX;
        let f = self.f;
        let mut uses: FxHashMap<VReg, Vec<u32>> = FxHashMap::default();
        for (at, i) in order.iter().enumerate() {
            let i = &insts[*i as usize];
            for o in f.opnds(i)[i.ndefs as usize..].iter().filter(|o| !f.vregs[o.v].is_remat()) {
                uses.entry(o.v).or_default().push(at as u32);
            }
        }
        leaving.iter().filter(|v| !f.vregs[**v].is_remat()).for_each(|v| uses.entry(*v).or_default().push(AFTER));
        let next = |v: VReg, at: u32| uses.get(&v).and_then(|u| u.get(u.partition_point(|x| *x < at))).copied().unwrap_or(NEVER);
        let defined: FxHashSet<VReg> = insts.iter().flat_map(|i| &f.opnds(i)[..i.ndefs as usize]).map(|o| o.v).collect();
        let mut held: [Vec<VReg>; CLASSES] = Default::default();
        let mut entering: Vec<(u32, VReg)> = uses.keys().filter(|v| !defined.contains(v)).map(|v| (next(*v, 0), *v)).collect();
        entering.sort_unstable();
        let mut cells: FxHashMap<VReg, u32> = FxHashMap::default();
        let mut out = body.reordered(&[]);
        for (_, v) in entering {
            let c = f.class(v) as usize;
            if (held[c].len() as u32) < most[c] {
                held[c].push(v);
            } else {
                cells.insert(v, NO_CELL);
            }
        }
        for (at, i) in order.iter().enumerate() {
            let at = at as u32;
            let ins = &insts[*i as usize];
            let ops = f.opnds(ins);
            let nd = ins.ndefs as usize;
            for (k, o) in ops.iter().enumerate().skip(nd).chain(ops.iter().enumerate().take(nd)) {
                let c = f.class(o.v) as usize;
                if f.vregs[o.v].is_remat() || held[c].contains(&o.v) {
                    continue;
                }
                if k == nd || k < nd {
                    held[c].retain(|v| next(*v, at + (k < nd) as u32) != NEVER);
                }
                let vector = f.class(o.v) == Class::Vec;
                let width = if vector { Width::of_bytes(f.vregs[o.v].bytes as u32) } else { Width::B16 };
                if held[c].len() as u32 >= most[c] {
                    let farthest = held[c].iter().enumerate().filter(|(_, v)| !ops.iter().any(|o| o.v == **v)).max_by_key(|(_, v)| next(**v, at));
                    if let Some((h, &v)) = farthest {
                        held[c].swap_remove(h);
                        if !cells.contains_key(&v) && next(v, at) != NEVER {
                            let cell = out.cells;
                            out.cells += 1;
                            cells.insert(v, cell);
                            if defined.contains(&v) {
                                let name: Vec<u32> = self.told.get(&v).copied().into_iter().collect();
                                let kind = if vector { Kind::VStore } else { Kind::Store };
                                out.push(None, None, Some(self.cpu.cost(kind, width)), 1, &[], &name, &[]);
                                let op = out.ops.last_mut().unwrap();
                                (op.cell, op.vector, op.forward) = (cell, vector, self.cpu.store_forward[vector as usize]);
                            }
                        }
                    }
                }
                if k >= nd {
                    let name: Vec<u32> = self.told.get(&o.v).copied().into_iter().collect();
                    out.push(None, Some(self.cpu.load(vector.then_some(width))), None, 1, &[], &[], &name);
                    let op = out.ops.last_mut().unwrap();
                    (op.cell, op.vector) = (cells.get(&o.v).copied().unwrap_or(NO_CELL), vector);
                }
                held[c].push(o.v);
            }
            out.append(body, *i);
        }
        out
    }

    pub fn loop_body(&mut self, block: MBlock) -> Option<Vec<(VReg, VReg)>> {
        let d = &self.f.blocks[block];
        let back = self.f.succs[d.succs].iter().find(|s| s.block == block)?;
        Some(self.f.regs[d.params].iter().copied().zip(self.f.regs[back.args].iter().copied()).collect())
    }
}

pub fn estimate<M: Machine>(f: &MFunc<M>, fl: &Flow, cpu: &Cpu) -> Vec<LoopEstimate> {
    let mut t = Timer::new(f, cpu);
    let mut out = vec![];
    for l in &fl.loops {
        if l.start != l.end {
            continue;
        }
        let Some(carried) = t.loop_body(MBlock(l.start)) else { continue };
        let insts = &f.insts[f.blocks[MBlock(l.start)].insts.start as usize..f.blocks[MBlock(l.start)].insts.end as usize];
        let body = t.body(insts, &carried);
        out.push(LoopEstimate { block: l.start, cycles: cycles_per_iteration(cpu, &body), instructions: insts.len() as u32 });
    }
    out
}
