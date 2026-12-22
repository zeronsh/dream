use crate::color::Coloring;
use crate::live::Live;
use crate::mir::*;
use crate::spill::{MEM, Plan, StoreAt};
use dream_x64::abi::{Reg, RegSet};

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

#[derive(Clone, Copy, Debug)]
pub struct Step {
    pub swap: bool,
    pub dst: Loc,
    pub src: Loc,
    pub class: Class,
    pub bytes: u8,
}

#[derive(Default)]
pub struct Allocation {
    pub loc: Vec<Loc>,
    pub steps: Vec<Step>,
    pub before: Vec<(u32, u32, u32)>,
    pub edges: Vec<(u32, u32)>,
    pub slots: Vec<u8>,
    pub used: RegSet,
}
impl Allocation {
    pub fn edge(&self, succ: u32) -> &[Step] {
        let (a, b) = self.edges[succ as usize];
        &self.steps[a as usize..b as usize]
    }
}

struct Resolver<'a> {
    f: &'a MFunc,
    p: &'a Plan,
    c: &'a Coloring,
    out: Allocation,
    slot: Vec<u32>,
    incoming: Vec<u32>,
    temp: Option<u32>,
}

pub fn resolve(f: &MFunc, live: &Live, p: &Plan, c: &Coloring) -> Allocation {
    let mut r = Resolver { f, p, c, out: Allocation { used: c.used, ..Default::default() }, slot: vec![u32::MAX; f.vregs.len()], incoming: vec![u32::MAX; f.vregs.len()], temp: None };
    for &(v, o) in &f.in_homes {
        r.incoming[v.0 as usize] = o;
    }
    r.assign_slots(live);
    r.operands();
    r.block_moves();
    r.edge_moves();
    r.out
}

pub fn slot_bytes(b: u8) -> u8 {
    b.max(8).next_power_of_two()
}

impl Resolver<'_> {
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
        let mut list: Vec<(u32, u32, VReg)> = vec![];
        for i in 0..nv {
            let v = VReg(i as u32);
            if !self.p.spilled[i] || self.incoming[i] != u32::MAX || self.f.vregs[v].is_remat() {
                continue;
            }
            let d = &self.f.blocks[live.def_block[i]].insts;
            list.push((hull[i].0.min(d.start), hull[i].1.max(d.end), v));
        }
        list.sort();
        let mut free_at: Vec<u32> = vec![];
        for (start, end, v) in list {
            let size = slot_bytes(self.f.vregs[v].bytes);
            let k = (0..free_at.len()).find(|&k| free_at[k] <= start && self.out.slots[k] == size).unwrap_or_else(|| {
                free_at.push(0);
                self.out.slots.push(size);
                free_at.len() - 1
            });
            free_at[k] = end;
            self.slot[v.0 as usize] = k as u32;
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
                    self.out.used.add(o.preg());
                    Loc::Reg(o.preg())
                } else if frag == MEM {
                    self.memory(o.v)
                } else {
                    let late = k < ins.ndefs as usize;
                    Loc::Reg(self.c.at(frag, 2 * i as u32 + late as u32))
                };
            }
            self.out.used = self.out.used.union(f.clobbers(ins));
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
                busy |= self.c.occ[2 * at as usize - 1];
            }
            if (at as usize) < n {
                busy |= self.c.occ[2 * at as usize];
            }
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
        for (b, d) in f.blocks.iter_enumerated() {
            for k in d.succs.range() {
                let s = f.succs.raw[k];
                let t = &f.blocks[s.block];
                let (end, start) = (2 * d.insts.end - 1, 2 * t.insts.start);
                let params = &f.regs[t.params];
                let args = &f.regs[s.args];
                let locate = |v: VReg| match self.p.exit[b.0 as usize].iter().find(|e| e.0 == v) {
                    Some(&(_, frag)) => Loc::Reg(self.c.at(frag, end)),
                    None => self.memory(v),
                };
                let mut group = vec![];
                for &(v, frag) in &self.p.entry[s.block.0 as usize] {
                    let src = match params.iter().position(|p| *p == v) {
                        Some(k) => args[k],
                        None => v,
                    };
                    group.push(self.step(v, Loc::Reg(self.c.at(frag, start)), locate(src)));
                }
                for (&p, &a) in params.iter().zip(args) {
                    if self.p.born_in_memory[p.0 as usize] {
                        group.push(self.step(p, self.memory(p), locate(a)));
                    }
                }
                let busy = self.c.occ[end as usize] | self.c.occ[start as usize];
                let from = self.out.steps.len() as u32;
                self.sequence(group, busy);
                self.out.edges[k] = (from, self.out.steps.len() as u32);
            }
        }
    }

    fn sequence(&mut self, mut m: Vec<Step>, busy: u32) {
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
            let all_regs = {
                let mut at = s.src;
                let mut ok = s.dst.is_reg() && s.src.is_reg();
                while at != s.dst && ok {
                    let n = m.iter().find(|x| x.dst == at).unwrap();
                    at = n.src;
                    ok &= n.src.is_reg();
                }
                ok
            };
            let free = self.p.avail.0 & !busy & 0xffff_0000;
            if all_regs && (s.class == Class::Gpr || free == 0) {
                self.out.steps.push(Step { swap: true, bytes: 32, ..s });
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
                let r = Reg(free.trailing_zeros() as u8);
                self.out.used.add(r);
                Loc::Reg(r)
            } else {
                let t = *self.temp.get_or_insert_with(|| {
                    self.out.slots.push(32);
                    self.out.slots.len() as u32 - 1
                });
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
