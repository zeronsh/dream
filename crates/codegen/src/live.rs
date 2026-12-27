use crate::flow::{Flow, NO_LOOP};
use crate::mir::*;
use crate::machine::{Machine, RegSet};

pub const FAR: u32 = 1_000_000;
pub const LOOP_EXIT: u32 = 50_000;
pub const CALL: u32 = 2_000;
pub const NEVER: u32 = u32::MAX;
const MOST_CARRIED: u32 = 256;

const MOST_WAITING_CONSTANTS: usize = 1 << 25;

#[derive(Clone, Copy, Debug)]
pub struct LiveIn {
    pub v: VReg,
    pub dist: u32,
}

#[derive(Default)]
pub struct Live {
    pub start: Vec<u32>,
    pub list: Vec<LiveIn>,
    pub def_block: Vec<MBlock>,
}
impl Live {
    pub fn at(&self, b: MBlock) -> &[LiveIn] {
        &self.list[self.start[b.0 as usize] as usize..self.start[b.0 as usize + 1] as usize]
    }
}

fn add(a: u32, b: u32) -> u32 {
    if a == NEVER { NEVER } else { (a + b).min(FAR * 100) }
}

impl Live {
    pub fn compute<M: Machine>(f: &MFunc<M>, fl: &Flow) -> Live {
        let nv = f.vregs.len();
        let nb = f.blocks.len();
        let mut def_block = vec![MBlock::NONE; nv];
        let mut uses: Vec<(VReg, MBlock)> = Vec::with_capacity(f.ops.len());
        for (b, d) in f.blocks.iter_enumerated() {
            for &p in &f.regs[d.params] {
                def_block[p.0 as usize] = b;
            }
            for i in d.insts.clone() {
                let ins = &f.insts[i as usize];
                for (k, o) in f.opnds(ins).iter().enumerate() {
                    if k < ins.ndefs as usize {
                        def_block[o.v.0 as usize] = b;
                    } else if def_block[o.v.0 as usize] != b {
                        uses.push((o.v, b));
                    }
                }
            }
            for s in &f.succs[d.succs] {
                for &a in &f.regs[s.args] {
                    if def_block[a.0 as usize] != b {
                        uses.push((a, b));
                    }
                }
            }
        }
        for &(v, _) in &f.in_homes {
            def_block[v.0 as usize] = MBlock(0);
        }
        let mut last = def_block.clone();
        for &(v, b) in &uses {
            if f.vregs[v].is_remat() {
                let (first, last) = (&mut def_block[v.0 as usize], &mut last[v.0 as usize]);
                if first.is_none() || fl.rank(b) < fl.rank(*first) {
                    *first = b;
                }
                if last.is_none() || fl.rank(b) > fl.rank(*last) {
                    *last = b;
                }
            }
        }
        for (v, first) in def_block.iter_mut().enumerate().filter(|(v, d)| f.vregs.raw[*v].is_remat() && d.is_some()) {
            *first = fl.intersect(*first, last[v]);
        }
        let mut carried = vec![0u32; fl.loops.len()];
        for v in 0..nv {
            if f.vregs.raw[v].is_remat() && def_block[v].is_some() {
                let mut d = def_block[v];
                let mut l = fl.loop_of[d];
                while l != NO_LOOP && carried[l as usize] < MOST_CARRIED {
                    carried[l as usize] += 1;
                    let lp = fl.loops[l as usize];
                    let h = MBlock(lp.start);
                    if fl.dominates(h, d) {
                        d = fl.idom[h];
                    }
                    l = lp.parent;
                }
                def_block[v] = d;
            }
        }

        let mut count = vec![0u32; nv + 1];
        for (v, _) in &uses {
            count[v.0 as usize + 1] += 1;
        }
        for i in 0..nv {
            count[i + 1] += count[i];
        }
        let mut grouped = vec![MBlock::NONE; uses.len()];
        let mut at = count.clone();
        for &(v, b) in &uses {
            grouped[at[v.0 as usize] as usize] = b;
            at[v.0 as usize] += 1;
        }
        let mut mark = vec![VReg::NONE; nb];
        let mut pairs: Vec<(MBlock, VReg)> = vec![];
        let mut work = vec![];
        let mut start = vec![0u32; nb + 1];
        let constants = (0..nv).filter(|i| f.vregs[VReg(*i as u32)].is_remat()).count();
        let too_many = constants.saturating_mul(nb) > MOST_WAITING_CONSTANTS;
        for i in 0..nv {
            let v = VReg(i as u32);
            let d = def_block[i];
            if too_many && f.vregs[v].is_remat() {
                continue;
            }
            for &b in &grouped[count[i] as usize..count[i + 1] as usize] {
                if b != d && mark[b.0 as usize] != v {
                    mark[b.0 as usize] = v;
                    work.push(b);
                }
                while let Some(b) = work.pop() {
                    pairs.push((b, v));
                    start[b.0 as usize + 1] += 1;
                    for &(p, _) in fl.preds(b) {
                        if p != d && mark[p.0 as usize] != v {
                            mark[p.0 as usize] = v;
                            work.push(p);
                        }
                    }
                }
            }
        }
        for i in 0..nb {
            start[i + 1] += start[i];
        }
        let mut list = vec![LiveIn { v: VReg::NONE, dist: NEVER }; pairs.len()];
        let mut at = start.clone();
        for (b, v) in pairs {
            list[at[b.0 as usize] as usize].v = v;
            at[b.0 as usize] += 1;
        }
        Live { start, list, def_block }
    }

    pub fn distances<M: Machine>(&mut self, f: &MFunc<M>, fl: &Flow) {
        let nb = f.blocks.len();
        let mut scratch = vec![NEVER; f.vregs.len()];
        let mut local = vec![NEVER; self.list.len()];
        let mut penalty = vec![[0u32; CLASSES]; nb];
        for (b, d) in f.blocks.iter_enumerated() {
            let mut touched: Vec<VReg> = vec![];
            let mut calls = [0u32; CLASSES];
            for (n, i) in d.insts.clone().enumerate() {
                let ins = &f.insts[i as usize];
                for o in &f.opnds(ins)[ins.ndefs as usize..] {
                    let s = &mut scratch[o.v.0 as usize];
                    if *s == NEVER {
                        *s = n as u32 + calls[f.class(o.v) as usize];
                        touched.push(o.v);
                    }
                }
                let c = f.clobbers(ins);
                if c.inter(M::GPRS).count() >= 8 {
                    calls[0] += CALL;
                }
                let unused = if f.high { RegSet::default() } else { M::HIGH_VECS };
                for class in [Class::Vec, Class::Mask] {
                    let all = M::registers(class).minus(unused);
                    if !all.is_empty() && all.minus(c).is_empty() {
                        calls[class as usize] += CALL;
                    }
                }
            }
            penalty[b.0 as usize] = calls;
            for s in &f.succs[d.succs] {
                for &a in &f.regs[s.args] {
                    let x = &mut scratch[a.0 as usize];
                    if *x == NEVER {
                        *x = d.insts.len() as u32 + calls[f.class(a) as usize];
                        touched.push(a);
                    }
                }
            }
            for k in self.start[b.0 as usize]..self.start[b.0 as usize + 1] {
                local[k as usize] = scratch[self.list[k as usize].v.0 as usize];
            }
            for v in touched {
                scratch[v.0 as usize] = NEVER;
            }
        }
        let deepest = fl.loops.iter().map(|l| fl.depth(MBlock(l.start))).max().unwrap_or(0);
        let mut moved = vec![false; nb];
        for round in 0..=deepest {
            if round > 0 && !moved.contains(&true) {
                break;
            }
            for i in (0..nb).rev() {
                let b = MBlock(i as u32);
                let d = &f.blocks[b];
                if round > 0 && !f.succs[d.succs].iter().any(|s| s.block <= b || moved[s.block.0 as usize]) {
                    moved[i] = false;
                    continue;
                }
                moved[i] = round == 0;
                for s in &f.succs[d.succs] {
                    let extra = LOOP_EXIT * fl.depth(b).saturating_sub(fl.depth(s.block));
                    for e in self.at(s.block) {
                        let x = &mut scratch[e.v.0 as usize];
                        *x = (*x).min(add(e.dist, extra));
                    }
                }
                let len = d.insts.len() as u32;
                for k in self.start[i]..self.start[i + 1] {
                    let k = k as usize;
                    let v = self.list[k].v;
                    let dist = if local[k] != NEVER { local[k] } else { add(scratch[v.0 as usize], len + penalty[i][f.class(v) as usize]) };
                    moved[i] |= dist != self.list[k].dist;
                    self.list[k].dist = dist;
                }
                for s in &f.succs[d.succs] {
                    for k in self.start[s.block.0 as usize]..self.start[s.block.0 as usize + 1] {
                        scratch[self.list[k as usize].v.0 as usize] = NEVER;
                    }
                }
            }
        }
    }
}
