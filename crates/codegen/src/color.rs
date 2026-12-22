use crate::flow::{Flow, NO_LOOP};
use crate::frame::quiet_blocks;
use crate::mir::*;
use crate::spill::{Frag, MEM, Plan};
use dream_x64::abi::{CALLEE_SAVED, Reg, RegSet};

#[derive(Clone, Copy, Debug)]
pub struct Piece {
    pub frag: u32,
    pub start: u32,
    pub end: u32,
    pub reg: Reg,
}

#[derive(Default)]
pub struct Coloring {
    pub reg: Vec<u8>,
    pub pieces: Vec<Piece>,
    pub occ: Vec<u32>,
    pub used: RegSet,
}
pub const SPLIT: u8 = 0xff;
const UNSET: u8 = 0xfe;

impl Coloring {
    pub fn at(&self, frag: u32, point: u32) -> Reg {
        let r = self.reg[frag as usize];
        if r < 32 {
            return Reg(r);
        }
        let i = self.pieces.partition_point(|p| (p.frag, p.end) <= (frag, point));
        let p = &self.pieces[i];
        debug_assert!(p.frag == frag && p.start <= point && point < p.end);
        p.reg
    }
}

#[derive(Clone, Copy)]
struct FixedUse {
    frag: u32,
    point: u32,
    points: u8,
    reg: u8,
    weight: f32,
}

struct Affinity {
    a: u32,
    b: u32,
    weight: f32,
    firm: bool,
}

struct Unit {
    frags: Vec<u32>,
    fixed: Vec<u32>,
    hot: f32,
    len: u32,
}

struct Colorer<'a> {
    f: &'a MFunc,
    fl: &'a Flow,
    p: &'a Plan,
    out: Coloring,
    parent: Vec<u32>,
    lists: Vec<Vec<u32>>,
    fixed: Vec<FixedUse>,
    links: Vec<Vec<(u32, f32)>>,
    hot: Vec<f32>,
    quiet: Option<Vec<bool>>,
    urgent: &'a [u32],
    stuck: u32,
}

fn find(p: &mut [u32], mut x: u32) -> u32 {
    while p[x as usize] != x {
        p[x as usize] = p[p[x as usize] as usize];
        x = p[x as usize];
    }
    x
}

pub const RETRIES: usize = 16;

pub fn color(f: &MFunc, fl: &Flow, p: &Plan, retries: usize) -> Option<Coloring> {
    let mut urgent = vec![];
    loop {
        match color_after(f, fl, p, &urgent) {
            Ok(c) => return Some(c),
            Err(stuck) if urgent.len() == retries || urgent.contains(&stuck) => return None,
            Err(stuck) => urgent.push(stuck),
        }
    }
}

fn color_after(f: &MFunc, fl: &Flow, p: &Plan, urgent: &[u32]) -> Result<Coloring, u32> {
    let n = p.frags.len();
    let mut c = Colorer {
        f,
        fl,
        p,
        out: Coloring { reg: vec![UNSET; n], occ: vec![0; 2 * f.insts.len()], ..Default::default() },
        parent: (0..n as u32).collect(),
        lists: (0..n as u32).map(|i| vec![i]).collect(),
        fixed: vec![],
        links: vec![vec![]; n],
        hot: vec![0.0; n],
        quiet: if p.avail.inter(CALLEE_SAVED).0 == 0 { None } else { quiet_blocks(f) },
        urgent,
        stuck: 0,
    };
    let aff = c.collect();
    c.coalesce(&aff);
    c.assign(&aff).ok_or(c.stuck)?;
    c.out.pieces.sort_by_key(|p| (p.frag, p.start));
    Ok(c.out)
}

impl Colorer<'_> {
    fn frag(&self, i: u32) -> &Frag {
        &self.p.frags[i as usize]
    }

    fn collect(&mut self) -> Vec<Affinity> {
        let f = self.f;
        let mut aff = vec![];
        for d in f.blocks.iter() {
            let w = d.freq;
            for i in d.insts.clone() {
                let ins = &f.insts[i as usize];
                let nd = ins.ndefs as usize;
                let ops = f.opnds(ins);
                let base = ins.ops as usize;
                let clobbers = f.clobbers(ins).0;
                self.out.occ[2 * i as usize + 1] |= clobbers;
                for (k, o) in ops.iter().enumerate() {
                    let frag = self.p.op_frag[base + k];
                    if frag != MEM {
                        self.hot[frag as usize] = w;
                    }
                    if o.con == Con::Fixed {
                        let bit = 1u32 << o.arg;
                        let (point, points) = match (k < nd, o.flags) {
                            (true, fl) if fl & Opnd::EARLY != 0 => (2 * i, 2),
                            (true, _) => (2 * i + 1, 1),
                            (false, fl) if fl & Opnd::LATE != 0 => (2 * i, 2),
                            _ => (2 * i, 1),
                        };
                        for q in point..point + points as u32 {
                            self.out.occ[q as usize] |= bit;
                        }
                        self.fixed.push(FixedUse { frag, point, points, reg: o.arg, weight: w });
                    }
                }
                for (k, o) in ops[..nd].iter().enumerate() {
                    if o.con == Con::Tied {
                        let each = 0.9 / o.arg.count_ones() as f32;
                        for j in 0..ins.nuses as usize {
                            if o.arg >> j & 1 != 0 && self.p.op_frag[base + nd + j] != MEM {
                                aff.push(Affinity { a: self.p.op_frag[base + nd + j], b: self.p.op_frag[base + k], weight: w * each, firm: true });
                            }
                        }
                    }
                }
                if matches!(ins.op, Op::Copy | Op::Add | Op::AddImm) && nd == 1 {
                    for j in 0..ins.nuses as usize {
                        let u = self.p.op_frag[base + 1 + j];
                        if u != MEM && ops[0].con == Con::Reg {
                            aff.push(Affinity { a: u, b: self.p.op_frag[base], weight: if ins.op == Op::Copy { w } else { w * 0.3 }, firm: ins.op == Op::Copy });
                        }
                    }
                }
            }
        }
        for (b, d) in f.blocks.iter_enumerated() {
            for s in &f.succs[d.succs] {
                let w = d.freq * s.prob;
                let from = &self.p.exit[b.0 as usize];
                let to = &self.p.entry[s.block.0 as usize];
                let params = &f.regs[f.blocks[s.block].params];
                for &(v, t) in to {
                    let src = match params.iter().position(|p| *p == v) {
                        Some(k) => f.regs[s.args][k],
                        None => v,
                    };
                    if let Some(&(_, a)) = from.iter().find(|e| e.0 == src) {
                        self.hot[a as usize] = self.hot[a as usize].max(if src == v { 0.0 } else { w });
                        aff.push(Affinity { a, b: t, weight: if src == v { w * 1.1 } else { w }, firm: true });
                    }
                }
            }
        }
        aff
    }

    fn overlaps(&self, a: u32, b: u32) -> bool {
        let (x, y) = (&self.lists[a as usize], &self.lists[b as usize]);
        let (x, y) = if x.len() <= y.len() { (x, y) } else { (y, x) };
        if y.len() > 8 * x.len() {
            return x.iter().any(|&i| {
                let r = self.frag(i);
                let k = y.partition_point(|&j| self.frag(j).end <= r.start);
                y.get(k).is_some_and(|&j| self.frag(j).start < r.end)
            });
        }
        let (mut i, mut j) = (0, 0);
        while i < x.len() && j < y.len() {
            let (r, s) = (self.frag(x[i]), self.frag(y[j]));
            if r.end <= s.start {
                i += 1;
            } else if s.end <= r.start {
                j += 1;
            } else {
                return true;
            }
        }
        false
    }

    fn coalesce(&mut self, aff: &[Affinity]) {
        let mut order: Vec<u32> = (0..aff.len() as u32).filter(|i| aff[*i as usize].firm).collect();
        order.sort_by(|a, b| aff[*b as usize].weight.total_cmp(&aff[*a as usize].weight));
        for i in order {
            let a = &aff[i as usize];
            let (x, y) = (find(&mut self.parent, a.a), find(&mut self.parent, a.b));
            if x == y || self.urgent.contains(&a.a) || self.urgent.contains(&a.b) || self.overlaps(x, y) {
                continue;
            }
            let (x, y) = if self.lists[x as usize].len() >= self.lists[y as usize].len() { (x, y) } else { (y, x) };
            let small = std::mem::take(&mut self.lists[y as usize]);
            self.parent[y as usize] = x;
            let mut big = std::mem::take(&mut self.lists[x as usize]);
            let frags = &self.p.frags;
            let key = |i: u32| (frags[i as usize].start, frags[i as usize].end, i);
            if small.len() * 8 < big.len() {
                for s in small {
                    let k = big.partition_point(|&j| key(j) < key(s));
                    big.insert(k, s);
                }
            } else {
                big.extend(small);
                big.sort_unstable_by_key(|&i| key(i));
            }
            self.lists[x as usize] = big;
        }
    }

    fn assign(&mut self, aff: &[Affinity]) -> Option<()> {
        for a in aff {
            let (x, y) = (find(&mut self.parent, a.a), find(&mut self.parent, a.b));
            if x != y {
                self.links[a.a as usize].push((a.b, a.weight));
                self.links[a.b as usize].push((a.a, a.weight));
            }
        }
        let n = self.p.frags.len();
        let mut hot = vec![0.0f32; n];
        for i in 0..n as u32 {
            let r = find(&mut self.parent, i) as usize;
            hot[r] = hot[r].max(self.hot[i as usize]);
        }
        let mut fixed_of: Vec<Vec<u32>> = vec![vec![]; n];
        for k in 0..self.fixed.len() {
            let fr = self.fixed[k].frag;
            if fr != MEM {
                let r = find(&mut self.parent, fr);
                fixed_of[r as usize].push(k as u32);
            }
        }
        let mut units: Vec<Unit> = vec![];
        for i in 0..n {
            if self.parent[i] == i as u32 {
                let frags = std::mem::take(&mut self.lists[i]);
                let len = frags.iter().map(|&j| self.frag(j).end - self.frag(j).start).sum();
                units.push(Unit { frags, fixed: std::mem::take(&mut fixed_of[i]), hot: hot[i], len });
            }
        }
        let bucket = |x: f32| (x.max(1e-6).log2() * 0.5).round() as i32;
        units.sort_by(|a, b| (bucket(b.hot), b.len).cmp(&(bucket(a.hot), a.len)).then(a.frags[0].cmp(&b.frags[0])));
        let (urgent, units): (Vec<Unit>, Vec<Unit>) = units.into_iter().partition(|u| self.urgent.contains(&u.frags[0]));
        for u in urgent {
            if !self.place(&u.frags, &u.fixed) {
                self.split(&u.frags, &u.fixed, NO_LOOP)?;
            }
        }
        let mut failed = vec![];
        for u in units {
            if !self.place(&u.frags, &u.fixed) {
                failed.push(u);
            }
        }
        for u in failed {
            self.split(&u.frags, &u.fixed, NO_LOOP)?;
        }
        Some(())
    }

    fn busy(&self, a: u32, b: u32) -> u32 {
        self.out.occ[a as usize..b as usize].iter().fold(0, |m, o| m | o)
    }
    fn occupy(&mut self, a: u32, b: u32, r: Reg) {
        for o in &mut self.out.occ[a as usize..b as usize] {
            *o |= 1 << r.0;
        }
        self.out.used.add(r);
    }

    fn exempt(&mut self, frags: &[u32], fixed: &[u32], on: bool) {
        for &k in fixed {
            let x = self.fixed[k as usize];
            if x.frag == MEM {
                continue;
            }
            let v = self.frag(x.frag).v;
            for q in x.point..x.point + x.points as u32 {
                let i = frags.partition_point(|&j| self.frag(j).end <= q);
                let other = frags.get(i).is_some_and(|&j| self.frag(j).start <= q && self.frag(j).v != v);
                if !other {
                    let bit = 1u32 << x.reg;
                    if on {
                        self.out.occ[q as usize] &= !bit;
                    } else {
                        self.out.occ[q as usize] |= bit;
                    }
                }
            }
        }
    }

    fn class_mask(&self, frag: u32) -> u32 {
        let c = self.f.class(self.frag(frag).v);
        self.p.avail.0 & if c == Class::Gpr { 0xffff } else { 0xffff_0000 }
    }

    fn free_mask(&mut self, frags: &[u32], fixed: &[u32]) -> u32 {
        self.exempt(frags, fixed, true);
        let mut m = 0;
        let want = self.class_mask(frags[0]);
        for &i in frags {
            let fr = *self.frag(i);
            m |= self.busy(fr.start, fr.end);
            if m & want == want {
                break;
            }
        }
        self.exempt(frags, fixed, false);
        want & !m
    }

    fn choose(&self, frags: &[u32], fixed: &[u32], free: u32) -> Reg {
        let mut score = [0.0f32; 32];
        for &k in fixed {
            let x = &self.fixed[k as usize];
            score[x.reg as usize] += x.weight;
        }
        for &i in frags {
            for &(j, w) in &self.links[i as usize] {
                let r = self.out.reg[j as usize];
                if r < 32 {
                    score[r as usize] += w;
                }
            }
        }
        if frags.first().is_some_and(|&i| Some(self.frag(i).v) == self.f.ctx) {
            score[Reg::R15.0 as usize] += 3.0;
        }
        const ORDER: [u8; 32] = [0, 1, 2, 6, 7, 8, 9, 10, 11, 3, 5, 14, 12, 13, 15, 4, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31];
        let mut best = (f32::NEG_INFINITY, Reg(0));
        for r in ORDER {
            if free >> r & 1 == 0 {
                continue;
            }
            let mut s = score[r as usize];
            if CALLEE_SAVED.has(Reg(r)) {
                s -= if self.out.used.has(Reg(r)) { 0.001 } else { 2.0 };
            }
            if s > best.0 {
                best = (s, Reg(r));
            }
        }
        best.1
    }

    fn place(&mut self, frags: &[u32], fixed: &[u32]) -> bool {
        let free = self.free_mask(frags, fixed);
        if free == 0 {
            return false;
        }
        let r = self.choose(frags, fixed, free);
        if CALLEE_SAVED.has(r) && self.leave_quiet_blocks(frags, fixed, free) {
            return true;
        }
        self.settle(frags, r);
        true
    }

    fn settle(&mut self, frags: &[u32], r: Reg) {
        for &i in frags {
            let fr = *self.frag(i);
            self.occupy(fr.start, fr.end, r);
            self.out.reg[i as usize] = r.0;
        }
    }

    fn leave_quiet_blocks(&mut self, frags: &[u32], fixed: &[u32], free: u32) -> bool {
        let Some(quiet) = &self.quiet else { return false };
        let (calm, rest): (Vec<u32>, Vec<u32>) = frags.iter().partition(|&&i| quiet[self.frag(i).block.0 as usize]);
        if calm.is_empty() || rest.is_empty() || self.frag(frags[0]).v == self.f.ctx.unwrap_or(VReg::NONE) {
            return false;
        }
        let calm_fixed = self.fixed_in(&calm, fixed);
        let scratch = self.free_mask(&calm, &calm_fixed) & !CALLEE_SAVED.0;
        if scratch == 0 {
            return false;
        }
        let r = self.choose(&calm, &calm_fixed, scratch);
        self.settle(&calm, r);
        let rest_fixed = self.fixed_in(&rest, fixed);
        let r = self.choose(&rest, &rest_fixed, free);
        self.settle(&rest, r);
        true
    }

    fn fixed_in(&self, frags: &[u32], fixed: &[u32]) -> Vec<u32> {
        fixed.iter().copied().filter(|&k| frags.contains(&self.fixed[k as usize].frag)).collect()
    }

    fn split(&mut self, frags: &[u32], fixed: &[u32], level: u32) -> Option<()> {
        let mut groups: Vec<(u32, Vec<u32>)> = vec![];
        for &i in frags {
            let mut l = self.fl.loop_of[self.frag(i).block];
            while l != level && l != NO_LOOP && self.fl.loops[l as usize].parent != level {
                l = self.fl.loops[l as usize].parent;
            }
            match groups.iter_mut().find(|g| g.0 == l) {
                Some(g) => g.1.push(i),
                None => groups.push((l, vec![i])),
            }
        }
        groups.sort_by_key(|g| g.0 == level);
        for (l, g) in groups {
            let fx = self.fixed_in(&g, fixed);
            if self.place(&g, &fx) {
                continue;
            }
            if l != level {
                self.split(&g, &fx, l)?;
                continue;
            }
            let mut by_freq = g.clone();
            by_freq.sort_by(|a, b| self.f.blocks[self.frag(*b).block].freq.total_cmp(&self.f.blocks[self.frag(*a).block].freq));
            for i in by_freq {
                let one = [i];
                let fx = self.fixed_in(&one, fixed);
                if !self.place(&one, &fx) {
                    self.cut(i, &fx)?;
                }
            }
        }
        Some(())
    }

    fn cut(&mut self, i: u32, fixed: &[u32]) -> Option<()> {
        let fr = *self.frag(i);
        let want = self.class_mask(i);
        self.exempt(&[i], fixed, true);
        let mut pieces = vec![];
        let mut at = fr.start;
        let mut ok = true;
        while at < fr.end {
            let mut free = want;
            let mut p = at;
            while p < fr.end {
                let next = ((p | 1) + 1).min(fr.end);
                let m = free & !self.busy(p, next);
                if m == 0 {
                    break;
                }
                free = m;
                p = next;
            }
            if p == at {
                ok = false;
                break;
            }
            pieces.push((at, p, free));
            at = p;
        }
        self.exempt(&[i], fixed, false);
        if !ok {
            self.stuck = i;
            return None;
        }
        self.out.reg[i as usize] = SPLIT;
        for (start, end, free) in pieces {
            let fx: Vec<u32> = fixed.iter().copied().filter(|&k| (start..end).contains(&self.fixed[k as usize].point)).collect();
            let reg = self.choose(&[], &fx, free);
            self.occupy(start, end, reg);
            self.out.pieces.push(Piece { frag: i, start, end, reg });
        }
        Some(())
    }
}
