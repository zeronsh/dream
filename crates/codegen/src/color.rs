use crate::flow::{Flow, NO_LOOP};
use crate::frame::quiet_blocks;
use crate::machine::{Bits, Word};
use crate::mir::*;
use crate::spill::{Frag, MEM, Plan, SELDOM};
use crate::turns;
use dream_base::FxHashMap;
use dream_cpu::Cpu;
use std::ops::Range;

const SHARES: [f32; 4] = [SELDOM / 64.0, SELDOM / 16.0, SELDOM / 4.0, SELDOM];

#[derive(Clone, Copy, Debug)]
pub struct Piece {
    pub frag: u32,
    pub start: u32,
    pub end: u32,
    pub reg: Reg,
}

pub struct Coloring<M: Machine> {
    pub quiet: Option<Vec<bool>>,
    pub reg: Vec<u8>,
    pub pieces: Vec<Piece>,
    pub occ: Vec<M::Word>,
    pub used: RegSet,
}
pub const SPLIT: u8 = 0xff;
const MUCH_HOTTER: f32 = 16.0;
const RENT: f32 = 0.5;
const TOUCHES: usize = 4;
const RARE: f32 = 0.125;
const ROOM: f32 = 0.1;
const ROOM_IN_SMALL: f32 = 1.0;
pub const UNSET: u8 = 0xfe;

impl<M: Machine> Coloring<M> {
    pub fn at(&self, frag: u32, point: u32) -> Reg {
        let r = self.reg[frag as usize];
        if r < UNSET {
            return Reg(r);
        }
        let i = self.pieces.partition_point(|p| (p.frag, p.end) <= (frag, point));
        let p = &self.pieces[i];
        debug_assert!(p.frag == frag && p.start <= point && point < p.end);
        p.reg
    }
}

#[derive(Clone, Copy)]
pub struct FixedUse {
    pub frag: u32,
    pub point: u32,
    pub points: u8,
    pub reg: u8,
    pub weight: f32,
}

struct Affinity {
    a: u32,
    b: u32,
    weight: f32,
    firm: bool,
    open: bool,
}

struct Unit {
    order: (i32, u32, u32),
    root: u32,
}

impl Unit {
    fn members<'a>(&'a self, lists: &'a [Vec<u32>]) -> &'a [u32] {
        members(lists, &self.root)
    }
}

fn members<'a>(lists: &'a [Vec<u32>], root: &'a u32) -> &'a [u32] {
    match &lists[*root as usize][..] {
        [] => std::slice::from_ref(root),
        list => list,
    }
}

#[derive(Default)]
pub struct Groups<T> {
    start: Vec<u32>,
    list: Vec<T>,
}
impl<T: Copy + Default> Groups<T> {
    pub fn new(n: usize, all: impl Iterator<Item = (u32, T)> + Clone) -> Self {
        let mut start = vec![0u32; n + 2];
        all.clone().for_each(|(i, _)| start[i as usize + 2] += 1);
        for i in 2..n + 2 {
            start[i] += start[i - 1];
        }
        let mut list = vec![T::default(); start[n + 1] as usize];
        for (i, x) in all {
            let at = &mut start[i as usize + 1];
            list[*at as usize] = x;
            *at += 1;
        }
        Groups { start, list }
    }
    pub fn at(&self, i: u32) -> &[T] {
        &self.list[self.start[i as usize] as usize..self.start[i as usize + 1] as usize]
    }
}

struct Colorer<'a, M: Machine> {
    f: &'a MFunc<M>,
    fl: &'a Flow,
    p: &'a Plan,
    room: f32,
    out: Coloring<M>,
    parent: Vec<u32>,
    lists: Vec<Vec<u32>>,
    fixed: Vec<FixedUse>,
    links: Groups<(u32, f32)>,
    hot: Vec<f32>,
    rank: Vec<u32>,
    stuck: Vec<u32>,
    halves_lost: Vec<(u32, M::Word)>,
    calls: Vec<u32>,
    clobbered: RegSet,
}

struct Resident<W> {
    frag: u32,
    reg: u8,
    calm: W,
    allowed: W,
    spots: u8,
}

fn seat<W: Word>(here: &[Resident<W>], stay: bool) -> Option<Vec<u8>> {
    fn go<W: Word>(here: &[Resident<W>], k: usize, taken: [W; 2], stay: bool, left: &mut u32, out: &mut Vec<u8>) -> bool {
        let Some(r) = here.get(k) else { return true };
        let old = if r.reg == UNSET { W::NONE } else { W::one(r.reg) };
        let mut free = r.allowed & !(0..2).filter(|s| r.spots >> s & 1 != 0).fold(W::NONE, |m, s| m | taken[s]);
        if stay && !(old & r.allowed).is_none() {
            free &= old;
        }
        while !free.is_none() && *left > 0 {
            *left -= 1;
            let best = [free & old, free & r.calm, free].into_iter().find_map(|m| m.first()).unwrap();
            let bit = W::one(best.0);
            free &= !bit;
            out[k] = best.0;
            let with = std::array::from_fn(|s| if r.spots >> s & 1 != 0 { taken[s] | bit } else { taken[s] });
            if go(here, k + 1, with, stay, left, out) {
                return true;
            }
        }
        false
    }
    let mut out = vec![UNSET; here.len()];
    let mut left = SEARCH;
    go(here, 0, [W::NONE; 2], stay, &mut left, &mut out).then_some(out)
}

fn find(p: &mut [u32], mut x: u32) -> u32 {
    while p[x as usize] != x {
        p[x as usize] = p[p[x as usize] as usize];
        x = p[x as usize];
    }
    x
}

const FEW: u32 = 2;
const NEW_TO_CALLERS: f32 = 0.75;

fn leaves_few<M: Machine>(f: &MFunc<M>, i: u32) -> bool {
    let i = &f.insts[i as usize];
    i.op.is_call() && M::CALLER_SAVED.minus(f.clobbers(i)).inter(M::GPRS).count() <= FEW
}

const ROUNDS: usize = 4;
const SEARCH: u32 = 4096;
const MOST_REGS: usize = Bits::BITS as usize;
type Score = [f32; MOST_REGS];

pub fn color<M: Machine>(f: &MFunc<M>, fl: &Flow, p: &Plan, cpu: &Cpu, small: bool) -> Option<Coloring<M>> {
    let n = p.frags.len();
    let mut c = Colorer {
        f,
        fl,
        p,
        room: if small { ROOM_IN_SMALL } else { ROOM },
        out: Coloring {
            quiet: if p.avail.inter(f.kept()).is_empty() { None } else { quiet_blocks(f, small) },
            reg: vec![UNSET; n],
            occ: vec![M::Word::NONE; 2 * f.insts.len()],
            pieces: vec![],
            used: RegSet::default(),
        },
        parent: (0..n as u32).collect(),
        lists: vec![vec![]; n],
        fixed: vec![],
        links: Groups::default(),
        hot: vec![0.0; n],
        rank: vec![],
        stuck: vec![],
        halves_lost: vec![],
        calls: if n == 0 { vec![] } else { (0..f.insts.len() as u32).filter(|i| leaves_few(f, *i)).map(|i| 2 * i + 1).collect() },
        clobbered: RegSet::default(),
    };
    let aff = c.collect();
    c.coalesce(&aff);
    c.assign(&aff);
    if !c.stuck.is_empty() {
        c.mend()?;
    }
    c.out.pieces.sort_by_key(|p| (p.frag, p.start));
    if !f.insts.iter().any(|i| i.op.enters_callee()) {
        f.given.inter(f.kept()).inter(c.out.used).iter().for_each(|r| c.leave_arrival(r));
    }
    turns::fewer(f, p, &mut c.out, &c.links, &c.fixed, &c.halves_lost, cpu);
    Some(c.out)
}

impl<M: Machine> Colorer<'_, M> {
    fn frag(&self, i: u32) -> &Frag {
        &self.p.frags[i as usize]
    }

    fn collect(&mut self) -> Vec<Affinity> {
        let f = self.f;
        let mut aff = vec![];
        for d in f.blocks.iter() {
            let w = d.freq + self.room;
            for i in d.insts.clone() {
                let ins = &f.insts[i as usize];
                let nd = ins.ndefs as usize;
                let ops = f.opnds(ins);
                let base = ins.ops as usize;
                let clobbers = f.clobbers(ins);
                self.out.occ[2 * i as usize + 1] |= M::Word::of(clobbers.minus(M::HALF_SAVED));
                self.clobbered = self.clobbered.union(clobbers);
                if !clobbers.inter(M::HALF_SAVED).is_empty() {
                    self.halves_lost.push((2 * i + 1, M::Word::of(clobbers.inter(M::HALF_SAVED))));
                }
                for (k, o) in ops.iter().enumerate() {
                    let frag = self.p.op_frag[base + k];
                    if frag != MEM {
                        self.hot[frag as usize] = d.freq;
                    }
                    if o.con == Con::Fixed {
                        let (point, points) = match (k < nd, o.flags) {
                            (true, fl) if fl & Opnd::EARLY != 0 => (2 * i, 2),
                            (true, _) => (2 * i + 1, 1),
                            (false, fl) if fl & Opnd::LATE != 0 => (2 * i, 2),
                            _ => (2 * i, 1),
                        };
                        self.busy_at(point, points, o.arg);
                        if k >= nd && !f.arrives_in(o.v, o.preg()) {
                            self.out.used.add(o.preg());
                        }
                        self.fixed.push(FixedUse { frag, point, points, reg: o.arg, weight: w });
                    }
                }
                for (k, o) in ops[..nd].iter().enumerate() {
                    if o.con == Con::Tied {
                        let each = 0.9 / o.arg.count_ones() as f32;
                        for j in 0..ins.nuses as usize {
                            if o.arg >> j & 1 != 0 && self.p.op_frag[base + nd + j] != MEM {
                                aff.push(Affinity { a: self.p.op_frag[base + nd + j], b: self.p.op_frag[base + k], weight: w * each, firm: true, open: each < 0.9 });
                            }
                        }
                    }
                }
                if nd == 1 && (ins.op == M::Op::COPY || M::adds(ins) || M::chooses(ins)) {
                    let first = if M::chooses(ins) { ins.nuses as usize - 2 } else { 0 };
                    for j in first..ins.nuses as usize {
                        let u = self.p.op_frag[base + 1 + j];
                        if u != MEM && ops[0].con == Con::Reg {
                            aff.push(Affinity { a: u, b: self.p.op_frag[base], weight: if ins.op == M::Op::COPY { w } else { w * 0.3 }, firm: ins.op == M::Op::COPY, open: false });
                        }
                    }
                }
            }
        }
        let mut leaving = vec![(MBlock::NONE, MEM); f.vregs.len()];
        for (b, d) in f.blocks.iter_enumerated() {
            for &(v, frag) in &self.p.exit[b.0 as usize] {
                leaving[v.0 as usize] = (b, frag);
            }
            for s in &f.succs[d.succs] {
                let w = d.freq * s.prob + self.room;
                let to = &self.p.entry[s.block.0 as usize];
                let params = &f.regs[f.blocks[s.block].params];
                for &(v, t) in to {
                    let src = match params.iter().position(|p| *p == v) {
                        Some(k) => f.regs[s.args][k],
                        None => v,
                    };
                    let (at, a) = leaving[src.0 as usize];
                    if at == b {
                        self.hot[a as usize] = self.hot[a as usize].max(if src == v { 0.0 } else { d.freq * s.prob });
                        aff.push(Affinity { a, b: t, weight: if src == v { w * 1.1 } else { w }, firm: true, open: false });
                    }
                }
            }
        }
        aff
    }

    fn members(&self, root: u32) -> &[u32] {
        members(&self.lists, &self.parent[root as usize])
    }

    fn overlaps(&self, a: u32, b: u32) -> bool {
        let (x, y) = (self.members(a), self.members(b));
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

    fn called(&self, from: u32, to: u32) -> bool {
        self.calls.get(self.calls.partition_point(|c| *c <= from)).is_some_and(|c| *c < to)
    }

    fn coalesce(&mut self, aff: &[Affinity]) {
        let firm = aff.iter().enumerate().filter(|(_, a)| a.firm);
        let mut order: Vec<u64> = firm.map(|(i, a)| (!a.weight.to_bits() as u64) << 32 | i as u64).collect();
        order.sort_unstable();
        let mut bound = vec![UNSET; self.p.frags.len()];
        for x in self.fixed.iter().filter(|x| x.frag != MEM) {
            bound[x.frag as usize] = x.reg;
        }
        let frags = &self.p.frags;
        let mut crosses: Vec<bool> = if self.calls.is_empty() { vec![] } else { frags.iter().map(|r| self.called(r.start, r.end)).collect() };
        let mut hot = if self.calls.is_empty() { vec![] } else { self.hot.clone() };
        let key = |i: u32| (frags[i as usize].start, frags[i as usize].end, i);
        let (at_once, mut next) = (order.len(), 0);
        while let Some(&i) = order.get(next) {
            next += 1;
            let a = &aff[i as u32 as usize];
            let (x, y) = (find(&mut self.parent, a.a), find(&mut self.parent, a.b));
            let (p, q) = (bound[x as usize], bound[y as usize]);
            if a.open && next <= at_once && p != q && p != UNSET && q != UNSET {
                order.push(i);
                continue;
            }
            if x == y || self.overlaps(x, y) {
                continue;
            }
            if !crosses.is_empty() {
                let (p, q) = (x as usize, y as usize);
                if crosses[p] != crosses[q] && a.weight * MUCH_HOTTER < if crosses[p] { hot[q] } else { hot[p] } {
                    continue;
                }
                crosses[p] |= crosses[q];
                crosses[q] = crosses[p];
                hot[p] = hot[p].max(hot[q]);
                hot[q] = hot[p];
            }
            let (x, y) = if self.members(x).len() >= self.members(y).len() { (x, y) } else { (y, x) };
            let mut big = std::mem::take(&mut self.lists[x as usize]);
            if big.is_empty() {
                big.push(x);
            }
            let small = self.members(y);
            if small.len() * 8 < big.len() {
                for &s in small {
                    let k = big.partition_point(|&j| key(j) < key(s));
                    big.insert(k, s);
                }
            } else {
                let (mut i, mut j) = (big.len(), small.len());
                big.resize(i + j, 0);
                while j > 0 {
                    let from_big = i > 0 && key(big[i - 1]) > key(small[j - 1]);
                    big[i + j - 1] = if from_big { big[i - 1] } else { small[j - 1] };
                    (i, j) = if from_big { (i - 1, j) } else { (i, j - 1) };
                }
            }
            self.lists[y as usize] = vec![];
            self.parent[y as usize] = x;
            self.lists[x as usize] = big;
            if bound[x as usize] == UNSET {
                bound[x as usize] = bound[y as usize];
            }
        }
    }

    fn assign(&mut self, aff: &[Affinity]) {
        let n = self.p.frags.len();
        self.links = Groups::new(n, aff.iter().flat_map(|a| [(a.a, (a.b, a.weight)), (a.b, (a.a, a.weight))]));
        let roots: Vec<u32> = (0..n as u32).map(|i| find(&mut self.parent, i)).collect();
        let mut hot = vec![0.0f32; n];
        for (i, r) in roots.iter().enumerate() {
            hot[*r as usize] = hot[*r as usize].max(self.hot[i]);
        }
        let fixed_of = Groups::new(n, self.fixed.iter().enumerate().filter(|(_, x)| x.frag != MEM).map(|(k, x)| (roots[x.frag as usize], k as u32)));
        let bucket = |x: f32| (x.max(1e-6).log2() * 0.5).round() as i32;
        let mut units: Vec<Unit> = vec![];
        for i in (0..n as u32).filter(|i| roots[*i as usize] == *i) {
            let frags = self.members(i);
            let len: u32 = frags.iter().map(|&j| self.frag(j).end - self.frag(j).start).sum();
            units.push(Unit { order: (-bucket(hot[i as usize]), !len, frags[0]), root: i });
        }
        units.sort_unstable_by_key(|u| u.order);
        let lists = std::mem::take(&mut self.lists);
        let mut failed: Vec<(Vec<u32>, Vec<u32>)> = vec![];
        for u in &units {
            let (frags, fixed) = (u.members(&lists), fixed_of.at(u.root));
            if !self.place(frags, fixed) {
                let rest = self.leave_rare_blocks(frags, fixed);
                failed.push(rest.unwrap_or_else(|| (frags.to_vec(), fixed.to_vec())));
            }
        }
        for (frags, fixed) in failed {
            self.spread(&frags, &fixed);
        }
        if !self.stuck.is_empty() {
            self.rank = vec![0; n];
            for (k, u) in units.iter().enumerate() {
                u.members(&lists).iter().for_each(|&i| self.rank[i as usize] = k as u32);
            }
        }
    }

    fn mend(&mut self) -> Option<()> {
        let block = |i: &u32| self.p.frags[*i as usize].block;
        let mut stuck = std::mem::take(&mut self.stuck);
        stuck.sort_by_key(block);
        let mut whole = std::mem::take(&mut self.out.pieces);
        let mut mended = vec![];
        for urgent in stuck.chunk_by(|a, b| block(a) == block(b)) {
            self.recolor(block(&urgent[0]), urgent.to_vec())?;
            mended.append(&mut self.out.pieces);
        }
        whole.retain(|p| stuck.binary_search_by_key(&block(&p.frag), block).is_err());
        whole.append(&mut mended);
        self.out.pieces = whole;
        Some(())
    }

    fn recolor(&mut self, b: MBlock, mut urgent: Vec<u32>) -> Option<()> {
        let (f, p) = (self.f, self.p);
        let insts = f.blocks[b].insts.clone();
        let (start, end) = (2 * insts.start, 2 * insts.end);
        let first = p.frags.partition_point(|x| x.block < b) as u32;
        let last = p.frags.partition_point(|x| x.block <= b) as u32;
        let before = self.out.reg[first as usize..last as usize].to_vec();
        let fixed = self.fixed.partition_point(|x| x.point < start)..self.fixed.partition_point(|x| x.point < end);
        let mut fixed_of: Vec<(u32, u32)> = fixed.clone().map(|k| (self.fixed[k].frag, k as u32)).filter(|x| x.0 != MEM).collect();
        fixed_of.sort_unstable();
        let fixed_in = |frags: &[u32]| -> Vec<u32> { frags.iter().flat_map(|&i| fixed_of[fixed_of.partition_point(|x| x.0 < i)..].iter().take_while(move |x| x.0 == i)).map(|x| x.1).collect() };
        let clobbering: Vec<(u32, M::Word)> = insts.clone().map(|i| (2 * i, M::Word::of(f.clobbers(&f.insts[i as usize]).minus(M::HALF_SAVED)))).filter(|c| !c.1.is_none()).collect();
        let homes: Vec<u32> = (first..last)
            .map(|i| {
                let x = &p.frags[i as usize];
                let crossed = clobbering[clobbering.partition_point(|c| c.0 < x.start)..].iter().take_while(|c| c.0 + 2 <= x.end);
                (self.class_mask(i) & !crossed.fold(M::Word::NONE, |m, c| m | c.1) & !self.halves_lost(i, x.start, x.end)).count()
            })
            .collect();
        for round in 0..ROUNDS {
            let rank = |i: u32| if round == 0 { self.rank[i as usize] } else { self.frag(i).start };
            let mut rest: Vec<u32> = (first..last).filter(|i| round == 1 || !urgent.contains(i)).collect();
            rest.sort_by_key(|&i| (homes[(i - first) as usize], rank(i), self.frag(i).start, self.frag(i).end, i));
            let mut groups: Vec<Vec<u32>> = rest.chunk_by(|a, b| round == 0 && self.rank[*a as usize] == self.rank[*b as usize]).map(|g| g.to_vec()).collect();
            groups.iter_mut().for_each(|g| g.sort_by_key(|&i| (self.frag(i).start, self.frag(i).end, i)));
            self.out.reg[first as usize..last as usize].fill(UNSET);
            self.vacate(insts.clone(), fixed.clone());
            for &i in urgent.iter().filter(|_| round != 1) {
                self.place_one(i, &fixed_in(&[i]));
            }
            for g in groups {
                let fx = fixed_in(&g);
                let old = before[(g[0] - first) as usize];
                let same = old < UNSET && g.iter().all(|i| before[(i - first) as usize] == old);
                if same && self.free_mask(&g, &fx).has(old) {
                    self.settle(&g, Reg(old));
                } else if !self.place(&g, &fx) {
                    g.iter().for_each(|&i| self.place_one(i, &fixed_in(&[i])));
                }
            }
            let stuck = std::mem::take(&mut self.stuck);
            if stuck.is_empty() {
                return Some(());
            }
            urgent.retain(|i| !stuck.contains(i));
            urgent.splice(0..0, stuck);
        }
        self.vacate(insts.clone(), fixed.clone());
        self.walk(insts, first..last, fixed)
    }

    fn vacate(&mut self, insts: Range<u32>, fixed: Range<usize>) {
        for i in insts {
            self.out.occ[2 * i as usize] = M::Word::NONE;
            self.out.occ[2 * i as usize + 1] = M::Word::of(self.f.clobbers(&self.f.insts[i as usize]).minus(M::HALF_SAVED));
        }
        for k in fixed {
            let x = self.fixed[k];
            self.busy_at(x.point, x.points, x.reg);
        }
        self.out.pieces.clear();
    }

    fn walk(&mut self, insts: Range<u32>, frags: Range<u32>, fixed: Range<usize>) -> Option<()> {
        let mut coming: Vec<u32> = frags.filter(|&i| self.frag(i).start < self.frag(i).end).collect();
        coming.sort_by_key(|&i| (self.frag(i).start, i));
        let (mut next, mut at) = (0, fixed.start);
        let mut here: Vec<Resident<M::Word>> = vec![];
        let mut path: Vec<Piece> = vec![];
        for i in insts.clone() {
            here.retain(|r| self.frag(r.frag).end > 2 * i);
            while next < coming.len() && self.frag(coming[next]).start < 2 * i + 2 {
                let fr = *self.frag(coming[next]);
                let calm = self.class_mask(coming[next]) & !self.busy_for(coming[next], fr.start, fr.end);
                here.push(Resident { frag: coming[next], reg: UNSET, calm, allowed: M::Word::NONE, spots: 0 });
                next += 1;
            }
            let from = at;
            while at < fixed.end && self.fixed[at].point < 2 * i + 2 {
                at += 1;
            }
            for r in &mut here {
                let fr = self.frag(r.frag);
                r.spots = (fr.start <= 2 * i) as u8 | ((fr.end >= 2 * i + 2) as u8) << 1;
                r.allowed = self.class_mask(r.frag);
                for spot in (0..2).filter(|s| r.spots >> s & 1 != 0) {
                    let point = 2 * i + spot;
                    let own = self.fixed[from..at].iter().filter(|x| x.frag == r.frag && (x.point..x.point + x.points as u32).contains(&point));
                    r.allowed &= !(self.out.occ[point as usize] & !own.fold(M::Word::NONE, |m, x| m | M::Word::one(x.reg)));
                    r.allowed &= !self.halves_lost(r.frag, point, point + 1);
                }
            }
            here.sort_by_key(|r| (r.allowed.count(), r.frag));
            let regs = seat(&here, true).or_else(|| seat(&here, false))?;
            for (r, reg) in here.iter_mut().zip(regs) {
                r.reg = reg;
                path.push(Piece { frag: r.frag, start: 2 * i, end: 2 * i + 2, reg: Reg(reg) });
            }
        }
        path.sort_by_key(|p| (p.frag, p.start));
        path.dedup_by(|next, last| {
            let same = next.frag == last.frag && next.reg == last.reg;
            last.end = if same { next.end } else { last.end };
            same
        });
        for run in path.chunk_by_mut(|a, b| a.frag == b.frag) {
            let fr = *self.frag(run[0].frag);
            run[0].start = fr.start;
            run.last_mut().unwrap().end = fr.end;
            self.out.reg[run[0].frag as usize] = if run.len() == 1 { run[0].reg.0 } else { SPLIT };
            for p in run.iter() {
                self.occupy(p.start, p.end, p.reg);
                self.out.used.add(p.reg);
            }
            if run.len() > 1 {
                self.out.pieces.extend_from_slice(run);
            }
        }
        Some(())
    }

    fn place_one(&mut self, i: u32, fixed: &[u32]) {
        if !self.place(&[i], fixed) {
            self.cut(i, fixed);
        }
    }

    fn busy_at(&mut self, point: u32, points: u8, reg: u8) {
        for q in point..point + points as u32 {
            self.out.occ[q as usize] |= M::Word::one(reg);
        }
    }

    fn halves_lost(&self, frag: u32, a: u32, b: u32) -> M::Word {
        let fr = self.frag(frag);
        if M::HALF_SAVED.is_empty() || self.halves_lost.is_empty() || !self.f.is_wide(fr.v) || self.f.class(fr.v) == Class::Gpr {
            return M::Word::NONE;
        }
        let from = self.halves_lost.partition_point(|x| x.0 < a.max(fr.start + 1));
        self.halves_lost[from..].iter().take_while(|x| x.0 < b).fold(M::Word::NONE, |m, x| m | x.1)
    }
    fn busy_for(&self, frag: u32, a: u32, b: u32) -> M::Word {
        self.busy(a, b) | self.halves_lost(frag, a, b)
    }
    fn busy(&self, a: u32, b: u32) -> M::Word {
        self.out.occ[a as usize..b as usize].iter().fold(M::Word::NONE, |m, o| m | *o)
    }
    fn occupy(&mut self, a: u32, b: u32, r: Reg) {
        let bit = M::Word::one(r.0);
        for o in &mut self.out.occ[a as usize..b as usize] {
            *o |= bit;
        }
    }

    #[inline]
    fn exempt(&mut self, frags: &[u32], fixed: &[u32], on: bool) {
        if !fixed.is_empty() {
            self.exempt_some(frags, fixed, on);
        }
    }
    fn exempt_some(&mut self, frags: &[u32], fixed: &[u32], on: bool) {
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
                    let bit = M::Word::one(x.reg);
                    if on {
                        self.out.occ[q as usize] &= !bit;
                    } else {
                        self.out.occ[q as usize] |= bit;
                    }
                }
            }
        }
    }

    fn class_mask(&self, frag: u32) -> M::Word {
        M::Word::of(self.p.avail.inter(self.f.registers(self.frag(frag).v)))
    }

    fn common_mask(&self, frags: &[u32]) -> M::Word {
        frags.iter().fold(M::Word::ALL, |m, &i| m & self.class_mask(i))
    }

    fn free_mask(&mut self, frags: &[u32], fixed: &[u32]) -> M::Word {
        let mut m = M::Word::NONE;
        let want = self.common_mask(frags);
        self.exempt(frags, fixed, true);
        for &i in frags {
            let fr = *self.frag(i);
            m |= self.busy_for(i, fr.start, fr.end);
            if m & want == want {
                break;
            }
        }
        self.exempt(frags, fixed, false);
        want & !m
    }

    fn wishes(&self, frags: &[u32], fixed: &[u32], mut each: impl FnMut(u8, f32)) {
        for &k in fixed {
            let x = &self.fixed[k as usize];
            each(x.reg, x.weight);
        }
        for &i in frags {
            for &(j, w) in self.links.at(i) {
                let r = self.out.reg[j as usize];
                if r < UNSET {
                    each(r, w);
                }
            }
        }
        if frags.first().is_some_and(|&i| Some(self.frag(i).v) == self.f.ctx) {
            each(M::CTX.0, 3.0);
        }
    }

    fn arrival(&self, frags: &[u32]) -> Option<Reg> {
        if self.f.arrivals.is_empty() {
            return None;
        }
        let of = |i: &u32| self.f.arrivals.iter().find(|a| a.0 == self.frag(*i).v).map(|a| a.1);
        frags.iter().find_map(of)
    }

    fn best(&self, score: &Score, free: M::Word, arrival: Option<Reg>) -> Reg {
        let kept = M::Word::of(self.f.kept());
        let begun = kept & M::Word::of(self.out.used);
        let mut best = (f32::NEG_INFINITY, Reg(0));
        let mut left = free;
        for &r in M::ORDER {
            if left.is_none() {
                break;
            }
            if !left.has(r) {
                continue;
            }
            left &= !M::Word::one(r);
            let mut s = score[r as usize];
            if kept.has(r) && arrival != Some(Reg(r)) {
                s -= if begun.has(r) { 0.001 } else { 2.0 };
            }
            if s > best.0 {
                best = (s, Reg(r));
            }
        }
        best.1
    }

    fn rent(&self, frags: &[u32]) -> f32 {
        let beside_calls = |i: &u32| {
            let l = self.fl.loop_of[self.frag(*i).block];
            l != NO_LOOP && {
                let l = &self.fl.loops[l as usize];
                self.called(2 * self.f.blocks[MBlock(l.start)].insts.start, 2 * self.f.blocks[MBlock(l.end)].insts.end)
            }
        };
        if self.calls.is_empty() || !frags.iter().any(beside_calls) || frags.iter().any(|i| self.called(self.frag(*i).start, self.frag(*i).end)) {
            return 0.0;
        }
        frags.iter().map(|i| self.hot[*i as usize]).fold(0.0, f32::max) * RENT
    }

    fn choose(&self, frags: &[u32], fixed: &[u32], free: M::Word) -> Reg {
        let mut score: Score = [0.0; MOST_REGS];
        self.wishes(frags, fixed, |r, w| score[r as usize] += w);
        let rent = self.rent(frags);
        if rent > 0.0 {
            self.f.kept().iter().for_each(|r| score[r.0 as usize] -= rent);
        }
        self.best(&score, free, self.arrival(frags))
    }

    fn place(&mut self, frags: &[u32], fixed: &[u32]) -> bool {
        let free = self.free_mask(frags, fixed);
        if free.is_none() {
            return false;
        }
        let r = self.choose(frags, fixed, free);
        if self.follow_uses(frags, fixed, free, r) {
            return true;
        }
        if self.f.kept().has(r) && self.leave_quiet_blocks(frags, fixed, free, r) {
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
            if !self.f.arrives_in(fr.v, r) {
                self.out.used.add(r);
            }
        }
    }

    fn follow_uses(&mut self, frags: &[u32], fixed: &[u32], free: M::Word, r: Reg) -> bool {
        if fixed.is_empty() {
            return false;
        }
        let class = self.common_mask(frags);
        let mut wanted = (0.0f32, u32::MAX);
        for &k in fixed {
            let x = &self.fixed[k as usize];
            if (class & !free).has(x.reg) && x.weight > wanted.0 {
                wanted = (x.weight, k);
            }
        }
        if wanted.1 == u32::MAX {
            return false;
        }
        let (reg, home) = (self.fixed[wanted.1 as usize].reg, self.frag(self.fixed[wanted.1 as usize].frag).block);
        let l = self.fl.loop_of[home];
        if l == NO_LOOP && !self.f.chained() {
            return false;
        }
        let within = |b: MBlock, share: f32| {
            if l == NO_LOOP {
                return self.f.blocks[b].freq >= self.f.blocks[home].freq * share;
            }
            let mut m = self.fl.loop_of[b];
            while m != l && m != NO_LOOP {
                m = self.fl.loops[m as usize].parent;
            }
            m == l
        };
        let shares: &[f32] = if l == NO_LOOP { &SHARES } else { &[SELDOM] };
        let kept_in = shares.iter().find_map(|&share| {
            let (near, rest): (Vec<u32>, Vec<u32>) = frags.iter().partition(|&&i| within(self.frag(i).block, share));
            let near_fixed = self.fixed_in(&near, fixed);
            (!rest.is_empty() && self.free_mask(&near, &near_fixed).has(reg)).then_some((near, rest, near_fixed))
        });
        let Some((near, rest, near_fixed)) = kept_in else { return false };
        let weight = |to: u8| near_fixed.iter().map(|&k| &self.fixed[k as usize]).filter(|x| x.reg == to).map(|x| x.weight).sum::<f32>();
        let around = rest.iter().map(|&i| self.f.blocks[self.frag(i).block].freq).fold(0.0, f32::max);
        if weight(reg) <= weight(r.0) + 2.0 * around {
            return false;
        }
        self.settle(&near, Reg(reg));
        let rest_fixed = self.fixed_in(&rest, fixed);
        let r = self.choose(&rest, &rest_fixed, free);
        self.settle(&rest, r);
        true
    }

    fn leave_quiet_blocks(&mut self, frags: &[u32], fixed: &[u32], free: M::Word, r: Reg) -> bool {
        let Some(quiet) = &self.out.quiet else { return false };
        let is_calm = |i: &&u32| quiet[self.frag(**i).block.0 as usize] && !self.f.arrives_in(self.frag(**i).v, r);
        if !frags.iter().any(|i| is_calm(&i)) || self.frag(frags[0]).v == self.f.ctx.unwrap_or(VReg::NONE) {
            return false;
        }
        let (calm, rest): (Vec<u32>, Vec<u32>) = frags.iter().partition(is_calm);
        let calm_fixed = self.fixed_in(&calm, fixed);
        let scratch = self.free_mask(&calm, &calm_fixed) & !M::Word::of(self.f.kept());
        if scratch.is_none() {
            return false;
        }
        let r = self.choose(&calm, &calm_fixed, scratch);
        self.settle(&calm, r);
        if !rest.is_empty() {
            let rest_fixed = self.fixed_in(&rest, fixed);
            let r = self.choose(&rest, &rest_fixed, free);
            self.settle(&rest, r);
        }
        true
    }

    fn leave_rare_blocks(&mut self, frags: &[u32], fixed: &[u32]) -> Option<(Vec<u32>, Vec<u32>)> {
        if frags.len() < 2 {
            return None;
        }
        self.exempt(frags, fixed, true);
        let free: Vec<M::Word> = frags.iter().map(|&i| self.class_mask(i) & !self.busy_for(i, self.frag(i).start, self.frag(i).end)).collect();
        self.exempt(frags, fixed, false);
        let hottest = frags.iter().map(|&i| self.f.blocks[self.frag(i).block].freq).fold(0.0, f32::max);
        let mut apart: Score = [0.0; MOST_REGS];
        let mut some = M::Word::NONE;
        for (&i, own) in frags.iter().zip(&free) {
            some |= *own;
            for &(j, w) in self.links.at(i).iter().filter(|x| x.0 > i) {
                if let Ok(k) = frags.binary_search_by_key(&(self.frag(j).start, self.frag(j).end, j), |&x| (self.frag(x).start, self.frag(x).end, x)) {
                    (*own ^ free[k]).regs().for_each(|r| apart[r.0 as usize] += w);
                }
            }
        }
        let holds = |r: u8| frags.iter().zip(&free).all(|(&i, m)| m.has(r) || self.f.blocks[self.frag(i).block].freq <= hottest * RARE);
        let cheap = some.regs().filter(|r| apart[r.0 as usize] <= hottest * RARE && holds(r.0)).fold(M::Word::NONE, |m, r| m | M::Word::one(r.0));
        if cheap.is_none() {
            return None;
        }
        let mut score: Score = [0.0; MOST_REGS];
        self.wishes(frags, fixed, |r, w| score[r as usize] += w);
        let r = self.best(&std::array::from_fn(|r| score[r] - 2.0 * apart[r]), cheap, self.arrival(frags));
        let (near, rest): (Vec<(u32, M::Word)>, Vec<(u32, M::Word)>) = frags.iter().copied().zip(free).partition(|x| x.1.has(r.0));
        let [near, rest] = [near, rest].map(|l| l.into_iter().map(|x| x.0).collect::<Vec<u32>>());
        self.settle(&near, r);
        let rest_fixed = self.fixed_in(&rest, fixed);
        Some((rest, rest_fixed))
    }

    fn leave_arrival(&mut self, r: Reg) {
        let is_foreign = |i: u32| !self.f.arrives_in(self.frag(i).v, r);
        let written: Vec<u32> = (0..self.p.frags.len() as u32).filter(|&i| self.out.reg[i as usize] == r.0 && is_foreign(i)).collect();
        if self.out.pieces.iter().any(|p| p.reg == r) || self.fixed.iter().any(|x| x.reg == r.0 && (x.frag == MEM || is_foreign(x.frag))) {
            return;
        }
        let open = M::Word::of(self.p.avail.minus(self.f.kept()));
        let free = written.iter().fold(open, |m, &i| if m.is_none() { m } else { m & self.class_mask(i) & !self.busy_for(i, self.frag(i).start, self.frag(i).end) });
        if free.is_none() {
            return;
        }
        let mut score: Score = [0.0; MOST_REGS];
        for &(j, w) in written.iter().flat_map(|&i| self.links.at(i)) {
            if self.out.reg[j as usize] < UNSET && written.binary_search(&j).is_err() {
                score[self.out.reg[j as usize] as usize] += w;
            }
        }
        let known = self.out.used.union(self.clobbered);
        (free & !M::Word::of(known)).regs().for_each(|r| score[r.0 as usize] -= NEW_TO_CALLERS);
        let to = self.best(&score, free, None);
        let gain = 2.0 * (written.iter().map(|&i| self.f.blocks[self.frag(i).block].freq).fold(0.0, f32::max).min(1.0) + self.room);
        if score[r.0 as usize] - score[to.0 as usize] >= gain {
            return;
        }
        for &i in &written {
            let x = *self.frag(i);
            self.out.occ[x.start as usize..x.end as usize].iter_mut().for_each(|o| *o &= !M::Word::one(r.0));
        }
        self.settle(&written, to);
        self.out.used = self.out.used.minus(RegSet(1 << r.0));
    }

    fn fixed_in(&self, frags: &[u32], fixed: &[u32]) -> Vec<u32> {
        fixed.iter().copied().filter(|&k| frags.contains(&self.fixed[k as usize].frag)).collect()
    }

    fn spread(&mut self, frags: &[u32], fixed: &[u32]) {
        self.exempt(frags, fixed, true);
        let free: Vec<M::Word> = frags.iter().map(|&i| self.class_mask(i) & !self.busy_for(i, self.frag(i).start, self.frag(i).end)).collect();
        self.exempt(frags, fixed, false);
        let place: FxHashMap<u32, u32> = frags.iter().zip(0..).map(|(i, k)| (*i, k)).collect();
        let mut fixed_of: Vec<(u32, u32)> = fixed.iter().map(|&k| (place[&self.fixed[k as usize].frag], k)).collect();
        fixed_of.sort_unstable();
        let mut own: Vec<Score> = vec![];
        let mut inner: Vec<(u32, u32, f32)> = vec![];
        for (k, &i) in frags.iter().enumerate() {
            let mut wishes: Score = [0.0; MOST_REGS];
            let from = fixed_of.partition_point(|x| x.0 < k as u32);
            fixed_of[from..].iter().take_while(|x| x.0 == k as u32).map(|x| &self.fixed[x.1 as usize]).for_each(|x| wishes[x.reg as usize] += x.weight);
            for &(j, w) in self.links.at(i) {
                match place.get(&j) {
                    Some(&to) if to > k as u32 => inner.push((k as u32, to, w)),
                    Some(_) => {}
                    None if self.out.reg[j as usize] < UNSET => wishes[self.out.reg[j as usize] as usize] += w,
                    None => {}
                }
            }
            own.push(wishes);
        }
        let mut chosen = vec![UNSET; frags.len()];
        let mut left = free.iter().filter(|m| !m.is_none()).count();
        while left > 0 {
            let mut score: Score = [0.0; MOST_REGS];
            let mut any = M::Word::NONE;
            for k in (0..frags.len()).filter(|k| chosen[*k] == UNSET) {
                any |= free[k];
                free[k].regs().for_each(|r| score[r.0 as usize] += own[k][r.0 as usize]);
            }
            for &(a, b, w) in &inner {
                let (a, b) = (a as usize, b as usize);
                let of = |k: usize| if chosen[k] == UNSET { free[k] } else { M::Word::one(chosen[k]) };
                if chosen[a] == UNSET || chosen[b] == UNSET {
                    (of(a) & of(b)).regs().for_each(|r| score[r.0 as usize] += w);
                }
            }
            let r = self.best(&score, any, None);
            for k in 0..frags.len() {
                if chosen[k] == UNSET && free[k].has(r.0) {
                    chosen[k] = r.0;
                    left -= 1;
                }
            }
        }
        let around = Groups::new(frags.len(), inner.iter().flat_map(|&(a, b, w)| [(a, (b, w)), (b, (a, w))]));
        for _ in 0..TOUCHES {
            let mut same = true;
            for k in (0..frags.len()).filter(|k| !free[*k].is_none()) {
                let mut score = own[k];
                around.at(k as u32).iter().filter(|x| chosen[x.0 as usize] < UNSET).for_each(|x| score[chosen[x.0 as usize] as usize] += x.1);
                let (mut best, mut most) = (chosen[k], score[chosen[k] as usize]);
                for r in free[k].regs().filter(|r| !self.f.kept().has(*r) || self.out.used.has(*r)) {
                    if score[r.0 as usize] > most {
                        (best, most) = (r.0, score[r.0 as usize]);
                    }
                }
                same &= best == chosen[k];
                chosen[k] = best;
            }
            if same {
                break;
            }
        }
        for (k, &i) in frags.iter().enumerate().filter(|x| chosen[x.0] < UNSET) {
            self.settle(&[i], Reg(chosen[k]));
        }
        for (k, &i) in frags.iter().enumerate().filter(|x| chosen[x.0] == UNSET) {
            let from = fixed_of.partition_point(|x| x.0 < k as u32);
            let fx: Vec<u32> = fixed_of[from..].iter().take_while(|x| x.0 == k as u32).map(|x| x.1).collect();
            self.cut(i, &fx);
        }
    }

    fn make_room(&mut self, i: u32, fixed: &[u32], cost: f32) -> bool {
        let fr = *self.frag(i);
        let frags = &self.p.frags;
        let first = frags.partition_point(|x| x.block < fr.block) as u32;
        let last = frags.partition_point(|x| x.block <= fr.block) as u32;
        let insts = &self.f.blocks[fr.block].insts;
        let from = self.fixed.partition_point(|x| x.point < 2 * insts.start);
        let mut bound: Vec<u32> = self.fixed[from..].iter().take_while(|x| x.point < 2 * insts.end).map(|x| x.frag).collect();
        bound.sort_unstable();
        let is_beside = |j: &u32| {
            let x = self.frag(*j);
            *j != i && self.out.reg[*j as usize] < UNSET && x.start < fr.end && fr.start < x.end && bound.binary_search(j).is_err()
        };
        let beside: Vec<u32> = (first..last).filter(is_beside).collect();
        let mut by_others = self.out.occ[fr.start as usize..fr.end as usize].to_vec();
        for &j in &beside {
            let x = self.frag(j);
            let within = x.start.max(fr.start) - fr.start..x.end.min(fr.end) - fr.start;
            by_others[within.start as usize..within.end as usize].iter_mut().for_each(|o| *o &= !M::Word::one(self.out.reg[j as usize]));
        }
        for x in fixed.iter().map(|k| &self.fixed[*k as usize]) {
            (x.point..x.point + x.points as u32).filter(|q| (fr.start..fr.end).contains(q)).for_each(|q| by_others[(q - fr.start) as usize] &= !M::Word::one(x.reg));
        }
        let open = self.class_mask(i) & !self.halves_lost(i, fr.start, fr.end) & !by_others.iter().fold(M::Word::NONE, |m, o| m | *o);
        let mut own: Score = [0.0; MOST_REGS];
        self.wishes(&[i], fixed, |r, w| own[r as usize] += w);
        let mut best: (f32, u8, Vec<(u32, Reg)>) = (cost, UNSET, vec![]);
        for r in open.regs() {
            let mut lost = -own[r.0 as usize];
            let mut moved = vec![];
            for &j in beside.iter().filter(|j| self.out.reg[**j as usize] == r.0) {
                let x = *self.frag(j);
                let free = self.class_mask(j) & !self.busy_for(j, x.start, x.end);
                if free.is_none() {
                    lost = f32::INFINITY;
                    break;
                }
                let mut score: Score = [0.0; MOST_REGS];
                self.wishes(&[j], &[], |r, w| score[r as usize] += w);
                let to = self.best(&score, free, self.arrival(&[j]));
                lost += score[r.0 as usize] - score[to.0 as usize];
                moved.push((j, to));
            }
            if lost < best.0 {
                best = (lost, r.0, moved);
            }
        }
        let (_, reg, moved) = best;
        if reg == UNSET {
            return false;
        }
        for (j, to) in moved {
            let x = *self.frag(j);
            self.out.occ[x.start as usize..x.end as usize].iter_mut().for_each(|o| *o &= !M::Word::one(reg));
            self.settle(&[j], to);
        }
        self.settle(&[i], Reg(reg));
        true
    }

    fn cut(&mut self, i: u32, fixed: &[u32]) {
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
                let m = free & !self.busy_for(i, p, next);
                if m.is_none() {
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
            self.stuck.push(i);
            return;
        }
        if pieces.len() > 1 && self.make_room(i, fixed, self.f.blocks[fr.block].freq * (pieces.len() - 1) as f32) {
            return;
        }
        self.out.reg[i as usize] = SPLIT;
        for (start, end, free) in pieces {
            let fx: Vec<u32> = fixed.iter().copied().filter(|&k| (start..end).contains(&self.fixed[k as usize].point)).collect();
            let reg = self.choose(&[], &fx, free);
            self.occupy(start, end, reg);
            self.out.used.add(reg);
            self.out.pieces.push(Piece { frag: i, start, end, reg });
        }
    }
}
