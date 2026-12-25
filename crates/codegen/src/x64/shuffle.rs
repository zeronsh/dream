use crate::isel::*;
use crate::mir::*;
use super::{MInst, Op, X64};
use dream_ir::*;
use dream_x64::asm::{VShift, Vop, vop};

type Pick = Option<(usize, u8)>;

fn elements(m: &[Pick], e: usize) -> Option<Vec<Pick>> {
    m.chunks(e)
        .map(|c| {
            let Some(k) = c.iter().position(|p| p.is_some()) else { return Some(None) };
            let (s, i) = c[k].unwrap();
            let base = i as usize - k.min(i as usize);
            if (i as usize) < k || base % e != 0 {
                return None;
            }
            let ok = c.iter().enumerate().all(|(j, p)| p.is_none_or(|(t, x)| t == s && x as usize == base + j));
            if ok { Some(Some((s, (base / e) as u8))) } else { None }
        })
        .collect()
}
fn imm4(el: &[Pick]) -> u8 {
    el.iter().take(4).enumerate().fold(0, |a, (k, p)| a | (p.map_or(k as u8, |p| p.1) & 3) << (2 * k))
}

impl Isel<'_, X64> {
    pub fn shuffle(&mut self, r: Value, a: Value, b: Value, m: ConstId) {
        let ty = self.ty(a);
        if !self.needed(a)
            && let Some((p, off)) = self.loaded_part(&Inst::Shuffle(a, b, m))
        {
            let from = self.memory_behind(a);
            let am = self.amode(p, off).within(from);
            return self.load_am(r, self.ty(r), am, MInst::READS);
        }
        if self.first_lanes(r, a, m) || self.repeated_row(r, a, m) {
            return;
        }
        if self.differences_beside_sums(r, a, b, m) {
            return;
        }
        if self.narrow_both(r, a, b, m) {
            return;
        }
        if self.beside_zeros(r, a, b, m) {
            return;
        }
        let sb = ty.scalar_bytes();
        let lanes = ty.lanes();
        let mask = &self.f.consts[m];
        let rt = self.ty(r);
        let per = (32 / sb) as usize;
        for k in 0..self.parts_of(rt) {
            let d = self.part(r, k);
            let part = &mask[k as usize * per..mask.len().min((k as usize + 1) * per)];
            let mut bytes = Vec::with_capacity(32);
            for &l in part {
                let l = l as u32;
                let (v, l) = if l >= lanes { (b, l - lanes) } else { (a, l) };
                let off = l * sb;
                let src = self.part(v, off / 32);
                bytes.extend((0..sb).map(|j| Some((src, (off % 32 + j) as u8))));
            }
            self.shuffle_part(d, &bytes);
        }
    }

    fn first_lanes(&mut self, r: Value, a: Value, m: ConstId) -> bool {
        let (from, to) = (self.ty(a), self.ty(r));
        if from.scalar() == Type::B1 || to.lanes() > from.lanes() || !self.f.consts[m].iter().enumerate().all(|(k, l)| *l as usize == k) {
            return false;
        }
        for k in 0..self.parts_of(to) {
            let (d, x) = (self.part(r, k), self.part(a, k));
            self.as_one(d, x);
        }
        true
    }

    fn repeated_row(&mut self, r: Value, a: Value, m: ConstId) -> bool {
        let (from, to) = (self.ty(a), self.ty(r));
        let (sb, w) = (from.scalar_bytes(), to.bytes());
        if self.needed(a) || !matches!(w, 32 | 64) || w == 64 && !self.wide {
            return false;
        }
        let picks = &self.f.consts[m];
        let per = (16 / sb) as usize;
        let first = picks[0] as u32;
        if first + per as u32 > from.lanes() || !picks.iter().enumerate().all(|(k, p)| *p as u32 == first + (k % per) as u32) {
            return false;
        }
        let Def::Inst(i, _) = self.f.values[a].def else { return false };
        let Some((p, off)) = self.readable(i).or_else(|| self.loaded_part(&self.f.insts[i].op)) else { return false };
        let Some(off) = off.checked_add((first * sb) as i32) else { return false };
        let mem = self.memory_of(i);
        let am = self.amode(p, off).within(mem);
        let d = self.part(r, 0);
        self.v2m(if to.is_float() { vop::VBROADCASTF128 } else { vop::VBROADCASTI128 }, w as u8, d, Src::M(am));
        true
    }

    fn differences_beside_sums(&mut self, r: Value, a: Value, b: Value, m: ConstId) -> bool {
        let ty = self.ty(r);
        let lanes = ty.lanes();
        if !ty.is_float() || ty != self.ty(a) || ty.bytes() < 16 || ty.bytes() > 32 || self.needed(a) || self.needed(b) {
            return false;
        }
        let (Some(Inst::Bin(o, x, y)), Some(Inst::Bin(p, z, w))) = (self.f.def_inst(a), self.f.def_inst(b)) else { return false };
        let odd = match (o, p) {
            (BinOp::FSub, BinOp::FAdd) => 1,
            (BinOp::FAdd, BinOp::FSub) => 0,
            _ => return false,
        };
        if (x, y) != (z, w) || !self.f.consts[m].iter().enumerate().all(|(j, p)| *p as u32 == j as u32 + if j % 2 == odd { lanes } else { 0 }) {
            return false;
        }
        let d = self.part(r, 0);
        let (x, y) = (self.part(x, 0), self.part(y, 0));
        self.v3(if ty.scalar_bytes() == 4 { vop::VADDSUBPS } else { vop::VADDSUBPD }, ty.bytes() as u8, d, x, y);
        true
    }

    fn beside_zeros(&mut self, r: Value, a: Value, b: Value, m: ConstId) -> bool {
        let ty = self.ty(a);
        let (x, first) = match (self.is_zero(a), self.is_zero(b)) {
            (false, true) => (a, 0),
            (true, false) => (b, ty.lanes()),
            _ => return false,
        };
        let w = ty.bytes() as usize;
        if self.ty(r) != ty || w < 16 || w > 32 && !self.wide {
            return false;
        }
        let sb = ty.scalar_bytes();
        let own = first..first + ty.lanes();
        let picks: Vec<Pick> = self.f.consts[m].iter().flat_map(|&l| (0..sb).map(move |j| (l as u32, j))).map(|(l, j)| own.contains(&l).then(|| (0, ((l - first) * sb + j) as u8))).collect();
        if picks.iter().enumerate().all(|(i, p)| p.is_none_or(|p| p.1 as usize == i)) {
            return false;
        }
        let (d, x) = (self.part(r, 0), self.part(x, 0));
        for (e, n) in [2usize, 4, 8].into_iter().flat_map(|e| (1..e).map(move |n| (e, n))) {
            let moved = |up: bool| {
                picks.iter().enumerate().all(|(i, p)| {
                    let from = if up { (i % e).checked_sub(n) } else { Some(i % e + n).filter(|k| *k < e) };
                    p.map(|p| p.1 as usize) == from.map(|k| i / e * e + k)
                })
            };
            for (up, by) in [(true, [VShift::Wll, VShift::Dll, VShift::Qll]), (false, [VShift::Wrl, VShift::Drl, VShift::Qrl])] {
                if moved(up) {
                    self.vshift(by[e.ilog2() as usize - 1], w as u8, d, x, 8 * n as u8);
                    return true;
                }
            }
        }
        if picks.iter().enumerate().all(|(i, p)| p.is_none_or(|p| p.1 as usize / 16 == i / 16)) {
            let c = self.byte_mask(&picks, |p| p.1 & 15);
            self.v3(vop::VPSHUFB, w as u8, d, x, c);
            return true;
        }
        if self.wide {
            for (e, op) in [(8, vop::VPERMQV), (4, vop::VPERMD), (2, vop::VPERMW), (1, vop::VPERMB)] {
                if (e > 1 || self.has(op))
                    && picks.chunks(e).all(|c| c.iter().all(|p| p.is_some() == c[0].is_some()))
                    && let Some(el) = elements(&picks, e)
                {
                    let i = self.indices(&el, w);
                    let kept = el.iter().enumerate().fold(0u64, |x, (k, p)| x | (p.is_some() as u64) << k);
                    self.v3_where(op, w as u8, d, i, x, kept, el.len() as u32);
                    return true;
                }
            }
        }
        let z = self.constant(Remat::Zero, w as u8);
        if w == 32 {
            for (x_at, n) in (1..32).filter(|n| *n != 16).flat_map(|n| [(32, n), (0, n)]) {
                let slid = |i: usize| (x_at..x_at + 32).contains(&(i + n)).then(|| (0, (i + n) as u8 & 31));
                if picks.iter().enumerate().all(|(i, p)| *p == slid(i)) {
                    let both: Vec<Pick> = (0..w).map(|i| Some(((i + n) / 32, (i + n) as u8 & 31))).collect();
                    let (low, high) = if x_at == 0 { (x, z) } else { (z, x) };
                    assert!(self.slide_over_both(d, low, high, &both));
                    return true;
                }
            }
        }
        let t = self.vec(w as u8);
        self.permute(t, x, &picks);
        let merged: Vec<Pick> = picks.iter().enumerate().map(|(i, p)| Some((p.is_none() as usize, i as u8))).collect();
        assert!(self.blend(d, t, z, &merged));
        true
    }

    pub fn shuffle_part(&mut self, d: VReg, m: &[Option<(VReg, u8)>]) {
        let w = if m.len() > 16 { 32 } else { 16 };
        let mut srcs: Vec<VReg> = vec![];
        let mut mask: Vec<Pick> = m
            .iter()
            .map(|p| {
                p.map(|(v, i)| {
                    let s = srcs.iter().position(|x| *x == v).unwrap_or_else(|| {
                        srcs.push(v);
                        srcs.len() - 1
                    });
                    (s, i)
                })
            })
            .collect();
        mask.resize(w, None);
        self.shuffle_srcs(d, &mut srcs, mask);
    }

    fn shuffle_srcs(&mut self, d: VReg, srcs: &mut [VReg], mut mask: Vec<Pick>) {
        let w = mask.len() as u8;
        if srcs.is_empty() {
            let z = self.constant(Remat::Zero, w);
            return self.copy(d, z);
        }
        if w == 16 {
            for s in 0..srcs.len() {
                if mask.iter().flatten().filter(|p| p.0 == s).all(|p| p.1 >= 16) {
                    let h = self.vec(16);
                    self.push(MInst { vop: vop::VEXTRACTI128_ST, flags: MInst::HAS_IMM, imm: 1, ..MInst::new(Op::VStore, 32) }, &[Opnd::reg(h)], &[Opnd::reg(srcs[s])]);
                    srcs[s] = h;
                    mask.iter_mut().flatten().filter(|p| p.0 == s).for_each(|p| p.1 -= 16);
                }
            }
        }
        match srcs.len() {
            1 => self.permute(d, srcs[0], &mask),
            2 => {
                if !self.two_source(d, srcs[0], srcs[1], &mask) {
                    self.permute_and_combine(d, srcs, &mask);
                }
            }
            _ => self.permute_and_combine(d, srcs, &mask),
        }
    }

    fn permute_and_combine(&mut self, d: VReg, srcs: &[VReg], mask: &[Pick]) {
        let w = mask.len() as u8;
        let mut acc: Option<VReg> = None;
        for (s, &v) in srcs.iter().enumerate() {
            let only: Vec<Pick> = mask.iter().map(|p| p.filter(|p| p.0 == s).map(|p| (0, p.1))).collect();
            let t = self.vec(w);
            self.permute(t, v, &only);
            acc = Some(match acc {
                None => t,
                Some(a) => {
                    let merged: Vec<Pick> = mask.iter().enumerate().map(|(i, p)| p.filter(|p| p.0 <= s).map(|p| ((p.0 == s) as usize, i as u8))).collect();
                    let o = if s == srcs.len() - 1 { d } else { self.vec(w) };
                    assert!(self.blend(o, a, t, &merged));
                    o
                }
            });
        }
    }

    fn looked_up_in(&self, v: Value) -> Option<(Value, Value)> {
        let Some(Inst::ShuffleBytes(table, at)) = self.takes(v) else { return None };
        match self.def(at)? {
            Inst::Bin(BinOp::UAddSat, x, past) if self.splat_const(past).is_some_and(|c| c & 0xff == 0x70) => Some((table, x)),
            _ => None,
        }
    }
    fn lookups(&self, v: Value, found: &mut Vec<(Value, Value)>) -> bool {
        match self.takes(v) {
            Some(Inst::Bin(BinOp::Or, a, b)) => self.lookups(a, found) && self.lookups(b, found),
            Some(Inst::ShuffleBytes(..)) if found.len() < 8 => self.looked_up_in(v).is_some_and(|l| (found.push(l), true).1),
            _ => false,
        }
    }
    fn block_of(&self, table: Value, w: usize) -> Option<(Value, usize)> {
        if w == 16 {
            return Some((table, 0));
        }
        let Some(Inst::Shuffle(x, y, m)) = self.def(table) else { return None };
        let (picks, ty) = (&self.f.consts[m], self.ty(x));
        let first = picks[0] as usize;
        let of_one = ty == self.ty(table) && first % 16 == 0 && picks.iter().enumerate().all(|(k, p)| *p as usize == first + k % 16);
        of_one.then_some(if first < w { (x, first) } else { (y, first - w) })
    }
    fn most_in_lanes(&self, v: Value) -> u8 {
        let constant = |v: Value| match self.def(v) {
            Some(Inst::Vconst(_, c)) => self.f.consts[c].iter().copied().max(),
            _ => self.splat_const(v).map(|x| x as u8),
        };
        match self.def(v) {
            Some(Inst::Vconst(..) | Inst::Splat(..)) => constant(v).unwrap_or(u8::MAX),
            Some(Inst::Bin(BinOp::And | BinOp::UMin, a, b)) => constant(a).unwrap_or(u8::MAX).min(constant(b).unwrap_or(u8::MAX)),
            Some(Inst::Bin(BinOp::LShr, _, n)) => self.splat_const(n).map_or(u8::MAX, |n| u8::MAX >> (n & 7)),
            _ => u8::MAX,
        }
    }
    fn numbers_of_lanes(&self, at: Value) -> Option<(Value, usize)> {
        let Inst::Bin(BinOp::Add, first, inside) = self.def(at)? else { return None };
        let Inst::Bin(BinOp::Shl, each, by) = self.def(first)? else { return None };
        let Inst::Vconst(_, c) = self.def(inside)? else { return None };
        let Inst::Shuffle(lanes, _, m) = self.def(each)? else { return None };
        let size = 1usize << (self.splat_const(by)? & 7);
        let in_order = |c: ConstId, f: &dyn Fn(usize) -> usize| self.f.consts[c].iter().enumerate().all(|(k, b)| *b as usize == f(k));
        (matches!(size, 4 | 8) && in_order(c, &|k| k % size) && in_order(m, &|k| k / size)).then_some((lanes, size))
    }
    fn table_of_words(&mut self, r: Value, table: Value, at: Value) -> bool {
        let Some((lanes, size)) = self.numbers_of_lanes(at) else { return false };
        let w = self.ty(r).bytes() as u8;
        let count = w as usize / size;
        let most = self.most_in_lanes(lanes) as usize;
        let always_inside = most < count;
        let by_lanes = size == 4 && most < 64 && self.ty(lanes).bytes() <= 16;
        let (d, x) = (self.reg(r), self.reg(table));
        let i = self.vec(w);
        if by_lanes {
            let lanes = self.reg(lanes);
            self.v2(vop::VPMOVZXBD, w, i, lanes);
        } else {
            let bytes = self.reg(at);
            self.vshift(VShift::Drl, w, i, bytes, 2);
        }
        if always_inside {
            self.v3(vop::VPERMD, w, d, i, x);
            return true;
        }
        let (found, inside) = (self.vec(w), self.vec(w));
        self.v3(vop::VPERMD, w, found, i, x);
        if by_lanes {
            let limit = self.splat_bytes(&(count as u32).to_le_bytes(), w);
            self.v3(vop::VPCMPGTD, w, inside, limit, i);
        } else {
            let bytes = self.reg(at);
            if most * size + size - 1 < 128 {
                let limit = self.splat_bytes(&[w], w);
                self.v3(vop::VPCMPGTB, w, inside, limit, bytes);
            } else {
                let (last, least) = (self.splat_bytes(&[w - 1], w), self.vec(w));
                self.v3(vop::VPMINUB, w, least, bytes, last);
                self.v3(vop::VPCMPEQB, w, inside, least, bytes);
            }
        }
        self.v3(vop::VPAND, w, d, found, inside);
        true
    }
    pub fn table_of_blocks(&mut self, r: Value, a: Value, b: Value) -> bool {
        let ty = self.ty(r);
        let w = ty.bytes() as usize;
        let by_bytes = self.wide && self.has(vop::VPERMB);
        if w < 16 || !by_bytes && w != 32 || self.parts_of(ty) != 1 {
            return false;
        }
        let mut found = vec![];
        if !self.lookups(a, &mut found) || !self.lookups(b, &mut found) {
            return false;
        }
        let blocks = w / 16;
        if found.len() != blocks && (found.len() != 2 * blocks || !by_bytes) {
            return false;
        }
        let behind = |x: Value, start: Value| match self.def(x) {
            _ if x == start => Some(0),
            Some(Inst::Bin(BinOp::Add, y, c)) if y == start => self.splat_const(c).map(|c| (c as u8).wrapping_neg() as usize),
            _ => None,
        };
        let sources = |start: Value| -> Option<[Option<Value>; 2]> {
            let (mut from, mut seen) = ([None; 2], 0u8);
            for &(table, x) in &found {
                let place = behind(x, start)?;
                let (source, first) = self.block_of(table, w)?;
                let side = from.get_mut(place / w)?;
                if place % w != first || seen >> (place / 16) & 1 != 0 || side.is_some_and(|s| s != source) {
                    return None;
                }
                seen |= 1 << (place / 16);
                *side = Some(source);
            }
            (from[0].is_some() && from[1].is_some() == (found.len() > blocks)).then_some(from)
        };
        let Some((at, [Some(first), second])) = found.iter().find_map(|l| Some((l.1, sources(l.1)?))) else { return false };
        if !by_bytes {
            return self.table_of_words(r, first, at);
        }
        let limit = found.len() * 16;
        let always_inside = (self.most_in_lanes(at) as usize) < limit;
        let (d, x, i) = (self.reg(r), self.reg(first), self.reg(at));
        let (op, d, uses) = match second {
            None => (MInst { vop: vop::VPERMB, ..MInst::new(Op::V3, w as u8) }, Opnd::reg(d), vec![Opnd::reg(i), Opnd::reg(x)]),
            Some(y) => {
                let y = self.reg(y);
                (MInst { vop: vop::VPERMT2B, ..MInst::new(Op::VTernary, w as u8) }, Opnd::tied(d, 1), vec![Opnd::reg(x), Opnd::reg(i).late(), Opnd::reg(y).late()])
            }
        };
        if always_inside {
            self.push(op, &[d], &uses);
        } else {
            self.v3_where_no_bit(op, d, &uses, i, !(limit as u8 - 1));
        }
        true
    }

    pub fn wide_shuffle(&mut self, r: Value, a: Value, b: Value, m: ConstId) {
        let ty = self.ty(a);
        if !self.needed(a)
            && let Some((p, off)) = self.loaded_part(&Inst::Shuffle(a, b, m))
        {
            let from = self.memory_behind(a);
            let am = self.amode(p, off).within(from);
            return self.load_am(r, self.ty(r), am, MInst::READS);
        }
        if self.first_lanes(r, a, m) || self.repeated_row(r, a, m) {
            return;
        }
        if self.differences_beside_sums(r, a, b, m) {
            return;
        }
        if self.beside_zeros(r, a, b, m) {
            return;
        }
        let (sb, lanes) = (ty.scalar_bytes(), ty.lanes());
        let d = self.reg(r);
        let f = self.f;
        let mut bytes = Vec::with_capacity(64);
        for &l in f.consts[m].iter() {
            let l = l as u32;
            let (v, l) = if l >= lanes { (b, l - lanes) } else { (a, l) };
            let src = self.reg(v);
            bytes.extend((0..sb).map(|j| Some((src, (l * sb + j) as u8))));
        }
        self.wide_shuffle_part(d, &bytes);
    }
    pub fn wide_shuffle_part(&mut self, d: VReg, m: &[Option<(VReg, u8)>]) {
        let mut w = m.len().max(16);
        let mut picks: Vec<Option<(VReg, u8)>> = m.to_vec();
        let mut srcs: Vec<VReg> = vec![];
        for (v, _) in m.iter().flatten() {
            if !srcs.contains(v) {
                srcs.push(*v);
            }
        }
        for s in srcs {
            let used = |p: &&mut Option<(VReg, u8)>| p.is_some_and(|p| p.0 == s);
            let window = picks.iter().flatten().find(|p| p.0 == s).unwrap().1 as usize / w;
            let inside = picks.iter().flatten().filter(|p| p.0 == s).all(|p| p.1 as usize / w == window);
            if inside && window > 0 {
                let part = self.vec(w as u8);
                let whole = if self.out.vregs[s].bytes > 32 { 64 } else { 32 };
                self.vextract(if w == 32 { vop::VEXTRACTI64X4_ST } else { vop::VEXTRACTI128_ST }, whole, part, s, window as u8);
                picks.iter_mut().filter(used).for_each(|p| *p = p.map(|p| (part, p.1 % w as u8)));
            }
        }
        if picks.iter().flatten().any(|p| p.1 as usize >= w) {
            w = 64;
        }
        let mut srcs: Vec<VReg> = vec![];
        let mut mask: Vec<Pick> = picks
            .iter()
            .map(|p| {
                p.map(|(v, i)| {
                    let s = srcs.iter().position(|x| *x == v).unwrap_or_else(|| {
                        srcs.push(v);
                        srcs.len() - 1
                    });
                    (s, i)
                })
            })
            .collect();
        mask.resize(w, None);
        self.shuffle_srcs(d, &mut srcs, mask);
    }
    fn indices(&mut self, el: &[Pick], w: usize) -> VReg {
        let (n, e) = (el.len(), w / el.len());
        let bytes: Vec<u8> = el.iter().flat_map(|p| (p.map_or(0, |(s, i)| s as u64 * n as u64 + i as u64)).to_le_bytes().into_iter().take(e)).collect();
        self.rodata(&bytes)
    }
    fn permute_wide(&mut self, d: VReg, x: VReg, m: &[Pick]) {
        let w = m.len();
        let blocks = w / 16;
        let in_lane = m.iter().enumerate().all(|(i, p)| p.is_none_or(|p| p.1 as usize / 16 == i / 16));
        let same = |el: &[Pick], n: usize| -> Option<Vec<Pick>> {
            let mut one = vec![None; n];
            for (i, p) in el.iter().enumerate() {
                let Some((_, at)) = *p else { continue };
                let (base, k) = (i / n * n, i % n);
                if (at as usize) < base || at as usize >= base + n || one[k].is_some_and(|(_, q)| q as usize != at as usize - base) {
                    return None;
                }
                one[k] = Some((0, at - base as u8));
            }
            Some(one)
        };
        if let Some(one) = elements(m, 4).and_then(|el| same(&el, 4)) {
            return self.v2i(vop::VPSHUFD, w as u8, d, x, imm4(&one));
        }
        if w == 64
            && let Some(el) = elements(m, 16)
        {
            return self.v3i(vop::VSHUFI64X2, 64, d, x, x, imm4(&el));
        }
        if let Some(el) = elements(m, 8) {
            if let Some(one) = same(&el, 4) {
                return self.v2i(vop::VPERMQ, w as u8, d, x, imm4(&one));
            }
            let i = self.indices(&el, w);
            return self.v3(vop::VPERMQV, w as u8, d, i, x);
        }
        if in_lane {
            let c = self.byte_mask(m, |p| p.1 & 15);
            return self.v3(vop::VPSHUFB, w as u8, d, x, c);
        }
        for (e, op) in [(4, vop::VPERMD), (2, vop::VPERMW), (1, vop::VPERMB)] {
            if e == 1 && !self.has(op) {
                break;
            }
            if let Some(el) = elements(m, e) {
                let i = self.indices(&el, w);
                return self.v3(op, w as u8, d, i, x);
            }
        }
        debug_assert!(blocks > 1);
        let t: [VReg; 4] = std::array::from_fn(|_| self.vec(w as u8));
        for side in 0..2 {
            let words: Vec<Pick> = (0..w / 2).map(|k| m[2 * k + side].map(|p| (0, p.1 / 2))).collect();
            let i = self.indices(&words, w);
            self.v3(vop::VPERMW, w as u8, t[side], i, x);
            let pick: Vec<Pick> = m.iter().enumerate().map(|(k, p)| p.filter(|_| k % 2 == side).map(|p| (0, (k & 14) as u8 | p.1 & 1))).collect();
            let c = self.byte_mask(&pick, |p| p.1);
            self.v3(vop::VPSHUFB, w as u8, t[2 + side], t[side], c);
        }
        self.v3(vop::VPOR, w as u8, d, t[2], t[3]);
    }
    fn permute_two(&mut self, d: VReg, a: VReg, b: VReg, m: &[Pick]) -> bool {
        let w = m.len();
        if let Some(el) = elements(m, 16)
            && w == 64
        {
            for (x, y, first) in [(a, b, 0), (b, a, 1)] {
                let fits = el.iter().enumerate().all(|(k, p)| p.is_none_or(|p| (p.0 == first) == (k < 2)));
                if fits {
                    self.v3i(vop::VSHUFI64X2, 64, d, x, y, imm4(&el));
                    return true;
                }
            }
        }
        if let Some(el) = elements(m, 4) {
            let n = el.len();
            for (lo, hi, first) in [(a, b, 0), (b, a, 1)] {
                for by in 1..n {
                    let fits = el.iter().enumerate().all(|(k, p)| p.is_none_or(|p| (p.0 == first) == (k + by < n) && p.1 as usize == (k + by) % n));
                    if fits {
                        self.v3i(vop::VALIGND, w as u8, d, hi, lo, by as u8);
                        return true;
                    }
                }
            }
        }
        for (e, op) in [(8, vop::VPERMT2Q), (4, vop::VPERMT2D), (2, vop::VPERMT2W), (1, vop::VPERMT2B)] {
            if e == 1 && !self.has(op) {
                break;
            }
            if let Some(el) = elements(m, e) {
                let i = self.indices(&el, w);
                self.push(MInst { vop: op, ..MInst::new(Op::VTernary, w as u8) }, &[Opnd::tied(d, 1)], &[Opnd::reg(a), Opnd::reg(i).late(), Opnd::reg(b).late()]);
                return true;
            }
        }
        false
    }

    fn permute(&mut self, d: VReg, x: VReg, m: &[Pick]) {
        let w = m.len() as u8;
        if m.iter().enumerate().all(|(i, p)| p.is_none_or(|p| p.1 as usize == i)) {
            return self.copy(d, x);
        }
        let low = m.iter().flatten().all(|p| p.1 < 16);
        for (e, op) in [(1usize, vop::VPBROADCASTB), (2, vop::VPBROADCASTW), (4, vop::VPBROADCASTD), (8, vop::VPBROADCASTQ)] {
            if let Some(el) = elements(m, e)
                && el.iter().all(|p| p.is_none_or(|p| p.1 == 0))
                && (w >= 32 || e < 4)
            {
                return self.v2(op, w, d, x);
            }
        }
        if w == 16 && low {
            if let Some(el) = elements(m, 4) {
                return self.v2i(vop::VPSHUFD, 16, d, x, imm4(&el));
            }
            let c = self.byte_mask(m, |p| p.1);
            return self.v3(vop::VPSHUFB, 16, d, x, c);
        }
        if self.wide {
            return self.permute_wide(d, x, m);
        }
        if w == 32 {
            if let Some(el) = elements(m, 8) {
                return self.v2i(vop::VPERMQ, 32, d, x, imm4(&el));
            }
            let in_lane = m.iter().enumerate().all(|(i, p)| p.is_none_or(|p| p.1 as usize / 16 == i / 16));
            if let Some(el) = elements(m, 4) {
                if in_lane && (0..4).all(|k| el[k].is_none() || el[k + 4].is_none() || el[k].unwrap().1 & 3 == el[k + 4].unwrap().1 & 3) {
                    let one: Vec<Pick> = (0..4).map(|k| el[k].or(el[k + 4])).collect();
                    return self.v2i(vop::VPSHUFD, 32, d, x, imm4(&one));
                }
                let idx: Vec<u8> = el.iter().enumerate().flat_map(|(k, p)| (p.map_or(k as u8, |p| p.1) as u32).to_le_bytes()).collect();
                let c = self.rodata(&idx);
                return self.v3(vop::VPERMD, 32, d, c, x);
            }
            if in_lane {
                let c = self.byte_mask(m, |p| p.1 & 15);
                return self.v3(vop::VPSHUFB, 32, d, x, c);
            }
        }
        if self.shuffle_then_permute(d, x, m) {
            return;
        }
        let swapped = self.vec(32);
        self.v2i(vop::VPERMQ, 32, swapped, x, 0x4e);
        let same: Vec<Pick> = m.iter().enumerate().map(|(i, p)| p.filter(|p| p.1 as usize / 16 == i / 16)).collect();
        let cross: Vec<Pick> = m.iter().enumerate().map(|(i, p)| p.filter(|p| p.1 as usize / 16 != i / 16)).collect();
        let (c0, c1) = (self.byte_mask(&same, |p| p.1 & 15), self.byte_mask(&cross, |p| p.1 & 15));
        let (t0, t1) = (self.vec(w), self.vec(w));
        self.v3(vop::VPSHUFB, w, t0, x, c0);
        self.v3(vop::VPSHUFB, w, t1, swapped, c1);
        self.v3(vop::VPOR, w, d, t0, t1);
    }
    fn shuffle_then_permute(&mut self, d: VReg, x: VReg, m: &[Pick]) -> bool {
        let mut slots: [Vec<[u8; 8]>; 2] = [vec![], vec![]];
        let mut order = 0u8;
        for (k, c) in m.chunks(8).enumerate() {
            let Some(lane) = c.iter().flatten().map(|p| p.1 / 16).next() else { continue };
            if !c.iter().flatten().all(|p| p.1 / 16 == lane) {
                return false;
            }
            let pat: [u8; 8] = std::array::from_fn(|j| c[j].map_or(0x80, |p| p.1 & 15));
            let l = lane as usize;
            let at = slots[l].iter().position(|s| *s == pat).unwrap_or_else(|| {
                slots[l].push(pat);
                slots[l].len() - 1
            });
            if at >= 2 {
                return false;
            }
            order |= ((l * 2 + at) as u8) << (2 * k);
        }
        let bytes: Vec<u8> = slots.iter().flat_map(|s| (0..2).flat_map(move |k| s.get(k).copied().unwrap_or([0x80; 8]))).collect();
        let c = self.rodata(&bytes);
        let t = self.vec(32);
        self.v3(vop::VPSHUFB, 32, t, x, c);
        self.v2i(vop::VPERMQ, 32, d, t, order);
        true
    }
    fn byte_mask(&mut self, m: &[Pick], f: impl Fn((usize, u8)) -> u8) -> VReg {
        let b: Vec<u8> = m.iter().map(|p| p.map_or(0x80, &f)).collect();
        self.rodata(&b)
    }

    fn blend(&mut self, d: VReg, a: VReg, b: VReg, m: &[Pick]) -> bool {
        let w = m.len() as u8;
        if !m.iter().enumerate().all(|(i, p)| p.is_none_or(|p| p.1 as usize == i)) {
            return false;
        }
        let bits = |el: &[Pick]| el.iter().enumerate().fold(0u64, |x, (k, p)| x | (p.is_some_and(|p| p.0 == 1) as u64) << k);
        if self.wide {
            let (e, el) = [8, 4, 2, 1].into_iter().find_map(|e| elements(m, e).map(|el| (e, el))).unwrap();
            self.blend_const(e as u32, w, d, a, b, bits(&el));
            return true;
        }
        if let Some(el) = elements(m, 4) {
            self.v3i(vop::VPBLENDD, w, d, a, b, bits(&el) as u8);
            return true;
        }
        if let Some(mut el) = elements(m, 2)
            && (w == 16 || w == 32 && (0..8).all(|k| el[k].is_none() || el[k + 8].is_none() || el[k].map(|p| p.0) == el[k + 8].map(|p| p.0)))
        {
            if w == 32 {
                el = (0..8).map(|k| el[k].or(el[k + 8])).collect();
            }
            self.v3i(vop::VPBLENDW, w, d, a, b, bits(&el) as u8);
            return true;
        }
        let sel: Vec<u8> = m.iter().map(|p| if p.is_some_and(|p| p.0 == 1) { 0xff } else { 0 }).collect();
        let c = self.rodata(&sel);
        self.v4(vop::VPBLENDVB, w, d, a, b, c);
        true
    }

    fn two_source(&mut self, d: VReg, a: VReg, b: VReg, m: &[Pick]) -> bool {
        let w = m.len() as u8;
        if self.blend(d, a, b, m) {
            return true;
        }
        if w == 16 && m.iter().flatten().any(|p| p.1 >= 16) {
            return false;
        }
        if let Some(el) = elements(m, 32)
            && w == 64
            && el[1].is_some_and(|p| p.1 == 0)
            && el[0].is_none_or(|p| p.1 == 0 && p.0 != el[1].unwrap().0)
        {
            let (lo, hi) = if el[1].unwrap().0 == 0 { (b, a) } else { (a, b) };
            self.v3i(vop::VINSERTI64X4, 64, d, lo, hi, 1);
            return true;
        }
        if let Some(el) = elements(m, 16)
            && w == 32
            && (!self.wide || el[0].is_none_or(|p| p.1 == 0 && p.0 == 0) && el[1].is_some_and(|p| p.1 == 0))
        {
            let code = |p: Pick| p.map_or(0, |p| (p.0 as u8) << 1 | p.1);
            if el[0].is_none_or(|p| p.1 == 0 && p.0 == 0) && el[1].is_some_and(|p| p.1 == 0) {
                let hi = if el[1].unwrap().0 == 0 { a } else { b };
                self.v3i(vop::VINSERTI128, 32, d, a, hi, 1);
            } else {
                self.v3i(vop::VPERM2I128, 32, d, a, b, code(el[0]) | code(el[1]) << 4);
            }
            return true;
        }
        let in_lane = m.iter().enumerate().all(|(i, p)| p.is_none_or(|p| p.1 as usize / 16 == i / 16));
        if !in_lane {
            return if self.wide { self.permute_two(d, a, b, m) } else { self.slide_over_both(d, a, b, m) || self.pair_then_permute(d, a, b, m) || self.pair_then_pick(d, a, b, m) };
        }
        if self.pair_in_lanes(d, a, b, m) {
            return true;
        }
        if self.wide && w > 16 && self.permute_two(d, a, b, m) {
            return true;
        }
        let parts: [Vec<Pick>; 2] = std::array::from_fn(|s| m.iter().map(|p| p.filter(|p| p.0 == s)).collect());
        let (c0, c1) = (self.byte_mask(&parts[0], |p| p.1 & 15), self.byte_mask(&parts[1], |p| p.1 & 15));
        let (t0, t1) = (self.vec(w), self.vec(w));
        self.v3(vop::VPSHUFB, w, t0, a, c0);
        self.v3(vop::VPSHUFB, w, t1, b, c1);
        self.v3(vop::VPOR, w, d, t0, t1);
        true
    }
    fn slide_over_both(&mut self, d: VReg, a: VReg, b: VReg, m: &[Pick]) -> bool {
        for (first, a, b) in [(0usize, a, b), (1, b, a)] {
            let Some(n) = (1..32usize).filter(|n| *n != 16).find(|n| m.iter().enumerate().all(|(i, p)| p.is_none_or(|p| (p.0 ^ first) * 32 + p.1 as usize == i + n))) else { continue };
            let middle = self.vec(32);
            self.v3i(vop::VPERM2I128, 32, middle, a, b, 0x21);
            let (low, high) = if n < 16 { (a, middle) } else { (middle, b) };
            self.v3i(vop::VPALIGNR, 32, d, high, low, n as u8 & 15);
            return true;
        }
        false
    }
    fn pair_then_permute(&mut self, d: VReg, a: VReg, b: VReg, m: &[Pick]) -> bool {
        let turned: Vec<Pick> = [0usize, 2, 1, 3].iter().flat_map(|q| m[8 * q..8 * q + 8].to_vec()).collect();
        if !turned.iter().enumerate().all(|(i, p)| p.is_none_or(|p| p.1 as usize / 16 == i / 16)) {
            return false;
        }
        let t = self.vec(32);
        if !self.pair_in_lanes(t, a, b, &turned) {
            return false;
        }
        self.v2i(vop::VPERMQ, 32, d, t, 0b11_01_10_00);
        true
    }
    fn pair_then_pick(&mut self, d: VReg, a: VReg, b: VReg, m: &[Pick]) -> bool {
        let mut from = [0u8; 2];
        let mut parts = vec![];
        for (h, half) in m.chunks(16).enumerate() {
            let mut lanes = half.iter().flatten().map(|p| p.1 / 16);
            let Some(lane) = lanes.next() else { return false };
            if lanes.any(|l| l != lane) {
                return false;
            }
            from[h] = lane;
            let low = half.iter().map(|p| p.map(|p| (p.0, p.1 & 15)));
            let high = half.iter().map(|p| p.map(|p| (p.0, p.1 & 15 | 16)));
            parts.push(low.chain(high).collect::<Vec<Pick>>());
        }
        let (Some(p0), Some(p1)) = (in_lanes(&parts[0]), in_lanes(&parts[1])) else { return false };
        let (t0, t1) = (self.vec(32), self.vec(32));
        self.pair(t0, a, b, 32, p0);
        self.pair(t1, a, b, 32, p1);
        self.v3i(vop::VPERM2I128, 32, d, t0, t1, from[0] | (2 | from[1]) << 4);
        true
    }
    fn pair_in_lanes(&mut self, d: VReg, a: VReg, b: VReg, m: &[Pick]) -> bool {
        let Some(how) = in_lanes(m) else { return false };
        self.pair(d, a, b, m.len() as u8, how);
        true
    }
    fn pair(&mut self, d: VReg, a: VReg, b: VReg, w: u8, (op, swap, imm): InLanes) {
        let (x, y) = if swap { (b, a) } else { (a, b) };
        match imm {
            Some(imm) => self.v3i(op, w, d, x, y, imm),
            None => self.v3(op, w, d, x, y),
        }
    }
}
type InLanes = (Vop, bool, Option<u8>);
fn in_lanes(m: &[Pick]) -> Option<InLanes> {
    let lanes = m.len() / 16;
    const LO: [Vop; 4] = [vop::VPUNPCKLBW, vop::VPUNPCKLWD, vop::VPUNPCKLDQ, vop::VPUNPCKLQDQ];
    const HI: [Vop; 4] = [vop::VPUNPCKHBW, vop::VPUNPCKHWD, vop::VPUNPCKHDQ, vop::VPUNPCKHQDQ];
    for (k, e) in [1usize, 2, 4, 8].into_iter().enumerate() {
        let Some(el) = elements(m, e) else { continue };
        let per = 16 / e;
        for (op, base) in [(LO[k], 0), (HI[k], per / 2)] {
            for swap in [0usize, 1] {
                let ok = el.iter().enumerate().all(|(i, p)| {
                    let (lane, j) = (i / per, i % per);
                    p.is_none_or(|p| p.0 == (j & 1) ^ swap && p.1 as usize == lane * per + base + j / 2)
                });
                if ok {
                    return Some((op, swap == 1, None));
                }
            }
        }
    }
    if let Some(el) = elements(m, 8) {
        for swap in [0usize, 1] {
            if el.iter().enumerate().all(|(i, p)| p.is_none_or(|p| p.0 == (i & 1) ^ swap)) {
                let imm = el.iter().enumerate().fold(0, |x, (i, p)| x | (p.map_or(0, |p| p.1) & 1) << i);
                return Some((vop::VSHUFPD, swap == 1, Some(imm)));
            }
        }
    }
    if let Some(el) = elements(m, 4) {
        for swap in [0usize, 1] {
            let side = el.iter().enumerate().all(|(i, p)| p.is_none_or(|p| p.0 == (i % 4 / 2) ^ swap));
            let one: Vec<Pick> = (0..4).map(|k| (0..lanes).find_map(|l| el[k + 4 * l])).collect();
            let uniform = el.iter().enumerate().all(|(i, p)| p.is_none_or(|p| p.1 & 3 == one[i % 4].unwrap().1 & 3));
            if side && uniform {
                return Some((vop::VSHUFPS, swap == 1, Some(imm4(&one))));
            }
        }
    }
    for swap in [0usize, 1] {
        for n in 1..16usize {
            let ok = m.iter().enumerate().all(|(i, p)| {
                let (lane, j) = (i / 16, i % 16 + n);
                p.is_none_or(|p| if j < 16 { p.0 == swap && p.1 as usize == lane * 16 + j } else { p.0 != swap && p.1 as usize == lane * 16 + j - 16 })
            });
            if ok {
                return Some((vop::VPALIGNR, swap == 0, Some(n as u8)));
            }
        }
    }
    None
}
