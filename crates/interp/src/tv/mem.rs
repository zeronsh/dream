use super::term::*;
use crate::val::{MAX_VALUE_BYTES, Val};
use dream_base::{FxHashMap, FxHashSet};
use dream_ir::*;

#[derive(Default)]
pub struct Objects {
    pub slots: FxHashMap<u32, SlotData>,
    pub private: FxHashSet<u32>,
    pub wandering: FxHashSet<u32>,
    pub loose: FxHashMap<T, FxHashSet<u32>>,
    pub exclusive: FxHashSet<u32>,
    pub kept: FxHashSet<u32>,
    pub readonly: FxHashSet<u32>,
    pub globals: Vec<Global>,
    pub classes: FxHashMap<T, Vec<(u32, u32)>>,
    pub context: Option<u32>,
    pub apart: FxHashSet<T>,
    pub speculable: FxHashMap<T, (u64, u8)>,
    pub strays: Strays,
}

#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Strays {
    named: FxHashSet<Op>,
    others: bool,
    classes: FxHashSet<(u32, u32)>,
    apart: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Overlap {
    Disjoint,
    Within(u32),
    Partial,
    Unknown,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Write {
    pub node: T,
    pub addr: T,
    pub size: Option<u64>,
}

impl Eff {
    pub fn touches_memory(&self) -> bool {
        match self {
            Eff::Call(..) | Eff::CallPtr(_) | Eff::Syscall | Eff::Atomic(_) | Eff::Masked(_) => true,
            Eff::VolatileLoad(_) | Eff::VolatileStore => false,
            Eff::Opaque(i) => matches!(i, Inst::SwitchStack { .. } | Inst::Privileged(..)),
        }
    }
}

impl Terms {
    pub fn root(&self, t: T) -> Option<T> {
        let r = self.base(t)?;
        (!self.strays(r) || self.stays_inside(t, r)).then_some(r)
    }
    fn strays(&self, r: T) -> bool {
        let s = &self.objects.strays;
        match self.op(r) {
            _ if !s.others && s.named.is_empty() => false,
            o @ (Op::Param(_) | Op::Slot(_) | Op::Global(_) | Op::Thread | Op::Func(_)) => s.named.contains(&o),
            _ => s.others,
        }
    }
    fn stays_inside(&self, t: T, r: T) -> bool {
        let (off, parts) = self.split(t);
        let size = match self.op(r) {
            Op::Slot(s) => self.objects.slots.get(&s).map_or(0, |d| d.size as u64),
            Op::Global(g) => {
                let d = &self.objects.globals[g.0 as usize];
                d.data.len() as u64 + d.zeroed
            }
            _ => 0,
        };
        let most = parts.iter().filter(|p| p.0 != r).fold(off as u128, |n, (a, k)| n.saturating_add(self.bound(*a) as u128 * *k as u128));
        parts.contains(&(r, 1)) && most < size as u128
    }
    pub fn accessed(&mut self, p: T, classes: Vec<(u32, u32)>, apart: bool) {
        let o = &mut self.objects;
        match o.classes.get(&p) {
            Some(old) => {
                let differ = old.iter().filter(|c| !classes.contains(c)).chain(classes.iter().filter(|c| !old.contains(c)));
                o.strays.classes.extend(differ);
                o.strays.apart |= apart != o.apart.contains(&p);
            }
            None => {
                o.classes.insert(p, classes);
                if apart {
                    o.apart.insert(p);
                }
            }
        }
    }
    pub fn made_from_number(&mut self, t: T) {
        let Some(r) = self.base(t) else { return };
        if self.strays(r) || self.stays_inside(t, r) {
            return;
        }
        match self.op(r) {
            o @ (Op::Param(_) | Op::Slot(_) | Op::Global(_) | Op::Thread | Op::Func(_)) => {
                self.objects.strays.named.insert(o);
            }
            _ => self.objects.strays.others = true,
        }
    }
    fn base(&self, t: T) -> Option<T> {
        match self.op(t) {
            Op::Lin(_) => {
                let n = &self.nodes[t as usize];
                let mut found = None;
                for (a, k) in n.args.iter().zip(&n.coefs) {
                    if self.pointers.contains(a) {
                        if *k != 1 || found.is_some() {
                            return None;
                        }
                        found = Some(*a);
                    }
                }
                found
            }
            _ if self.pointers.contains(&t) => Some(t),
            _ => None,
        }
    }
    pub fn slot_of(&self, addr: T) -> Option<u32> {
        match self.op(self.root(addr)?) {
            Op::Slot(s) => Some(s),
            _ => None,
        }
    }
    pub fn is_private(&self, addr: T) -> bool {
        self.slot_of(addr).is_some_and(|s| self.objects.private.contains(&s))
    }
    pub fn maybe_private(&self, addr: T) -> bool {
        match self.root(addr).map(|r| self.op(r)) {
            Some(Op::Slot(s)) => self.objects.private.contains(&s),
            Some(Op::Param(_) | Op::Global(_) | Op::Thread | Op::Func(_) | Op::Load | Op::EffResult(_) | Op::EffError(_)) => false,
            _ => !self.objects.wandering.is_disjoint(&self.objects.private),
        }
    }
    fn differs_at(&self, base: T, addr: T) -> bool {
        match self.slot_of(addr) {
            Some(s) => self.objects.loose[&base].contains(&s),
            None => self.maybe_private(addr),
        }
    }
    pub fn common(&mut self, base: T) -> T {
        match self.op(base) {
            Op::MuMem(p, k) if self.objects.loose.contains_key(&base) => self.intern(Op::MuMem(p, k & !3), MEM, &[]),
            _ => base,
        }
    }
    fn maybe_slot(&self, addr: T) -> bool {
        match self.root(addr).map(|r| self.op(r)) {
            Some(Op::Slot(_)) => true,
            Some(Op::Param(_) | Op::Global(_) | Op::Thread | Op::Func(_) | Op::Load | Op::EffResult(_) | Op::EffError(_)) => false,
            _ => !self.objects.wandering.is_empty(),
        }
    }
    pub fn doubtful(&mut self, t: T) -> bool {
        if let Some(d) = self.doubts.get(&t) {
            return *d;
        }
        let args = self.args(t).to_vec();
        let d = match self.op(t) {
            Op::Mu(..) => self.soft.contains(&t),
            Op::Load => self.maybe_slot(args[1]),
            Op::MemFn(_) => self.maybe_slot(args[1]) || self.maybe_slot(args[2]) || self.doubtful(args[3]),
            Op::Pure(_) | Op::Lin(_) | Op::Concat | Op::Valid { .. } | Op::ValidLen { .. } => args.into_iter().any(|a| self.doubtful(a)),
            Op::EffResult(_) => matches!(self.op(args[0]), Op::Effect(Eff::Masked(_))),
            _ => false,
        };
        self.doubts.insert(t, d);
        d
    }
    pub fn soften(&mut self, symbol: T) -> bool {
        self.doubts.clear();
        self.soft.insert(symbol)
    }
    pub fn defined(&mut self, t: T) -> T {
        if !self.doubtful(t) {
            return self.bool(true);
        }
        let t = self.as_not(t).unwrap_or(t);
        if let Op::Valid { .. } = self.op(t) {
            return self.defined(self.arg(t, 0));
        }
        self.intern(Op::Defined, Type::B1, &[t])
    }
    pub fn never_written(&self, addr: T) -> bool {
        match self.root(addr).map(|r| self.op(r)) {
            Some(Op::Param(p)) => self.objects.readonly.contains(&p),
            Some(Op::Global(g)) => !self.objects.globals[g.0 as usize].writable,
            _ => false,
        }
    }
    fn unreachable_by_others(&self, addr: T) -> bool {
        match self.root(addr).map(|r| self.op(r)) {
            Some(Op::Slot(s)) => self.objects.private.contains(&s),
            Some(Op::Param(p)) => self.objects.exclusive.contains(&p) && !self.objects.kept.contains(&p),
            _ => false,
        }
    }

    fn apart(&self, x: T, y: T, depth: u32) -> bool {
        if x == y {
            return false;
        }
        for (a, b) in [(x, y), (y, x)] {
            if let Some((_, l, r)) = self.as_gamma(a) {
                let part = |t| self.root(t).is_some_and(|t| self.apart(t, b, depth + 1));
                return depth < 6 && part(l) && part(r);
            }
        }
        let early = |t: T| match self.op(t) {
            Op::Param(_) | Op::Global(_) | Op::Thread | Op::Func(_) => true,
            Op::Load => self.op(self.arg(t, 0)) == Op::MemInit && self.slot_of(self.arg(t, 1)).is_none(),
            _ => false,
        };
        let outside = |t: T| early(t) || matches!(self.op(t), Op::Load | Op::EffResult(_) | Op::EffError(_));
        for (a, b) in [(x, y), (y, x)] {
            match (self.op(a), self.op(b)) {
                (Op::Slot(_), Op::Slot(_)) | (Op::Global(_), Op::Global(_)) => return true,
                (Op::Slot(s), _) if early(b) || self.objects.private.contains(&s) && (outside(b) || !self.objects.wandering.contains(&s)) => return true,
                (Op::Param(p), _) if self.objects.exclusive.contains(&p) && (early(b) || !self.objects.kept.contains(&p) && outside(b)) => return true,
                _ => {}
            }
        }
        false
    }
    pub fn separate(&self, a: T, b: T) -> bool {
        if let (Some(x), Some(y)) = (self.root(a), self.root(b)) {
            let context = |t: T| matches!(self.op(t), Op::Param(p) if self.objects.context == Some(p));
            let claimed = |t: T| !self.objects.strays.apart && self.objects.apart.contains(&t);
            if self.apart(x, y, 0) || claimed(a) && context(y) || claimed(b) && context(x) {
                return true;
            }
        }
        let (Some(x), Some(y)) = (self.objects.classes.get(&a), self.objects.classes.get(&b)) else { return false };
        let known = |c: &&(u32, u32)| !self.objects.strays.classes.contains(c);
        x.iter().filter(known).any(|(d, c)| y.iter().filter(known).any(|(e, k)| d == e && c != k))
    }
    pub fn overlap(&mut self, a: T, n: u64, b: T, m: u64) -> Overlap {
        let d = self.lin(Type::I64, 0, [(a, 1), (b, u64::MAX)]);
        if let Some(d) = self.as_int(d) {
            let d = d as i64;
            return if d >= m as i64 || d <= -(n as i64) {
                Overlap::Disjoint
            } else if d >= 0 && (d as u64).checked_add(n).is_some_and(|end| end <= m) {
                Overlap::Within(d as u32)
            } else {
                Overlap::Partial
            };
        }
        if self.separate(a, b) { Overlap::Disjoint } else { Overlap::Unknown }
    }

    pub fn apart_from(&mut self, (a, n): (T, Option<u64>), (b, m): (T, Option<u64>)) -> bool {
        match (n, m) {
            (Some(0), _) | (_, Some(0)) => true,
            (Some(n), Some(m)) => self.overlap(a, n, b, m) == Overlap::Disjoint,
            _ => self.separate(a, b),
        }
    }

    pub fn slice(&mut self, v: T, off: u32, ty: Type) -> T {
        let from = self.ty(v);
        if let Some(c) = self.as_const(v) {
            let r = Val::from_bytes(ty, &c.to_bytes()[off as usize..]);
            return self.constant(ty, r.w);
        }
        if from == ty {
            return v;
        }
        if ty.is_vector() {
            let one = ty.scalar();
            let lanes = (0..ty.lanes()).map(|k| self.slice(v, off + k * one.bytes(), one)).collect();
            return self.concat(ty, lanes);
        }
        if from.is_vector() {
            let n = from.scalar_bytes();
            if ty.bytes() <= n {
                let l = self.lane(v, off / n);
                return self.slice(l, off % n, ty);
            }
            let whole = Type::int_of_bytes(ty.bytes());
            let part = Type::int_of_bytes(n);
            let pieces: Vec<(T, u64)> = (0..ty.bytes() / n)
                .map(|k| {
                    let l = self.lane(v, off / n + k);
                    let l = self.cast(CastOp::Bitcast, part, l);
                    (self.cast(CastOp::Zext, whole, l), 1u64 << (k * n * 8))
                })
                .collect();
            let sum = self.join(whole, pieces);
            return self.cast(CastOp::Bitcast, ty, sum);
        }
        if from.bytes() == ty.bytes() {
            return self.cast(CastOp::Bitcast, ty, v);
        }
        let whole = Type::int_of_bytes(from.bytes());
        let part = Type::int_of_bytes(ty.bytes());
        if let Some(p) = self.piece(v, off, part) {
            return self.cast(CastOp::Bitcast, ty, p);
        }
        let i = self.cast(CastOp::Bitcast, whole, v);
        let k = self.int(whole, off as u64 * 8);
        let s = self.bin(BinOp::LShr, whole, i, k);
        let s = self.cast(CastOp::Trunc, part, s);
        self.cast(CastOp::Bitcast, ty, s)
    }
    fn piece(&mut self, v: T, off: u32, ty: Type) -> Option<T> {
        match self.op(v) {
            Op::Const(_) => Some(self.slice(v, off, ty)),
            Op::Pure(Inst::Bin(o @ (BinOp::And | BinOp::Or | BinOp::Xor), ..)) => {
                let (a, b) = (self.arg(v, 0), self.arg(v, 1));
                let (a, b) = (self.piece(a, off, ty)?, self.piece(b, off, ty)?);
                Some(self.bin(o, ty, a, b))
            }
            Op::Lin(0) => {
                let (_, parts) = self.split(v);
                let mut spans: Vec<(u32, u32, T)> = vec![];
                for (t, k) in parts {
                    let inner = matches!(self.op(t), Op::Pure(Inst::Cast(CastOp::Zext, ..))).then(|| self.arg(t, 0))?;
                    let n = self.ty(inner);
                    if !k.is_power_of_two() || k.trailing_zeros() % 8 != 0 || n == Type::B1 {
                        return None;
                    }
                    let at = k.trailing_zeros() / 8;
                    spans.push((at, at + n.bytes(), inner));
                }
                spans.sort();
                if spans.windows(2).any(|w| w[0].1 > w[1].0) || spans.last()?.1 > self.ty(v).bytes() {
                    return None;
                }
                let end = off + ty.bytes();
                match spans.into_iter().find(|s| s.0 < end && off < s.1) {
                    None => Some(self.int(ty, 0)),
                    Some((from, to, inner)) if from <= off && end <= to => Some(self.slice(inner, off - from, ty)),
                    _ => None,
                }
            }
            _ => None,
        }
    }
    fn join(&mut self, whole: Type, pieces: Vec<(T, u64)>) -> T {
        let inner: Vec<Option<T>> = pieces.iter().map(|(p, _)| matches!(self.op(*p), Op::Pure(Inst::Cast(CastOp::Zext, ..))).then(|| self.arg(*p, 0))).collect();
        if let Some(Some(first)) = inner.first().copied() {
            let n = whole.bytes() as usize / pieces.len();
            if self.op(first) == Op::Load && self.ty(first).bytes() as usize == n {
                let (m, p) = (self.arg(first, 0), self.arg(first, 1));
                let all = self.load(m, p, whole);
                if self.op(all) == Op::Load && self.arg(all, 1) == p {
                    let same = (0..pieces.len()).all(|k| {
                        let q = self.add(p, (k * n) as u64);
                        let (mem, ty) = (self.arg(all, 0), self.ty(first));
                        Some(self.load(mem, q, ty)) == inner[k]
                    });
                    if same {
                        return all;
                    }
                }
            }
        }
        self.lin(whole, 0, pieces)
    }
    fn part(&mut self, v: T, off: u32, ty: Type) -> Option<T> {
        let from = self.ty(v);
        if from == ty {
            return Some(v);
        }
        if ty.scalar() == Type::B1 {
            return None;
        }
        if from == Type::B1 {
            return Some(self.cast(CastOp::Zext, ty, v));
        }
        if from.scalar() == Type::B1 {
            if ty != Type::I8 {
                return None;
            }
            let lane = self.lane(v, off);
            return Some(self.cast(CastOp::Zext, ty, lane));
        }
        Some(self.slice(v, off, ty))
    }

    pub fn load(&mut self, mem: T, addr: T, ty: Type) -> T {
        let ty = plain(ty);
        if let Some(t) = self.loads.get(&(mem, addr, ty)) {
            return *t;
        }
        let t = if ty.is_vector() {
            let one = ty.scalar();
            let lanes = (0..ty.lanes())
                .map(|k| {
                    let p = self.add(addr, (k * one.bytes()) as u64);
                    self.load(mem, p, one)
                })
                .collect();
            self.concat(ty, lanes)
        } else if ty.is_float() {
            let v = self.load(mem, addr, Type::int_of_bytes(ty.bytes()));
            self.cast(CastOp::Bitcast, ty, v)
        } else {
            self.read(mem, addr, ty)
        };
        self.loads.insert((mem, addr, ty), t);
        t
    }
    pub fn byte_of(&mut self, mem: T, addr: T, at: u32) -> T {
        let p = self.add(addr, at as u64);
        self.load(mem, p, Type::I8)
    }
    pub fn is_truth(&mut self, byte: T) -> T {
        let two = self.int(Type::I8, 2);
        self.ult(byte, two)
    }
    fn constant_data(&mut self, addr: T, ty: Type) -> Option<T> {
        let (off, parts) = self.split(addr);
        let [(g, 1)] = parts[..] else { return None };
        let Op::Global(g) = self.op(g) else { return None };
        let d = &self.objects.globals[g.0 as usize];
        let (n, total) = (ty.bytes() as u64, d.data.len() as u64 + d.zeroed);
        if d.writable || off.checked_add(n)? > total {
            return None;
        }
        if let Some((_, s, k)) = d.relocs.iter().find(|r| (r.0 as u64) < off + n && off < r.0 as u64 + 8).copied() {
            if ty != Type::I64 || !d.relocs.iter().any(|r| r.0 as u64 == off) {
                return None;
            }
            let base = match s {
                Sym::Func(f) => self.intern(Op::Func(f), Type::I64, &[]),
                Sym::Global(g) => self.intern(Op::Global(g), Type::I64, &[]),
            };
            self.pointers.insert(base);
            return Some(self.add(base, k as u64));
        }
        let bytes: Vec<u8> = (off..off + n).map(|i| d.data.get(i as usize).copied().unwrap_or(0)).collect();
        if ty.scalar() == Type::B1 && bytes.iter().any(|b| *b > 1) {
            return None;
        }
        Some(self.constant(ty, Val::from_bytes(ty, &bytes).w))
    }
    fn read(&mut self, mem: T, addr: T, ty: Type) -> T {
        let n = ty.bytes() as u64;
        let mut mem = mem;
        if self.never_written(addr) {
            if let Some(c) = self.constant_data(addr, ty) {
                return c;
            }
            mem = self.intern(Op::MemInit, MEM, &[]);
        }
        loop {
            self.steps += 1;
            if let Some((c, x, y)) = self.as_gamma(mem) {
                let (x, y) = (self.load(x, addr, ty), self.load(y, addr, ty));
                return self.gamma(c, x, y);
            }
            let node = self.nodes[mem as usize].clone();
            let a = &node.args;
            let (at, size) = match node.op {
                Op::Store => (a[1], Some(self.ty(a[2]).bytes() as u64)),
                Op::Fill => (a[1], self.as_int(a[3])),
                Op::Copy(_) => (a[1], self.as_int(a[3])),
                Op::EffMem => {
                    let touched = matches!(self.op(a[0]), Op::Effect(e) if e.touches_memory());
                    if !touched || self.unreachable_by_others(addr) {
                        mem = a[1];
                        continue;
                    }
                    let base = self.intern(Op::MemInit, MEM, &[]);
                    mem = self.intern(Op::EffMem, MEM, &[a[0], base]);
                    break;
                }
                Op::Partway(_) => (a[1], None),
                Op::MuMem(..) if self.objects.loose.contains_key(&mem) && !self.differs_at(mem, addr) => {
                    mem = self.common(mem);
                    break;
                }
                _ => break,
            };
            let how = match size {
                Some(0) => Overlap::Disjoint,
                Some(size) => self.overlap(addr, n, at, size),
                None if self.separate(addr, at) => Overlap::Disjoint,
                None => Overlap::Unknown,
            };
            match how {
                Overlap::Disjoint => {
                    mem = a[0];
                    continue;
                }
                Overlap::Within(off) => {
                    let found = match node.op {
                        Op::Store => self.part(a[2], off, ty),
                        Op::Copy(_) => {
                            let from = self.add(a[2], off as u64);
                            Some(self.load(a[0], from, ty))
                        }
                        _ if ty.scalar() == Type::B1 => None,
                        _ => Some(self.repeated(a[2], ty)),
                    };
                    if let Some(v) = found {
                        return v;
                    }
                }
                Overlap::Partial if n > 1 => {
                    let half = Type::int_of_bytes(ty.bytes() / 2);
                    let up = self.add(addr, n / 2);
                    let (lo, hi) = (self.load(mem, addr, half), self.load(mem, up, half));
                    let (lo, hi) = (self.cast(CastOp::Zext, ty, lo), self.cast(CastOp::Zext, ty, hi));
                    return self.lin(ty, 0, [(lo, 1), (hi, 1 << (n * 4))]);
                }
                _ => {}
            }
            mem = self.strip(mem, &[(addr, Some(n))]);
            break;
        }
        self.intern(Op::Load, ty, &[mem, addr])
    }
    pub fn repeated(&mut self, byte: T, ty: Type) -> T {
        if let Some(b) = self.as_int(byte) {
            return self.constant(ty, Val::from_bytes(ty, &[b as u8; MAX_VALUE_BYTES as usize]).w);
        }
        let whole = Type::I8.vec(ty.bytes());
        let v = if ty.bytes() == 1 { byte } else { self.pure(Inst::Splat(whole, Value(0)), whole, &[byte]) };
        if ty == Type::I8 { v } else { self.cast(CastOp::Bitcast, ty, v) }
    }
    pub fn strip(&mut self, mem: T, read: &[(T, Option<u64>)]) -> T {
        let mut kept = vec![];
        let mut m = mem;
        loop {
            let node = &self.nodes[m as usize];
            match node.op {
                Op::Store | Op::Fill => {
                    let (at, below) = (node.args[1], node.args[0]);
                    let size = if node.op == Op::Store { Some(self.ty(node.args[2]).bytes() as u64) } else { self.as_int(node.args[3]) };
                    let gone = read.iter().all(|r| self.apart_from(*r, (at, size)));
                    if !gone {
                        kept.push(m);
                    }
                    m = below;
                }
                Op::EffMem if !matches!(self.op(node.args[0]), Op::Effect(e) if e.touches_memory()) => m = node.args[1],
                Op::EffMem if read.iter().all(|r| self.unreachable_by_others(r.0)) => m = node.args[1],
                Op::EffMem if read.iter().any(|r| self.maybe_private(r.0)) => break,
                Op::EffMem => {
                    let e = node.args[0];
                    let base = self.intern(Op::MemInit, MEM, &[]);
                    m = self.intern(Op::EffMem, MEM, &[e, base]);
                    break;
                }
                Op::MuMem(..) if self.objects.loose.contains_key(&m) && read.iter().all(|r| !self.differs_at(m, r.0)) => {
                    m = self.common(m);
                    break;
                }
                _ => break,
            }
        }
        for k in kept.into_iter().rev() {
            let mut args = self.args(k).to_vec();
            args[0] = m;
            m = self.intern(self.op(k), MEM, &args);
        }
        m
    }

    pub fn compare_memory(&mut self, equal: bool, mem: T, a: T, b: T, len: T) -> T {
        let n = self.as_int(len);
        let mem = self.strip(mem, &[(a, n), (b, n)]);
        self.intern(Op::MemFn(equal), if equal { Type::B1 } else { Type::I32 }, &[mem, a, b, len])
    }

    pub fn store(&mut self, mem: T, addr: T, v: T) -> T {
        if self.op(mem) == Op::Store && self.arg(mem, 1) == addr && self.ty(self.arg(mem, 2)).bytes() == self.ty(v).bytes() {
            let below = self.arg(mem, 0);
            return self.store(below, addr, v);
        }
        self.intern(Op::Store, MEM, &[mem, addr, v])
    }

    pub fn token(&mut self, mem: T, memo: &mut FxHashMap<T, T>) -> T {
        if let Some(t) = memo.get(&mem) {
            return *t;
        }
        let mut m = mem;
        let t = loop {
            if let Some((c, x, y)) = self.as_gamma(m) {
                let (x, y) = (self.token(x, memo), self.token(y, memo));
                break self.gamma(c, x, y);
            }
            match self.op(m) {
                Op::Store | Op::Fill | Op::Copy(_) | Op::Partway(_) => m = self.arg(m, 0),
                Op::EffMem => break self.arg(m, 0),
                _ => break self.common(m),
            }
        };
        memo.insert(mem, t);
        t
    }

    pub fn claiming(&mut self, mut list: Vec<Claim>) -> u32 {
        if list.is_empty() {
            return 0;
        }
        list.sort_by_key(|c| format!("{c:?}"));
        list.dedup();
        let k = self.claims.iter().position(|c| *c == list).unwrap_or_else(|| {
            self.claims.push(list);
            self.claims.len() - 1
        });
        k as u32 + 1
    }
    fn claimed(&self, claims: u32) -> &[Claim] {
        if claims == 0 { &[] } else { &self.claims[claims as usize - 1] }
    }
    pub fn allows(&self, given: Access, wanted: Access) -> bool {
        let covers = |g: &Claim, w: &Claim| match (*g, *w) {
            (Claim::Class { domain, class, depth }, Claim::Class { domain: d, class: c, depth: k }) => domain == d && class == c && depth <= k,
            (g, w) => g == w,
        };
        (given.write || !wanted.write) && (given.made || !wanted.made) && (wanted.in_page || !given.in_page) && self.claimed(wanted.claims).iter().all(|w| self.claimed(given.claims).iter().any(|g| covers(g, w)))
    }
    fn whole_classes(&self, a: Access) -> impl Iterator<Item = (u32, u32)> {
        self.claimed(a.claims).iter().filter_map(|c| match *c {
            Claim::Class { domain, class, depth: 0 } => Some((domain, class)),
            _ => None,
        })
    }
    pub fn has_class(&self, a: Access) -> bool {
        self.whole_classes(a).next().is_some()
    }
    pub fn other_class(&self, a: Access, b: Access) -> bool {
        self.whole_classes(a).any(|(d, c)| self.whole_classes(b).any(|(e, k)| d == e && c != k))
    }
    pub fn inside(&self, (a, n): (T, u64), (b, m): (T, u64)) -> bool {
        let ((x, p), (y, q)) = (self.split(a), self.split(b));
        p == q && x.wrapping_sub(y).checked_add(n).is_some_and(|end| end <= m)
    }
    fn needs_no_claim(&self, addr: T) -> bool {
        match self.root(addr).map(|r| self.op(r)) {
            Some(Op::Slot(_)) => true,
            Some(Op::Global(g)) => !self.objects.globals[g.0 as usize].writable || self.objects.exclusive.is_empty() && self.objects.readonly.is_empty(),
            _ => false,
        }
    }

    pub fn valid(&mut self, addr: T, size: u64, mut access: Access) -> T {
        if size == 0 {
            return self.bool(true);
        }
        access.write &= self.slot_of(addr).is_none();
        access.made &= !self.needs_no_claim(addr);
        let (align_log2, write) = (access.align_log2, access.write);
        let silent = !access.made && access.claims == 0;
        let (off, parts) = self.split(addr);
        if let [(r, 1)] = parts[..] {
            let known = match self.op(r) {
                Op::Slot(s) => self.objects.slots.get(&s).map(|d| (d.size as u64, d.align_log2, true)),
                Op::Global(g) => {
                    let d = &self.objects.globals[g.0 as usize];
                    Some((d.data.len() as u64 + d.zeroed, d.align_log2, d.writable))
                }
                _ => None,
            };
            if let Some((total, align, writable)) = known {
                let inside = off.checked_add(size).is_some_and(|e| e <= total);
                if !inside && (self.strays(r) || access.in_page) {
                    return self.intern(Op::Valid { size, access }, Type::B1, &[addr]);
                }
                if !inside || write && !writable {
                    return self.bool(false);
                }
                if silent && align >= align_log2 && off & ((1 << align_log2) - 1) == 0 {
                    return self.bool(true);
                }
            }
        } else if let Some(r) = self.root(addr).filter(|_| silent) {
            let known = match self.op(r) {
                Op::Slot(s) => self.objects.slots.get(&s).map(|d| (d.size as u64, d.align_log2)),
                Op::Global(g) if !write => Some(&self.objects.globals[g.0 as usize]).map(|d| (d.data.len() as u64 + d.zeroed, d.align_log2)),
                _ => None,
            };
            let index = self.lin(Type::I64, 0, [(addr, 1), (r, u64::MAX)]);
            let (off, parts) = self.split(index);
            let aligned = parts.iter().map(|p| p.1).chain([off]).all(|k| k & ((1 << align_log2) - 1) == 0);
            if known.is_some_and(|(total, align)| aligned && align >= align_log2 && self.bound(index).checked_add(size).is_some_and(|e| e <= total)) {
                return self.bool(true);
            }
        }
        self.intern(Op::Valid { size, access }, Type::B1, &[addr])
    }

    pub fn writes(&self, mem: T) -> (Vec<Write>, T) {
        let mut list = vec![];
        let mut m = mem;
        loop {
            let n = &self.nodes[m as usize];
            let size = match n.op {
                Op::Store => Some(self.ty(n.args[2]).bytes() as u64),
                Op::Fill | Op::Copy(_) | Op::Partway(_) => self.as_int(n.args[3]),
                Op::EffMem if !matches!(self.op(n.args[0]), Op::Effect(e) if e.touches_memory()) => {
                    m = n.args[1];
                    continue;
                }
                Op::EffMem => return (list, n.args[0]),
                _ => return (list, m),
            };
            list.push(Write { node: m, addr: n.args[1], size });
            m = n.args[0];
        }
    }
    pub fn private_writes(&self, mem: T) -> (Vec<Write>, Vec<T>) {
        let (mut list, mut bases) = (vec![], vec![]);
        let mut seen = FxHashSet::default();
        let mut stack = vec![mem];
        while let Some(m) = stack.pop() {
            if !seen.insert(m) {
                continue;
            }
            let n = &self.nodes[m as usize];
            let size = match n.op {
                Op::Store => Some(self.ty(n.args[2]).bytes() as u64),
                Op::Fill | Op::Copy(_) | Op::Partway(_) => self.as_int(n.args[3]),
                Op::EffMem => {
                    stack.push(n.args[1]);
                    continue;
                }
                Op::Pure(Inst::Select(..)) => {
                    stack.extend([n.args[1], n.args[2]]);
                    continue;
                }
                _ => {
                    bases.push(m);
                    continue;
                }
            };
            if self.maybe_private(n.args[1]) {
                list.push(Write { node: m, addr: n.args[1], size });
            }
            stack.push(n.args[0]);
        }
        (list, bases)
    }
    pub fn uninitialized(&self, t: T) -> bool {
        match self.op(t) {
            Op::Load => self.op(self.arg(t, 0)) == Op::MemInit && self.slot_of(self.arg(t, 1)).is_some(),
            Op::Pure(Inst::Cast(CastOp::Bitcast | CastOp::Trunc, ..)) => self.uninitialized(self.arg(t, 0)),
            Op::Lin(_) => {
                let n = &self.nodes[t as usize];
                n.args.iter().zip(&n.coefs).any(|(a, k)| k & 1 == 1 && self.uninitialized(*a))
            }
            Op::Concat => self.args(t).iter().all(|a| self.uninitialized(*a)),
            _ => false,
        }
    }
}
