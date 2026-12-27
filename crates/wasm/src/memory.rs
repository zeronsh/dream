use crate::code::{Code, Num, Op, Var};
use crate::helpers::{Helper, LARGEST_HELPED_MOVE};
use crate::op::*;
use crate::select::{Held, Role, Select};
use dream_ir::{BinOp, CastOp, GlobalId, Inst, Mem, RmwOp, Type, Value};

const LARGEST_INLINE_COPY: i64 = 64;
const LARGEST_BRIEF_COPY: i64 = 8;
const LARGEST_INLINE_COMPARISON: i64 = 16;
const HIGHEST_DEPTH: u32 = 6;
const LARGEST_OFFSET_IN_A_GLOBAL: u128 = 1 << 31;

#[derive(Clone, Copy)]
pub enum Spot {
    Offset(u32),
    Global(GlobalId, i32),
}

impl Select<'_> {
    pub fn address(&mut self, base: Value, index: Value, scale: u32, disp: i32) {
        self.scaled(base, index, scale);
        self.plus(disp as i64);
    }
    fn plus(&mut self, disp: i64) {
        if disp as i32 != 0 {
            self.i32(disp as i32);
            self.put(i32_add);
        }
    }
    fn index(&mut self, index: Value, scale: u32) {
        self.emit_low(index);
        if scale.is_power_of_two() {
            if scale > 1 {
                self.i32(scale.trailing_zeros() as i32);
                self.put(i32_shl);
            }
        } else {
            self.i32(scale as i32);
            self.put(i32_mul);
        }
    }
    fn scaled(&mut self, base: Value, index: Value, scale: u32) {
        self.emit(base);
        if index.is_some() {
            self.index(index, scale);
            self.put(i32_add);
        }
    }
    fn highest(&self, v: Value, depth: u32) -> u64 {
        let end = u64::MAX >> (64 - self.ty(v).scalar_bits().min(64));
        let known = |v: Value| if depth == 0 { u64::MAX } else { self.highest(v, depth - 1) };
        let within = |x: Option<u64>| x.unwrap_or(end).min(end);
        let constant = |v: Value| self.f.as_iconst(v).map(|k| k as u64 & end);
        let exact = |x: Option<u64>| if x.is_some_and(|x| x <= end) { x.unwrap() } else { end };
        match self.f.def_inst(v) {
            Some(Inst::Iconst(_, k)) => k as u64 & end,
            Some(Inst::Cast(CastOp::Zext, _, a)) => within(Some(known(a).min(u64::MAX >> (64 - self.ty(a).scalar_bits())))),
            Some(Inst::Cast(CastOp::Trunc, _, a)) => within(Some(known(a))),
            Some(Inst::Bin(BinOp::And | BinOp::UMin, a, b)) => within(Some(known(a).min(known(b)))),
            Some(Inst::Bin(BinOp::URem, _, b)) => within(constant(b).and_then(|k| k.checked_sub(1))),
            Some(Inst::Bin(BinOp::LShr, a, b)) => constant(b).filter(|k| *k < self.ty(v).scalar_bits() as u64).map_or(end, |k| known(a).min(end) >> k),
            Some(Inst::Bin(BinOp::Add, a, b)) => exact(known(a).checked_add(known(b))),
            Some(Inst::Bin(BinOp::Mul, a, b)) => exact(known(a).checked_mul(known(b))),
            Some(Inst::Bin(BinOp::Shl, a, b)) => exact(constant(b).filter(|k| *k < 32).and_then(|k| known(a).checked_mul(1 << k))),
            _ => end,
        }
    }
    fn never_wraps(&self, index: Value, scale: u32, disp: i64) -> bool {
        let last = self.highest(index, HIGHEST_DEPTH) as u128 * scale as u128 + disp as u128;
        last < LARGEST_OFFSET_IN_A_GLOBAL
    }
    pub fn place(&mut self, p: Value, o: i32) -> Spot {
        match self.f.def_inst(p) {
            Some(Inst::GlobalAddr(g, d)) => {
                self.op(Op::Global(g, d.wrapping_add(o)));
                return Spot::Offset(0);
            }
            Some(Inst::SlotAddr(s, d)) => {
                let at = self.slot(s, d) + o as i64;
                self.get(self.frame.unwrap());
                return if self.is_in_frame(at) { Spot::Offset(at as u32) } else { self.offset(at) };
            }
            Some(Inst::Addr { base, index, scale, disp }) if self.is_inline(p) => {
                let disp = disp as i64 + o as i64;
                if let Some(Inst::SlotAddr(s, d)) = self.f.def_inst(base)
                    && index.is_some()
                    && let at = self.slot(s, d) + disp
                    && self.is_free(at)
                {
                    self.get(self.frame.unwrap());
                    self.index(index, scale);
                    self.put(i32_add);
                    return Spot::Offset(at as u32);
                }
                if let Some(Inst::GlobalAddr(g, d)) = self.f.def_inst(base)
                    && index.is_some()
                    && disp >= 0
                    && self.never_wraps(index, scale, disp)
                    && let Ok(d) = i32::try_from(d as i64 + disp)
                {
                    self.index(index, scale);
                    if !self.small && scale.is_power_of_two() && scale > 1 {
                        self.op(Op::Global(g, d));
                        self.put(i32_add);
                        return Spot::Offset(0);
                    }
                    return Spot::Global(g, d);
                }
                self.scaled(base, index, scale);
                return self.offset(disp);
            }
            _ => {}
        }
        self.emit(p);
        self.offset(o as i64)
    }
    fn is_in_frame(&self, offset: i64) -> bool {
        (0..self.body.frame as i64).contains(&offset)
    }
    fn is_free(&self, offset: i64) -> bool {
        (0..=self.largest_free_offset).contains(&offset)
    }
    fn offset(&mut self, at: i64) -> Spot {
        if self.is_free(at) {
            return Spot::Offset(at as u32);
        }
        self.plus(at);
        Spot::Offset(0)
    }
    pub fn access(&mut self, code: Code, spot: Spot, align: u8) {
        self.op(match spot {
            Spot::Offset(o) => Op::Mem(code, o, align),
            Spot::Global(g, o) => Op::MemOfGlobal(code, g, o, align),
        });
    }
    pub fn access_lane(&mut self, code: Code, spot: Spot, align: u8, lane: u8) {
        self.op(match spot {
            Spot::Offset(o) => Op::MemLane(code, o, align, lane),
            Spot::Global(g, o) => Op::MemLaneOfGlobal(code, g, o, align, lane),
        });
    }
    pub fn load(&mut self, code: Code, p: Value, o: i32, m: Mem, bytes: u32) {
        let spot = self.place(p, o);
        self.access(code, spot, m.align_log2.min(bytes.trailing_zeros() as u8));
    }
    pub fn load_plain(&mut self, ty: Type, p: Value, o: i32, m: Mem) {
        let (code, bytes) = match ty {
            Type::B1 | Type::I8 => (i32_load8_u, 1),
            Type::I16 => (i32_load16_u, 2),
            Type::I64 => (i64_load, 8),
            Type::F32 => (f32_load, 4),
            Type::F64 => (f64_load, 8),
            _ => (i32_load, 4),
        };
        self.load(code, p, o, m, bytes);
    }
    pub fn store(&mut self, v: Value, p: Value, o: i32, m: Mem) {
        let ty = self.ty(v);
        if ty.is_vector() {
            return self.store_vector(v, p, o, m);
        }
        let spot = self.place(p, o);
        let mut bytes = ty.bytes();
        let mut from = v;
        while let Some(Inst::Cast(CastOp::Trunc, to, a)) = self.inlined(from) {
            if to == Type::B1 {
                break;
            }
            from = a;
        }
        let wide = Num::of(self.ty(from)) == Num::I64;
        let code = match ty {
            Type::F32 => f32_store,
            Type::F64 => f64_store,
            _ if ty.is_ptr() && bytes == 8 => {
                self.emit(v);
                self.put(i64_extend_i32_u);
                self.access(i64_store, spot, m.align_log2.min(3));
                return;
            }
            _ if wide && bytes < 8 && self.inlined(from).is_none_or(|op| matches!(op, Inst::Load(..) | Inst::Call(..))) => {
                self.emit(from);
                self.access([i64_store8, i64_store16, i64_store32][bytes.trailing_zeros() as usize], spot, m.align_log2.min(bytes.trailing_zeros() as u8));
                return;
            }
            Type::I64 => i64_store,
            Type::B1 | Type::I8 => i32_store8,
            Type::I16 => i32_store16,
            _ => i32_store,
        };
        if wide && bytes < 8 {
            self.emit_low(from);
        } else {
            self.emit(from);
        }
        if ty.is_ptr() {
            bytes = 4;
        }
        self.access(code, spot, m.align_log2.min(bytes.trailing_zeros() as u8));
    }

    fn largest_inline_copy(&self) -> i64 {
        if self.is_brief { LARGEST_BRIEF_COPY } else { LARGEST_INLINE_COPY }
    }
    pub fn mem_copy(&mut self, d: Value, s: Value, n: Value) {
        if let Some(count) = self.f.as_iconst(n).filter(|n| (0..=self.largest_inline_copy()).contains(n)) {
            if let Some(Inst::GlobalAddr(g, o)) = self.f.def_inst(s)
                && !self.m.globals[g].writable
            {
                return self.copy_of_data(d, g, o, count as u32);
            }
            let (to, from) = (self.hold_apart(d), self.hold_apart(s));
            let parts = pieces(count as u32);
            let mut read: Vec<Var> = vec![];
            for (at, size) in &parts {
                let near = self.near(from);
                self.op(Op::Mem([i32_load8_u, i32_load16_u, i32_load, i64_load, v128_load][size.trailing_zeros() as usize], near + at, 0));
                read.push(self.stash([Num::I32, Num::I32, Num::I32, Num::I64, Num::V128][size.trailing_zeros() as usize]));
            }
            for ((at, size), x) in parts.iter().zip(read) {
                let near = self.near(to);
                self.get(x);
                self.op(Op::Mem([i32_store8, i32_store16, i32_store, i64_store, v128_store][size.trailing_zeros() as usize], near + at, 0));
            }
            return;
        }
        self.emit(d);
        self.emit(s);
        self.emit_low(n);
        if self.role == Role::Helper || self.f.as_iconst(n).is_some_and(|n| !(0..=LARGEST_HELPED_MOVE).contains(&n)) {
            self.put(memory_copy);
        } else {
            self.helper(Helper::MemMove);
        }
    }
    fn copy_of_data(&mut self, d: Value, g: GlobalId, o: i32, count: u32) {
        let to = self.hold_apart(d);
        for (at, size) in fewest(count) {
            let near = self.near(to);
            let k = size.trailing_zeros() as usize;
            self.op(Op::Global(g, o.wrapping_add(at as i32)));
            self.op(Op::Mem([i32_load8_u, i32_load16_u, i32_load, i64_load, v128_load][k], 0, 0));
            self.op(Op::Mem([i32_store8, i32_store16, i32_store, i64_store, v128_store][k], near + at, 0));
        }
    }
    pub fn mem_set(&mut self, d: Value, b: Value, n: Value) {
        if let Some(count) = self.f.as_iconst(n).filter(|n| (0..=LARGEST_INLINE_COPY).contains(n))
            && let Some(byte) = self.f.as_iconst(b)
        {
            let to = self.hold_apart(d);
            let whole = u64::from_ne_bytes([byte as u8; 8]);
            for (at, size) in pieces(count as u32) {
                let near = self.near(to);
                match size {
                    16 => self.vector([byte as u8; 16]),
                    8 => self.i64(whole as i64),
                    _ => self.i32(whole as u32 as i32),
                }
                self.op(Op::Mem([i32_store8, i32_store16, i32_store, i64_store, v128_store][size.trailing_zeros() as usize], near + at, 0));
            }
            return;
        }
        let is_there = self.f.as_iconst(n).is_some_and(|n| n != 0) || matches!(self.f.def_inst(d), Some(Inst::SlotAddr(..) | Inst::GlobalAddr(..)));
        if is_there {
            self.emit(d);
            self.emit(b);
            self.emit_low(n);
            return self.put(memory_fill);
        }
        let (to, with) = (self.hold_apart(d), self.hold_apart(b));
        self.emit_low(n);
        let n = self.keep(Num::I32);
        self.op(Op::If);
        self.held(to);
        self.held(with);
        self.get(n);
        self.put(memory_fill);
        self.op(Op::End);
    }
    fn hold_apart(&mut self, p: Value) -> Held {
        if self.is_again_here(p) {
            return Held::Again(p);
        }
        let held = self.hold(p);
        self.put(drop);
        held
    }
    fn near(&mut self, h: Held) -> u32 {
        if let Held::Again(p) = h
            && let Some(Inst::SlotAddr(s, o)) = self.f.def_inst(p)
            && let at = self.slot(s, o)
            && self.is_in_frame(at)
        {
            self.get(self.frame.unwrap());
            return at as u32;
        }
        self.held(h);
        0
    }
    pub fn mem_eq(&mut self, a: Value, b: Value, n: Value) {
        if let Some(count) = self.f.as_iconst(n).filter(|n| (1..=LARGEST_INLINE_COMPARISON).contains(n)) {
            let (x, y) = (self.hold_apart(a), self.hold_apart(b));
            let parts = overlapping(count as u32);
            let wide = parts[0].1 == 8;
            for (k, (at, size)) in parts.iter().enumerate() {
                for h in [x, y] {
                    let near = self.near(h);
                    let code = match (size, wide) {
                        (1, false) => i32_load8_u,
                        (2, false) => i32_load16_u,
                        (4, false) => i32_load,
                        (1, true) => i64_load8_u,
                        (2, true) => i64_load16_u,
                        (4, true) => i64_load32_u,
                        _ => i64_load,
                    };
                    self.op(Op::Mem(code, near + at, 0));
                }
                if parts.len() == 1 {
                    self.put(if wide { i64_eq } else { i32_eq });
                    return;
                }
                self.put(if wide { i64_xor } else { i32_xor });
                if k > 0 {
                    self.put(if wide { i64_or } else { i32_or });
                }
            }
            self.put(if wide { i64_eqz } else { i32_eqz });
            return;
        }
        self.emit(a);
        self.emit(b);
        self.emit_low(n);
        self.helper(Helper::MemEq);
    }

    pub fn atomic(&mut self, op: RmwOp, ty: Type, p: Value, x: Value) {
        let to = self.hold_apart(p);
        let with = self.hold_apart(x);
        self.held(to);
        self.load_here(ty);
        let old = self.stash(Num::of(ty));
        self.held(to);
        let wide = ty == Type::I64;
        let plain = |narrow: Code, wide_: Code| if wide { wide_ } else { narrow };
        if op != RmwOp::Xchg {
            self.get(old);
        }
        self.held(with);
        match op {
            RmwOp::Add => self.put(plain(i32_add, i64_add)),
            RmwOp::Sub => self.put(plain(i32_sub, i64_sub)),
            RmwOp::And => self.put(plain(i32_and, i64_and)),
            RmwOp::Or => self.put(plain(i32_or, i64_or)),
            RmwOp::Xor => self.put(plain(i32_xor, i64_xor)),
            RmwOp::Xchg => {}
            RmwOp::SMin | RmwOp::SMax | RmwOp::UMin | RmwOp::UMax => unreachable!("written as a loop before"),
        }
        if ty == Type::B1 {
            self.i32(1);
            self.put(i32_and);
        }
        self.store_here(ty);
        self.get(old);
    }
    fn load_here(&mut self, ty: Type) {
        let align = ty.bytes().trailing_zeros() as u8;
        self.op(match ty {
            Type::B1 | Type::I8 => Op::Mem(i32_load8_u, 0, 0),
            Type::I16 => Op::Mem(i32_load16_u, 0, 1),
            Type::I64 => Op::Mem(i64_load, 0, 3),
            Type::F32 => Op::Mem(f32_load, 0, 2),
            Type::F64 => Op::Mem(f64_load, 0, 3),
            _ => Op::Mem(i32_load, 0, align.min(2)),
        });
    }
    fn store_here(&mut self, ty: Type) {
        if ty.is_ptr() && ty.bytes() == 8 {
            self.put(i64_extend_i32_u);
        }
        self.op(match ty {
            Type::B1 | Type::I8 => Op::Mem(i32_store8, 0, 0),
            Type::I16 => Op::Mem(i32_store16, 0, 1),
            Type::I64 => Op::Mem(i64_store, 0, 3),
            Type::F32 => Op::Mem(f32_store, 0, 2),
            Type::F64 => Op::Mem(f64_store, 0, 3),
            _ if ty.bytes() == 8 => Op::Mem(i64_store, 0, 3),
            _ => Op::Mem(i32_store, 0, 2),
        });
    }
    pub fn exchange(&mut self, p: Value, e: Value, x: Value, results: Vec<Value>) {
        let ty = self.ty(e);
        let num = Num::of(ty);
        let to = self.hold_apart(p);
        let bits = ty.scalar_bits();
        if bits < 32 { self.emit_zero(e) } else { self.emit(e) }
        let wanted = self.stash(num);
        let new = self.hold_apart(x);
        self.held(to);
        self.held(to);
        self.load_here(ty);
        let old = self.stash(num);
        self.held(new);
        self.get(old);
        self.get(old);
        self.get(wanted);
        self.put(match num {
            Num::I64 => i64_eq,
            Num::F32 => f32_eq,
            Num::F64 => f64_eq,
            _ => i32_eq,
        });
        let hit = self.keep(Num::I32);
        self.put(select);
        self.store_here(ty);
        self.get(hit);
        self.result(results[1]);
        self.get(old);
        self.result(results[0]);
    }
}

pub fn pieces(count: u32) -> Vec<(u32, u32)> {
    let mut parts = vec![];
    let mut at = 0;
    while at < count {
        let size = 1 << (count - at).min(16).ilog2();
        parts.push((at, size));
        at += size;
    }
    parts
}

fn fewest(count: u32) -> Vec<(u32, u32)> {
    let mut parts: Vec<_> = (0..count / 16).map(|k| (k * 16, 16)).collect();
    let (at, rest) = (count / 16 * 16, count % 16);
    if rest != 0 {
        let size = if rest.is_power_of_two() { rest } else { (rest.next_power_of_two()).min(count.next_power_of_two() / 2) };
        if rest == 3 && count == 3 || size > count {
            parts.extend(pieces(rest).into_iter().map(|(k, size)| (at + k, size)));
        } else {
            for k in 0..rest.div_ceil(size) {
                let start = (at + k * size).min(count - size);
                parts.push((start, size));
            }
        }
    }
    parts
}

fn overlapping(count: u32) -> Vec<(u32, u32)> {
    let size = 1 << count.ilog2().min(3);
    let mut parts: Vec<_> = (0..count / size).map(|k| (k * size, size)).collect();
    if count % size != 0 {
        parts.push((count - size, size));
    }
    parts
}
