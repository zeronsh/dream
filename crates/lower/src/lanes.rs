use crate::fx::Fx;
use dream_ir::{BinOp, CastOp, Inst, RedOp, Type, UnOp, Value};
use dream_thir::{Intrinsic, Ty};

const BLOCK: u32 = 16;
const PAST_ONE_BLOCK: u8 = 0x70;

pub struct Lanes {
    pub from: Ty,
    pub to: Ty,
    pub ty: Type,
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    pub fn lanes(&mut self, op: Intrinsic, v: &[Value], l: &Lanes) -> Result<Value, &'static str> {
        use Intrinsic as I;
        let ty = l.ty;
        let from = v.first().map_or(ty, |x| self.b.ty(*x));
        let signed = crate::intrin::signed(l.from);
        Ok(match op {
            I::SimdAddSat | I::SimdSubSat | I::SimdMulHigh if ty.is_float() => return Err("this operation works on vectors of integers"),
            I::SimdAddSat => self.b.bin(if signed { BinOp::SAddSat } else { BinOp::UAddSat }, v[0], v[1]),
            I::SimdSubSat => self.b.bin(if signed { BinOp::SSubSat } else { BinOp::USubSat }, v[0], v[1]),
            I::SimdMulHigh => self.b.bin(if signed { BinOp::SMulHi } else { BinOp::UMulHi }, v[0], v[1]),
            I::SimdNeg => self.b.un(if ty.is_float() { UnOp::FNeg } else { UnOp::Neg }, v[0]),
            I::SimdSteps => self.steps(ty),
            I::SimdBits => {
                let m = self.b.un(UnOp::MoveMask, v[0]);
                self.b.resize(m, Type::I64, false)
            }
            I::SimdReduceMin | I::SimdReduceMax => {
                let o = match (op == I::SimdReduceMin, ty.is_float(), signed) {
                    (true, true, _) => RedOp::FMin,
                    (false, true, _) => RedOp::FMax,
                    (true, _, true) => RedOp::SMin,
                    (false, _, true) => RedOp::SMax,
                    (true, _, false) => RedOp::UMin,
                    (false, _, false) => RedOp::UMax,
                };
                self.b.ins(Inst::Reduce(o, v[0]))
            }
            I::SimdReinterpret if from.bytes() != ty.bytes() => return Err("a vector can only be viewed as one of the same size in bytes"),
            I::SimdReinterpret => self.recast(v[0], ty),
            I::SimdNarrow => {
                if from.is_float() || ty.is_float() {
                    return Err("this operation works on vectors of integers");
                }
                let limited = self.limited(v[0], l);
                self.vector_cast(limited, l.from, l.to, ty).ok_or("there is no conversion between these vectors")?
            }
            I::SimdLow | I::SimdHigh => {
                if ty.lanes() > from.lanes() {
                    return Err("a part of a vector cannot have more numbers than the vector");
                }
                let first = if op == I::SimdLow { 0 } else { from.lanes() - ty.lanes() };
                self.shuffled(v[0], v[0], (first..first + ty.lanes()).map(|k| k as u8))
            }
            I::SimdJoin if from.lanes() * 2 != ty.lanes() => return Err("two vectors join to one that has twice as many numbers"),
            I::SimdJoin => self.shuffled(v[0], v[1], 0..ty.lanes() as u8),
            I::SimdPermute => {
                let at = self.lane_numbers(v[1], ty.lanes());
                self.permuted(v[0], at)
            }
            I::SimdPick => {
                let lanes = self.lane_numbers(v[2], 2 * ty.lanes());
                let at = self.byte_numbers(lanes, ty, 2 * ty.lanes());
                let bytes = Type::I8.vec(ty.bytes());
                let past = self.every(bytes, ty.bytes() as i64);
                let second = self.b.bin(BinOp::Sub, at, past);
                let (x, y) = (self.recast(v[0], bytes), self.recast(v[1], bytes));
                let (x, y) = (self.bytes_at(x, at), self.bytes_at(y, second));
                let both = self.b.bin(BinOp::Or, x, y);
                self.recast(both, ty)
            }
            _ => unreachable!("{op:?}"),
        })
    }

    fn recast(&mut self, v: Value, ty: Type) -> Value {
        if self.b.ty(v) == ty { v } else { self.b.cast(CastOp::Bitcast, ty, v) }
    }
    pub fn shuffled(&mut self, a: Value, b: Value, from: impl Iterator<Item = u8>) -> Value {
        let c = self.b.f.consts.push(from.collect());
        self.b.ins(Inst::Shuffle(a, b, c))
    }
    fn every(&mut self, ty: Type, x: i64) -> Value {
        let size = ty.scalar_bytes() as usize;
        let lanes = x.to_le_bytes()[..size].repeat(ty.lanes() as usize);
        self.b.vconst(ty, &lanes)
    }
    fn steps(&mut self, ty: Type) -> Value {
        let lane = |k: u32| match ty.scalar() {
            Type::F32 => (k as f32).to_bits() as u64,
            Type::F64 => (k as f64).to_bits(),
            _ => k as u64,
        };
        let size = ty.scalar_bytes() as usize;
        let bytes: Vec<u8> = (0..ty.lanes()).flat_map(|k| lane(k).to_le_bytes()[..size].to_vec()).collect();
        self.b.vconst(ty, &bytes)
    }
    fn limited(&mut self, v: Value, l: &Lanes) -> Value {
        let from = self.b.ty(v);
        let (have, want) = (from.scalar_bits(), l.ty.scalar_bits());
        let (signed, to_signed) = (crate::intrin::signed(l.from), crate::intrin::signed(l.to));
        let range = |bits: u32, signed: bool| if signed { (-1i128 << (bits - 1), (1i128 << (bits - 1)) - 1) } else { (0, (1i128 << bits) - 1) };
        let ((least, most), (low, high)) = (range(have, signed), range(want, to_signed));
        let mut x = v;
        if low > least {
            let c = self.every(from, low as i64);
            x = self.b.bin(BinOp::SMax, x, c);
        }
        if high < most {
            let c = self.every(from, high as i64);
            x = self.b.bin(if signed { BinOp::SMin } else { BinOp::UMin }, x, c);
        }
        x
    }

    fn lane_numbers(&mut self, index: Value, most: u32) -> Value {
        let ty = self.b.ty(index);
        if ty.scalar() == Type::I8 {
            return index;
        }
        let past = self.every(ty, most as i64);
        let within = self.b.bin(BinOp::UMin, index, past);
        self.b.cast(CastOp::Trunc, Type::I8.vec(ty.lanes()), within)
    }
    fn permuted(&mut self, v: Value, lane: Value) -> Value {
        let ty = self.b.ty(v);
        let bytes = self.recast(v, Type::I8.vec(ty.bytes()));
        let at = self.byte_numbers(lane, ty, ty.lanes());
        let found = self.bytes_at(bytes, at);
        self.recast(found, ty)
    }
    fn byte_numbers(&mut self, lane: Value, ty: Type, most: u32) -> Value {
        let (size, whole) = (ty.scalar_bytes() as u8, ty.bytes());
        if size == 1 {
            return lane;
        }
        let past = self.every(self.b.ty(lane), most as i64);
        let within = self.b.bin(BinOp::UMin, lane, past);
        let each = self.shuffled(within, within, (0..whole as u8).map(|k| k / size));
        let by = self.every(Type::I8.vec(whole), size.trailing_zeros() as i64);
        let first = self.b.bin(BinOp::Shl, each, by);
        let inside: Vec<u8> = (0..whole as u8).map(|k| k % size).collect();
        let inside = self.b.vconst(Type::I8.vec(whole), &inside);
        self.b.bin(BinOp::Add, first, inside)
    }
    fn bytes_at(&mut self, bytes: Value, at: Value) -> Value {
        let whole = self.b.ty(bytes).bytes();
        if whole > BLOCK {
            let mut all = None;
            for first in (0..whole).step_by(BLOCK as usize) {
                let part = self.shuffled(bytes, bytes, (0..whole).map(|k| (k % BLOCK + first) as u8));
                let before = self.every(Type::I8.vec(whole), first as i64);
                let at = if first == 0 { at } else { self.b.bin(BinOp::Sub, at, before) };
                let found = self.looked_up(part, at);
                all = Some(all.map_or(found, |x| self.b.bin(BinOp::Or, x, found)));
            }
            all.unwrap()
        } else if whole == BLOCK {
            self.looked_up(bytes, at)
        } else {
            let zero = self.every(Type::I8.vec(whole), 0);
            let table = self.shuffled(bytes, zero, (0..BLOCK as u8).map(|k| k.min(whole as u8)));
            let at = self.shuffled(at, zero, (0..BLOCK as u8).map(|k| k.min(whole as u8)));
            let found = self.looked_up(table, at);
            self.shuffled(found, found, 0..whole as u8)
        }
    }
    fn looked_up(&mut self, table: Value, at: Value) -> Value {
        let ty = self.b.ty(at);
        let past = self.every(ty, PAST_ONE_BLOCK as i64);
        let at = self.b.bin(BinOp::UAddSat, at, past);
        self.b.ins(Inst::ShuffleBytes(table, at))
    }
}
