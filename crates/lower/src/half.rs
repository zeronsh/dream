use crate::call::Operand;
use crate::fx::{Fx, Place};
use crate::ssa::Vals;
use crate::layout::Lay;
use dream_base::{Symbol, half};
use dream_ir::{BinOp as B, Callee, Fcc, Inst, Type, Value};
use dream_thir::{BinOp, DefId, FloatTy, Intrinsic, Mode, Ty, TyKind};

const SIGN: i64 = -0x8000;
const REST: i64 = 0x7fff;

pub fn float_of(t: Ty) -> Option<FloatTy> {
    match t.kind() {
        TyKind::Float(f) => Some(f),
        TyKind::View(t) => float_of(t),
        _ => None,
    }
}
pub fn is_half(t: Ty) -> bool {
    float_of(t) == Some(FloatTy::F16)
}
pub fn bits_of(t: Ty, v: f64) -> u64 {
    match float_of(t) {
        Some(FloatTy::F16) => half::from_f64(v) as u64,
        Some(FloatTy::F32) => (v as f32).to_bits() as u64,
        _ => v.to_bits(),
    }
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    pub fn float(&mut self, l: Lay, v: f64) -> Value {
        let ty = l.comps[0].ty;
        let bits = bits_of(l.ty, v);
        if is_half(l.ty) { self.b.iconst(ty, bits as i16 as i64) } else { self.b.fconst(ty, bits) }
    }
    pub fn from_half(&mut self, t: Ty, v: Value) -> Value {
        if !is_half(t) || self.b.dead() {
            return v;
        }
        if let Some(k) = self.b.as_const(v) {
            let wide = half::to_f64(k as u16) as f32;
            if !wide.is_nan() {
                return self.b.fconst(Type::F32, wide.to_bits() as u64);
            }
        }
        if self.cx.opts.card {
            return self.on_card(dream_gpu::half::TO_WIDE, v, Type::F32);
        }
        self.converted(self.cx.lang.half_wide, Ty::U16, &[v], Ty::F32)
    }
    pub fn to_half(&mut self, v: Value) -> Value {
        if self.b.dead() {
            return v;
        }
        let single = self.b.ty(v) == Type::F32;
        if let Some(k) = self.b.as_fconst(v) {
            let wide = if single { f32::from_bits(k as u32) as f64 } else { f64::from_bits(k) };
            if !wide.is_nan() {
                return self.b.iconst(Type::I16, half::from_f64(wide) as i16 as i64);
            }
        }
        if self.cx.opts.card && single {
            return self.on_card(dream_gpu::half::TO_HALF, v, Type::I16);
        }
        let (f, t) = if single { (self.cx.lang.half_near, Ty::F32) } else { (self.cx.lang.half_near_double, Ty::F64) };
        self.converted(f, t, &[v], Ty::U16)
    }
    fn on_card(&mut self, name: &str, v: Value, to: Type) -> Value {
        let f = self.cx.card_call(Symbol::intern(name), vec![self.b.ty(v)], &[to]);
        self.b.call(Callee::Func(f), &[v], &[to])[0]
    }
    fn converted(&mut self, f: DefId, from: Ty, v: &[Value], to: Ty) -> Value {
        if f.is_none() {
            self.unsupported("`f16`");
            return Value::NONE;
        }
        let lay = self.lay(from);
        let ops = v.iter().map(|v| Operand { place: Place::Val(Vals::of(&[*v])), lay, mode: Mode::Read }).collect();
        let (l, out) = (self.lay(to), self.frames[self.fr].out);
        let r = self.call_def(f, &[], ops, l, None, out);
        self.read(r, l).first().copied().unwrap_or(Value::NONE)
    }

    pub fn half_binary(&mut self, op: BinOp, x: Value, y: Value) -> Value {
        let [x, y] = [x, y].map(|v| self.from_half(Ty::F16, v));
        if self.b.dead() {
            return Value::NONE;
        }
        let r = self.float_binary(op, x, y);
        if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem) { self.to_half(r) } else { r }
    }
    pub fn half_negated(&mut self, v: Value) -> Value {
        let sign = self.b.iconst(Type::I16, SIGN);
        self.b.bin(B::Xor, v, sign)
    }

    pub fn half_intrinsic(&mut self, op: Intrinsic, v: &[Value]) -> Option<Value> {
        use Intrinsic as I;
        if self.b.dead() {
            return Some(Value::NONE);
        }
        Some(match op {
            I::FloatBits | I::FloatFromBits => v[0],
            I::Abs => {
                let rest = self.b.iconst(Type::I16, REST);
                self.b.bin(B::And, v[0], rest)
            }
            I::Copysign => {
                let (rest, sign) = (self.b.iconst(Type::I16, REST), self.b.iconst(Type::I16, SIGN));
                let (a, b) = (self.b.bin(B::And, v[0], rest), self.b.bin(B::And, v[1], sign));
                self.b.bin(B::Or, a, b)
            }
            I::Min | I::Max => {
                let [x, y] = [v[0], v[1]].map(|v| self.from_half(Ty::F16, v));
                if self.b.dead() {
                    return Some(Value::NONE);
                }
                let first = self.b.ins(Inst::Fcmp(if op == I::Min { Fcc::Lt } else { Fcc::Gt }, x, y));
                self.b.select(first, v[0], v[1])
            }
            I::Sqrt | I::Floor | I::Ceil | I::Trunc | I::Round => {
                use dream_ir::UnOp as U;
                let x = self.from_half(Ty::F16, v[0]);
                if self.b.dead() {
                    return Some(Value::NONE);
                }
                let r = self.b.un(
                    match op {
                        I::Sqrt => U::FSqrt,
                        I::Floor => U::FFloor,
                        I::Ceil => U::FCeil,
                        I::Trunc => U::FTrunc,
                        _ => U::FRound,
                    },
                    x,
                );
                self.to_half(r)
            }
            I::Fma if self.cx.opts.card => {
                let [x, y, z] = [v[0], v[1], v[2]].map(|v| self.from_half(Ty::F16, v));
                if self.b.dead() {
                    return Some(Value::NONE);
                }
                let product = self.b.bin(B::FMul, x, y);
                let sum = self.b.bin(B::FAdd, product, z);
                self.to_half(sum)
            }
            I::Fma => self.converted(self.cx.lang.half_fused, Ty::U16, &v[..3], Ty::U16),
            _ => return None,
        })
    }
}
