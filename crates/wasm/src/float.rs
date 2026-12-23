use crate::code::{Code, Num};
use crate::op::*;
use crate::select::Select;
use dream_ir::{BinOp, Fcc, Type, UnOp, Value};

impl Select<'_> {
    pub fn float_bin(&mut self, op: BinOp, ty: Type, a: Value, b: Value) {
        let plain = |single: Code, double: Code| if ty == Type::F64 { double } else { single };
        if matches!(op, BinOp::FMin | BinOp::FMax) {
            let x = self.hold(a);
            let y = self.hold(b);
            self.held(x);
            self.held(y);
            self.put(if op == BinOp::FMin { plain(f32_lt, f64_lt) } else { plain(f32_gt, f64_gt) });
            self.put(select);
            return;
        }
        self.emit(a);
        self.emit(b);
        self.put(match op {
            BinOp::FAdd => plain(f32_add, f64_add),
            BinOp::FSub => plain(f32_sub, f64_sub),
            BinOp::FMul => plain(f32_mul, f64_mul),
            BinOp::FDiv => plain(f32_div, f64_div),
            _ => plain(f32_copysign, f64_copysign),
        });
    }
    pub fn float_un(&mut self, op: UnOp, ty: Type, a: Value) {
        let plain = |single: Code, double: Code| if ty == Type::F64 { double } else { single };
        self.emit(a);
        self.put(match op {
            UnOp::FNeg => plain(f32_neg, f64_neg),
            UnOp::FAbs => plain(f32_abs, f64_abs),
            UnOp::FSqrt => plain(f32_sqrt, f64_sqrt),
            UnOp::FFloor => plain(f32_floor, f64_floor),
            UnOp::FCeil => plain(f32_ceil, f64_ceil),
            UnOp::FTrunc => plain(f32_trunc, f64_trunc),
            _ => plain(f32_nearest, f64_nearest),
        });
    }
    pub fn fcmp(&mut self, cc: Fcc, a: Value, b: Value) {
        let ty = self.ty(a);
        let plain = |single: Code, double: Code| if ty == Type::F64 { double } else { single };
        if matches!(cc, Fcc::Ord | Fcc::Uno) {
            let same = if cc == Fcc::Ord { plain(f32_eq, f64_eq) } else { plain(f32_ne, f64_ne) };
            for (k, v) in [a, b].into_iter().enumerate() {
                if k == 1 && a == b {
                    return;
                }
                self.emit(v);
                let x = self.keep(Num::of(ty));
                self.get(x);
                self.put(same);
            }
            self.put(if cc == Fcc::Ord { i32_and } else { i32_or });
            return;
        }
        self.emit(a);
        self.emit(b);
        self.put(match cc {
            Fcc::Eq => plain(f32_eq, f64_eq),
            Fcc::Ne => plain(f32_ne, f64_ne),
            Fcc::Lt => plain(f32_lt, f64_lt),
            Fcc::Le => plain(f32_le, f64_le),
            Fcc::Gt => plain(f32_gt, f64_gt),
            _ => plain(f32_ge, f64_ge),
        });
    }
}
