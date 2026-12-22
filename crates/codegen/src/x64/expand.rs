use super::X64;
use super::memory::{INLINE_COPY, INLINE_EQ};
use super::timing::feature;
use super::vector::b1_op;
use super::wide::has_masks;
use crate::expand::{expand_ops, splat_bits};
use dream_cpu::{Cpu, Feature};
use dream_ir::*;
use dream_x64::asm::vop;

pub fn expand(f: &Function, cpu: &Cpu) -> Option<Function> {
    if !f.has_wide_or_masked() {
        return expand_ops::<X64>(f, cpu, false);
    }
    if has_masks(cpu) {
        return expand_ops::<X64>(f, cpu, true);
    }
    let f = f.halved(true, &|_| false);
    Some(expand_ops::<X64>(&f, cpu, false).unwrap_or(f))
}

pub fn needed(f: &Function, cpu: &Cpu, wide: bool, cold: bool, op: &Inst) -> bool {
    use BinOp::*;
    let known = |n: Value, limit: i64| f.as_iconst(n).is_some_and(|k| (0..=limit).contains(&k));
    match *op {
        Inst::MemCopy(_, _, n, _) | Inst::MemSet(_, _, n, _) => !known(n, INLINE_COPY) && !cold,
        Inst::MemMove(_, _, n, _) => !known(n, INLINE_COPY),
        Inst::MemEq(_, _, n) => !known(n, INLINE_EQ),
        Inst::MemCmp(_, _, n) => !f.as_iconst(n).is_some_and(|k| matches!(k, 0 | 1 | 2 | 4 | 8)),
        Inst::Bin(o, a, b) => {
            let ty = f.ty(a);
            if !ty.is_vector() || o.is_float() {
                return false;
            }
            if ty.scalar() == Type::B1 {
                return b1_op(o).is_none();
            }
            let sb = ty.scalar_bytes();
            let has = |v| feature(v).is_some_and(|x| cpu.features.has(x));
            match o {
                Add | Sub | Mul | And | Or | Xor | AndNot => false,
                Shl | LShr | AShr if splat_bits(f, b).is_some() => false,
                Shl | LShr | AShr | SMulHi | UMulHi if wide && sb == 1 => false,
                Shl | LShr | AShr if sb == 2 => !has(vop::VPSLLVW),
                Shl | LShr => sb < 4,
                AShr => sb < 4 || sb == 8 && !has(vop::VPSRAVQ),
                SMin | SMax | UMin | UMax => sb == 8 && !has(vop::VPMINSQ),
                Rotl | Rotr => sb < 4 || !has(vop::VPROLVD),
                SAddSat | SSubSat | UAddSat | USubSat => sb >= 4,
                SMulHi | UMulHi => matches!(sb, 1 | 8),
                _ => true,
            }
        }
        Inst::Un(o, a) => {
            let ty = f.ty(a);
            let leading = wide && o == UnOp::Clz && ty.is_int() && ty.scalar_bytes() >= 4 && cpu.features.has(Feature::Avx512cd);
            ty.is_vector() && !leading && (matches!(o, UnOp::Clz | UnOp::Ctz) || ty.scalar() == Type::B1 && !matches!(o, UnOp::Not | UnOp::MoveMask | UnOp::Popcnt))
        }
        Inst::Cast(o, to, a) => {
            let (from, to) = (f.ty(a), to);
            if !from.is_vector() || !to.is_vector() {
                return false;
            }
            let (s, t) = (from.scalar(), to.scalar());
            match o {
                CastOp::SiToFp | CastOp::UiToFp if wide && (s == Type::I32 || s == Type::I64 && t == Type::F64) => false,
                CastOp::SiToFp => s != Type::I32,
                CastOp::UiToFp => s != Type::I32 || t != Type::F64,
                CastOp::FpToSi => t != Type::I32,
                CastOp::FpToUi => true,
                _ => false,
            }
        }
        _ => false,
    }
}
