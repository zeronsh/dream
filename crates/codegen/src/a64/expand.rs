use super::A64;
use super::memory::{INLINE_EQ, INLINE_MOVE};
use super::vector::b1_op;
use crate::expand::expand_ops;
use dream_a64::abi::PART;
use dream_cpu::Cpu;
use dream_ir::*;

pub fn expand(f: &Function, cpu: &Cpu) -> Option<Function> {
    let halves = f.has_wide_or_masked().then(|| f.halved(true, &|_| false));
    let expanded = expand_ops::<A64>(halves.as_ref().unwrap_or(f), cpu, false).or(halves);
    let now = expanded.as_ref().unwrap_or(f);
    let expanded = if now.has_wider_or_masked(PART) { Some(now.halved_to(PART, true, &|_| false)) } else { expanded };
    let expanded = super::tests::in_one_step(expanded.as_ref().unwrap_or(f)).or(expanded);
    let expanded = super::tests::without_bits(expanded.as_ref().unwrap_or(f)).or(expanded);
    let expanded = super::masks::spread(expanded.as_ref().unwrap_or(f)).or(expanded);
    let expanded = super::sums::in_pairs(expanded.as_ref().unwrap_or(f)).or(expanded);
    let expanded = super::bytes::in_one_move(expanded.as_ref().unwrap_or(f)).or(expanded);
    let expanded = super::bytes::thirds_together(expanded.as_ref().unwrap_or(f)).or(expanded);
    let expanded = super::bytes::narrow_sizes(expanded.as_ref().unwrap_or(f)).or(expanded);
    let expanded = super::factors::narrow(expanded.as_ref().unwrap_or(f)).or(expanded);
    let expanded = super::walks::through_records(expanded.as_ref().unwrap_or(f)).or(expanded);
    let expanded = super::bases::before_the_loop(expanded.as_ref().unwrap_or(f)).or(expanded);
    super::counted::up_to_zero(expanded.as_ref().unwrap_or(f)).or(expanded)
}

pub fn needed(f: &Function, op: &Inst) -> bool {
    use BinOp::*;
    let known = |n: Value, limit: i64| f.as_iconst(n).is_some_and(|k| (0..=limit).contains(&k));
    match *op {
        Inst::MemCopy(_, _, n, _) | Inst::MemSet(_, _, n, _) => !known(n, i64::MAX),
        Inst::MemMove(_, _, n, _) => !known(n, INLINE_MOVE),
        Inst::MemEq(_, _, n) => !known(n, INLINE_EQ),
        Inst::MemCmp(_, _, n) => !f.as_iconst(n).is_some_and(|k| matches!(k, 0 | 1 | 2 | 4 | 8)),
        Inst::Bin(o, a, _) => {
            let ty = f.ty(a);
            if !ty.is_vector() || o.is_float() {
                return false;
            }
            if ty.scalar() == Type::B1 {
                return b1_op(o).is_none();
            }
            match o {
                SMulHi | UMulHi => ty.scalar_bytes() == 8,
                UDiv | SDiv | URem | SRem => true,
                _ => false,
            }
        }
        Inst::Un(UnOp::Clz | UnOp::Ctz, a) => f.ty(a).is_vector() && f.ty(a).scalar_bytes() == 8,
        _ => false,
    }
}
