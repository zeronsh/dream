use super::Rv64;
use super::memory::{INLINE_COPY, INLINE_EQUAL};
use crate::expand::expand_ops;
use crate::walks::{Reach, walked};
use dream_cpu::{Cpu, Feature};
use dream_ir::*;

pub fn expand(f: &Function, cpu: &Cpu) -> Option<Function> {
    let scalar = f.has_vectors().then(|| f.without_vectors());
    let expanded = expand_ops::<Rv64>(scalar.as_ref().unwrap_or(f), cpu, false);
    let expanded = expanded.map(|f| if f.has_vectors() { f.without_vectors() } else { f }).or(scalar);
    walked(expanded.as_ref().unwrap_or(f), Reach { scales: cpu.features.has(Feature::Zba), farthest: 2047 }).or(expanded)
}

pub fn needed(f: &Function, cpu: &Cpu, op: &Inst) -> bool {
    let known = |n: Value, most: i64| f.as_iconst(n).is_some_and(|k| (0..=most).contains(&k));
    match *op {
        Inst::MemCopy(_, _, n, _) | Inst::MemMove(_, _, n, _) | Inst::MemSet(_, _, n, _) => !known(n, INLINE_COPY),
        Inst::MemEq(_, _, n) => !known(n, INLINE_EQUAL),
        Inst::MemCmp(_, _, n) => !f.as_iconst(n).is_some_and(|k| matches!(k, 0 | 1) || matches!(k, 2 | 4 | 8) && cpu.features.has(Feature::Zbb)),
        _ => false,
    }
}
