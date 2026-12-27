use super::Rv64;
use super::memory::{INLINE_COPY, INLINE_EQUAL};
use crate::expand::expand_ops;
use dream_rv64::abi::VECTOR;
use crate::walks::{Reach, walked};
use dream_cpu::{Cpu, Feature};
use dream_ir::*;

pub fn expand(f: &Function, cpu: &Cpu, way: u8) -> Option<Function> {
    let fitting = |f: &Function| {
        if way == 0 {
            return f.has_vectors().then(|| f.without_vectors());
        }
        let mut halves = None;
        for part in [2, 1].map(|n| n * VECTOR).into_iter().filter(|p| *p >= VECTOR * way as u32) {
            let now = halves.as_ref().unwrap_or(f);
            if now.has_wider(part) {
                halves = Some(now.halved_to(part, true, &|_, _| true));
            }
        }
        halves
    };
    let first = fitting(f);
    let expanded = expand_ops::<Rv64>(first.as_ref().unwrap_or(f), cpu, way > 0);
    let expanded = expanded.map(|f| fitting(&f).unwrap_or(f)).or(first);
    walked(expanded.as_ref().unwrap_or(f), Reach { scales: cpu.features.has(Feature::Zba), folds: false, farthest: 2047 }).or(expanded)
}

pub fn needed(f: &Function, cpu: &Cpu, op: &Inst) -> bool {
    let known = |n: Value, most: i64| f.as_iconst(n).is_some_and(|k| (0..=most).contains(&k));
    match *op {
        Inst::MemCopy(_, _, n, _) | Inst::MemMove(_, _, n, _) | Inst::MemSet(_, _, n, _) => !known(n, INLINE_COPY),
        Inst::MemEq(_, _, n) => !known(n, INLINE_EQUAL),
        Inst::MemCmp(_, _, n) => !f.as_iconst(n).is_some_and(|k| matches!(k, 0 | 1) || matches!(k, 2 | 4 | 8) && cpu.features.has(Feature::Zbb)),
        _ => super::vector::needed(f, op),
    }
}
