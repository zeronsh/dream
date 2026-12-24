use crate::shader::{Home, Shader};
use dream_ir::{BinOp, Def, Inst, Value};

pub const QUOTIENTS: &str = "static uint quotient(uint a, uint before, uint by, uint after, bool adds) {
  uint t = mulhi(a >> before, by);
  return (adds ? ((a - t) >> 1u) + t : t) >> after;
}
static uint rest(uint a, uint before, uint by, uint after, bool adds, uint d) {
  return a - quotient(a, before, by, after, adds) * d;
}
static uint signed_quotient(uint a, uint before, uint by, uint after, bool adds) {
  uint t = uint(mulhi(int(a), int(by))) + (adds ? a : 0u);
  return uint(int(t) >> after) + (a >> 31u);
}
static uint signed_rest(uint a, uint before, uint by, uint after, bool adds, uint d) {
  return a - signed_quotient(a, before, by, after, adds) * d;
}
";

pub struct Quotient {
    pub before: u32,
    pub by: u32,
    pub after: u32,
    pub adds: bool,
}

impl Quotient {
    pub fn unsigned(d: u32) -> Quotient {
        let found = |before: u32| {
            let (d, bits) = ((d >> before) as u64, 32 - before);
            (0..32u32).find_map(|s| {
                let whole = 1u128 << (32 + s);
                let by = whole.div_ceil(d as u128);
                (by >> 32 == 0 && by * d as u128 - whole <= 1 << (32 + s - bits)).then_some(Quotient { before, by: by as u32, after: s, adds: false })
            })
        };
        found(0).or_else(|| found(d.trailing_zeros()).filter(|_| d % 2 == 0)).unwrap_or_else(|| {
            let s = 32 - (d - 1).leading_zeros();
            let by = (1u128 << (32 + s)).div_ceil(d as u128) - (1 << 32);
            Quotient { before: 0, by: by as u32, after: s - 1, adds: true }
        })
    }
    pub fn signed(d: u32) -> Quotient {
        let s = 32 - (d - 1).leading_zeros();
        let by = (1u64 << (31 + s)) / d as u64 + 1;
        Quotient { before: 0, by: by as u32, after: s - 1, adds: by >> 31 != 0 }
    }
    #[cfg(test)]
    fn of(&self, a: u32) -> u32 {
        let high = |x: u32| (x as u64 * self.by as u64 >> 32) as u32;
        let t = high(a >> self.before);
        (if self.adds { (a.wrapping_sub(t) >> 1).wrapping_add(t) } else { t }) >> self.after
    }
    #[cfg(test)]
    fn of_signed(&self, a: i32) -> i32 {
        let t = (a as i64 * self.by as i32 as i64 >> 32) as i32;
        let t = if self.adds { t.wrapping_add(a) } else { t };
        (t >> self.after).wrapping_add((a as u32 >> 31) as i32)
    }
}

pub fn are_taken(s: &Shader) -> bool {
    let f = s.f;
    f.blocks.iter().flat_map(|b| &b.insts).any(|i| match f.insts[*i].op {
        Inst::Bin(BinOp::UMulHi | BinOp::SMulHi | BinOp::Rotl | BinOp::Rotr, ..) => true,
        Inst::Bin(BinOp::LShr | BinOp::AShr, _, n) => f.as_iconst(n).is_none_or(|n| n & 31 >= 8),
        Inst::Bin(BinOp::UDiv | BinOp::SDiv, _, d) => f.as_iconst(d).is_none_or(|d| d as u32 >= 256),
        _ => false,
    })
}

pub fn is_at_risk(s: &Shader, a: Value, d: Value, signed: bool) -> bool {
    let f = s.f;
    if let Some(d) = f.as_iconst(d) {
        let d = d as u32;
        return f.as_iconst(a).is_none() && !d.is_power_of_two() && !(signed && d.wrapping_neg().is_power_of_two());
    }
    !match f.def_inst(d) {
        Some(Inst::Load(_, p, ..)) => s.at[p].is_some_and(|at| matches!(at.home, Home::Buffer(_) | Home::Given)),
        Some(_) => false,
        None => matches!(f.values[d].def, Def::Param(b, _) if b == dream_ir::Function::ENTRY),
    }
}

#[cfg(test)]
mod tests {
    use super::Quotient;

    #[test]
    fn quotients_are_right() {
        let mut x = 1u32;
        let mut next = || {
            x = x.wrapping_mul(1664525).wrapping_add(1013904223);
            (x ^ x >> 13) >> (x >> 7 & 31)
        };
        for k in 0..20_000 {
            let d = if k < 5000 { k + 2 } else { next().max(2) };
            if d.is_power_of_two() {
                continue;
            }
            let (own, signed) = (Quotient::unsigned(d), (d < 1 << 31).then(|| Quotient::signed(d)));
            let most = u32::MAX / d * d;
            let edges = [0, 1, d - 1, d, d.wrapping_add(1), most, most - 1, u32::MAX, u32::MAX - 1, 1 << 31, (1 << 31) - 1, (1 << 31) + 1];
            for a in edges.into_iter().chain((0..40).map(|_| next())) {
                assert_eq!(own.of(a), a / d, "{a} / {d}");
                if let Some(q) = &signed {
                    assert_eq!(q.of_signed(a as i32), a as i32 / d as i32, "{} / {d}", a as i32);
                }
            }
        }
    }
}
