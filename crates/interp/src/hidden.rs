use crate::machine::Machine;
use crate::val::{Res, Small, Stop};
use dream_ir::*;

pub fn decides<T>() -> Res<T> {
    Err(Stop::Unsupported("where something lies decides what comes out".into()))
}

impl<'m> Machine<'m> {
    pub fn hide_addresses(&mut self) {
        self.hides = true;
        self.mem.hides = true;
    }

    fn lies_in(&self, x: Small) -> Option<u32> {
        (x.prov != 0).then(|| self.mem.alloc_of(x.prov))
    }

    fn is_settled(&self, cc: Cc, a: Small, b: Small) -> bool {
        let is_equality = matches!(cc, Cc::Eq | Cc::Ne);
        let is_order = matches!(cc, Cc::Ult | Cc::Ule | Cc::Ugt | Cc::Uge);
        let is_inside = |x: Small| self.mem.is_inside(x);
        match (self.lies_in(a), self.lies_in(b)) {
            (None, None) => true,
            (Some(x), Some(y)) => x == y && (is_equality || is_order && is_inside(a) && is_inside(b)),
            (Some(_), None) => b.w == 0 && !b.is_undef() && (is_equality || is_order) && is_inside(a),
            (None, Some(_)) => a.w == 0 && !a.is_undef() && (is_equality || is_order) && is_inside(b),
        }
    }

    pub fn kept_hidden(&mut self, f: &Function, i: InstId) -> Res<bool> {
        use Inst::*;
        let n = &f.insts[i];
        let word = if self.m.narrow { 4 } else { 8 };
        let (mut marked, mut placed) = (false, false);
        f.operands(&n.op, |v| {
            let is_ptr = f.ty(v).is_ptr();
            let has_place = self.small(v).prov != 0;
            marked |= has_place && !is_ptr;
            placed |= has_place && is_ptr;
        });
        let made = |k: &mut Self, x: Small| {
            k.set_small(n.first, x);
            Ok(true)
        };
        match n.op {
            FuncAddr(_) | AtomicRmw(..) | CmpXchg(..) | MaskLoad(..) | MaskStore(..) | SwitchStack { .. } | Syscall(_) | Privileged(..) => decides(),
            Cast(CastOp::PtrToInt | CastOp::IntToPtr | CastOp::Bitcast, to, x) if (marked || placed) && f.ty(x).bytes() == word && to.bytes() == word && !to.is_vector() && !to.is_float() => {
                let x = self.small(x);
                made(self, x.typed(to))
            }
            Bin(op @ (BinOp::Add | BinOp::Sub), a, b) if marked => {
                let ty = f.ty(a);
                let (a, b) = (self.small(a), self.small(b));
                if a.is_undef() || b.is_undef() || ty.bytes() != word {
                    return decides();
                }
                let w = crate::sem::bin(op, ty, a.w, b.w).unwrap_or(0);
                let prov = match (op, self.lies_in(a), self.lies_in(b)) {
                    (BinOp::Sub, Some(x), Some(y)) if x == y => 0,
                    (_, Some(_), None) => a.prov,
                    (BinOp::Add, None, Some(_)) => b.prov,
                    _ => return decides(),
                };
                let mut x = Small::new(ty, w);
                x.prov = prov;
                made(self, x)
            }
            Cmp(cc, a, b) if marked || placed => if self.is_settled(cc, self.small(a), self.small(b)) { Ok(false) } else { decides() },
            Select(c, a, b) if (marked || placed) && !f.ty(c).is_vector() && f.ty(a).bytes() <= 8 && !self.small(c).is_undef() => {
                let x = self.small(if self.small(c).w != 0 { a } else { b });
                made(self, x)
            }
            Store(v, ..) | AtomicStore(v, ..) if marked && f.ty(v).bytes() == word => Ok(false),
            Call(..) => Ok(false),
            Addr { .. } | Load(..) | Store(..) | AtomicLoad(..) | AtomicStore(..) | MemCopy(..) | MemMove(..) | MemSet(..) | MemEq(..) | MemCmp(..) | Valid(..) | Prefetch(_) if !marked => Ok(false),
            _ if marked || placed => decides(),
            _ => Ok(false),
        }
    }

    pub fn chooses_by_an_address(&self, f: &Function, t: &Term) -> bool {
        matches!(t, Term::Switch { val, .. } if self.small(*val).prov != 0) || matches!(t, Term::Br { cond, .. } if !f.ty(*cond).is_ptr() && self.small(*cond).prov != 0)
    }
}
