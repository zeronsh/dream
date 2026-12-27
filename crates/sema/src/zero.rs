use crate::cx::*;
use crate::types::*;
use dream_ast::{Ast, BinOp, ExprId, ExprKind, TyKind as A, UnOp};
use dream_base::{Symbol, sym};
use dream_thir::{Field, Generics, Ty, TyKind};

const MOST_BITS: u32 = 32;

struct Zero<'a> {
    cx: &'a Cx<'a>,
    a: &'a Ast,
    env: TyEnv<'a>,
    field: Symbol,
    ty: Ty,
}

fn fits(n: i128, t: Ty) -> bool {
    matches!(t.kind(), TyKind::Int(i) if (int_min(i)..=int_max(i)).contains(&n))
}

impl Cx<'_> {
    pub fn zero_keeps(&self, a: &Ast, scope: ScopeId, fields: &[Field], invariants: &[ExprId]) -> bool {
        let [f] = fields else { return false };
        if !matches!(f.ty.kind(), TyKind::Int(i) if i.bits() <= MOST_BITS) {
            return false;
        }
        let g = Generics::default();
        let zero = Zero { cx: self, a, env: TyEnv { scope, generics: &g, self_ty: None, assoc: &[] }, field: f.name, ty: f.ty };
        invariants.iter().all(|e| zero.holds(*e) == Some(true))
    }
}

impl Zero<'_> {
    fn holds(&self, e: ExprId) -> Option<bool> {
        match self.a.exprs[e].kind {
            ExprKind::Paren(x) => self.holds(x),
            ExprKind::Bool(b) => Some(b),
            ExprKind::Unary(UnOp::Not, x) => self.holds(x).map(|b| !b),
            ExprKind::Binary(BinOp::And, l, r) => Some(self.holds(l)? & self.holds(r)?),
            ExprKind::Binary(BinOp::Or, l, r) => Some(self.holds(l)? | self.holds(r)?),
            ExprKind::Binary(BinOp::Implies, l, r) => Some(!self.holds(l)? | self.holds(r)?),
            ExprKind::Binary(op, l, r) => {
                let t = self.type_of(l).or_else(|| self.type_of(r))?;
                let (l, r) = (self.number(l, t)?, self.number(r, t)?);
                Some(match op {
                    BinOp::Eq => l == r,
                    BinOp::Ne => l != r,
                    BinOp::Lt => l < r,
                    BinOp::Le => l <= r,
                    BinOp::Gt => l > r,
                    BinOp::Ge => l >= r,
                    _ => return None,
                })
            }
            _ => None,
        }
    }

    fn is_the_field(&self, e: ExprId) -> bool {
        match self.a.exprs[e].kind {
            ExprKind::Path(p) => self.a.single_ident(p).is_some_and(|i| i.sym == self.field),
            ExprKind::Field(of, name) => name.sym == self.field && self.is_self(of),
            _ => false,
        }
    }

    fn is_self(&self, e: ExprId) -> bool {
        matches!(self.a.exprs[e].kind, ExprKind::Path(p) if self.a.single_ident(p).is_some_and(|i| i.sym == sym::SELF_VALUE))
    }

    fn starts_at_the_value(&self, e: ExprId) -> bool {
        match self.a.exprs[e].kind {
            ExprKind::Field(of, _) => self.starts_at_the_value(of),
            _ => self.is_self(e) || self.is_the_field(e),
        }
    }

    fn type_of(&self, e: ExprId) -> Option<Ty> {
        match self.a.exprs[e].kind {
            _ if self.is_the_field(e) => Some(self.ty),
            ExprKind::Paren(x) | ExprKind::Unary(UnOp::Neg, x) => self.type_of(x),
            ExprKind::Cast(_, to) => match self.a.tys[to].kind {
                A::Path(p) => primitive(self.a.single_ident(p)?.sym).filter(|t| matches!(t.kind(), TyKind::Int(_))),
                _ => None,
            },
            ExprKind::Binary(_, l, r) => self.type_of(l).or_else(|| self.type_of(r)),
            _ => None,
        }
    }

    fn number(&self, e: ExprId, want: Ty) -> Option<i128> {
        let n = match self.a.exprs[e].kind {
            _ if self.is_the_field(e) => (want == self.ty).then_some(0),
            ExprKind::Paren(x) => self.number(x, want),
            ExprKind::Int { .. } => self.cx.const_int(self.a, self.env, e, want, 0).ok(),
            ExprKind::Path(_) | ExprKind::Field(..) if !self.starts_at_the_value(e) => self.cx.const_int(self.a, self.env, e, want, 0).ok(),
            ExprKind::Unary(UnOp::Neg, x) => self.number(x, want)?.checked_neg(),
            ExprKind::Cast(x, _) if self.type_of(e) == Some(want) => self.number(x, self.type_of(x)?),
            ExprKind::Binary(op, l, r) => {
                let (l, r) = (self.number(l, want)?, self.number(r, want)?);
                match op {
                    BinOp::Add => l.checked_add(r),
                    BinOp::Sub => l.checked_sub(r),
                    BinOp::Mul => l.checked_mul(r),
                    BinOp::Div => l.checked_div(r),
                    BinOp::Rem => l.checked_rem(r),
                    BinOp::BitAnd => Some(l & r),
                    BinOp::BitOr => Some(l | r),
                    BinOp::BitXor => Some(l ^ r),
                    _ => None,
                }
            }
            _ => None,
        };
        n.filter(|n| fits(*n, want))
    }
}
