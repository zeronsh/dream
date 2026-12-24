use crate::check::Checker;
use dream_thir::*;

const MOST_STEPS: u32 = 2000;
const LARGEST: i128 = 1 << 64;

#[derive(Clone, Copy)]
pub enum Fact {
    Condition { cond: ExprId, holds: bool },
    Runs { local: LocalId, lo: ExprId, hi: ExprId, inclusive: bool },
}

type Term = (LocalId, i128);

impl Checker<'_> {
    pub fn learn(&mut self, cond: ExprId, holds: bool) {
        match self.b.exprs[cond].kind {
            ExprKind::Coerce(_, x) => self.learn(x, holds),
            ExprKind::Block { stmts, tail } if stmts.is_empty() && tail.is_some() => self.learn(tail, holds),
            ExprKind::Unary(UnOp::Not, _, x) => self.learn(x, !holds),
            ExprKind::Logic(op, a, b) if op == if holds { LogicOp::And } else { LogicOp::Or } => {
                self.learn(a, holds);
                self.learn(b, holds);
            }
            ExprKind::Binary(BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, ..) => self.facts.push(Fact::Condition { cond, holds }),
            _ => {}
        }
    }
    pub fn learn_range(&mut self, pat: PatId, iter: ExprId) {
        if let (PatKind::Bind { local, .. }, ExprKind::Range { lo, hi, inclusive }) = (&self.b.pats[pat].kind, self.b.exprs[iter].kind) {
            self.facts.push(Fact::Runs { local: *local, lo, hi, inclusive });
        }
    }
    pub fn apart(&self, a: ExprId, b: ExprId) -> bool {
        self.less(a, b, true) || self.less(b, a, true) || self.known_to_differ(a, b)
    }
    pub fn less(&self, a: ExprId, b: ExprId, strict: bool) -> bool {
        let (Some(a), Some(b)) = (self.linear_term(a), self.linear_term(b)) else { return false };
        self.at_most((a.0, a.1 + strict as i128), b, 6, &std::cell::Cell::new(MOST_STEPS))
    }
    fn at_most(&self, a: Term, b: Term, depth: u32, left: &std::cell::Cell<u32>) -> bool {
        if a.0 == b.0 {
            return a.1 <= b.1;
        }
        depth > 0
            && self.facts.iter().any(|f| {
                if left.get() == 0 {
                    return false;
                }
                left.set(left.get() - 1);
                let next = |small: ExprId, large: ExprId, gap: i128| {
                    let (Some(s), Some(l)) = (self.linear_term(small), self.linear_term(large)) else { return false };
                    s.0 == a.0 && self.at_most((l.0, l.1 + a.1 - s.1 - gap), b, depth - 1, left)
                };
                match *f {
                    Fact::Condition { cond, holds } => {
                        let ExprKind::Binary(op, _, x, y) = self.b.exprs[cond].kind else { return false };
                        match (op, holds) {
                            (BinOp::Lt, true) | (BinOp::Ge, false) => next(x, y, 1),
                            (BinOp::Gt, true) | (BinOp::Le, false) => next(y, x, 1),
                            (BinOp::Le, true) | (BinOp::Gt, false) => next(x, y, 0),
                            (BinOp::Ge, true) | (BinOp::Lt, false) => next(y, x, 0),
                            (BinOp::Eq, true) | (BinOp::Ne, false) => next(x, y, 0) || next(y, x, 0),
                            _ => false,
                        }
                    }
                    Fact::Runs { local, lo, hi, inclusive } => {
                        let below = local == a.0 && hi.is_some() && self.linear_term(hi).is_some_and(|h| self.at_most((h.0, h.1 + a.1 - !inclusive as i128), b, depth - 1, left));
                        below || local == b.0 && lo.is_some() && self.linear_term(lo).is_some_and(|l| self.at_most(a, (l.0, l.1 + b.1), depth - 1, left))
                    }
                }
            })
    }
    fn known_to_differ(&self, a: ExprId, b: ExprId) -> bool {
        let (Some(a), Some(b)) = (self.linear_term(a), self.linear_term(b)) else { return false };
        self.facts.iter().any(|f| {
            let Fact::Condition { cond, holds } = *f else { return false };
            let ExprKind::Binary(op, _, x, y) = self.b.exprs[cond].kind else { return false };
            let (Some(x), Some(y)) = (self.linear_term(x), self.linear_term(y)) else { return false };
            let same = |x: Term, y: Term| x.0 == a.0 && y.0 == b.0 && a.1 - x.1 == b.1 - y.1;
            matches!((op, holds), (BinOp::Ne, true) | (BinOp::Eq, false)) && (same(x, y) || same(y, x))
        })
    }
    fn keeps_every_number(&self, from: Ty, to: Ty) -> bool {
        let (TyKind::Int(from), TyKind::Int(to)) = (from.kind(), to.kind()) else { return false };
        if from.signed() == to.signed() { from.bits() <= to.bits() } else { to.signed() && from.bits() < to.bits() }
    }
    fn linear_term(&self, e: ExprId) -> Option<Term> {
        match self.b.exprs[e].kind {
            ExprKind::Int(n) if n.abs() <= LARGEST => Some((LocalId::NONE, n)),
            ExprKind::Cast(x) if self.keeps_every_number(self.b.exprs[x].ty, self.b.exprs[e].ty) => self.linear_term(x),
            ExprKind::Local(l) if !self.b.locals[l].may_change() => Some((l, 0)),
            ExprKind::Binary(op @ (BinOp::Add | BinOp::Sub), Overflow::Trap, a, b) => {
                let (x, i) = self.linear_term(a)?;
                let (LocalId::NONE, j) = self.linear_term(b)? else { return None };
                Some((x, if op == BinOp::Add { i + j } else { i - j })).filter(|t| t.1.abs() <= LARGEST)
            }
            _ => None,
        }
    }
}
