use crate::check::{Checker, Place};
use crate::flow;
use crate::sets::Set;
use crate::token::{NOWHERE, Token};
use dream_base::BitSet;
use dream_thir::*;

const MOST_STEPS: u32 = 2000;
const LARGEST: i128 = 1 << 64;

#[derive(Clone, Copy)]
pub enum Fact {
    Condition { cond: ExprId, holds: bool },
    Runs { local: LocalId, lo: ExprId, hi: ExprId, inclusive: bool },
}

type Term = (LocalId, i128);

#[derive(Clone, Copy)]
pub enum PlaceStep {
    Field(u32),
    Index(ExprId),
    Slice { lo: ExprId, hi: ExprId, inclusive: bool },
}

#[derive(Clone, Copy)]
pub struct Named {
    pub token: u32,
    pub place: ExprId,
    pub whole: bool,
}

#[derive(Clone, Default)]
pub struct Undisturbed {
    pub names: BitSet,
    pub given: BitSet,
    pub stated: Vec<(LocalId, ExprId)>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Touched {
    Unknown,
    Place(ExprId),
    WhereElementsAre(ExprId),
}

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
    pub fn steps_to(&self, e: ExprId) -> Option<(LocalId, Vec<PlaceStep>)> {
        let (mut e, mut steps) = (e, vec![]);
        loop {
            e = match self.b.exprs[e].kind {
                ExprKind::Local(l) => {
                    steps.reverse();
                    return Some((l, steps));
                }
                ExprKind::Field(x, i) if !self.field_is_mut_ref(x, i) => {
                    steps.push(PlaceStep::Field(i));
                    x
                }
                ExprKind::Index(x, i) => {
                    steps.push(PlaceStep::Index(i));
                    x
                }
                ExprKind::Slice { base, lo, hi, inclusive } => {
                    steps.push(PlaceStep::Slice { lo, hi, inclusive });
                    base
                }
                ExprKind::Coerce(c, x) if self.reborrows(c, e, x) => x,
                _ => return None,
            }
        }
    }
    pub fn loans_that_proofs_follow(&self, holder: u32) -> Vec<u32> {
        let (mut next, mut tokens) = (holder, vec![]);
        while let Some(name) = self.named.get(&next) {
            if !self.is_followed_by_proofs(name.place) {
                return vec![];
            }
            tokens.push(name.token);
            next = self.steps_to(name.place).map_or(next, |(root, _)| root.0);
            if tokens.len() > self.named.len() {
                return vec![];
            }
        }
        tokens
    }
    fn is_followed_by_proofs(&self, e: ExprId) -> bool {
        match self.b.exprs[e].kind {
            ExprKind::Local(_) => true,
            ExprKind::Field(x, _) | ExprKind::Index(x, _) | ExprKind::Slice { base: x, .. } | ExprKind::Coerce(Coercion::ArrayToSlice | Coercion::VecToSlice, x) => {
                !matches!(self.ty(e).kind(), TyKind::View(_) | TyKind::MutRef(_)) && self.is_followed_by_proofs(x)
            }
            _ => false,
        }
    }
    pub fn is_a_part(&self, mut e: ExprId) -> bool {
        while let ExprKind::Field(x, _) = self.b.exprs[e].kind {
            e = x;
        }
        matches!(self.b.exprs[e].kind, ExprKind::Index(..) | ExprKind::Slice { .. })
    }
    pub fn never_meet(&self, held: &[PlaceStep], touched: &[PlaceStep], only_where_elements_are: bool) -> bool {
        use PlaceStep::*;
        for (a, b) in held.iter().zip(touched) {
            match (*a, *b) {
                (Field(i), Field(j)) if i == j => {}
                (Field(_), Field(_)) => return true,
                (Index(i), Index(j)) if self.apart(i, j) => return true,
                (Index(_), Index(_)) => {}
                (Slice { lo, hi, inclusive }, Slice { lo: from, hi: to, inclusive: whole }) => return self.ends_before(hi, inclusive, from) || self.ends_before(to, whole, lo),
                (Index(i), Slice { lo, hi, inclusive }) | (Slice { lo, hi, inclusive }, Index(i)) => return lo.is_some() && self.less(i, lo, true) || self.ends_before(hi, inclusive, i),
                _ => return false,
            }
        }
        only_where_elements_are && matches!(held.get(touched.len()), Some(Index(_) | Slice { .. }))
    }
    fn ends_before(&self, hi: ExprId, inclusive: bool, next: ExprId) -> bool {
        hi.is_some() && next.is_some() && self.less(hi, next, inclusive)
    }
    pub fn name_of_a_place(&mut self, l: LocalId, pl: &Place) -> bool {
        let rooted = pl.expr.is_some() && !self.joining && self.steps_to(pl.expr).is_some_and(|(root, _)| root.0 == pl.root);
        if rooted {
            let token = self.s.tokens.id(self.loan(pl, true));
            self.named.insert(l.0, Named { token, place: pl.expr, whole: false });
            self.names.insert(l.0 as usize);
        } else {
            self.named.remove(&l.0);
        }
        rooted
    }
    pub fn name_of_what_a_call_gives(&mut self, l: LocalId, pl: &Place, held: Set) {
        let tokens = self.s.sets.get(held).iter().map(|t| self.s.tokens.all[*t as usize]);
        let lent: Vec<u32> = tokens.clone().filter_map(|t| if let Token::Loan { root, exclusive: true, .. } = t { Some(root) } else { None }).collect();
        let mut alone = tokens.map(|t| match t {
            Token::Loan { exclusive, .. } => exclusive,
            Token::Param { local, slot } => matches!(slot as usize, flow::PLACE | flow::OWNED) && self.b.locals[local].kind == LocalKind::Param(Mode::Mut) && lent.contains(&local.0),
            _ => false,
        });
        if pl.root == NOWHERE && !self.joining && !self.p.is_trusted(self.def) && !lent.is_empty() && alone.all(|a| a) {
            self.given.insert(l.0 as usize);
        } else {
            self.disturbed.insert(l.0 as usize);
        }
    }
    pub fn undisturbed(&self) -> Undisturbed {
        let left = |all: &BitSet| {
            let mut left = BitSet::default();
            (0..self.b.locals.len()).filter(|l| all.contains(*l) && !self.disturbed.contains(*l)).for_each(|l| _ = left.insert(l));
            left
        };
        let mut stated = self.stated.clone();
        stated.sort_unstable();
        stated.dedup();
        Undisturbed { names: left(&self.names), given: left(&self.given), stated }
    }
    pub fn untouched(&self, mut name: Named, mut steps: Vec<PlaceStep>, touched: Touched, root: u32) -> Option<u32> {
        let (Touched::Place(e) | Touched::WhereElementsAre(e)) = touched else { return None };
        let (at, touching) = self.steps_to(e).filter(|(at, _)| at.0 == root)?;
        loop {
            let (next, before) = self.steps_to(name.place)?;
            if !name.whole {
                steps.clear();
            }
            steps.splice(0..0, before);
            if next == at {
                return self.never_meet(&steps, &touching, matches!(touched, Touched::WhereElementsAre(_))).then_some(name.token);
            }
            name = *self.named.get(&next.0)?;
        }
    }
    pub fn untouched_operand(&self, place: &Place, touched: Touched, root: u32) -> Option<u32> {
        let (l, steps) = if touched != Touched::Unknown && place.expr.is_some() && place.root != root { self.steps_to(place.expr)? } else { return None };
        if l.0 != place.root {
            return None;
        }
        self.untouched(*self.named.get(&l.0)?, steps, touched, root)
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
