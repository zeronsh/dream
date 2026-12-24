use super::*;
use crate::infer::Kind;
use ast::ExprKind as E;
use dream_base::List;

const MOST_AT_ONCE: usize = 16;
const PLACES: &str = "xyzw";
const COLORS: &str = "rgba";

pub(super) fn parts_named(name: Symbol) -> Option<Vec<usize>> {
    let name = name.as_str();
    if name.is_empty() || name.len() > 4 {
        return None;
    }
    [PLACES, COLORS].into_iter().find_map(|all| name.chars().map(|c| all.find(c)).collect())
}

impl Fcx<'_> {
    pub(super) fn list_of(&self, t: Ty) -> Option<(Ty, Option<usize>)> {
        match self.see_through(self.s.infer.shallow(t)).kind() {
            TyKind::Array(x, n) => Some((self.s.infer.shallow(x), self.s.infer.shallow(n).as_const().map(|n| n as usize))),
            _ => None,
        }
    }
    fn counts_with(&self, el: Ty) -> bool {
        el.is_numeric() || matches!(self.s.infer.kind(el), Some(Kind::Int | Kind::Float)) || matches!(el.kind(), TyKind::Param(..))
    }

    pub(super) fn part_names(&self, t: Ty) -> Option<usize> {
        let (el, n) = self.list_of(t)?;
        n.filter(|n| (2..=4).contains(n) && self.counts_with(el))
    }

    fn hold(&mut self, e: ExprId, stmts: &mut Vec<Stmt>) -> LocalId {
        if let ExprKind::Local(l) = self.body.exprs[e].kind
            && !self.body.locals[l].mutable
            && !matches!(self.body.locals[l].ty.kind(), TyKind::MutRef(_))
        {
            return l;
        }
        let (t, span) = (self.shallow_ty(e), self.span_of(e));
        let (l, pat) = self.named(sym::EMPTY, t, pat::By::Value, span);
        stmts.push(Stmt { kind: StmtKind::Let { pat, init: e, els: ExprId::NONE, mode: Mode::Move }, span });
        l
    }
    fn held(&mut self, l: LocalId, span: Span) -> ExprId {
        self.push(ExprKind::Local(l), self.body.locals[l].ty, span)
    }
    fn at(&mut self, list: ExprId, i: usize, el: Ty, span: Span) -> ExprId {
        let i = self.push(ExprKind::Int(i as i128), Ty::USIZE, span);
        self.push(ExprKind::Index(list, i), el, span)
    }
    fn one_of(&mut self, l: LocalId, i: Option<usize>, span: Span) -> ExprId {
        let whole = self.held(l, span);
        let Some(i) = i else { return whole };
        let el = self.list_of(self.body.locals[l].ty).unwrap().0;
        self.at(whole, i, el, span)
    }
    pub(super) fn with_before(&mut self, stmts: Vec<Stmt>, tail: ExprId, span: Span) -> ExprId {
        if stmts.is_empty() {
            return tail;
        }
        let t = if tail.is_some() { self.shallow_ty(tail) } else { Ty::UNIT };
        let stmts = self.body.stmts.extend(stmts);
        self.push(ExprKind::Block { stmts, tail }, t, span)
    }
    fn listed(&mut self, parts: Vec<ExprId>, el: Ty, span: Span) -> ExprId {
        let n = parts.len() as u64;
        let l = self.body.expr_lists.extend(parts);
        self.push(ExprKind::Array(l), Ty::array(el, n), span)
    }

    pub(super) fn named_parts(&mut self, b: ExprId, t: Ty, name: ast::Ident, span: Span) -> Option<ExprId> {
        let n = self.part_names(t)?;
        let which = parts_named(name.sym)?;
        let (el, _) = self.list_of(t).unwrap();
        if let Some(far) = which.iter().find(|i| **i >= n) {
            self.no_such_part(t, n, name, *far);
            return Some(self.error(span));
        }
        if let [i] = which[..] {
            return Some(match self.read_from(b) {
                Some(place) => {
                    let one = self.at(place, i, el, span);
                    self.copied_out(one)
                }
                None => self.at(b, i, el, span),
            });
        }
        let mut stmts = vec![];
        let l = self.hold(b, &mut stmts);
        let parts = which.iter().map(|i| self.one_of(l, Some(*i), span)).collect();
        let list = self.listed(parts, el, span);
        Some(self.with_before(stmts, list, span))
    }
    fn no_such_part(&mut self, t: Ty, n: usize, name: ast::Ident, far: usize) {
        let own = |all: &str| all[..n].chars().map(|c| format!("`{c}`")).collect::<Vec<_>>().join(", ");
        let which = name.sym.as_str().chars().nth(parts_named(name.sym).unwrap().iter().position(|i| *i == far).unwrap()).unwrap();
        let t = self.zonk(t);
        self.diags.push(Diag::error("E0112", name.span, format!("{} has no part `{which}`", self.quoted(t))).note(format!("its parts are {} or {}", own(PLACES), own(COLORS))));
    }

    pub(super) fn is_joined(&self, a: Ty, b: Ty) -> bool {
        let one = |t: Ty| self.list_of(t).is_some_and(|(el, _)| self.counts_with(el));
        let number = |t: Ty| self.counts_with(self.s.infer.shallow(t));
        one(a) && (one(b) || number(b)) || one(b) && number(a)
    }
    fn how_many(&mut self, op: ast::BinOp, a: ExprId, b: Option<ExprId>, span: Span) -> Option<usize> {
        let mut found = None;
        for e in [Some(a), b].into_iter().flatten() {
            let t = self.shallow_ty(e);
            let Some((_, n)) = self.list_of(t) else { continue };
            let Some(n) = n.filter(|n| *n <= MOST_AT_ONCE) else {
                let t = self.zonk(t);
                self.diags.push(
                    Diag::error("E0207", span, format!("`{}` works on arrays of up to {MOST_AT_ONCE} numbers at once, found {}", op.as_str(), self.quoted(t)))
                        .note("a loop goes over longer ones, or over ones whose length is a parameter: `for i in 0..xs.len { .. }`"),
                );
                return None;
            };
            if found.is_some_and(|m| m != n) {
                let m = found.unwrap();
                self.diags.push(Diag::error("E0207", span, format!("`{}` needs two arrays of the same length, found {m} and {n} numbers", op.as_str())));
                return None;
            }
            found = Some(n);
        }
        found
    }
    pub(super) fn joined(&mut self, op: ast::BinOp, a: ExprId, b: ExprId, span: Span) -> ExprId {
        let Some(n) = self.how_many(op, a, Some(b), span) else { return self.error(span) };
        let known = self.diags.len();
        let mut stmts = vec![];
        let (x, y) = (self.hold(a, &mut stmts), self.hold(b, &mut stmts));
        let many = [x, y].map(|l| self.list_of(self.body.locals[l].ty).is_some());
        let mut parts = Vec::with_capacity(n);
        for i in 0..n {
            let (p, q) = (self.one_of(x, many[0].then_some(i), span), self.one_of(y, many[1].then_some(i), span));
            let one = self.operator(op, p, q, span);
            if self.diags.len() > known {
                self.diags.truncate(known);
                return self.bad_operands(op, a, b, span);
            }
            parts.push(one);
        }
        let el = parts.first().map_or(Ty::ERROR, |p| self.shallow_ty(*p));
        if el == Ty::ERROR {
            return self.error(span);
        }
        let list = self.listed(parts, el, span);
        self.with_before(stmts, list, span)
    }
    pub(super) fn turned(&mut self, op: UnOp, v: ExprId, span: Span) -> Option<ExprId> {
        let t = self.shallow_ty(v);
        let (el, n) = self.list_of(t)?;
        let n = n.filter(|n| *n <= MOST_AT_ONCE)?;
        let is_int = el.is_int() || self.s.infer.kind(el) == Some(Kind::Int);
        let fits = match op {
            UnOp::Neg => !matches!(el.kind(), TyKind::Int(i) if !i.signed()) && (el.is_numeric() || matches!(self.s.infer.kind(el), Some(Kind::Int | Kind::Float))),
            _ => is_int,
        };
        if !fits {
            return None;
        }
        let ov = if op == UnOp::Neg { Overflow::Trap } else { Overflow::Wrap };
        let mut stmts = vec![];
        let l = self.hold(v, &mut stmts);
        let mut parts = Vec::with_capacity(n);
        for i in 0..n {
            let one = self.one_of(l, Some(i), span);
            parts.push(self.push(ExprKind::Unary(op, ov, one), el, span));
        }
        let list = self.listed(parts, el, span);
        Some(self.with_before(stmts, list, span))
    }

    pub(super) fn assign_joined(&mut self, op: ast::BinOp, place: ast::ExprId, p: ExprId, v: ExprId, span: Span) -> ExprId {
        let r = self.joined(op, p, v, span);
        if self.shallow_ty(r) == Ty::ERROR {
            return self.push(ExprKind::Error, Ty::UNIT, span);
        }
        let again = self.expr(place, NO);
        let again = self.read_from(again).unwrap_or(again);
        let t = self.shallow_ty(again);
        let r = self.coerce(r, if let TyKind::MutRef(x) = t.kind() { x } else { t });
        self.push(ExprKind::Assign { place: again, value: r }, Ty::UNIT, span)
    }
    pub(super) fn assign_named_parts(&mut self, op: Option<ast::BinOp>, place: ast::ExprId, value: ast::ExprId, span: Span) -> Option<ExprId> {
        let E::Field(base, name) = self.ast.exprs[place].kind else { return None };
        let which = parts_named(name.sym).filter(|w| w.len() > 1)?;
        let known = self.diags.len();
        if self.static_base(base).is_some() {
            self.diags.truncate(known);
            return None;
        }
        let b = self.expr(base, NO);
        let t = self.shallow_ty(b);
        let Some(n) = self.part_names(t) else {
            self.diags.truncate(known);
            return None;
        };
        let wrong = |s: &mut Self| Some(s.push(ExprKind::Error, Ty::UNIT, span));
        if let Some(far) = which.iter().find(|i| **i >= n) {
            self.no_such_part(t, n, name, *far);
            return wrong(self);
        }
        if (1..which.len()).any(|i| which[..i].contains(&which[i])) {
            self.diags.push(Diag::error("E0208", name.span, format!("`{}` names a part twice, so it cannot be assigned to", name.sym)));
            return wrong(self);
        }
        let b = self.read_from(b).unwrap_or(b);
        if !self.repeatable(b) {
            self.diags.push(Diag::error("E0208", self.span_of(b), "the place would be evaluated twice").note("store the index in a variable first"));
            return wrong(self);
        }
        let (el, _) = self.list_of(t).unwrap();
        let mine = Ty::array(el, which.len() as u64);
        let mut stmts = vec![];
        let v = match op {
            None => self.give(value, mine),
            Some(op) => {
                let old = self.expr(place, NO);
                let hint = if matches!(self.ast.exprs[value].kind, E::Int { .. } | E::Float { .. }) { el } else { NO };
                let v = self.expr(value, hint);
                let r = self.operator(op, old, v, span);
                if self.shallow_ty(r) == Ty::ERROR { r } else { self.coerce(r, mine) }
            }
        };
        if self.shallow_ty(v) == Ty::ERROR {
            return wrong(self);
        }
        let l = self.hold(v, &mut stmts);
        for (k, i) in which.iter().enumerate() {
            let whole = self.expr(base, NO);
            let whole = self.read_from(whole).unwrap_or(whole);
            let to = self.at(whole, *i, el, span);
            let from = self.one_of(l, Some(k), span);
            let kind = StmtKind::Expr(self.push(ExprKind::Assign { place: to, value: from }, Ty::UNIT, span));
            stmts.push(Stmt { kind, span });
        }
        Some(self.with_before(stmts, ExprId::NONE, span))
    }

    fn whole_of(&self, x: ast::ExprId) -> Option<ast::ExprId> {
        match self.ast.exprs[x].kind {
            E::Range { lo: ast::ExprId::NONE, hi, inclusive: false } if hi.is_some() => Some(hi),
            _ => None,
        }
    }
    pub(super) fn spreads(&self, es: List<ast::ExprId>) -> bool {
        self.ast.expr_lists[es].iter().any(|x| self.whole_of(*x).is_some())
    }
    pub(super) fn spread_out(&mut self, es: List<ast::ExprId>, mut el: Ty, stmts: &mut Vec<Stmt>, out: &mut Vec<ExprId>) -> Ty {
        for x in &self.ast.expr_lists[es] {
            let span = self.ast.exprs[*x].span;
            if let Some(whole) = self.whole_of(*x) {
                let known = self.diags.len();
                let v = self.expr(whole, NO);
                let t = self.shallow_ty(v);
                if t == Ty::ERROR {
                    out.push(v);
                    continue;
                }
                if let Some((one, n)) = self.list_of(t) {
                    if el == NO {
                        el = one;
                    }
                    let copied = self.is_copy(one) || self.s.infer.kind(one).is_some();
                    let Some(n) = n.filter(|_| copied) else {
                        let why = if copied { "its length is a parameter" } else { "its elements cannot be copied" };
                        self.diags.push(Diag::error("E0200", span, format!("this array cannot be spread out here: {why}")));
                        out.push(self.error(span));
                        continue;
                    };
                    let l = self.hold(v, stmts);
                    for i in 0..n {
                        let part = self.one_of(l, Some(i), span);
                        out.push(self.coerce(part, el));
                    }
                    continue;
                }
                if matches!(self.see_through(t).kind(), TyKind::Slice(_)) || self.is_lang(self.see_through(t), self.cx.lang.vec) {
                    self.diags.push(Diag::error("E0200", span, format!("{} cannot be spread out: how long it is shows only when the program runs", self.quoted(t))).note("start with a `Vec` and add it: `all.extend(more)`"));
                    out.push(self.error(span));
                    continue;
                }
                self.diags.truncate(known);
            }
            let v = if el == NO { self.expr(*x, NO) } else { self.expr_to(*x, el) };
            if el == NO && self.shallow_ty(v) != Ty::NEVER {
                el = self.shallow_ty(v);
            }
            self.hand_over(*x, v);
            let v = if matches!(self.body.exprs[v].kind, ExprKind::Int(_) | ExprKind::Float(_)) {
                v
            } else {
                let l = self.hold(v, stmts);
                self.held(l, span)
            };
            out.push(v);
        }
        el
    }
}
