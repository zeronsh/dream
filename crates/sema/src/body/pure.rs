use super::*;

pub struct SpecCode {
    from: u32,
    to: u32,
    function: bool,
    pub ghost: bool,
}

impl SpecCode {
    pub fn range(&self) -> (u32, u32) {
        (self.from, self.to)
    }
}

fn taken(m: Mode) -> Option<&'static str> {
    match m {
        Mode::Read => None,
        Mode::Mut => Some("a `mut` borrow"),
        Mode::Move => Some("a `move`"),
    }
}

impl<'a> Fcx<'a> {
    pub fn in_spec<R>(&mut self, function: bool, check: impl FnOnce(&mut Self) -> R) -> R {
        if self.spec {
            return check(self);
        }
        let from = self.body.exprs.len() as u32;
        self.spec = true;
        let r = check(self);
        self.spec = false;
        self.spec_code.push(SpecCode { from, to: self.body.exprs.len() as u32, function, ghost: false });
        r
    }
    pub fn in_ghost<R>(&mut self, check: impl FnOnce(&mut Self) -> R) -> R {
        let known = self.spec_code.len();
        let outer = std::mem::replace(&mut self.ghostly, true);
        let r = self.in_spec(false, check);
        self.ghostly = outer;
        self.spec_code[known..].iter_mut().for_each(|s| s.ghost = true);
        r
    }
    pub fn ghost_statement(&mut self, e: ast::ExprId, span: Span) -> StmtKind {
        let ast::ExprKind::Assign { op, place, value } = self.ast.exprs[e].kind else {
            self.diags.push(Diag::error("E0305", span, "`ghost` stands before `let`, `var` or an assignment").note("a call that only proves something is written `assert .. by lemma(..)`"));
            return StmtKind::Expr(self.error(span));
        };
        let from = self.spec_code.len();
        let p = self.in_ghost(|f| f.expr(place, NO));
        let t = self.shallow_ty(p);
        if t != Ty::ERROR && !self.is_ghost_place(p) {
            let at = self.span_of(p);
            self.diags.push(Diag::error("E0305", at, "this is no ghost variable or field, so ghost code cannot change it").note("nothing that the program sees may change when ghost code is left out"));
            self.spec_code.truncate(from);
            self.in_ghost(|f| f.expr(value, NO));
            return StmtKind::Expr(self.error(span));
        }
        let v = match op {
            Some(op) => self.in_ghost(|f| f.binary(op, place, value, t, span)),
            None => self.in_ghost(|f| f.expr_to(value, t)),
        };
        let v = self.coerce(v, t);
        StmtKind::Ghost(self.push(ExprKind::Assign { place: p, value: v }, Ty::UNIT, span))
    }
    fn is_ghost_place(&self, mut p: ExprId) -> bool {
        loop {
            p = match self.body.exprs[p].kind {
                ExprKind::Coerce(Coercion::FromGhost, _) => return true,
                ExprKind::Field(b, _) | ExprKind::Index(b, _) | ExprKind::Coerce(Coercion::VecToSlice | Coercion::ArrayToSlice, b) => b,
                _ => return false,
            }
        }
    }

    pub fn check_lemma(&mut self, by: ExprId) {
        let Expr { kind, span, .. } = self.body.exprs[by];
        let states = |d: DefId| self.cx.p.defs[d].kind == DefKind::Law || self.cx.p.fns[&d].flavor == FnFlavor::Ghost;
        let ok = match kind {
            ExprKind::Error => true,
            ExprKind::Call { callee: Callee::Fn { def, .. } | Callee::Trait { method: def, .. }, .. } => states(def),
            _ => false,
        };
        if !ok {
            self.diags.push(Diag::error("E0305", span, "only a call of a `law` or a `ghost fn` can stand after `by`"));
        }
    }

    pub fn check_spec_code(&mut self, marks: &[Mode]) {
        for s in std::mem::take(&mut self.spec_code) {
            let loops: Vec<LoopId> = (s.from..s.to)
                .filter_map(|i| match self.body.exprs[ExprId(i)].kind {
                    ExprKind::Loop { id, .. } | ExprKind::While { id, .. } | ExprKind::For { id, .. } => Some(id),
                    _ => None,
                })
                .collect();
            let kind = |i: u32| self.body.exprs[ExprId(i)].kind;
            let direct = (s.from..s.to).find_map(|i| Some((i, self.changes(kind(i)).or_else(|| self.leaves(kind(i), i, &s, &loops))?)));
            let taken = || (s.from..s.to).filter(|i| matches!(kind(*i), ExprKind::Local(_))).filter(|i| !s.ghost || marks[*i as usize] != Mode::Mut).find_map(|i| Some((i, taken(marks[i as usize])?)));
            if let Some((i, what)) = direct.or_else(taken) {
                let d = Diag::error("E0305", self.body.exprs[ExprId(i)].span, format!("{what} cannot stand in a contract, an `assert`, a `law` or a `ghost fn`"));
                self.diags.push(d.note("they only state what holds: nothing may change when they are left out of the program"));
            }
        }
    }
    fn changes(&self, k: ExprKind) -> Option<&'static str> {
        let b = &self.body;
        Some(match k {
            ExprKind::Assign { .. } | ExprKind::AssignOp { .. } => "an assignment",
            ExprKind::Call { args, .. } if b.args[args].iter().any(|a| a.mode == Mode::Mut) => "a call that changes its argument",
            ExprKind::Call { callee: Callee::Value(f), .. } if self.changes_captures(f) => "a call of a closure that changes a variable",
            ExprKind::Adt { fields, .. } if b.field_inits[fields].iter().any(|f| f.mode == Mode::Mut) => "a `mut` borrow",
            ExprKind::Match { mode: Mode::Mut, .. } | ExprKind::Is(_, Mode::Mut, _) | ExprKind::For { mode: Mode::Mut, .. } => "a `mut` borrow",
            ExprKind::Is(a, _, p) if b.steps(p) && self.is_place(a) => "a pattern that takes the next items of an iterator",
            ExprKind::Closure(c) if b.closures[c].captures.iter().any(|x| x.mode == Mode::Move && !self.is_copy(x.ty)) => "a closure that takes ownership",
            ExprKind::Block { stmts, .. } => return b.stmts[stmts].iter().find_map(|s| match s.kind {
                StmtKind::Provide { .. } => Some("`provide`"),
                StmtKind::Defer(_) => Some("`defer`"),
                StmtKind::Let { mode: Mode::Mut, .. } => Some("a `mut` borrow"),
                _ => None,
            }),
            _ => return None,
        })
    }
    fn changes_captures(&self, f: ExprId) -> bool {
        self.body.exprs[f].ty.any(&mut |t| matches!(t.kind(), TyKind::Closure(d, c, _) if d == self.owner && self.body.closures[ClosureId(c)].captures.iter().any(|x| x.mode == Mode::Mut)))
    }
    fn leaves(&self, k: ExprKind, at: u32, s: &SpecCode, loops: &[LoopId]) -> Option<&'static str> {
        let what = match k {
            ExprKind::Break { id, .. } if !loops.contains(&id) => return Some("a `break` out of it"),
            ExprKind::Continue { id } if !loops.contains(&id) => return Some("a `continue` out of it"),
            ExprKind::Yield(_) => "a `yield`",
            ExprKind::Return(_) => "a `return`",
            ExprKind::Fail { .. } => "a `fail`",
            ExprKind::Propagate { .. } | ExprKind::PropagateOption(_) | ExprKind::PropagateResult { .. } => "a `?`",
            _ => return None,
        };
        let inside = s.function || self.closure_ranges.iter().any(|c| c.0 >= s.from && (c.0..c.1).contains(&at));
        (!inside).then_some(what)
    }
}
