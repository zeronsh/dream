use super::*;
use dream_base::List;

impl Fcx<'_> {
    pub fn take_items(&mut self) {
        let indexed = std::mem::take(&mut self.indexed);
        let is_unnamed = |s: &Self, e: ExprId| s.body.exprs.get(e).is_some_and(|x| !s.is_copy(x.ty)) && s.is_out_of_what_nobody_named(e);
        if !indexed.iter().any(|e| is_unnamed(self, *e)) {
            return;
        }
        self.take_what_is_opened();
        let mut taken = vec![];
        self.each_value(&mut |e| self.reach_items(e, &mut taken));
        for e in taken {
            self.take_item(e);
        }
    }
    fn is_out_of_what_nobody_named(&self, e: ExprId) -> bool {
        let ExprKind::Index(b, _) = self.body.exprs[e].kind else { return false };
        self.item_of_what_nobody_named(e).is_some() || self.is_made_here(b)
    }

    fn take_what_is_opened(&mut self) {
        let mut opened = vec![];
        for x in self.body.exprs.iter() {
            match x.kind {
                ExprKind::Match { scrut, mode, arms } if mode != Mode::Mut && self.is_in_an_unnamed_array(scrut) => {
                    if self.body.arms[arms].iter().any(|a| self.takes_a_part(a.pat)) {
                        opened.push(scrut);
                    }
                }
                ExprKind::Is(v, mode, pat) if mode != Mode::Mut && self.is_in_an_unnamed_array(v) && self.takes_a_part(pat) => opened.push(v),
                _ => {}
            }
        }
        for e in opened {
            let Expr { kind, ty, span } = self.body.exprs[e];
            let tail = self.push(kind, ty, span);
            self.body.exprs[e].kind = ExprKind::Block { stmts: List::EMPTY, tail };
        }
    }
    fn is_in_an_unnamed_array(&self, mut e: ExprId) -> bool {
        loop {
            e = match self.body.exprs[e].kind {
                ExprKind::Field(b, _) => b,
                ExprKind::Index(b, _) => match self.body.exprs[b].ty.kind() {
                    TyKind::Array(..) => return self.is_made_here(b),
                    _ => return false,
                },
                _ => return false,
            }
        }
    }
    fn takes_a_part(&self, pat: PatId) -> bool {
        let mut takes = false;
        pat_nodes(&self.body, pat, &mut |p| {
            if let PatKind::Bind { local, .. } = self.body.pats[p].kind {
                let l = &self.body.locals[local];
                takes |= l.kind == LocalKind::Var && !self.is_copy(l.ty);
            }
        });
        takes
    }

    fn item_of_what_nobody_named(&self, e: ExprId) -> Option<(ExprId, ExprId)> {
        let ExprKind::Index(slice, at) = self.body.exprs[e].kind else { return None };
        let ExprKind::Coerce(Coercion::VecToSlice, list) = self.body.exprs[slice].kind else { return None };
        let is_a_list = matches!(self.body.exprs[list].ty.kind(), TyKind::Adt(d, _) if d == self.cx.lang.vec);
        (is_a_list && matches!(self.body.exprs[at].ty.kind(), TyKind::Int(t) if !t.signed() && t.bits() <= 64) && self.is_made_here(list)).then_some((list, at))
    }
    pub fn is_a_part_of_an_unnamed_item(&self, mut e: ExprId) -> bool {
        while self.item_of_what_nobody_named(e).is_none() {
            e = match self.body.exprs[e].kind {
                ExprKind::Field(b, _) | ExprKind::Index(b, _) if self.is_made_here(b) => b,
                _ => return false,
            };
        }
        true
    }
    fn is_made_here(&self, mut e: ExprId) -> bool {
        loop {
            let x = self.body.exprs[e];
            if !matches!(x.ty.kind(), TyKind::Adt(..) | TyKind::Tuple(_) | TyKind::Array(..)) {
                return false;
            }
            e = match x.kind {
                ExprKind::Field(b, _) => b,
                ExprKind::Index(b, _) => match self.body.exprs[b].kind {
                    ExprKind::Coerce(Coercion::VecToSlice, list) => list,
                    _ => b,
                },
                ExprKind::Call { .. } | ExprKind::VecLit(_) | ExprKind::VecRepeat(..) | ExprKind::Array(_) | ExprKind::Tuple(_) | ExprKind::Adt { .. } => return true,
                ExprKind::Block { .. } | ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Loop { .. } => return true,
                ExprKind::Propagate { .. } | ExprKind::PropagateOption(_) | ExprKind::PropagateResult { .. } | ExprKind::Catch { .. } | ExprKind::CatchResult { .. } => return true,
                ExprKind::ElseFail { .. } | ExprKind::ElseOption { .. } | ExprKind::ElseResult { .. } => return true,
                _ => return false,
            }
        }
    }

    fn each_value(&self, f: &mut dyn FnMut(ExprId)) {
        let b = &self.body;
        f(b.value.0);
        b.closures.iter().for_each(|c| f(c.body));
        for x in b.exprs.iter() {
            match x.kind {
                ExprKind::Block { tail, .. } => f(tail),
                ExprKind::If { then, els, .. } => {
                    f(then);
                    f(els);
                }
                ExprKind::Match { scrut, mode, arms } => {
                    if mode == Mode::Move {
                        f(scrut);
                    }
                    b.arms[arms].iter().for_each(|a| f(a.body));
                }
                ExprKind::Is(v, Mode::Move, _) | ExprKind::For { iter: v, mode: Mode::Move, .. } => f(v),
                ExprKind::Catch { arms, .. } => b.arms[arms].iter().for_each(|a| f(a.body)),
                ExprKind::CatchResult { value, arms } => {
                    f(value);
                    b.arms[arms].iter().for_each(|a| f(a.body));
                }
                ExprKind::ElseFail { block, .. } => f(block),
                ExprKind::ElseOption { value, block } | ExprKind::ElseResult { value, block } => {
                    f(value);
                    f(block);
                }
                ExprKind::Return(v) | ExprKind::Yield(v) | ExprKind::Break { value: v, .. } | ExprKind::Fail { value: v, .. } => f(v),
                ExprKind::PropagateOption(v) | ExprKind::PropagateResult { value: v, .. } | ExprKind::Assign { value: v, .. } => f(v),
                ExprKind::Tuple(l) | ExprKind::Array(l) | ExprKind::VecLit(l) => b.expr_lists[l].iter().for_each(|v| f(*v)),
                ExprKind::VecRepeat(v, _) => f(v),
                ExprKind::Adt { fields, base, .. } => {
                    b.field_inits[fields].iter().filter(|q| q.mode != Mode::Mut).for_each(|q| f(q.value));
                    f(base);
                }
                ExprKind::Call { args, .. } => b.args[args].iter().filter(|a| a.mode == Mode::Move).for_each(|a| f(a.value)),
                _ => {}
            }
        }
        for s in &b.stmts.raw {
            if let StmtKind::Let { init: v, mode: Mode::Move, .. } | StmtKind::Provide { value: v, .. } = s.kind {
                f(v);
            }
        }
    }
    fn reach_items(&self, mut e: ExprId, taken: &mut Vec<ExprId>) {
        while let Some(x) = self.body.exprs.get(e)
            && !self.is_copy(x.ty)
        {
            e = match x.kind {
                ExprKind::Index(..) if let Some((list, _)) = self.item_of_what_nobody_named(e) => {
                    taken.push(e);
                    list
                }
                ExprKind::Field(b, _) | ExprKind::Index(b, _) if matches!(self.body.exprs[b].ty.kind(), TyKind::Adt(..) | TyKind::Tuple(_) | TyKind::Array(..)) => b,
                ExprKind::Coerce(Coercion::Boxed | Coercion::Reveal | Coercion::Subset | Coercion::Closure, b) => b,
                _ => return,
            }
        }
    }

    fn take_item(&mut self, e: ExprId) {
        let Some((list, at)) = self.item_of_what_nobody_named(e) else { return };
        let Expr { ty, span, .. } = self.body.exprs[e];
        let all = self.body.exprs[list].ty;
        let Some(target) = self.inherent(all, Symbol::intern("swap_remove")) else { return };
        let args = self.final_tys(intern_tys(&target.inst));
        let (whole, of_the_list) = self.kept_as(list, true);
        let is_a_size = self.body.exprs[at].ty == Ty::USIZE;
        let at = if is_a_size { at } else { self.push(ExprKind::Cast(at), Ty::USIZE, self.body.exprs[at].span) };
        let (index, of_the_index) = self.kept_as(at, false);
        let named = self.push(ExprKind::Local(whole), all, span);
        let slice = self.push(ExprKind::Coerce(Coercion::VecToSlice, named), Ty::new(TyKind::Slice(ty)), span);
        let place = self.push(ExprKind::Local(index), Ty::USIZE, span);
        let item = self.push(ExprKind::Index(slice, place), ty, span);
        let seen = self.local(sym::EMPTY, ty, false, LocalKind::Borrow, span);
        let pat = self.body.pats.push(Pat { kind: PatKind::Bind { local: seen, sub: PatId::NONE }, ty, span });
        let is_there = Stmt { kind: StmtKind::Let { pat, init: item, els: ExprId::NONE, mode: Mode::Read }, span };
        let stmts = self.body.stmts.extend([of_the_list, of_the_index, is_there]);
        let named = self.push(ExprKind::Local(whole), all, span);
        let place = self.push(ExprKind::Local(index), Ty::USIZE, span);
        let given = self.body.args.extend([Arg { mode: Mode::Mut, value: named }, Arg { mode: Mode::Read, value: place }]);
        let tail = self.push(ExprKind::Call { callee: Callee::Fn { def: target.def, args }, args: given, fails: Ty::UNIT, jumps: false }, ty, span);
        self.body.exprs[e].kind = ExprKind::Block { stmts, tail };
    }
    fn kept_as(&mut self, value: ExprId, mutable: bool) -> (LocalId, Stmt) {
        let Expr { ty, span, .. } = self.body.exprs[value];
        let local = self.local(sym::EMPTY, ty, mutable, LocalKind::Var, span);
        let pat = self.body.pats.push(Pat { kind: PatKind::Bind { local, sub: PatId::NONE }, ty, span });
        (local, Stmt { kind: StmtKind::Let { pat, init: value, els: ExprId::NONE, mode: Mode::Move }, span })
    }
}
