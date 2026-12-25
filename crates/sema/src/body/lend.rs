use super::*;

impl Fcx<'_> {
    pub fn lend_choices(&mut self) {
        for e in (0..self.body.exprs.len()).map(|e| ExprId(e as u32)) {
            match self.body.exprs[e].kind {
                ExprKind::Call { args, .. } => {
                    for a in args.range() {
                        if self.body.args.raw[a].mode == Mode::Read {
                            self.lend(self.body.args.raw[a].value);
                        }
                    }
                }
                ExprKind::Interp { parts, .. } => {
                    for p in parts.range() {
                        if let InterpPart::Expr { value, .. } = self.body.interp.raw[p] {
                            self.lend(value);
                        }
                    }
                }
                ExprKind::Coerce(Coercion::VecToSlice | Coercion::ArrayToSlice | Coercion::StringToStr | Coercion::ToView | Coercion::Behind, x) | ExprKind::Len(x) | ExprKind::For { iter: x, mode: Mode::Read, .. } => self.lend(x),
                ExprKind::Field(x, _) | ExprKind::Index(x, _) if self.is_copy(self.body.exprs[e].ty) => self.lend(x),
                ExprKind::Binary(_, _, a, b) => {
                    self.lend(a);
                    self.lend(b);
                }
                _ => {}
            }
        }
        for v in std::mem::take(&mut self.views_in_arms) {
            let (t, span) = (self.body.exprs[v].ty, self.body.exprs[v].span);
            self.mismatch(span, t.erase_views(), t);
        }
        for e in (0..self.body.exprs.len()).map(|e| ExprId(e as u32)) {
            let x = self.body.exprs[e];
            if matches!(x.kind, ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Block { .. }) && matches!(x.ty.kind(), TyKind::View(_) | TyKind::Slice(_)) {
                self.copy_what_ends(e, &mut vec![]);
            }
        }
    }
    fn copy_what_ends(&mut self, e: ExprId, ending: &mut Vec<LocalId>) {
        let known = ending.len();
        match self.body.exprs[e].kind {
            ExprKind::If { then, els, .. } => {
                self.copy_what_ends(then, ending);
                if els.is_some() {
                    self.copy_what_ends(els, ending);
                }
            }
            ExprKind::Match { scrut, mode, arms } => {
                let ends = mode != Mode::Read || !self.outlives(scrut, &[]);
                for a in arms.range() {
                    let arm = self.body.arms.raw[a];
                    if ends {
                        self.bound_in(arm.pat, ending);
                    }
                    self.copy_what_ends(arm.body, ending);
                    ending.truncate(known);
                }
            }
            ExprKind::Block { stmts, tail } if tail.is_some() => {
                for s in &self.body.stmts[stmts] {
                    if let StmtKind::Let { pat, .. } = s.kind {
                        self.bound_in(pat, ending);
                    }
                }
                self.copy_what_ends(tail, ending);
            }
            ExprKind::Coerce(Coercion::ToView, x) => self.copy_what_ends(x, ending),
            ExprKind::Coerce(how @ (Coercion::Behind | Coercion::ArrayToSlice), x) if self.is_copy(self.body.exprs[x].ty) && self.ends_with(x, ending) => {
                let from = self.body.exprs[x];
                let copy = self.push(ExprKind::Block { stmts: dream_base::List::EMPTY, tail: x }, from.ty, from.span);
                self.body.exprs[e].kind = ExprKind::Coerce(how, copy);
            }
            _ => {}
        }
        ending.truncate(known);
    }
    fn ends_with(&self, e: ExprId, ending: &[LocalId]) -> bool {
        let x = self.body.exprs[e];
        match x.kind {
            ExprKind::Coerce(Coercion::VecToSlice | Coercion::ArrayToSlice, b) => self.ends_with(b, ending),
            _ if matches!(x.ty.kind(), TyKind::View(_) | TyKind::MutRef(_) | TyKind::Slice(_) | TyKind::Str) => false,
            ExprKind::Local(l) => ending.contains(&l),
            ExprKind::Field(b, _) | ExprKind::Index(b, _) => self.ends_with(b, ending),
            _ => false,
        }
    }
    fn lend(&mut self, mut e: ExprId) {
        while let ExprKind::Field(b, _) | ExprKind::Index(b, _) | ExprKind::Coerce(Coercion::VecToSlice | Coercion::ArrayToSlice, b) = self.body.exprs[e].kind {
            e = b;
        }
        let t = self.body.exprs[e].ty;
        let chooses = matches!(self.body.exprs[e].kind, ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Block { .. });
        let held = matches!(t.kind(), TyKind::Never | TyKind::Error | TyKind::View(_) | TyKind::MutRef(_) | TyKind::Fn(_) | TyKind::Closure(..)) || t.has(flags::OPAQUE);
        if chooses && !held && !self.is_copy(t) && self.gives_places(e, &mut vec![]) {
            self.as_choice(e, Ty::view(t));
        }
    }
    fn gives_places(&self, e: ExprId, ending: &mut Vec<LocalId>) -> bool {
        let known = ending.len();
        let gives = match self.body.exprs[e].kind {
            _ if matches!(self.body.exprs[e].ty.kind(), TyKind::Never | TyKind::View(_) | TyKind::Error) => true,
            ExprKind::Coerce(Coercion::NeverToAny, _) => true,
            ExprKind::If { cond, then, els } => {
                self.bound_by(cond, ending);
                els.is_some() && self.gives_places(then, ending) && self.gives_places(els, ending)
            }
            ExprKind::Match { scrut, mode, arms } => self.body.arms[arms].iter().all(|a| {
                let known = ending.len();
                if mode != Mode::Read || !self.outlives(scrut, ending) {
                    self.bound_in(a.pat, ending);
                }
                let gives = self.gives_places(a.body, ending);
                ending.truncate(known);
                gives
            }),
            ExprKind::Block { stmts, tail } => {
                for s in &self.body.stmts[stmts] {
                    if let StmtKind::Let { pat, .. } = s.kind {
                        self.bound_in(pat, ending);
                    }
                }
                tail.is_some() && self.gives_places(tail, ending)
            }
            _ => self.outlives(e, ending),
        };
        ending.truncate(known);
        gives
    }
    fn outlives(&self, e: ExprId, ending: &[LocalId]) -> bool {
        match self.body.exprs[e].kind {
            ExprKind::Local(l) => !ending.contains(&l),
            ExprKind::Const(..) | ExprKind::Comptime(_) => true,
            ExprKind::Field(b, _) | ExprKind::Index(b, _) | ExprKind::Coerce(Coercion::VecToSlice | Coercion::ArrayToSlice, b) => self.outlives(b, ending),
            _ => false,
        }
    }
    fn bound_by(&self, cond: ExprId, ending: &mut Vec<LocalId>) {
        match self.body.exprs[cond].kind {
            ExprKind::Is(value, _, pat) if !self.outlives(value, ending) => self.bound_in(pat, ending),
            ExprKind::Logic(_, a, b) => {
                self.bound_by(a, ending);
                self.bound_by(b, ending);
            }
            _ => {}
        }
    }
    fn as_choice(&mut self, e: ExprId, to: Ty) {
        let x = self.body.exprs[e];
        self.views_in_arms.retain(|v| *v != e);
        if x.ty == Ty::NEVER || x.ty == to {
            return;
        }
        self.body.exprs[e].ty = to;
        match x.kind {
            ExprKind::If { cond, then, els } => {
                let (then, els) = (self.lent_arm(then, to), self.lent_arm(els, to));
                self.body.exprs[e].kind = ExprKind::If { cond, then, els };
            }
            ExprKind::Match { arms, .. } => {
                for a in arms.range() {
                    self.body.arms.raw[a].body = self.lent_arm(self.body.arms.raw[a].body, to);
                }
            }
            ExprKind::Block { stmts, tail } => {
                let tail = self.lent_arm(tail, to);
                self.body.exprs[e].kind = ExprKind::Block { stmts, tail };
            }
            _ => {}
        }
    }
    fn lent_arm(&mut self, e: ExprId, to: Ty) -> ExprId {
        match self.body.exprs[e].kind {
            ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Block { .. } | ExprKind::Coerce(Coercion::NeverToAny, _) => {
                self.as_choice(e, to);
                e
            }
            _ if self.body.exprs[e].ty == Ty::NEVER => e,
            _ if self.body.exprs[e].ty == to => {
                self.views_in_arms.retain(|v| *v != e);
                e
            }
            _ => {
                let span = self.body.exprs[e].span;
                self.push(ExprKind::Coerce(Coercion::ToView, e), to, span)
            }
        }
    }
    fn bound_in(&self, pat: PatId, ending: &mut Vec<LocalId>) {
        let Some(p) = self.body.pats.get(pat) else { return };
        match p.kind {
            PatKind::Bind { local, sub } => {
                ending.push(local);
                self.bound_in(sub, ending);
            }
            PatKind::Variant { fields, .. } | PatKind::Struct { fields } => self.body.field_pats[fields].iter().for_each(|f| self.bound_in(f.1, ending)),
            PatKind::Tuple(all) | PatKind::Or(all) | PatKind::IterSeq { items: all, .. } => self.body.pat_lists[all].iter().for_each(|q| self.bound_in(*q, ending)),
            PatKind::ErrorCase { pat, .. } => self.bound_in(pat, ending),
            PatKind::Seq { before, rest, after, .. } => {
                self.body.pat_lists[before].iter().chain([&rest]).chain(&self.body.pat_lists[after]).for_each(|q| self.bound_in(*q, ending));
            }
            PatKind::Error | PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } => {}
        }
    }
}
