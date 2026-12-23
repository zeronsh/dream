use super::*;

impl<'a> Fcx<'a> {
    fn root(&self, mut e: ExprId) -> Option<ExprId> {
        loop {
            match self.body.exprs[e].kind {
                ExprKind::Local(_) => return Some(e),
                ExprKind::Field(b, _) | ExprKind::Index(b, _) | ExprKind::Slice { base: b, .. } => e = b,
                ExprKind::Coerce(Coercion::VecToSlice | Coercion::ArrayToSlice | Coercion::StringToStr | Coercion::ToView | Coercion::FromGhost, b) => e = b,
                _ => return None,
            }
        }
    }
    fn mark(&self, e: ExprId, m: Mode, marks: &mut [Mode]) {
        if e.is_none() {
            return;
        }
        if m == Mode::Move && self.is_copy(self.body.exprs[e].ty) {
            return;
        }
        if let Some(r) = self.root(e) {
            let at = &mut marks[r.0 as usize];
            *at = (*at).max(m);
        }
    }

    pub fn captures(&mut self) {
        if self.body.closures.is_empty() && self.spec_code.is_empty() {
            return;
        }
        let b = &self.body;
        let mut marks = vec![Mode::Read; b.exprs.len()];
        let consume = |e: ExprId, marks: &mut Vec<Mode>| self.mark(e, Mode::Move, marks);
        for x in b.exprs.iter() {
            match x.kind {
                ExprKind::Assign { place, value } => {
                    self.mark(place, Mode::Mut, &mut marks);
                    consume(value, &mut marks);
                }
                ExprKind::AssignOp { place, .. } => self.mark(place, Mode::Mut, &mut marks),
                ExprKind::Call { args, .. } => b.args[args].iter().filter(|a| a.mode != Mode::Read).for_each(|a| self.mark(a.value, a.mode, &mut marks)),
                ExprKind::Adt { fields, base, .. } => {
                    b.field_inits[fields].iter().for_each(|a| self.mark(a.value, a.mode, &mut marks));
                    consume(base, &mut marks);
                }
                ExprKind::Tuple(l) | ExprKind::Array(l) | ExprKind::VecLit(l) => b.expr_lists[l].iter().for_each(|e| consume(*e, &mut marks)),
                ExprKind::Repeat(e, _) | ExprKind::VecRepeat(e, _) | ExprKind::Return(e) | ExprKind::Fail { value: e, .. } | ExprKind::Break { value: e, .. } | ExprKind::PropagateOption(e) => consume(e, &mut marks),
                ExprKind::PropagateResult { value, .. } | ExprKind::CatchResult { value, .. } => consume(value, &mut marks),
                ExprKind::ElseOption { value, block } | ExprKind::ElseResult { value, block } => {
                    consume(value, &mut marks);
                    consume(block, &mut marks);
                }
                ExprKind::ElseFail { block, .. } => consume(block, &mut marks),
                ExprKind::If { then, els, .. } => {
                    consume(then, &mut marks);
                    consume(els, &mut marks);
                }
                ExprKind::Match { scrut, mode, arms } => {
                    if mode != Mode::Read {
                        self.mark(scrut, mode, &mut marks);
                    }
                    b.arms[arms].iter().for_each(|a| consume(a.body, &mut marks));
                }
                ExprKind::Is(a, p) if b.steps(p) => self.mark(a, Mode::Mut, &mut marks),
                ExprKind::Catch { arms, .. } => b.arms[arms].iter().for_each(|a| consume(a.body, &mut marks)),
                ExprKind::For { iter, mode, source, .. } => {
                    let m = if matches!(source, IterSource::Generator | IterSource::Next { .. }) { Mode::Move } else { mode };
                    if m != Mode::Read {
                        self.mark(iter, m, &mut marks);
                    }
                }
                ExprKind::Block { stmts, tail } => {
                    consume(tail, &mut marks);
                    for s in &b.stmts[stmts] {
                        match s.kind {
                            StmtKind::Let { init, mode: Mode::Move, .. } => consume(init, &mut marks),
                            StmtKind::Provide { value, .. } => consume(value, &mut marks),
                            _ => {}
                        }
                    }
                }
                ExprKind::Closure(c) => consume(b.closures[c].body, &mut marks),
                _ => {}
            }
        }
        let ghosts: Vec<(u32, u32)> = self.spec_code.iter().filter(|s| s.ghost).map(|s| s.range()).collect();
        let mut all = vec![];
        for c in b.closures.ids() {
            let (from, to) = self.closure_ranges[c.0 as usize];
            let owned = b.closures[c].moves;
            let mut found: Vec<Capture> = vec![];
            for i in from..to {
                let ExprKind::Local(l) = b.exprs[ExprId(i)].kind else { continue };
                if self.inside(self.owners[l.0 as usize], c) {
                    continue;
                }
                let ghost = marks[i as usize] == Mode::Read && ghosts.iter().any(|g| (g.0..g.1).contains(&i));
                let mode = if owned && !ghost { Mode::Move } else { marks[i as usize] };
                match found.iter_mut().find(|f| f.local == l) {
                    Some(f) => {
                        f.mode = f.mode.max(mode);
                        f.ghost &= ghost;
                    }
                    None => found.push(Capture { local: l, mode, ty: b.locals[l].ty, ghost }),
                }
            }
            all.push(found);
        }
        for c in b.closures.ids().filter(|c| !b.closures[*c].moves) {
            let changed = self.changed_by_kept(&all, c);
            all[c.0 as usize].iter_mut().filter(|q| q.mode == Mode::Read && !q.ghost && changed.contains(&q.local)).for_each(|q| q.mode = Mode::Mut);
        }
        for (c, l) in self.copied_captures(&all).into_iter().chain(self.captures_kept_by_callee(&all)) {
            all[c.0 as usize].iter_mut().filter(|q| q.local == l).for_each(|q| q.mode = Mode::Move);
        }
        for (c, f) in self.body.closures.iter_mut().zip(all) {
            c.captures = f;
        }
        self.check_spec_code(&marks);
    }
    fn changed_by_kept(&self, all: &[Vec<Capture>], c: ClosureId) -> Vec<LocalId> {
        let kept = |q: &Capture| match q.ty.kind() {
            TyKind::Closure(d, i, _) if d == self.owner => Some(ClosureId(i)),
            _ => None,
        };
        let mut runs: Vec<ClosureId> = all[c.0 as usize].iter().filter_map(kept).collect();
        let mut changed = vec![];
        let mut k = 0;
        while let Some(&r) = runs.get(k) {
            for q in &all[r.0 as usize] {
                if q.mode == Mode::Mut {
                    changed.push(q.local);
                }
                if let Some(more) = kept(q).filter(|m| !runs.contains(m)) {
                    runs.push(more);
                }
            }
            k += 1;
        }
        changed
    }
    fn copied_captures(&self, all: &[Vec<Capture>]) -> Vec<(ClosureId, LocalId)> {
        let b = &self.body;
        let mut out = vec![];
        let results = b.closures.ids().map(|c| (c, b.closures[c].ret));
        let ends = b.exprs.iter().filter_map(|x| if let ExprKind::Return(v) = x.kind { Some(v) } else { None }).chain([b.value.0]);
        let results = results.chain(ends.filter(|e| e.is_some()).map(|e| match b.exprs[e].kind {
            ExprKind::Coerce(Coercion::Reveal, x) => (ClosureId::NONE, b.exprs[x].ty),
            _ => (ClosureId::NONE, b.exprs[e].ty),
        }));
        for (maker, ret) in results {
            let mut returned = vec![];
            closures_in(self.owner, ret, &mut returned);
            let mut k = 0;
            while let Some(&c) = returned.get(k) {
                closures_in(self.owner, b.closures[c].ret, &mut returned);
                for q in all[c.0 as usize].iter().filter(|q| !b.locals[q.local].mutable) {
                    closures_in(self.owner, q.ty, &mut returned);
                }
                k += 1;
            }
            for c in returned {
                let read = all[c.0 as usize].iter().filter(|q| q.mode == Mode::Read && self.owners[q.local.0 as usize] == maker);
                out.extend(read.filter(|q| self.is_fixed(q.local, maker) && self.is_copy(q.ty)).map(|q| (c, q.local)));
            }
        }
        out
    }
    fn captures_kept_by_callee(&self, all: &[Vec<Capture>]) -> Vec<(ClosureId, LocalId)> {
        let b = &self.body;
        let mut out = vec![];
        for x in b.exprs.iter() {
            let ExprKind::Call { callee: Callee::Fn { def: callee, .. } | Callee::Trait { method: callee, .. } | Callee::Service { method: callee, .. }, args, .. } = x.kind else { continue };
            if !self.cx.p.fns.get(&callee).is_some_and(|s| s.keeps) {
                continue;
            }
            for a in &b.args[args] {
                let ExprKind::Closure(c) = b.exprs[a.value].kind else { continue };
                let read = all[c.0 as usize].iter().filter(|q| q.mode == Mode::Read && !q.ghost);
                out.extend(read.filter(|q| self.is_fixed(q.local, self.owners[q.local.0 as usize]) && self.is_copy(q.ty)).map(|q| (c, q.local)));
            }
        }
        out
    }
    fn is_fixed(&self, l: LocalId, maker: ClosureId) -> bool {
        let l = &self.body.locals[l];
        !l.mutable && (matches!(l.kind, LocalKind::Var | LocalKind::Param(Mode::Move)) || maker.is_none() && l.kind == LocalKind::Param(Mode::Read))
    }
    pub fn inside(&self, mut owner: ClosureId, c: ClosureId) -> bool {
        while owner.is_some() {
            if owner == c {
                return true;
            }
            owner = self.closure_parents[owner.0 as usize];
        }
        false
    }
}

fn closures_in(owner: DefId, t: Ty, out: &mut Vec<ClosureId>) {
    if !t.has(flags::CLOSURE | flags::OPAQUE) {
        return;
    }
    t.any(&mut |x| {
        if let TyKind::Closure(d, i, _) = x.kind()
            && d == owner
            && !out.contains(&ClosureId(i))
        {
            out.push(ClosureId(i));
        }
        false
    });
}
