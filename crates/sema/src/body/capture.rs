use super::*;

const THROUGH: u32 = u32::MAX;

impl<'a> Fcx<'a> {
    fn part_of(&self, e: ExprId) -> Option<(ExprId, u32)> {
        match self.body.exprs[e].kind {
            ExprKind::Field(b, f) => Some((b, f)),
            ExprKind::Coerce(Coercion::Through, b) if self.names_a_cell(b) => Some((b, THROUGH)),
            _ => None,
        }
    }
    fn root(&self, mut e: ExprId) -> Option<ExprId> {
        loop {
            match self.body.exprs[e].kind {
                ExprKind::Local(_) => return Some(e),
                ExprKind::Coerce(Coercion::Through, b) if self.names_a_cell(b) => return Some(e),
                ExprKind::Field(b, _) | ExprKind::Index(b, _) | ExprKind::Slice { base: b, .. } => e = b,
                ExprKind::Coerce(Coercion::VecToSlice | Coercion::ArrayToSlice | Coercion::StringToStr | Coercion::ToView | Coercion::FromGhost | Coercion::Behind, b) => e = b,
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
                ExprKind::AssignOp { place, .. } | ExprKind::Is(place, Mode::Mut, _) | ExprKind::Coerce(Coercion::ToMut, place) => self.mark(place, Mode::Mut, &mut marks),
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
                ExprKind::Is(a, _, p) if b.steps(p) => self.mark(a, Mode::Mut, &mut marks),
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
                            StmtKind::Let { init, mode: Mode::Mut, .. } => self.mark(init, Mode::Mut, &mut marks),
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
        let read = self.capture_copied_fields(&marks, &ghosts);
        marks.resize(self.body.exprs.len(), Mode::Read);
        let read = self.capture_what_changes_later(&mut marks, read);
        let b = &self.body;
        let mut all = vec![];
        for c in b.closures.ids() {
            let (from, to) = self.closure_ranges[c.0 as usize];
            let owned = b.closures[c].moves;
            let mut found: Vec<Capture> = vec![];
            for i in (from..to).chain(read.iter().filter(|r| self.inside(r.1, c)).map(|r| r.0.0)) {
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
        let parts = self.names_of_parts(&marks);
        let belongs_to = |l: LocalId| {
            let mut found = vec![l];
            let mut k = 0;
            while let Some(&at) = found.get(k) {
                let more: Vec<LocalId> = parts.iter().filter(|p| p.0 == at && !found.contains(&p.1)).map(|p| p.1).collect();
                found.extend(more);
                k += 1;
            }
            found
        };
        for c in b.closures.ids().filter(|c| !b.closures[*c].moves) {
            let own = all[c.0 as usize].iter().filter(|q| q.mode == Mode::Mut).map(|q| q.local);
            let changed: Vec<LocalId> = self.changed_by_kept(&all, c).into_iter().chain(own).collect();
            let is_changed = |l: LocalId| changed.iter().any(|x| belongs_to(l).contains(x) || belongs_to(*x).contains(&l));
            all[c.0 as usize].iter_mut().filter(|q| q.mode == Mode::Read && !q.ghost && is_changed(q.local)).for_each(|q| q.mode = Mode::Mut);
        }
        for (c, l) in self.refilled_captures(&all, &marks) {
            all[c.0 as usize].iter_mut().filter(|q| q.local == l).for_each(|q| q.mode = Mode::Mut);
        }
        for (c, l) in self.copied_captures(&all).into_iter().chain(self.captures_kept_by_callee(&all)) {
            all[c.0 as usize].iter_mut().filter(|q| q.local == l).for_each(|q| q.mode = Mode::Move);
        }
        for (c, l) in self.captures_taken_within(&all) {
            all[c.0 as usize].iter_mut().filter(|q| q.local == l).for_each(|q| q.mode = Mode::Move);
        }
        let used_up = self.take_closures_used_up(&mut all, &marks);
        self.give_an_alloc_to_what_ends_inside(&used_up);
        let whole = self.closures_that_take_all(&all, &marks);
        for (c, f) in self.body.closures.iter_mut().zip(all) {
            c.captures = f;
        }
        whole.into_iter().for_each(|c| self.body.closures[c].moves = true);
        self.check_spec_code(&marks);
    }
    fn closures_that_take_all(&self, all: &[Vec<Capture>], marks: &[Mode]) -> Vec<ClosureId> {
        let b = &self.body;
        let mut handed: Vec<ClosureId> = vec![];
        for x in b.exprs.iter() {
            let ExprKind::Call { args, .. } = x.kind else { continue };
            for a in b.args[args].iter().filter(|a| a.value.is_some() && matches!(b.exprs[a.value].kind, ExprKind::Local(_))) {
                if let TyKind::Closure(d, i, _) = self.zonk(b.exprs[a.value].ty).kind()
                    && d == self.owner
                    && !b.closures[ClosureId(i)].moves
                    && !handed.contains(&ClosureId(i))
                {
                    handed.push(ClosureId(i));
                }
            }
        }
        handed.retain(|c| {
            let (from, to) = self.closure_ranges[c.0 as usize];
            let named = |l: LocalId| b.exprs.iter_enumerated().filter(move |(_, x)| matches!(x.kind, ExprKind::Local(k) if k == l)).map(|x| x.0);
            let is_of_a_part = |e: ExprId| b.exprs.iter().any(|x| matches!(x.kind, ExprKind::Field(y, _) | ExprKind::Index(y, _) if y == e));
            let is_taken = |l: LocalId| named(l).all(|e| (from..to).contains(&e.0)) && named(l).any(|e| marks[e.0 as usize] == Mode::Move && !is_of_a_part(e));
            let takes = all[c.0 as usize].iter().any(|q| q.mode == Mode::Move && !q.ghost);
            takes && all[c.0 as usize].iter().all(|q| q.ghost || q.mode == Mode::Read && self.is_copy(q.ty) && !b.locals[q.local].mutable || q.mode == Mode::Move && !self.is_copy(q.ty) && is_taken(q.local))
        });
        handed
    }
    fn take_closures_used_up(&self, all: &mut [Vec<Capture>], marks: &[Mode]) -> Vec<ClosureId> {
        let b = &self.body;
        let mut used_up: Vec<ClosureId> = vec![];
        for c in b.closures.ids() {
            let (from, to) = self.closure_ranges[c.0 as usize];
            let is_taken = |l: LocalId| (from..to).any(|i| marks[i as usize] == Mode::Move && matches!(b.exprs[ExprId(i)].kind, ExprKind::Local(x) if x == l));
            if all[c.0 as usize].iter().any(|q| q.mode == Mode::Move && !q.ghost && !self.is_copy(q.ty) && (!b.closures[c].moves || is_taken(q.local))) {
                used_up.push(c);
            }
        }
        let is_a_part = |e: ExprId| matches!(b.exprs[e].kind, ExprKind::Field(..));
        let mut run: Vec<(ExprId, LocalId, u32)> = vec![];
        for x in b.exprs.iter() {
            let ExprKind::Call { callee, args, .. } = x.kind else { continue };
            let called = if let Callee::Value(v) = callee { Some(v) } else { None };
            for e in called.into_iter().chain(b.args[args].iter().map(|a| a.value)).filter(|e| e.is_some() && is_a_part(*e)) {
                if let TyKind::Closure(d, i, _) = self.zonk(b.exprs[e].ty).kind()
                    && d == self.owner
                    && let Some(ExprKind::Local(l)) = self.root(e).map(|r| b.exprs[r].kind)
                {
                    run.push((e, l, i));
                }
            }
        }
        let mut k = 0;
        while let Some(&g) = used_up.get(k) {
            for c in b.closures.ids() {
                let (from, to) = self.closure_ranges[c.0 as usize];
                let runs_a_part = |l: LocalId| run.iter().any(|x| x.1 == l && x.2 == g.0 && (from..to).contains(&x.0.0));
                let of_it = |q: &&mut Capture| q.mode == Mode::Read && !q.ghost && (matches!(q.ty.kind(), TyKind::Closure(d, i, _) if d == self.owner && i == g.0) || runs_a_part(q.local));
                let mut taken = all[c.0 as usize].iter_mut().filter(of_it).peekable();
                if taken.peek().is_none() {
                    continue;
                }
                taken.for_each(|q| q.mode = Mode::Move);
                if !used_up.contains(&c) {
                    used_up.push(c);
                }
            }
            k += 1;
        }
        used_up
    }
    fn capture_what_changes_later(&mut self, marks: &mut Vec<Mode>, mut read: Vec<(ExprId, ClosureId)>) -> Vec<(ExprId, ClosureId)> {
        for c in self.body.closures.ids() {
            if !self.body.closures[c].moves {
                continue;
            }
            let (from, to) = self.closure_ranges[c.0 as usize];
            let b = &self.body;
            let mut taken: Vec<LocalId> = vec![];
            for i in from..to {
                if let ExprKind::Local(l) = b.exprs[ExprId(i)].kind
                    && !taken.contains(&l)
                    && !self.inside(self.owners[l.0 as usize], c)
                    && !matches!(b.locals[l].ty.kind(), TyKind::MutRef(_))
                {
                    taken.push(l);
                }
            }
            if taken.is_empty() {
                continue;
            }
            let at = b.exprs[b.closures[c].body].span.lo;
            let end = self.call_that_only_runs(c).map_or(b.exprs.len() as u32, |e| e.0);
            let mut changed: Vec<LocalId> = vec![];
            for (e, x) in b.exprs.iter_enumerated() {
                if let ExprKind::Local(l) = x.kind
                    && marks[e.0 as usize] == Mode::Mut
                    && (e.0 >= to && e.0 < end || e.0 < from && x.span.lo > at)
                {
                    changed.push(l);
                }
            }
            taken.retain(|l| changed.contains(l));
            for l in taken {
                let span = self.body.exprs[ExprId((from..to).find(|i| matches!(self.body.exprs[ExprId(*i)].kind, ExprKind::Local(x) if x == l)).unwrap())].span;
                let of = &self.body.locals[l];
                let (name, ty) = (of.name, of.ty);
                let own = Local { name, ty, mutable: false, kind: LocalKind::Var, span: of.span };
                self.owners.push(self.closure_parents[c.0 as usize]);
                let own = self.body.locals.push(own);
                for i in from..to {
                    if matches!(self.body.exprs[ExprId(i)].kind, ExprKind::Local(x) if x == l) {
                        self.body.exprs[ExprId(i)].kind = ExprKind::Local(own);
                    }
                }
                let init = self.body.exprs.push(Expr { kind: ExprKind::Local(l), ty, span });
                marks.push(if self.is_copy(ty) { Mode::Read } else { Mode::Move });
                read.push((init, self.closure_parents[c.0 as usize]));
                let pat = self.body.pats.push(Pat { kind: PatKind::Bind { local: own, sub: PatId::NONE }, ty, span });
                self.body.closures[c].copies.push((pat, init));
            }
        }
        read
    }
    fn call_that_only_runs(&self, c: ClosureId) -> Option<ExprId> {
        let b = &self.body;
        b.exprs.iter_enumerated().skip(self.closure_ranges[c.0 as usize].1 as usize).find_map(|(e, x)| {
            let ExprKind::Call { callee, args, .. } = x.kind else { return None };
            if !b.args[args].iter().any(|a| a.mode == Mode::Read && matches!(b.exprs[a.value].kind, ExprKind::Closure(k) if k == c)) {
                return None;
            }
            let def = match callee {
                Callee::Fn { def, .. } => def,
                Callee::Trait { method, .. } | Callee::Service { method, .. } => method,
                Callee::Value(_) => return None,
            };
            self.cx.p.fns.get(&def).filter(|s| !s.keeps && s.generator.is_none() && !s.ret.has(flags::OPAQUE)).map(|_| e)
        })
    }
    fn capture_copied_fields(&mut self, marks: &[Mode], ghosts: &[(u32, u32)]) -> Vec<(ExprId, ClosureId)> {
        let mut read = vec![];
        for c in self.body.closures.ids() {
            if !self.body.closures[c].moves {
                continue;
            }
            let (from, to) = self.closure_ranges[c.0 as usize];
            let mut whole = vec![];
            let mut parts: Vec<(ExprId, LocalId, Vec<u32>)> = vec![];
            let mut within = vec![false; (to - from) as usize];
            for i in (from..to).rev() {
                let e = ExprId(i);
                if within[(i - from) as usize] {
                    continue;
                }
                let mut path = vec![];
                let mut at = e;
                let mut is_read = true;
                while let Some((b, f)) = self.part_of(at) {
                    is_read &= marks[at.0 as usize] == Mode::Read;
                    path.push(f);
                    at = b;
                }
                let ExprKind::Local(l) = self.body.exprs[at].kind else { continue };
                let mut b = e;
                while let Some((inner, _)) = self.part_of(b) {
                    within[(inner.0 - from) as usize] = true;
                    b = inner;
                }
                if self.inside(self.owners[l.0 as usize], c) {
                    continue;
                }
                let ghost = ghosts.iter().any(|g| (g.0..g.1).contains(&at.0));
                if path.is_empty() || ghost || !is_read || marks[at.0 as usize] != Mode::Read || !self.is_copy(self.body.exprs[e].ty) {
                    whole.push(l);
                } else {
                    path.reverse();
                    parts.push((e, l, path));
                }
            }
            parts.retain(|p| !whole.contains(&p.1) && !self.is_copy(self.body.locals[p.1].ty));
            if parts.is_empty() {
                continue;
            }
            parts.reverse();
            let mut lets: Vec<(LocalId, Vec<u32>, LocalId)> = vec![];
            let mut copies = vec![];
            for (e, l, path) in parts {
                let known = lets.iter().find(|x| x.0 == l && x.1 == path).map(|x| x.2);
                let copy = known.unwrap_or_else(|| {
                    let x = self.body.exprs[e];
                    self.owners.push(self.closure_parents[c.0 as usize]);
                    let mut name = self.body.locals[l].name.to_string();
                    let mut of = self.body.locals[l].ty;
                    for f in &path {
                        if *f == THROUGH {
                            of = if let TyKind::MutRef(x) = of.kind() { x } else { of };
                            continue;
                        }
                        of = of.erase_views();
                        match (of.kind(), of.as_adt().and_then(|(d, _)| self.cx.p.adts.get(&d))) {
                            (_, Some(a)) => {
                                let field = &a.variants[0].fields[*f as usize];
                                name = format!("{name}.{}", field.name);
                                of = field.ty;
                            }
                            (TyKind::Tuple(ts), _) => {
                                name = format!("{name}.{f}");
                                of = ts[*f as usize];
                            }
                            _ => {}
                        }
                    }
                    let name = Symbol::intern(&name);
                    let copy = self.body.locals.push(Local { name, ty: x.ty, mutable: false, kind: LocalKind::Var, span: x.span });
                    let mut chain = vec![];
                    let mut at = e;
                    while let Some((b, f)) = self.part_of(at) {
                        chain.push((at, f));
                        at = b;
                    }
                    let mut init = self.body.exprs.push(self.body.exprs[at]);
                    read.push((init, self.closure_parents[c.0 as usize]));
                    for (of, f) in chain.into_iter().rev() {
                        let kind = if f == THROUGH { ExprKind::Coerce(Coercion::Through, init) } else { ExprKind::Field(init, f) };
                        init = self.body.exprs.push(Expr { kind, ..self.body.exprs[of] });
                    }
                    let pat = self.body.pats.push(Pat { kind: PatKind::Bind { local: copy, sub: PatId::NONE }, ty: x.ty, span: x.span });
                    copies.push((pat, init));
                    lets.push((l, path.clone(), copy));
                    copy
                });
                let mut at = Some(e);
                while let Some(e) = at {
                    at = self.part_of(e).map(|x| x.0);
                    self.body.exprs[e].kind = ExprKind::Local(copy);
                }
            }
            self.body.closures[c].copies = copies;
        }
        read
    }
    fn names_of_parts(&self, marks: &[Mode]) -> Vec<(LocalId, LocalId)> {
        let b = &self.body;
        let is_name = |l: LocalId| b.locals[l].kind == LocalKind::MutBorrow || b.locals[l].ty.any(&mut |t| matches!(t.kind(), TyKind::MutRef(_)));
        if b.closures.is_empty() || !b.locals.ids().any(is_name) {
            return vec![];
        }
        let mut out: Vec<(LocalId, LocalId)> = vec![];
        let mut binds = |of: ExprId, pat: PatId| {
            if of.is_none() || pat.is_none() {
                return;
            }
            let mut names = vec![];
            dream_thir::pat_nodes(b, pat, &mut |p| {
                if let PatKind::Bind { local, .. } = b.pats[p].kind
                    && is_name(local)
                {
                    names.push(local);
                }
            });
            if names.is_empty() {
                return;
            }
            let mut wholes = vec![];
            match self.root(of).map(|r| b.exprs[r].kind) {
                Some(ExprKind::Local(l)) => wholes.push(l),
                _ => lent_in(b, of, &|e, l| marks[e.0 as usize] == Mode::Mut || is_name(l), &mut wholes),
            }
            out.extend(names.iter().flat_map(|n| wholes.iter().map(|w| (*n, *w))).filter(|x| x.0 != x.1));
        };
        for x in b.exprs.iter() {
            match x.kind {
                ExprKind::Match { scrut, arms, .. } => b.arms[arms].iter().for_each(|a| binds(scrut, a.pat)),
                ExprKind::Is(of, _, pat) | ExprKind::For { iter: of, pat, .. } => binds(of, pat),
                _ => {}
            }
        }
        for s in b.stmts.raw.iter() {
            if let StmtKind::Let { pat, init, .. } = s.kind {
                binds(init, pat);
            }
        }
        out
    }
    fn changed_by_kept(&self, all: &[Vec<Capture>], c: ClosureId) -> Vec<LocalId> {
        let mut runs: Vec<ClosureId> = vec![];
        all[c.0 as usize].iter().for_each(|q| closures_in(self.owner, q.ty, &mut runs));
        let mut changed = vec![];
        let mut k = 0;
        while let Some(&r) = runs.get(k) {
            for q in &all[r.0 as usize] {
                if q.mode == Mode::Mut {
                    changed.push(q.local);
                }
                closures_in(self.owner, q.ty, &mut runs);
            }
            k += 1;
        }
        changed
    }
    fn refilled_captures(&self, all: &[Vec<Capture>], marks: &[Mode]) -> Vec<(ClosureId, LocalId)> {
        let b = &self.body;
        let mut out = vec![];
        for c in b.closures.ids().filter(|c| !b.closures[*c].moves) {
            let taken = || all[c.0 as usize].iter().filter(|q| q.mode == Mode::Move && !self.is_copy(q.ty));
            if taken().next().is_none() {
                continue;
            }
            let (from, to) = self.closure_ranges[c.0 as usize];
            let owners = b.closures.ids().filter(|k| *k != c && b.closures[*k].moves && self.inside(*k, c));
            let owned: Vec<(u32, u32)> = owners.map(|k| self.closure_ranges[k.0 as usize]).collect();
            let own = || (from..to).filter(|i| !owned.iter().any(|r| (r.0..r.1).contains(i)));
            let wholes: Vec<u32> = own().filter_map(|i| if let ExprKind::Field(x, _) = b.exprs[ExprId(i)].kind { Some(x.0) } else { None }).collect();
            for q in taken() {
                let of_it = |e: ExprId| matches!(b.exprs[e].kind, ExprKind::Local(l) if l == q.local);
                let is_filled = own().any(|i| matches!(b.exprs[ExprId(i)].kind, ExprKind::Assign { place, .. } if of_it(place)));
                let is_changed = own().any(|i| of_it(ExprId(i)) && marks[i as usize] == Mode::Mut);
                let goes_whole = own().any(|i| of_it(ExprId(i)) && marks[i as usize] == Mode::Move && !wholes.contains(&i));
                if is_filled || is_changed && !goes_whole {
                    out.push((c, q.local));
                }
            }
        }
        out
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
    fn captures_taken_within(&self, all: &[Vec<Capture>]) -> Vec<(ClosureId, LocalId)> {
        let b = &self.body;
        let mut out = vec![];
        for inner in b.closures.ids().filter(|k| b.closures[*k].moves) {
            for q in all[inner.0 as usize].iter().filter(|q| !q.ghost && !self.is_copy(q.ty) && matches!(b.locals[q.local].kind, LocalKind::Var | LocalKind::Param(Mode::Move))) {
                let mut c = self.closure_parents[inner.0 as usize];
                while c.is_some() && !self.inside(self.owners[q.local.0 as usize], c) {
                    if all[c.0 as usize].iter().any(|k| k.local == q.local && k.mode == Mode::Read && !k.ghost) {
                        out.push((c, q.local));
                    }
                    c = self.closure_parents[c.0 as usize];
                }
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
                let shown = b.closures[c].fails.iter().chain([&b.closures[c].ret]);
                let mut handed_out = vec![];
                shown.clone().for_each(|t| closures_in(self.owner, *t, &mut handed_out));
                let looks_at = |l: LocalId| handed_out.iter().any(|k| !b.closures[*k].moves && all[k.0 as usize].iter().any(|q| q.local == l && q.mode == Mode::Read));
                let is_kept_as_it_is = |t: Ty| matches!(t.kind(), TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char | TyKind::View(_) | TyKind::Slice(_) | TyKind::Str);
                let shows = |q: &Capture| looks_at(q.local) && !is_kept_as_it_is(q.ty) || shown.clone().any(|r| self.may_show_a_place_in(*r, q.ty));
                let read = all[c.0 as usize].iter().filter(|q| q.mode == Mode::Read && !q.ghost && !shows(q));
                out.extend(read.filter(|q| self.is_fixed(q.local, self.owners[q.local.0 as usize]) && self.is_copy(q.ty)).map(|q| (c, q.local)));
            }
        }
        out
    }
    fn may_show_a_place_in(&self, shown: Ty, owner: Ty) -> bool {
        let views = self.kinds_within(shown);
        let wanted: Vec<Ty> = views.iter().filter_map(|t| match t.kind() {
            TyKind::Slice(_) | TyKind::Str => Some(*t),
            TyKind::View(x) | TyKind::MutRef(x) => Some(x),
            _ => None,
        }).collect();
        !wanted.is_empty() && self.kinds_within(owner).iter().any(|t| wanted.iter().any(|w| match (w.kind(), t.kind()) {
            (TyKind::Slice(x), TyKind::Array(y, _)) => x == y,
            (TyKind::Str, TyKind::Array(y, _)) => y == Ty::U8,
            (TyKind::Slice(_) | TyKind::Str, _) => false,
            _ => w == t,
        }))
    }
    fn kinds_within(&self, t: Ty) -> Vec<Ty> {
        const MOST: usize = 256;
        let mut all = vec![t];
        let mut next = 0;
        while let Some(t) = all.get(next).copied().filter(|_| all.len() < MOST) {
            next += 1;
            let more: Vec<Ty> = match t.kind() {
                TyKind::Array(x, _) => vec![x],
                TyKind::Tuple(ts) => ts.to_vec(),
                TyKind::Adt(d, args) => self.cx.p.adts.get(&d).into_iter().flat_map(|a| a.variants.iter().flat_map(|v| &v.fields)).map(|f| f.ty.subst(args)).collect(),
                _ => vec![],
            };
            more.into_iter().for_each(|x| if !all.contains(&x) {
                all.push(x);
            });
        }
        all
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

fn lent_in(b: &Body, e: ExprId, is_lent: &dyn Fn(ExprId, LocalId) -> bool, out: &mut Vec<LocalId>) {
    if let ExprKind::Local(l) = b.exprs[e].kind
        && is_lent(e, l)
        && !out.contains(&l)
    {
        out.push(l);
    }
    dream_thir::order::children(b, e, &mut |x| lent_in(b, x, is_lent, out));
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
