use super::path::Value;
use super::*;
use dream_ast::PatKind as P;
use dream_base::List;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum By {
    Value,
    Borrow,
    Mut,
    Each(u64),
}

impl<'a> Fcx<'a> {
    pub fn binds_to_change(&self, p: ast::PatId) -> bool {
        let any = |l: List<ast::PatId>| self.ast.pat_lists[l].iter().any(|p| self.binds_to_change(*p));
        match self.ast.pats[p].kind {
            ast::PatKind::Bind { mode, sub, .. } => mode == ast::Mode::Mut || sub.is_some() && self.binds_to_change(sub),
            ast::PatKind::Tuple(l) | ast::PatKind::Or(l) | ast::PatKind::TupleVariant { pats: l, .. } => any(l),
            ast::PatKind::Seq { before, rest, after } => any(before) || any(after) || rest.is_some_and(|r| r.is_some() && self.binds_to_change(r)),
            ast::PatKind::Record { fields, .. } => self.ast.field_pats[fields].iter().any(|f| self.binds_to_change(f.pat)),
            _ => false,
        }
    }
    pub fn scrutinee(&self, v: ExprId, mode: Mode) -> By {
        match mode {
            Mode::Move => By::Value,
            Mode::Mut => By::Mut,
            Mode::Read if self.is_place(v) => By::Borrow,
            Mode::Read => match self.body.exprs[v].kind {
                ExprKind::Tuple(l) if l.len() <= 64 => By::Each(self.body.expr_lists[l].iter().enumerate().filter(|(_, e)| self.is_place(**e)).fold(0, |m, (i, _)| m | 1 << i)),
                _ => By::Value,
            },
        }
    }
    pub(super) fn mkp(&mut self, kind: PatKind, ty: Ty, span: Span) -> PatId {
        self.body.pats.push(Pat { kind, ty, span })
    }

    pub fn pattern(&mut self, p: ast::PatId, ty: Ty, by: By) -> PatId {
        let (known, is_part) = (self.diags.len(), self.bound_from.is_some());
        self.bound_from.get_or_insert(self.undo.len());
        let id = self.pattern_part(p, ty, by);
        if !is_part {
            self.bound_from = None;
        }
        if self.diags.len() > known {
            self.told_what_a_pattern_means(known, self.ast.pats[p].span, ty);
        }
        id
    }
    pub fn once(&mut self, name: ast::Ident, from: usize) {
        if name.sym != sym::UNDERSCORE && self.undo[from..].iter().any(|u| u.0 == name.sym) {
            let d = Diag::error("E0100", name.span, format!("`{}` is bound twice in the same pattern or parameter list", name.sym));
            let first = self.find_local(name.sym).map(|l| self.body.locals[l].span);
            self.diags.push(match first {
                Some(s) => d.label(s, "first bound here"),
                None => d,
            });
        }
    }
    fn pattern_part(&mut self, p: ast::PatId, ty: Ty, by: By) -> PatId {
        let ast::Pat { kind, span } = self.ast.pats[p];
        let looks_inside = !matches!(kind, P::Wild | P::Bind { sub: ast::PatId::NONE, .. });
        let t = if looks_inside { self.s.infer.raises_no_more(ty) } else { self.s.infer.shallow(ty) };
        let inner = self.see_through(t);
        let viewed = matches!(t.kind(), TyKind::View(_));
        let within = match by {
            _ if viewed => By::Value,
            By::Value if matches!(t.kind(), TyKind::MutRef(_)) => By::Borrow,
            by => by,
        };
        let head = match kind {
            P::Bind { name, .. } => Some(name),
            P::Path(path) | P::TupleVariant { path, .. } | P::Record { path, .. } => self.ast.segs[path.segs].last().map(|s| s.name),
            _ => None,
        };
        if head.is_some_and(|name| self.cx.asks(name)) {
            self.offer_patterns(t);
        }
        if let TyKind::ErrorSet(set) = t.kind() {
            return self.error_pattern(p, t, set, by);
        }
        match kind {
            P::Error | P::MacroCall { .. } => self.mkp(PatKind::Error, t, span),
            P::Wild => self.mkp(PatKind::Wild, t, span),
            P::Bind { name, mode, sub } => {
                let local = self.pattern_local(name, mode, t, by);
                let sub = if sub.is_some() { self.pattern(sub, t, by) } else { PatId::NONE };
                self.mkp(PatKind::Bind { local, sub }, t, span)
            }
            P::Lit(e) => {
                let v = self.literal(e, inner);
                self.mkp(PatKind::Lit(v), t, span)
            }
            P::Range { lo, hi, .. } if lo.is_none() && hi.is_none() => {
                self.diags.push(Diag::error("E0200", span, "`..` stands for the remaining values inside `(..)` or `[..]`; it is not a pattern of its own").note("write `_` to match anything"));
                self.mkp(PatKind::Error, t, span)
            }
            P::Range { lo, hi, inclusive } => {
                let lo = if lo.is_some() { self.literal(lo, t) } else { ExprId::NONE };
                let hi = if hi.is_some() { self.literal(hi, t) } else { ExprId::NONE };
                let t = self.s.infer.shallow(t);
                if !(t.is_numeric() || t == Ty::CHAR || t == Ty::ERROR || self.s.infer.kind(t).is_some()) {
                    self.diags.push(Diag::error("E0200", span, format!("a range pattern needs a number or a `char`, found `{}`", self.show(t))));
                }
                self.mkp(PatKind::Range { lo, hi, inclusive }, t, span)
            }
            P::Tuple(ps) => {
                let ps = &self.ast.pat_lists[ps];
                let ps = match inner.kind() {
                    TyKind::Tuple(ts) => self.spread(ps, ts.len()),
                    _ => ps.to_vec(),
                };
                let ts: Vec<Ty> = match inner.kind() {
                    TyKind::Tuple(ts) if ts.len() == ps.len() => ts.iter().map(|t| self.part(*t, viewed)).collect(),
                    TyKind::Infer(_) if self.s.infer.kind(inner) == Some(Kind::Any) => {
                        let ts: Vec<Ty> = ps.iter().map(|_| self.s.infer.fresh(Kind::Any, span)).collect();
                        self.s.infer.unify(t, Ty::tuple(&ts));
                        ts
                    }
                    TyKind::Error => vec![Ty::ERROR; ps.len()],
                    _ => {
                        let shown = self.show(t);
                        let shown = if matches!(inner.kind(), TyKind::Infer(_)) { shown } else { format!("a `{shown}`") };
                        self.diags.push(Diag::error("E0200", span, format!("this pattern has {} elements, but the value is {shown}", ps.len())));
                        for p in ps {
                            self.pattern(p, Ty::ERROR, by);
                        }
                        return self.mkp(PatKind::Error, t, span);
                    }
                };
                let each = |i: usize| match within {
                    By::Each(places) if places >> i & 1 != 0 => By::Borrow,
                    By::Each(_) => By::Value,
                    by => by,
                };
                let ids: Vec<PatId> = ps.iter().zip(&ts).enumerate().map(|(i, (p, t))| self.pattern_or_rest(*p, *t, each(i), span)).collect();
                let l = self.body.pat_lists.extend(ids);
                self.mkp(PatKind::Tuple(l), t, span)
            }
            P::Seq { before, rest, after } => self.sequence(before, rest, after, t, within, span),
            P::Path(path) => self.path_pattern(path, t, span),
            P::TupleVariant { path, pats } => {
                let ps = &self.ast.pat_lists[pats];
                let Some((shape, i)) = self.pattern_target(path, inner) else {
                    ps.iter().for_each(|p| {
                    self.pattern(*p, Ty::ERROR, by);
                });
                    return self.mkp(PatKind::Error, t, span);
                };
                self.tuple_fields(path, shape, i, ps, (within, viewed), span)
            }
            P::Record { path, fields, rest } => {
                let fs = &self.ast.field_pats[fields];
                let Some((shape, i)) = self.pattern_target(path, inner) else {
                    fs.iter().for_each(|f| {
                        self.pattern(f.pat, Ty::ERROR, by);
                    });
                    return self.mkp(PatKind::Error, t, span);
                };
                self.record_fields(shape, i, fs, rest, (within, viewed), span)
            }
            P::Or(ps) => self.or_pattern(ps, t, by, span),
        }
    }

    fn spread(&self, ps: &[ast::PatId], n: usize) -> Vec<ast::PatId> {
        let rest = |p: &ast::PatId| matches!(self.ast.pats[*p].kind, P::Range { lo, hi, inclusive: false } if lo.is_none() && hi.is_none());
        let mut out = ps.to_vec();
        if ps.iter().filter(|p| rest(p)).count() == 1
            && ps.len() <= n + 1
            && let Some(at) = ps.iter().position(rest)
        {
            out.splice(at..at + 1, std::iter::repeat_n(ast::PatId::NONE, n + 1 - ps.len()));
        }
        out
    }
    fn pattern_or_rest(&mut self, p: ast::PatId, t: Ty, by: By, span: Span) -> PatId {
        if p.is_some() { self.pattern(p, t, by) } else { self.mkp(PatKind::Wild, t, span) }
    }
    fn or_pattern(&mut self, ps: List<ast::PatId>, t: Ty, by: By, span: Span) -> PatId {
        let outer = self.alternatives.clone();
        let was = self.in_alternative;
        let started = self.bound_from;
        let mut ids = vec![];
        let mark = self.undo.len();
        let mut names: Vec<(Symbol, LocalId)> = vec![];
        for (i, p) in self.ast.pat_lists[ps].iter().enumerate() {
            if i == 0 {
                ids.push(self.pattern(*p, t, by));
                names = self.undo[mark..].iter().filter_map(|(n, _)| self.find_local(*n).map(|l| (*n, l))).collect();
                if !was {
                    self.alternatives = names.clone();
                    self.in_alternative = true;
                }
                continue;
            }
            let from = self.undo.len();
            self.bound_from = Some(from);
            ids.push(self.pattern(*p, t, by));
            let pspan = self.ast.pats[*p].span;
            for (n, _) in &names {
                if !self.undo[from..].iter().any(|u| u.0 == *n) {
                    self.diags.push(Diag::error("E0246", pspan, format!("`{n}` is bound in the first alternative, but not in this one")));
                }
            }
        }
        self.bound_from = started;
        self.alternatives = outer;
        self.in_alternative = was;
        let l = self.body.pat_lists.extend(ids);
        self.mkp(PatKind::Or(l), t, span)
    }

    fn pattern_local(&mut self, name: ast::Ident, mode: ast::Mode, t: Ty, by: By) -> LocalId {
        self.once(name, self.bound_from.unwrap_or(self.undo.len()));
        let given = if let TyKind::MutRef(x) = t.kind()
            && !(by == By::Mut || by == By::Borrow && mode == ast::Mode::Mut)
        {
            Some(self.s.infer.shallow(x)).filter(|x| mode == ast::Mode::Mut || !matches!(x.kind(), TyKind::Slice(_)))
        } else {
            None
        };
        if self.in_alternative {
            match self.alternatives.iter().find(|a| a.0 == name.sym).copied() {
                Some((_, l)) => {
                    let old = self.body.locals[l].ty;
                    if !self.s.infer.unify(old, given.unwrap_or(t)) {
                        self.mismatch_of_a_part(name.span, old, t);
                    }
                    self.bind(name.sym, l);
                    return l;
                }
                None => self.diags.push(Diag::error("E0246", name.span, format!("`{}` is not bound in every alternative", name.sym))),
            }
        }
        let kind = match (by, mode) {
            (By::Mut, _) => LocalKind::MutBorrow,
            (By::Value, ast::Mode::Mut) if given.is_some() => LocalKind::MutBorrow,
            (By::Value, _) if given.is_some() => LocalKind::Borrow,
            (By::Value | By::Each(0), _) | (By::Borrow | By::Each(_), ast::Mode::Move) => LocalKind::Var,
            (By::Borrow, ast::Mode::Mut) => LocalKind::MutBorrow,
            (By::Each(_), ast::Mode::Mut) => {
                self.diags.push(Diag::error("E0205", name.span, "this value is only borrowed, it cannot be changed here").note("match one place at a time to change it: `if place is Some(mut x) { .. }`, `match mut place { .. }`"));
                LocalKind::MutBorrow
            }
            (By::Borrow | By::Each(_), ast::Mode::Read) => LocalKind::Borrow,
        };
        let l = self.local(name.sym, given.unwrap_or(t), mode == ast::Mode::Mut, kind, name.span);
        self.bind(name.sym, l);
        l
    }
    pub fn named(&mut self, name: Symbol, t: Ty, by: By, span: Span) -> (LocalId, PatId) {
        let kind = if matches!(by, By::Borrow) { LocalKind::Borrow } else { LocalKind::Var };
        let local = self.local(name, t, false, kind, span);
        (local, self.mkp(PatKind::Bind { local, sub: PatId::NONE }, t, span))
    }
    fn literal(&mut self, e: ast::ExprId, t: Ty) -> ExprId {
        let want = match t.kind() {
            _ if self.is_lang(t, self.cx.lang.string) => Ty::STR,
            TyKind::Array(x, n) if let ast::Expr { kind: ast::ExprKind::ByteStr(s), span } = self.ast.exprs[e] => {
                let given = s.as_str().chars().count() as i128;
                if let Some(n) = n.as_const().filter(|n| *n != given) {
                    self.diags.push(Diag::error("E0200", span, format!("this pattern has {given} elements, but the array has {n}")));
                }
                Ty::slice(x)
            }
            TyKind::Adt(d, args) if d == self.cx.lang.vec && matches!(self.ast.exprs[e].kind, ast::ExprKind::ByteStr(_)) => Ty::slice(args[0]),
            _ => t,
        };
        self.expr_to(e, want)
    }

    fn sequence(&mut self, before: List<ast::PatId>, rest: Option<ast::PatId>, after: List<ast::PatId>, t: Ty, by: By, span: Span) -> PatId {
        let (bs, afs) = (&self.ast.pat_lists[before], &self.ast.pat_lists[after]);
        let inner = self.see_through(t);
        let viewed = matches!(t.kind(), TyKind::View(_));
        let by = if by == By::Value && matches!(inner.kind(), TyKind::Slice(_)) { By::Borrow } else { by };
        let direct = match inner.kind() {
            TyKind::Slice(x) => Some((x, Ty::slice(x))),
            TyKind::Array(x, n) => {
                let least = (bs.len() + afs.len()) as i128;
                if let Some(n) = n.as_const() {
                    if n < least || rest.is_none() && n != least {
                        self.diags.push(Diag::error("E0200", span, format!("this pattern has {least} elements, but the array has {n}")));
                    }
                    Some((x, Ty::array(x, (n - least).max(0) as u64)))
                } else {
                    Some((x, Ty::slice(x)))
                }
            }
            TyKind::Adt(d, args) if d == self.cx.lang.vec => Some((args[0], Ty::slice(args[0]))),
            TyKind::Str => {
                self.diags.push(Diag::error("E0200", span, "a `str` cannot be matched by a sequence pattern").note("match on `.bytes()` instead"));
                Some((Ty::ERROR, Ty::ERROR))
            }
            TyKind::Error => Some((Ty::ERROR, Ty::ERROR)),
            _ => None,
        };
        let direct = direct.map(|(el, rest)| (self.part(el, viewed), if viewed && !matches!(rest.kind(), TyKind::Slice(_)) { Ty::slice(el) } else { rest }));
        let Some((el, rest_ty)) = direct else {
            self.cause = span;
            let Some(item) = self.iterated(t) else {
                self.diags.push(Diag::error("E0200", span, format!("a sequence pattern cannot match {}", self.quoted(t))));
                bs.iter().chain(afs).for_each(|p| {
                    self.pattern(*p, Ty::ERROR, by);
                });
                return self.mkp(PatKind::Error, t, span);
            };
            if rest.is_some() {
                self.diags.push(Diag::error("E0247", span, "`..` cannot be used when matching an iterator").note("collect it into a `Vec` first"));
            }
            let ids: Vec<PatId> = bs.iter().chain(afs).map(|p| self.pattern(*p, item, By::Value)).collect();
            let items = self.body.pat_lists.extend(ids);
            let tr = self.cx.lang.iter;
            let m = self.cx.p.traits[&tr].methods.iter().find(|m| m.0 == sym::NEXT).map_or(DefId::NONE, |m| m.1);
            let target = self.trait_target(tr, m, t, Some(vec![item]), span);
            let args = intern_tys(&target.inst);
            let next = if target.trait_ { Callee::Trait { method: m, self_ty: t, args } } else { Callee::Fn { def: target.def, args } };
            return self.mkp(PatKind::IterSeq { items, next }, t, span);
        };
        let ids: Vec<PatId> = bs.iter().map(|p| self.pattern(*p, el, by)).collect();
        let before = self.body.pat_lists.extend(ids);
        let r = match rest {
            Some(p) if p.is_some() => {
                let by = if by == By::Mut { By::Mut } else { by };
                self.pattern(p, rest_ty, by)
            }
            _ => PatId::NONE,
        };
        let ids: Vec<PatId> = afs.iter().map(|p| self.pattern(*p, el, by)).collect();
        let after = self.body.pat_lists.extend(ids);
        self.mkp(PatKind::Seq { before, rest: r, has_rest: rest.is_some(), after }, t, span)
    }

    fn pattern_target(&mut self, path: ast::Path, t: Ty) -> Option<(Ty, u32)> {
        let found = self.find_pattern_target(path, t)?;
        self.note_variant(path, found);
        Some(found)
    }
    pub fn note_variant(&self, path: ast::Path, (t, i): (Ty, u32)) {
        if self.cx.uses.is_some()
            && let Some((d, _)) = self.s.infer.shallow(t).as_adt()
            && let Some(a) = self.cx.p.adts.get(&d)
        {
            let last = self.ast.segs[path.segs].last().unwrap().name;
            self.cx.note(last, if a.is_enum { crate::uses::Meaning::Variant(d, i) } else { crate::uses::Meaning::Def(d) });
        }
    }
    fn find_pattern_target(&mut self, path: ast::Path, t: Ty) -> Option<(Ty, u32)> {
        let segs = &self.ast.segs[path.segs];
        let last = segs[segs.len() - 1].name;
        if t == Ty::ERROR {
            return None;
        }
        if let Some(v) = self.variant_named(t, last.sym) {
            if segs.len() > 1 {
                let head = ast::Path { segs: path.segs.sub(0, segs.len() - 1), span: path.span };
                let q = self.path_type(head);
                if q != Ty::ERROR && !self.s.infer.unify(q, t) {
                    self.mismatch_of_a_part(path.span, t, q);
                }
            }
            return Some((t, v));
        }
        if let TyKind::Infer(_) = t.kind() {
            let env = self.env();
            let n = self.cx.lookup(self.scope, last.sym, VARIANT);
            let known = if segs.len() > 1 {
                let head = ast::Path { segs: path.segs.sub(0, segs.len() - 1), span: path.span };
                Some(self.path_type(head))
            } else if n.variant.0.is_some() {
                Some(self.adt_instance(n.variant.0, NO))
            } else if let Some(Value::Variant(d, _)) = self.lang_variant(last.sym) {
                Some(self.adt_instance(d, NO))
            } else if self.cx.lookup(env.scope, last.sym, TY).ty.is_some() {
                Some(self.path_type(path))
            } else {
                None
            };
            let Some(k) = known else {
                self.diags.push(Diag::error("E0201", path.span, "the type of the matched value must be known here"));
                return None;
            };
            if !self.s.infer.unify(t, k) {
                self.mismatch_of_a_part(path.span, t, k);
                return None;
            }
            return self.pattern_target(path, k);
        }
        if let Some((d, _)) = t.as_adt()
            && let Some(a) = self.cx.p.adts.get(&d)
        {
            if !a.is_enum && a.variants[0].name == last.sym {
                return Some((t, 0));
            }
            if a.is_enum {
                let mut c = Closest::new(last.sym.as_str());
                a.variants.iter().for_each(|v| c.offer(v.name));
                let missing = Diag::error("E0112", last.span, format!("`{}` has no variant `{}`", self.show(t), last.sym));
                let holder = [(self.cx.lang.option, "Some"), (self.cx.lang.result, "Ok")].into_iter().find(|h| h.0 == d).map(|h| h.1);
                let within = holder.filter(|_| {
                    let inner = t.as_adt().and_then(|(_, args)| self.s.infer.shallow(args[0]).as_adt());
                    inner.and_then(|(e, _)| self.cx.p.adts.get(&e)).is_some_and(|e| e.is_enum && e.variants.iter().any(|v| v.name == last.sym))
                });
                self.diags.push(match within {
                    Some(holder) => missing.note(format!("the value is inside: write `{holder}(..)` around this pattern")),
                    None => did_you_mean(missing, c.get()),
                });
                return None;
            }
        }
        self.diags.push(Diag::error("E0200", path.span, format!("this pattern cannot match a value of type `{}`", self.show(t))));
        None
    }
    fn wrap_fields(&mut self, t: Ty, i: u32, fields: Vec<(u32, PatId)>, viewed: bool, span: Span) -> PatId {
        let is_enum = t.as_adt().is_some_and(|(d, _)| self.cx.p.adts[&d].is_enum);
        if let Some((d, _)) = t.as_adt()
            && !self.cx.unsealed_for(d, self.owner)
        {
            self.diags.push(Diag::error("E0103", span, format!("{} can take a `{}` apart", self.cx.who_may(d), self.cx.name(d))).note("use one of its methods"));
        }
        let fields = self.body.field_pats.extend(fields);
        self.mkp(if is_enum { PatKind::Variant { variant: i, fields } } else { PatKind::Struct { fields } }, self.part(t, viewed), span)
    }
    fn tuple_fields(&mut self, path: ast::Path, t: Ty, i: u32, ps: &[ast::PatId], (by, viewed): (By, bool), span: Span) -> PatId {
        let TyKind::Adt(d, args) = t.kind() else { unreachable!() };
        let v = &self.cx.p.adts[&d].variants[i as usize];
        let ps = &self.spread(ps, v.fields.len())[..];
        if !v.tuple || v.fields.len() != ps.len() {
            let msg = if v.fields.is_empty() {
                format!("`{}` carries no data", v.name)
            } else if !v.tuple {
                format!("`{0}` has named fields: write `{0} {{ .. }}`", v.name)
            } else {
                format!("`{}` has {} value{}, this pattern has {}", v.name, v.fields.len(), if v.fields.len() == 1 { "" } else { "s" }, ps.len())
            };
            self.diags.push(Diag::error("E0200", path.span, msg));
            ps.iter().for_each(|p| {
                    self.pattern(*p, Ty::ERROR, by);
                });
            return self.mkp(PatKind::Error, t, span);
        }
        let mut fields = vec![];
        for (k, (p, f)) in ps.iter().zip(&v.fields).enumerate() {
            let ft = self.settled_later(f.ty.subst(args), span);
            let ft = self.part(ft, viewed);
            fields.push((k as u32, self.pattern_or_rest(*p, ft, by, span)));
        }
        self.wrap_fields(t, i, fields, viewed, span)
    }
    fn record_fields(&mut self, t: Ty, i: u32, fs: &[ast::FieldPat], rest: bool, (by, viewed): (By, bool), span: Span) -> PatId {
        let TyKind::Adt(d, args) = t.kind() else { unreachable!() };
        let v = &self.cx.p.adts[&d].variants[i as usize];
        let mut fields: Vec<(u32, PatId)> = vec![];
        for f in fs {
            if self.cx.asks(f.name) {
                self.offer_fields(t, i, fs.iter().filter(|x| x.name.span != f.name.span).map(|x| x.name.sym));
            }
            match v.fields.iter().position(|x| x.name == f.name.sym) {
                Some(k) => {
                    if fields.iter().any(|x| x.0 == k as u32) {
                        self.diags.push(Diag::error("E0202", f.name.span, format!("field `{}` is matched twice", f.name.sym)));
                    }
                    self.check_field_access(d, f.name);
                    self.cx.note(f.name, crate::uses::Meaning::Field(d, i, k as u32));
                    let ft = self.settled_later(v.fields[k].ty.subst(args), span);
                    let ft = self.part(ft, viewed);
                    fields.push((k as u32, self.pattern(f.pat, ft, by)));
                }
                None => {
                    let mut c = Closest::new(f.name.sym.as_str());
                    v.fields.iter().for_each(|x| c.offer(x.name));
                    let e = Diag::error("E0112", f.name.span, format!("`{}` has no field `{}`", v.name, f.name.sym));
                self.diags.push(did_you_mean(self.name_the_enum(e, d), c.get()));
                    self.pattern(f.pat, Ty::ERROR, by);
                }
            }
        }
        let ghosts = v.fields.iter().enumerate().filter(|(k, f)| self.ghost_of(f.ty).is_some() && !fields.iter().any(|x| x.0 == *k as u32)).count();
        if !rest && fields.len() + ghosts < v.fields.len() && fields.len() == fs.len() {
            let missing: Vec<String> = v.fields.iter().enumerate().filter(|(k, f)| self.ghost_of(f.ty).is_none() && !fields.iter().any(|x| x.0 == *k as u32)).map(|(_, f)| format!("`{}`", f.name)).collect();
            self.diags.push(Diag::error("E0202", span, format!("this pattern does not mention {}", missing.join(", "))).note("add `..` to ignore the other fields"));
        }
        self.wrap_fields(t, i, fields, viewed, span)
    }
    fn path_pattern(&mut self, path: ast::Path, whole: Ty, span: Span) -> PatId {
        let t = self.see_through(whole);
        let viewed = matches!(whole.kind(), TyKind::View(_));
        let segs = &self.ast.segs[path.segs];
        let last = segs[segs.len() - 1].name;
        let is_variant = self.variant_named(t, last.sym).is_some();
        if !is_variant && segs.len() == 1 {
            let n = self.cx.lookup(self.scope, last.sym, VAL);
            let param = self.cx.param_index(self.env(), last.sym).filter(|i| matches!(self.generics.params[*i as usize].kind, GenericKind::Const(_)));
            if n.val.is_some() && self.cx.p.defs[n.val].kind == DefKind::Const || param.is_some() {
                let v = self.path(path, NO);
                let v = self.coerce(v, t);
                return self.constant_pattern(v, t, span);
            }
        }
        if !is_variant && segs.len() > 1 && (self.is_number_of_c(t) || !matches!(t.kind(), TyKind::Infer(_) | TyKind::Adt(..))) {
            let v = self.path(path, t);
            let v = self.coerce(v, t);
            return self.constant_pattern(v, t, span);
        }
        let Some((t, i)) = self.pattern_target(path, t) else {
            return self.mkp(PatKind::Error, t, span);
        };
        let TyKind::Adt(d, _) = t.kind() else { unreachable!() };
        let v = &self.cx.p.adts[&d].variants[i as usize];
        if !v.fields.is_empty() {
            let shape = if v.tuple { "(..)" } else { " { .. }" };
            self.diags.push(Diag::error("E0200", span, format!("`{0}` carries data: write `{0}{shape}`", v.name)));
        }
        self.wrap_fields(t, i, vec![], viewed, span)
    }

    fn is_number_of_c(&self, t: Ty) -> bool {
        t.as_adt().is_some_and(|(d, _)| self.cx.p.adts.get(&d).is_some_and(|a| a.c == Some(CKind::Number)))
    }
    fn constant_pattern(&mut self, v: ExprId, t: Ty, span: Span) -> PatId {
        if !self.is_number_of_c(t) || self.body.exprs[v].ty == Ty::ERROR {
            return self.mkp(PatKind::Lit(v), t, span);
        }
        let Some((d, _)) = t.as_adt() else { unreachable!() };
        let number = self.cx.p.adts[&d].variants[0].fields[0].ty;
        let code = self.push(ExprKind::Field(v, 0), number, span);
        let code = self.mkp(PatKind::Lit(code), number, span);
        self.wrap_fields(t, 0, vec![(0, code)], false, span)
    }

    fn error_pattern(&mut self, p: ast::PatId, t: Ty, set: Tys, by: By) -> PatId {
        let ast::Pat { kind, span } = self.ast.pats[p];
        let case = |s: &mut Self, ty: Ty, pat: PatId| s.mkp(PatKind::ErrorCase { ty, pat }, t, span);
        let path = match kind {
            P::Error => return self.mkp(PatKind::Error, t, span),
            P::Wild => return self.mkp(PatKind::Wild, t, span),
            P::Bind { name, mode, sub } => {
                if let [one] = set {
                    let inner = self.pattern(p, *one, by);
                    return case(self, *one, inner);
                }
                let sub = if sub.is_some() { self.pattern(sub, t, by) } else { PatId::NONE };
                if sub.is_some() && let PatKind::ErrorCase { ty: one, pat } = self.body.pats[sub].kind {
                    let local = self.pattern_local(name, mode, one, by);
                    let inner = self.mkp(PatKind::Bind { local, sub: pat }, one, span);
                    return case(self, one, inner);
                }
                let local = self.pattern_local(name, mode, t, by);
                return self.mkp(PatKind::Bind { local, sub }, t, span);
            }
            P::Or(ps) => return self.or_pattern(ps, t, by, span),
            P::Path(path) | P::TupleVariant { path, .. } | P::Record { path, .. } => path,
            _ => {
                if let [one] = set {
                    let inner = self.pattern(p, *one, by);
                    return case(self, *one, inner);
                }
                self.diags.push(Diag::error("E0200", span, format!("this pattern cannot match the errors `{}`", self.show(t))));
                return self.mkp(PatKind::Error, t, span);
            }
        };
        let segs = &self.ast.segs[path.segs];
        let last = segs[segs.len() - 1].name;
        if segs.len() > 1 || self.variant_among(set, last.sym).is_none() {
            let env = self.env();
            let named = match self.cx.type_if_known(self.ast, env, path) {
                Some(crate::types::TypeRes::Def(d)) => set.iter().copied().find(|t| t.as_adt().is_some_and(|x| x.0 == d)),
                Some(crate::types::TypeRes::Ty(x)) => set.iter().copied().find(|t| *t == x),
                _ => None,
            };
            if let Some(e) = named {
                let whole = matches!(kind, P::Path(_)) && e.as_adt().is_some_and(|(d, _)| self.cx.p.adts[&d].is_enum || !self.cx.p.adts[&d].variants[0].fields.is_empty());
                let inner = if whole { self.mkp(PatKind::Wild, e, span) } else { self.pattern(p, e, by) };
                return case(self, e, inner);
            }
        }
        if segs.len() > 1 {
            let head = ast::Path { segs: path.segs.sub(0, segs.len() - 1), span: path.span };
            let q = self.path_type(head);
            if q != Ty::ERROR {
                let like: Vec<Ty> = set.iter().copied().filter(|t| t.as_adt().is_some_and(|x| q.as_adt().is_some_and(|y| x.0 == y.0))).collect();
                let found = if set.contains(&q) { Some(q) } else { like.first().copied().filter(|t| like.len() == 1 && self.s.infer.unify(q, *t)) };
                if let Some(e) = found {
                    let inner = self.pattern(p, e, by);
                    return case(self, e, inner);
                }
                let said = if like.len() > 1 && q.has(flags::INFER) {
                    let all: Vec<String> = like.iter().map(|t| format!("`{}`", self.show(*t))).collect();
                    format!("this call can fail with {}: write out which one is meant", all.join(" and "))
                } else {
                    format!("this call cannot fail with `{}`", self.show(q))
                };
                self.diags.push(Diag::error("E0200", path.span, said));
            }
            return self.mkp(PatKind::Error, t, span);
        }
        if let Some(e) = self.variant_among(set, last.sym) {
            if self.is_shared_name(set, last) {
                return self.mkp(PatKind::Error, t, span);
            }
            let inner = self.pattern(p, e, by);
            return case(self, e, inner);
        }
        let mut c = Closest::new(last.sym.as_str());
        for e in set {
            if let Some((d, _)) = e.as_adt() {
                c.offer(self.cx.name(d));
                self.cx.p.adts[&d].variants.iter().for_each(|v| c.offer(v.name));
            }
        }
        self.diags.push(did_you_mean(Diag::error("E0112", last.span, format!("`{}` is not one of the errors `{}`", last.sym, self.show(t))), c.get()));
        self.mkp(PatKind::Error, t, span)
    }
    pub fn is_shared_name(&mut self, set: &[Ty], name: ast::Ident) -> bool {
        let mut having: Vec<Ty> = vec![];
        for t in set.iter().filter(|t| self.variant_named(**t, name.sym).is_some()) {
            if !having.contains(t) {
                having.push(*t);
            }
        }
        let all: Vec<String> = having.iter().map(|t| format!("`{}.{}`", self.show(*t), name.sym)).collect();
        if all.len() > 1 {
            self.diags.push(Diag::error("E0248", name.span, format!("`{}` could mean {}", name.sym, all.join(" or "))).note("write the one you mean, with its type; `A.X | B.X` matches both"));
        }
        all.len() > 1
    }
    fn variant_among(&self, set: Tys, name: Symbol) -> Option<Ty> {
        set.iter().copied().find(|t| self.variant_named(*t, name).is_some())
    }
}
