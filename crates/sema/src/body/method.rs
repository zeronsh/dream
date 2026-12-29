use super::call::Target;
use super::select::Sel;
use super::*;
use dream_ast::GenericArg;
use dream_base::List;

pub struct Found {
    pub target: Target,
    pub recv: ExprId,
}

impl<'a> Fcx<'a> {
    fn name_for_api(&self, t: Ty) -> String {
        match t.kind() {
            TyKind::Slice(..) => "[T]".into(),
            TyKind::Array(..) => "\"[T; N]\"".into(),
            _ => self.show(t).split('<').next().unwrap_or("").replace("Iter from", "Iter").split(' ').next().unwrap_or("").to_string(),
        }
    }
    pub fn inherent(&mut self, t: Ty, name: Symbol) -> Option<Target> {
        let found = self.member_of(&self.cx.inherent, 0, t, name);
        if found.is_none()
            && let Some((d, _)) = t.as_adt()
        {
            self.cx.sm.unread.asked_for_member(self.cx.p.defs[d].name, name);
        }
        found
    }
    fn is_a_part_of_std(&self, m: DefId) -> bool {
        !self.cx.p.defs[m].is_pub && self.cx.in_std(m) && !self.cx.in_std(self.owner)
    }
    fn is_out_of_sight(&self, m: DefId) -> bool {
        self.is_a_part_of_std(m) || !self.cx.is_in_sight(self.owner, m)
    }
    fn handler_method(&mut self, t: Ty, name: Symbol) -> Option<Target> {
        self.member_of(&self.cx.handler_methods, 1, t, name)
    }
    fn member_of(&mut self, map: &'a MemberMap, which: usize, t: Ty, name: Symbol) -> Option<Target> {
        let head = head_key(t)?;
        let list = map.get(&(head, name))?;
        let mut near = vec![];
        let list = match inner_key(t) {
            Some(k) if list.len() > CROWDED => {
                let like = |k| self.cx.crowded[which].get(&(head, name, k)).into_iter().flatten().copied();
                near.extend(like(Some(k)).chain(like(None)));
                near.sort_unstable();
                &near
            }
            _ => list,
        };
        for &(im, m) in list {
            let i = &self.cx.p.impls[&im];
            if differ_inside(i.ty, t) || self.is_out_of_sight(m) {
                continue;
            }
            if i.generics.params.is_empty() {
                if i.ty == t || t.has(flags::INFER) && self.s.infer.unify(i.ty, t) {
                    return Some(Target { def: m, inst: vec![], trait_: false });
                }
                continue;
            }
            let snap = self.s.infer.snapshot();
            let inst = self.fresh_args(&i.generics);
            if self.s.infer.unify(i.ty.subst(&inst), t) {
                self.s.infer.commit(snap);
                return Some(Target { def: m, inst, trait_: false });
            }
            self.s.infer.rollback(snap);
        }
        None
    }
    fn method_behind(&mut self, t: Ty, name: Symbol, span: Span) -> Option<Target> {
        let any = crate::any::of(self.see_through(t))?;
        let p = &self.cx.p;
        let hits: Vec<(DefId, DefId)> = crate::any::parts(any).filter_map(|(d, _)| Some((d, p.trait_method(d, name)?))).collect();
        let (tr, m) = *hits.first()?;
        let mut me = self.see_through(t);
        if hits.len() > 1 {
            let names: Vec<String> = hits.iter().map(|h| format!("`{}`", self.cx.name(h.0))).collect();
            self.diags.push(Diag::error("E0241", span, format!("`{name}` is ambiguous: {} provide it for `{}`", names.join(" and "), self.show(t))));
        } else if let Some(why) = crate::any::why_not_called(p, m) {
            let d = Diag::error("E0112", span, format!("`{name}` cannot be called on `{}`: {why}", self.show(t)));
            self.diags.push(d.label(def_span(self.cx, m), "declared here"));
            me = Ty::ERROR;
        }
        let mut inst = vec![me];
        inst.extend_from_slice(crate::any::args_of(p, any, tr)?);
        Some(Target { def: m, inst, trait_: true })
    }
    fn trait_method(&mut self, t: Ty, name: Symbol, span: Span) -> Option<Target> {
        if let Some(found) = self.method_behind(t, name, span) {
            return Some(found);
        }
        let list = self.cx.trait_methods.get(&name)?;
        let (mut hits, mut bounded) = (vec![], vec![]);
        for &(tr, m) in list {
            if !self.cx.is_in_sight(self.owner, tr) {
                continue;
            }
            let snap = self.s.infer.snapshot();
            let pending = self.pending.len();
            let args: Vec<Ty> = self.cx.p.traits[&tr].generics.params[1..].iter().map(|_| self.s.infer.fresh(Kind::Any, span)).collect();
            let r = self.select(t, TraitRef { def: tr, args: intern_tys(&args) });
            self.pending.truncate(pending);
            self.s.infer.rollback(snap);
            match r {
                Sel::Env => bounded.push((tr, m)),
                Sel::Unknown if self.bound_on(t, tr) => bounded.push((tr, m)),
                Sel::None => {}
                _ => hits.push((tr, m)),
            }
        }
        if !bounded.is_empty() {
            hits = bounded;
        }
        if hits.len() > 1 && !self.cx.in_std(self.owner) {
            let hidden = |h: &(DefId, DefId)| self.is_a_part_of_std(h.1) || !self.cx.may_use(h.1, self.owner);
            if !hits.iter().all(hidden) {
                hits.retain(|h| !hidden(h));
            }
            let far = |h: &(DefId, DefId)| self.cx.package_of(h.0) != self.cx.package_of(self.owner) && self.cx.lookup(self.scope, self.cx.name(h.0), TY).ty != h.0;
            if !hits.iter().all(far) {
                hits.retain(|h| !far(h));
            }
        }
        if hits.len() > 1 {
            let names: Vec<String> = hits.iter().map(|h| format!("`{}`", self.cx.name(h.0))).collect();
            let mut said = Diag::error("E0241", span, format!("`{name}` is ambiguous: {} {} provide it for `{}`", names.join(" and "), if names.len() == 2 { "both" } else { "all" }, self.show(t)));
            let last = hits[hits.len() - 1];
            if self.cx.p.fns.get(&last.1).is_some_and(|f| f.has_self) {
                said = said.note(format!("say which one by the name of its trait: `{}.{name}(..)`, with the value as the first argument", self.cx.name(last.0)));
            }
            self.diags.push(said);
        }
        let (tr, m) = *hits.last()?;
        Some(self.trait_target(tr, m, t, None, span))
    }
    fn bound_on(&self, t: Ty, tr: DefId) -> bool {
        self.generics.bounds.iter().any(|b| b.ty == t && b.trait_.def == tr) || crate::resolve::promised(&self.cx.p, t).any(|b| b.def == tr)
    }
    pub fn trait_target(&mut self, tr: DefId, m: DefId, t: Ty, args: Option<Vec<Ty>>, span: Span) -> Target {
        let args = args.unwrap_or_else(|| self.cx.p.traits[&tr].generics.params[1..].iter().map(|_| self.s.infer.fresh(Kind::Any, span)).collect());
        let mut inst = vec![t];
        inst.extend_from_slice(&args);
        self.cause = span;
        match self.select(t, TraitRef { def: tr, args: intern_tys(&args) }) {
            Sel::Impl(d, iargs) => match self.cx.p.impls[&d].methods.get(&self.cx.name(m)) {
                Some(x) if self.takes_what_is_declared(*x, m) => Target { def: *x, inst: iargs, trait_: false },
                Some(_) => Target { def: m, inst, trait_: true },
                None => Target { def: m, inst, trait_: false },
            },
            Sel::Builtin if self.cx.p.fns.get(&m).is_some_and(|f| f.has_body) => Target { def: m, inst, trait_: false },
            _ => Target { def: m, inst, trait_: true },
        }
    }

    pub fn takes_what_is_declared(&self, made: DefId, declared: DefId) -> bool {
        let takes = |f: &FnSig| (f.has_self, f.params.len(), f.generics.params.len() - f.generics.parent_count as usize);
        let [made, declared] = [made, declared].map(|d| self.cx.p.fns.get(&d).map(takes));
        made.is_some() && (made == declared || declared.is_none())
    }

    pub fn find_method(&mut self, recv: ExprId, name: Symbol, given: Option<usize>, span: Span) -> Option<Found> {
        let mut recv = recv;
        let mut t = self.shallow_ty(recv);
        if matches!(t.kind(), TyKind::Infer(_)) {
            self.settle();
            t = self.s.infer.raises_no_more(self.body.exprs[recv].ty);
            if let Some(k) = self.s.infer.kind(t)
                && k != Kind::Any
            {
                return self.literal_method(recv, t, k, name, span);
            }
        }
        for step in 0..2 {
            t = self.see_through(t);
            if t.has(flags::INFER) {
                t = self.zonk(t);
            }
            let own = self.inherent(t, name);
            let m = own.or_else(|| self.trait_method(t, name, span).filter(|m| step > 0 || !self.is_meant_for_the_view(m.def, t, name, given))).or_else(|| self.handler_method(t, name));
            if let Some(target) = m {
                return Some(Found { target, recv });
            }
            if step == 0 {
                let Some(viewed) = self.as_view(recv, t) else {
                    let lent = self.lent_by(recv, t, span)?;
                    return self.find_method(lent, name, given, span);
                };
                recv = viewed;
                t = self.shallow_ty(recv);
            }
        }
        None
    }
    fn is_meant_for_the_view(&mut self, of_a_trait: DefId, t: Ty, name: Symbol, given: Option<usize>) -> bool {
        let Some((_, viewed)) = self.view_of(t) else { return false };
        let Some(own) = self.inherent(viewed, name) else { return false };
        let fits = |d: DefId| {
            self.cx.p.fns.get(&d).is_some_and(|f| f.has_self && given.is_none_or(|n| n < f.params.len() && f.params[n + 1..].iter().all(|p| p.default.is_some())))
        };
        fits(own.def) && !fits(of_a_trait)
    }
    pub fn lends(&self, t: Ty) -> Option<Lends> {
        self.cx.p.adts.get(&self.see_through(t).as_adt()?.0)?.lends
    }
    fn lent(&mut self, t: Ty) -> Option<(Target, Ty)> {
        let lends = self.lends(t)?;
        let t = self.see_through(t);
        let target = self.inherent(t, lends.method)?;
        let sig = self.cx.p.fns.get(&target.def)?;
        if !sig.has_self || sig.params.len() != 1 || sig.params[0].mode != Mode::Read {
            return None;
        }
        let lent = sig.ret.subst(&target.inst);
        Some((target, self.s.infer.shallow(self.see_through(lent))))
    }
    pub fn lending(&mut self, t: Ty) -> Option<(Target, Vec<Ty>)> {
        const MOST_IN_A_ROW: usize = 16;
        let (target, mut last) = self.lent(t)?;
        let mut all = vec![last];
        while self.lends(last).is_some() {
            if all.len() == MOST_IN_A_ROW {
                return None;
            }
            last = self.lent(last)?.1;
            all.push(last);
        }
        Some((target, all))
    }
    pub fn lent_by(&mut self, e: ExprId, t: Ty, span: Span) -> Option<ExprId> {
        let call = self.lent_to_read(e, t, span)?;
        if self.lends(t).is_some_and(|l| l.changes != sym::EMPTY) {
            self.by_lending.push(call);
        }
        Some(call)
    }
    pub fn lent_to_read(&mut self, e: ExprId, t: Ty, span: Span) -> Option<ExprId> {
        let (target, _) = self.lending(t)?;
        let at = self.span_of(e);
        Some(self.call(target, Some(e), List::EMPTY, List::EMPTY, NO, at, span))
    }
    pub fn lending_to_change(&mut self, x: Expr) -> Option<ExprId> {
        let ExprKind::Call { args, .. } = x.kind else { unreachable!() };
        let base = self.body.args[args].first()?.value;
        let base = self.to_change(base);
        let t = self.see_through(self.shallow_ty(base));
        let target = self.inherent(t, self.lends(t)?.changes)?;
        let sig = self.cx.p.fns.get(&target.def)?;
        if !sig.has_self || sig.params.len() != 1 || sig.params[0].mode != Mode::Mut || !matches!(sig.ret.kind(), TyKind::MutRef(_)) {
            return None;
        }
        let base = self.lent_by_call(base);
        let call = self.finish_call(target.def, target.trait_, sig, target.inst, &[base], vec![], x.span, x.span);
        Some(self.given_place(call))
    }
    fn lends_field(&mut self, t: Ty, name: Symbol) -> bool {
        let Some((_, all)) = self.lending(t) else { return false };
        all.iter().filter_map(|lent| lent.as_adt()).any(|(d, _)| {
            self.cx.p.adts.get(&d).is_some_and(|a| !a.is_enum && self.sees_fields(d) && self.place_of(d, &a.variants[0].fields, name, |f| f.name).is_some())
        })
    }
    pub fn as_view(&mut self, e: ExprId, t: Ty) -> Option<ExprId> {
        let span = self.span_of(e);
        let t = self.see_through(t);
        let (c, to) = self.view_of(t)?;
        self.shows_texts |= c == Coercion::StringToStr;
        Some(self.push(ExprKind::Coerce(c, e), to, span))
    }
    pub fn view_of(&self, t: Ty) -> Option<(Coercion, Ty)> {
        Some(match t.kind() {
            TyKind::Array(x, _) => (Coercion::ArrayToSlice, Ty::slice(x)),
            TyKind::Adt(d, args) if d == self.cx.lang.vec && d.is_some() => (Coercion::VecToSlice, Ty::slice(args[0])),
            TyKind::Adt(d, _) if d == self.cx.lang.string && d.is_some() => (Coercion::StringToStr, Ty::STR),
            _ => return None,
        })
    }
    fn literal_method(&mut self, recv: ExprId, t: Ty, k: Kind, name: Symbol, span: Span) -> Option<Found> {
        const INTS: [Ty; 10] = [Ty::I64, Ty::USIZE, Ty::U64, Ty::I32, Ty::U32, Ty::U8, Ty::U16, Ty::I8, Ty::I16, Ty::ISIZE];
        const FLOATS: [Ty; 2] = [Ty::F64, Ty::F32];
        let options: &[Ty] = if k == Kind::Int { &INTS } else { &FLOATS };
        for o in options {
            if self.cx.inherent.contains_key(&(head_key(*o).unwrap(), name)) {
                self.s.infer.unify(t, *o);
                let target = self.inherent(*o, name)?;
                return Some(Found { target, recv });
            }
        }
        self.s.infer.unify(t, options[0]);
        let target = self.trait_method(options[0], name, span)?;
        Some(Found { target, recv })
    }

    pub fn find_static(&mut self, t: Ty, name: Symbol, span: Span) -> Option<Target> {
        let t = self.s.infer.shallow(t);
        if let Some(x) = self.inherent(t, name) {
            return Some(x);
        }
        self.trait_method(t, name, span)
    }

    pub fn member(&mut self, b: ExprId, name: ast::Ident, want: Ty, span: Span) -> ExprId {
        let b = self.lent_by_call(b);
        if self.cx.asks(name) {
            self.offer_members(b);
        }
        let mut t = self.shallow_ty(b);
        if matches!(t.kind(), TyKind::Infer(_)) {
            self.settle();
            t = self.s.infer.raises_no_more(self.body.exprs[b].ty);
        }
        let viewed = matches!(t.kind(), TyKind::View(_));
        t = self.see_through(t);
        if let Some(cell) = self.behind_ref(t, name.sym) {
            let args = self.body.expr_lists.extend([b]);
            let place = self.push(ExprKind::Intrinsic { op: Intrinsic::RefPlace, targs: intern_tys(&[cell]), args }, Ty::new(TyKind::MutRef(cell)), span);
            let part = self.member(place, name, want, span);
            return self.copied_out(part);
        }
        match t.kind() {
            TyKind::Error => return self.error(span),
            TyKind::Never => return b,
            TyKind::Adt(d, args) => {
                if let Some(a) = self.cx.p.adts.get(&d)
                    && !a.is_enum
                    && (d != self.cx.lang.reference || self.cx.in_std(self.owner))
                    && let Some(i) = self.place_of(d, &a.variants[0].fields, name.sym, |f| f.name)
                    && (self.sees_fields(d) || !self.lends_field(t, name.sym))
                {
                    self.check_field_access(d, name);
                    if self.cx.union_field(d).is_some() && !self.cx.in_std(self.owner) {
                        let m = name.sym;
                        self.diags.push(Diag::error("E0103", name.span, format!("the fields of a union lie at the same place, so `{m}` is not a field of its own")).note(format!("`{m}()` reads the bytes as this type, `{}.of_{m}(..)` makes a union with them", self.cx.name(d))));
                    }
                    if self.cx.p.lang.items.get(&sym::LOOSE) == Some(&d) {
                        self.diags.push(Diag::error("E0103", name.span, format!("the value in a `{}` lies at any address and is read as a whole", self.cx.name(d))).note("`get()` gives it, `set(..)` changes it"));
                        return self.error(span);
                    }
                    self.cx.note(name, crate::uses::Meaning::Field(d, 0, i));
                    let mut ty = a.variants[0].fields[i as usize].ty.subst(args);
                    if let TyKind::MutRef(x) = ty.kind() {
                        ty = x;
                    }
                    let ty = self.settled_later(ty, span);
                    let ty = self.part(ty, viewed);
                    let v = self.push(ExprKind::Field(b, i), ty, span);
                    return self.unveiled(v, name.sym);
                }
            }
            TyKind::Tuple(ts) => {
                if let Ok(i) = name.sym.as_str().parse::<usize>() {
                    if let Some(t) = ts.get(i) {
                        let t = self.part(*t, viewed);
                        return self.push(ExprKind::Field(b, i as u32), t, span);
                    }
                    self.diags.push(Diag::error("E0112", name.span, format!("`{}` has only {} elements", self.show(t), ts.len())));
                    return self.error(span);
                }
            }
            TyKind::Array(..) => {
                if let Some(r) = self.named_parts(b, t, name, span) {
                    return r;
                }
            }
            _ => {}
        }
        if self.lends(t).is_some()
            && (self.lends_field(t, name.sym) || !self.has_own(t, name.sym))
            && let Some(lent) = self.lent_by(b, t, name.span)
        {
            return self.member(lent, name, want, span);
        }
        if name.sym == sym::LEN {
            let v = if matches!(t.kind(), TyKind::Slice(_) | TyKind::Str | TyKind::Array(..)) { Some(b) } else { self.as_view(b, t) };
            if let Some(v) = v {
                return self.push(ExprKind::Len(v), Ty::USIZE, span);
            }
        }
        let found = if self.asks_how_many(t, name.sym, want) { None } else { self.find_method(b, name.sym, Some(0), name.span) };
        if let Some(f) = found {
            self.cx.note_def(name, f.target.def);
            self.check_visible(f.target.def, name);
            if let Some(sig) = self.cx.p.fns.get(&f.target.def)
                && sig.has_self
                && sig.params.len() == 1
            {
                return self.call(f.target, Some(f.recv), List::EMPTY, List::EMPTY, want, span, name.span);
            }
            if self.cx.p.consts.contains_key(&f.target.def) {
                self.diags.push(Diag::error("E0112", span, format!("`{0}` is a constant of the type, not a part of the value: write `{1}.{0}`", name.sym, self.show(t))));
                return self.error(span);
            }
            let d = Diag::error("E0112", span, format!("`{0}` is a method with arguments; call it with `{0}(..)`", name.sym));
            let follows = self.cx.sm.text(Span::new(span.hi, span.hi + 2));
            self.diags.push(if follows == " |" { d.note(format!("a closure without the parentheses of the call has its body in braces: `{} |..| {{ .. }}`", name.sym)) } else { d });
            return self.error(span);
        }
        self.no_member(t, name, false, None);
        self.error(span)
    }
    fn asks_how_many(&self, t: Ty, name: Symbol, want: Ty) -> bool {
        let TyKind::Array(x, _) = t.kind() else { return false };
        let x = self.s.infer.shallow(x);
        let has_length = x.is_float() || matches!(x.kind(), TyKind::Param(..)) || self.s.infer.kind(x) == Some(crate::infer::Kind::Float);
        name.as_str() == "length" && (want != NO && want.is_int() || !has_length)
    }
    pub fn part(&self, t: Ty, viewed: bool) -> Ty {
        if viewed && !matches!(t.kind(), TyKind::MutRef(_)) { self.s.infer.view(self.s.infer.shallow(t)) } else { t }
    }
    fn has_own(&mut self, t: Ty, name: Symbol) -> bool {
        self.inherent(t, name).is_some() || self.trait_method(t, name, Span::NONE).is_some()
    }
    fn behind_ref(&mut self, t: Ty, name: Symbol) -> Option<Ty> {
        let (d, args) = t.as_adt()?;
        if d != self.cx.lang.reference {
            return None;
        }
        let cell = self.s.infer.shallow(args[0]);
        let has = match cell.kind() {
            TyKind::Adt(d, _) => self.cx.p.adts.get(&d).is_some_and(|a| !a.is_enum && self.place_of(d, &a.variants[0].fields, name, |f| f.name).is_some()),
            TyKind::Tuple(_) => name.as_str().parse::<usize>().is_ok(),
            _ => false,
        };
        has.then_some(cell)
    }
    pub fn copied_out(&mut self, place: ExprId) -> ExprId {
        let x = self.body.exprs[place];
        if !matches!(x.kind, ExprKind::Field(..) | ExprKind::Index(..)) {
            return place;
        }
        let args = self.body.expr_lists.extend([place]);
        self.push(ExprKind::Intrinsic { op: Intrinsic::RefLoad, targs: intern_tys(&[x.ty]), args }, x.ty, x.span)
    }
    pub fn read_from(&self, e: ExprId) -> Option<ExprId> {
        match self.body.exprs[e].kind {
            ExprKind::Intrinsic { op: Intrinsic::RefLoad, args, .. } => Some(self.body.expr_lists[args][0]),
            _ => None,
        }
    }
    fn sees_fields(&self, d: DefId) -> bool {
        (self.cx.p.defs[d].is_pub || self.cx.package_of(d) == self.cx.package_of(self.owner)) && self.cx.unsealed_for(d, self.owner)
    }
    pub fn check_field_access(&mut self, d: DefId, name: ast::Ident) {
        let def = &self.cx.p.defs[d];
        if !def.is_pub && self.cx.package_of(d) != self.cx.package_of(self.owner) {
            self.diags.push(Diag::error("E0103", name.span, format!("the fields of `{}` are private to its package", def.name)));
        }
    }
    fn derived_with(&self, name: ast::Ident) -> Option<DefId> {
        let by = self.cx.sm.fragment_of(name.span.lo).filter(|_| name.span.is_made())?.by;
        let derived = by.as_str().strip_prefix("@derive(")?.split(')').next()?;
        self.cx.trait_methods.get(&name.sym)?.iter().map(|m| m.0).find(|t| self.cx.name(*t).as_str() == derived)
    }
    pub fn no_member(&mut self, t: Ty, name: ast::Ident, on_type: bool, given: Option<usize>) {
        let t = self.zonk(t);
        let t = self.see_through(t);
        if t.has(flags::ERROR) {
            return;
        }
        if matches!(t.kind(), TyKind::Infer(_)) {
            self.diags.push(Diag::error("E0201", name.span, format!("the type of this value must be known before `.{}` can be used", name.sym)).note("add a type annotation where the value is introduced"));
            return;
        }
        if t.as_adt().map_or_else(|| matches!(t.kind(), TyKind::Fn(_)) && self.is_refused_function(name.span), |a| self.was_refused(a.0)) {
            return;
        }
        if let Some(tr) = self.derived_with(name).filter(|_| !on_type) {
            return self.unsatisfied(t, TraitRef { def: tr, args: &[] }, name.span);
        }
        let mut best = Closest::new(name.sym.as_str());
        if let Some((d, _)) = t.as_adt()
            && let Some(a) = self.cx.p.adts.get(&d)
        {
            if !a.is_enum && !on_type {
                a.variants[0].fields.iter().for_each(|f| best.offer(f.name));
            } else if a.is_enum && on_type {
                a.variants.iter().for_each(|v| best.offer(v.name));
            }
        }
        let mut heads: Vec<u64> = head_key(t).into_iter().collect();
        match t.kind() {
            TyKind::Array(..) => heads.extend(head_key(Ty::slice(Ty::U8))),
            TyKind::Adt(d, _) if d == self.cx.lang.vec => heads.extend(head_key(Ty::slice(Ty::U8))),
            TyKind::Adt(d, _) if d == self.cx.lang.string => heads.extend(head_key(Ty::STR)),
            _ => {}
        }
        if matches!(t.kind(), TyKind::Opaque(..))
            && let Some(i) = self.cx.p.traits.get(&self.cx.lang.iter)
        {
            i.methods.iter().for_each(|m| best.offer(m.0));
        }
        let held = match t.kind() {
            TyKind::Array(x, n) => match self.s.infer.kind(x) {
                Some(Kind::Int) => Ty::new(TyKind::Array(Ty::I64, n)),
                Some(Kind::Float) => Ty::new(TyKind::Array(Ty::F64, n)),
                _ => t,
            },
            _ => t,
        };
        let is_there = |m: &(DefId, DefId)| !self.is_out_of_sight(m.1) && crate::resolve::is_for(&self.cx.p, &self.generics.bounds, m.0, held);
        self.cx.inherent.iter().filter(|(k, of)| heads.contains(&k.0) && of.iter().any(is_there)).for_each(|(k, _)| best.offer(k.1));
        if let Some((d, _)) = t.as_adt() {
            self.cx.sm.unread.offer(dream_base::unread::Hint::Member { of: self.cx.p.defs[d].name }, |_, name, _| best.offer(name));
        }
        let of_iterators = !on_type && head_key(t).is_some_and(|_| self.cx.inherent.keys().any(|k| heads.contains(&k.0) && k.1.as_str() == "iter")) && self.cx.p.traits.get(&self.cx.lang.iter).is_some_and(|i| i.methods.iter().any(|m| m.0 == name.sym));
        let has = |n: &str| n == "len" || self.cx.inherent.keys().any(|k| heads.contains(&k.0) && k.1.as_str() == n);
        let word = vocabulary::member(&self.show(t), name.sym.as_str(), on_type).filter(|w| w.1.is_none_or(|n| has(n) || self.find_static(t, Symbol::intern(n), Span::NONE).is_some()));
        let what = if on_type { "nothing called" } else { "no field or method" };
        let mut d = Diag::error("E0112", name.span, format!("`{}` has {what} `{}`", self.show(t), name.sym));
        if let TyKind::Param(_, p) = t.kind()
            && let Some(ts) = self.cx.trait_methods.get(&name.sym)
        {
            d = d.note(format!("add the bound `{p}: {}`", self.cx.name(ts[0].0)));
        } else if let Some((o, args)) = t.as_adt()
            && o == self.cx.lang.option
            && o.is_some()
        {
            d = if word.is_some() { d } else { d.note(format!("this may be `None`: get {} with `?`, `else {{ .. }}` or `match`", if self.s.infer.kind(args[0]).is_some() { self.show(args[0]) } else { format!("the `{}`", self.show(args[0])) })) };
        }
        if name.sym.as_str() == "iter" && self.iter_item_direct(t).is_some() {
            let after = self.cx.sm.text(Span::new(name.span.lo, name.span.hi + 3));
            let d = d.note("it is an iterator already");
            return self.diags.push(match after {
                "iter()." => d.replace(Span::new(name.span.lo, name.span.hi + 3), ""),
                _ if after.starts_with("iter()") => d.replace(Span::new(name.span.lo - 1, name.span.hi + 2), ""),
                _ => d,
            });
        }
        if t == Ty::STR && name.sym.as_str() == "as_str" && !on_type {
            let d = d.note("it is a `str` already");
            let called = Span::new(name.span.lo - 1, name.span.hi + if given.is_some() { 2 } else { 0 });
            return self.diags.push(if [".as_str()", ".as_str"].contains(&self.cx.sm.text(called)) { d.replace(called, "") } else { d });
        }
        if name.sym.as_str() == "into_iter" && !on_type && self.cx.inherent.keys().any(|k| heads.contains(&k.0) && k.1.as_str() == "iter") {
            return self.diags.push(d.note("`.iter()` goes through what it holds").replace(name.span, "iter"));
        }
        if word.is_none()
            && let Some((o, _)) = t.as_adt()
            && !self.cx.in_std(o)
            && let Some(module) = self.cx.unread_module_with(o, name.sym)
        {
            self.cx.sm.unread.asked_for_module(&module.0);
            if module.1 {
                let ty = self.cx.name(o);
                return self.diags.push(d.note(format!("the `{ty}` of the module `{0}` has one, which is another type: `{0}.{ty}`", module.0)));
            }
            let d = d.note(format!("it is in the module `{0}`, which nothing uses yet: add `use {0}`", module.0));
            return self.diags.push(self.cx.with_use(d, &module.0));
        }
        if name.sym.as_str() == "clone" && !on_type {
            let d = if self.has_copies(t) { self.suggest_derive(d, t, self.cx.lang.clone) } else { d.note("there is only one of it: whoever only uses it takes it as a plain argument or as a `view`") };
            return self.diags.push(d);
        }
        if let TyKind::Array(x, _) = t.kind()
            && let grown = Ty::adt(self.cx.lang.vec, &[x])
            && head_key(grown).is_some_and(|k| self.cx.inherent.contains_key(&(k, name.sym)))
        {
            let item = match self.s.infer.kind(x) {
                Some(Kind::Int) => "i64".into(),
                Some(Kind::Float) => "f64".into(),
                _ => self.show(x),
            };
            return self.diags.push(d.note(format!("the length of an array is part of its type; a list whose length changes is a `Vec`: `var xs: Vec<{item}> = [..]`")));
        }
        self.diags.push(match word {
            Some(w) => {
                let d = foreign_word(d, w);
                match self.unwrapped_after(name.span).filter(|_| w.1 == Some("cmp")) {
                    Some(rest) => d.replace(rest, ""),
                    None => d,
                }
            }
            None if of_iterators => {
                let has_args = given.is_some();
                let d = d.note(format!("`{}` belongs to iterators, so start with `.iter()`; `.collect()` makes a `Vec` of the result", name.sym));
                if has_args { d.insert_before(name.span, "iter().") } else { d }
            }
            None if on_type && name.sym == sym::NEW && t.as_adt().is_some_and(|(o, _)| self.cx.p.adts.get(&o).is_some_and(|a| !a.is_enum && !a.variants[0].tuple)) => {
                let (o, _) = t.as_adt().unwrap();
                let fields: Vec<String> = self.cx.p.adts[&o].variants[0].fields.iter().map(|f| format!("{}: ..", f.name)).collect();
                d.note(format!("build one with `{} {{ {} }}`, or write a function `new` in an `impl`", self.cx.name(o), fields.join(", ")))
            }
            None => match best.get().inspect(|b| if given.is_some() && !self.cx.inherent.keys().any(|k| k.1 == *b) { self.cx.sm.unread.looked_for_everywhere() }) {
                Some(b) if given.is_none_or(|n| self.accepts(&heads, b, n)) => did_you_mean(d, Some(b)),
                Some(b) => d.label(name.span, format!("did you mean `{b}`?")),
                None if t.as_adt().is_none_or(|a| self.cx.in_std(a.0)) && !matches!(t.kind(), TyKind::Fn(_) | TyKind::Tuple(..) | TyKind::Closure(..)) => d.note(format!("`dream api {}` lists what it has", self.name_for_api(t))),
                None if on_type => match self.functions_of(&heads) {
                    Some(all) if name.sym.as_str() == "with" && all.contains("`times`") => d.note(format!("how many runs there are does not follow from what it takes: `{}.times(count, ..)`", self.show(t))),
                    Some(all) => d.note(format!("it has {all}")),
                    None => d,
                },
                None => d,
            },
        });
    }
    fn functions_of(&self, heads: &[u64]) -> Option<String> {
        const MOST: usize = 6;
        let is_there = |m: &(DefId, DefId)| !self.is_out_of_sight(m.1);
        let mut all: Vec<String> = self.cx.inherent.iter().filter(|(k, of)| heads.contains(&k.0) && of.iter().any(is_there)).map(|(k, _)| format!("`{}`", k.1)).collect();
        all.sort();
        (1..=MOST).contains(&all.len()).then(|| all.join(", "))
    }
    fn unwrapped_after(&self, name: Span) -> Option<Span> {
        let whole = self.cx.sm.text(Span::new(name.lo, self.ast.items.iter().map(|i| i.span).find(|s| s.lo <= name.lo && name.hi <= s.hi)?.hi));
        let mut open = 0;
        let end = whole.char_indices().find(|(_, c)| {
            open += (*c == '(') as i32 - (*c == ')') as i32;
            *c == ')' && open == 0
        })?.0 as u32 + 1;
        let unwrap = ".unwrap()";
        whole[end as usize..].starts_with(unwrap).then(|| Span::new(name.lo + end, name.lo + end + unwrap.len() as u32))
    }
    fn accepts(&self, heads: &[u64], name: Symbol, given: usize) -> bool {
        let methods = self.cx.inherent.iter().filter(|(k, _)| k.1 == name && heads.contains(&k.0)).flat_map(|(_, list)| list);
        methods.filter_map(|(_, m)| self.cx.p.fns.get(m)).any(|f| {
            let own = &f.params[f.has_self as usize..];
            given <= own.len() && given >= own.iter().filter(|p| p.default.is_none()).count()
        })
    }

    fn has_len(&self, t: Ty) -> bool {
        let t = self.see_through(t);
        match t.kind() {
            TyKind::Slice(_) | TyKind::Str | TyKind::Array(..) => true,
            TyKind::Adt(d, _) => self.cx.p.adts.get(&d).is_some_and(|a| !a.is_enum && a.variants[0].fields.iter().any(|f| f.name == sym::LEN)) || d == self.cx.lang.string,
            _ => false,
        }
    }
    fn items_before(&mut self, name: Symbol, want: Ty, items: Ty) -> Ty {
        if want == NO && items == NO {
            return NO;
        }
        let p = &self.cx.p;
        let Some(sig) = p.traits.get(&self.cx.lang.iter).and_then(|t| t.methods.iter().find(|m| m.0 == name)).and_then(|m| p.fns.get(&m.1)) else { return NO };
        let result = match sig.ret.kind() {
            TyKind::Opaque(d, args) => p.opaque.get(&d).map(|o| (o.item.subst(args), items)),
            _ => Some((sig.ret, want)),
        };
        let Some((given, wanted)) = result.filter(|r| r.1 != NO && !r.0.has(flags::ASSOC)) else { return NO };
        let wanted = self.zonk(wanted);
        if wanted.has(flags::INFER | flags::ERROR) || matches!(given.kind(), TyKind::Param(..)) && sig.ret == given {
            return NO;
        }
        let snap = self.s.infer.snapshot();
        let inst: Vec<Ty> = sig.generics.params.iter().map(|_| self.s.infer.fresh(Kind::Any, Span::NONE)).collect();
        let fits = self.s.infer.unify(given.subst(&inst), wanted);
        let found = inst.get(1).map_or(NO, |t| self.zonk(*t));
        self.s.infer.rollback(snap);
        if fits && !found.has(flags::INFER) { found } else { NO }
    }
    pub fn method_call(&mut self, e: ast::ExprId, recv: ast::ExprId, name: ast::Ident, targs: List<GenericArg>, args: List<ast::Arg>, want: Ty) -> ExprId {
        let span = self.ast.exprs[e].span;
        if let Some(b) = self.static_base(recv) {
            return self.static_call(b, name, targs, args, want, span);
        }
        let items = if self.gathered.0 == e { std::mem::replace(&mut self.gathered, (ast::ExprId::NONE, NO)).1 } else { NO };
        let before = self.items_before(name.sym, want, items);
        self.gathered = if before == NO { (ast::ExprId::NONE, NO) } else { (recv, before) };
        let r = self.expr(recv, NO);
        self.gathered = (ast::ExprId::NONE, NO);
        if self.cx.asks(name) {
            self.offer_members(r);
        }
        let t = self.shallow_ty(r);
        if t == Ty::ERROR {
            self.check_args_loosely(args);
            return self.error(span);
        }
        let found = if self.asks_how_many(t, name.sym, want) { None } else { self.find_method(r, name.sym, Some(args.len()), name.span) };
        if let Some(f) = found {
            let def = f.target.def;
            self.cx.note_def(name, def);
            self.check_visible(def, name);
            let sig = self.cx.p.fns.get(&def);
            if sig.is_some_and(|s| !s.has_self) {
                self.diags.push(Diag::error("E0112", name.span, format!("`{0}` takes no `self`; call it as `{1}.{0}(..)`", name.sym, self.show(t))));
                self.check_args_loosely(args);
                return self.error(span);
            }
            self.items_wanted = items;
            return self.call(f.target, Some(f.recv), targs, args, want, span, name.span);
        }
        if let Some((d, targs2)) = self.see_through(t).as_adt()
            && let Some(a) = self.cx.p.adts.get(&d)
            && !a.is_enum
            && let Some(i) = self.place_of(d, &a.variants[0].fields, name.sym, |f| f.name)
        {
            let ty = a.variants[0].fields[i as usize].ty.subst(targs2);
            if matches!(ty.kind(), TyKind::Fn(_)) {
                self.cx.note(name, crate::uses::Meaning::Field(d, 0, i));
                let ty = self.settled_later(ty, span);
                let f = self.push(ExprKind::Field(r, i as u32), ty, span);
                return self.call_value(f, args, want, span);
            }
        }
        if name.sym == sym::LEN && args.is_empty() && targs.is_empty() && self.has_len(t) {
            return self.member(r, name, want, span);
        }
        let t = self.shallow_ty(r);
        if !self.is_older_member(e, recv, t, name, &self.ast.args[args]) {
            self.no_member(t, name, false, Some(args.len()));
        }
        self.check_args_loosely(args);
        self.error(span)
    }
    pub fn check_internal(&mut self, def: DefId, name: ast::Ident) -> bool {
        let hidden = !self.cx.may_use(def, self.owner);
        if hidden {
            self.diags.push(self.cx.internal(def, name));
        }
        hidden
    }
    pub fn check_visible(&mut self, def: DefId, name: ast::Ident) {
        if self.check_internal(def, name) {
            return;
        }
        let d = &self.cx.p.defs[def];
        if !d.is_pub && self.cx.module_of(def) != self.cx.scopes[self.scope].module {
            let m = self.cx.p.path(self.cx.module_of(def));
            let found = Diag::error("E0103", name.span, format!("`{}` is private to module `{m}`", name.sym));
            self.diags.push(if self.cx.is_edited_here(def) { found.label(d.span, "add `pub` here to use it from other modules") } else { found });
        }
    }
    pub fn check_args_loosely(&mut self, args: List<ast::Arg>) {
        for a in &self.ast.args[args] {
            match self.ast.exprs[a.value].kind {
                ast::ExprKind::Closure { params, owned, .. } => {
                    let params: Vec<(Mode, Ty)> = self.ast.closure_params[params].iter().map(|_| (Mode::Read, Ty::ERROR)).collect();
                    let TyKind::Fn(unknown) = Ty::func(if owned { FnKind::Owned } else { FnKind::Many }, &params, Ty::ERROR, &[], &[]).kind() else { unreachable!() };
                    let known = self.diags.len();
                    self.closure(a.value, Some(unknown), None);
                    let found = self.diags.split_off(known);
                    self.diags.extend(found.into_iter().filter(|d| matches!(d.code, "E0100" | "E0101" | "E0103" | "E0110" | "E0111")));
                }
                _ if self.is_interp(a.value) => _ = self.scratch_interp(a.value, NO),
                _ => _ = self.expr(a.value, NO),
            }
        }
    }
}
