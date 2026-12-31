use crate::check::{Access, Checker, Place, Reach};
use crate::path::{Path, Step};
use crate::place::{content_of, is_view};
use crate::props;
use crate::regions::VARIANT;
use crate::sets::Set;
use crate::state::{Cell, Val};
use crate::token::NOWHERE;
use dream_thir::*;

pub fn is_lent(t: Ty) -> bool {
    matches!(t.kind(), TyKind::MutRef(_))
}

impl<'a> Checker<'a> {
    pub fn bind(&mut self, pat: PatId, pl: Place, owned: bool) {
        let q = self.b.pats[pat];
        match q.kind {
            PatKind::Error | PatKind::Lit(_) | PatKind::Range { .. } => {}
            PatKind::Wild => {
                if owned && self.reach && self.is_linear(q.ty) {
                    self.report_ignored(q.span, q.ty);
                }
            }
            PatKind::Bind { local, sub } => {
                self.bind_local(pat, local, &pl, owned);
                if sub.is_some() {
                    self.bound.iter_mut().filter(|b| **b == local.0).for_each(|b| *b = NOWHERE);
                    let taken = owned && !self.is_copy(q.ty) && self.b.locals[local].kind == LocalKind::Var;
                    let borrows = matches!(self.b.locals[local].kind, LocalKind::Borrow | LocalKind::MutBorrow);
                    let from = if taken {
                        self.capture_place(local)
                    } else if pl.root == NOWHERE && borrows {
                        Place { root: local.0, path: Path::ROOT, skipped: Some(0), lent: self.s.state.cells[local.0 as usize].place, behind: true, ..pl }
                    } else {
                        pl
                    };
                    self.bind(sub, from, owned && !taken);
                }
                self.bound.push(local.0);
            }
            PatKind::Variant { variant, fields } => {
                let inner = self.opened(pl, q.ty);
                self.a_step_in(VARIANT | variant, |c| c.bind_fields(&inner, q, variant, fields, owned));
            }
            PatKind::Struct { fields } => {
                let inner = self.opened(pl, q.ty);
                self.bind_fields(&inner, q, 0, fields, owned);
            }
            PatKind::Tuple(l) => {
                let inner = self.opened(pl, q.ty);
                let pointers = if pl.path.is_root() && pl.expr.is_some() && self.ty(pl.expr) == q.ty { self.pointers_in.get(&pl.expr).cloned() } else { None };
                for (i, x) in self.b.pat_lists[l].iter().enumerate() {
                    let part = self.step(&inner, Step::Field(i as u32));
                    let stored = self.stored_part(q.ty, i);
                    let mut part = self.behind_a_place(part, inner.val, stored, owned);
                    if let Some(v) = pointers.as_ref().and_then(|all| all.get(i)).filter(|_| matches!(self.b.pats[*x].ty.kind(), TyKind::Ptr(_))) {
                        part.val = *v;
                    }
                    self.a_step_in(i as u32, |c| c.bind(*x, part, owned && !stored.is_some_and(is_lent)));
                }
            }
            PatKind::ErrorCase { pat, .. } => self.bind(pat, pl, owned),
            PatKind::Seq { before, rest, has_rest, after } => {
                let base = self.pattern_elements(pl, q.ty);
                let by_value = owned && matches!(q.ty.kind(), TyKind::Array(..));
                if by_value && has_rest && self.reach && self.is_linear(q.ty) {
                    self.check_elements_consumed(q, (before.len + after.len) as u64);
                }
                let first = self.bound.len();
                for (i, x) in self.b.pat_lists[before].iter().enumerate() {
                    let part = self.step(&base, Step::Index(Some(i as u64)));
                    self.bind(*x, part, by_value);
                }
                let outer = self.apart;
                self.apart = outer.min(first);
                for x in &self.b.pat_lists[after] {
                    let part = self.step(&base, Step::Index(None));
                    self.bind(*x, part, by_value);
                }
                self.apart = outer;
                if rest.is_some()
                    && let Pat { kind: PatKind::Bind { local, .. }, ty, .. } = self.b.pats[rest]
                    && matches!(ty.kind(), TyKind::Array(..))
                    && self.b.locals[local].kind != LocalKind::MutBorrow
                {
                    let part = self.step(&base, Step::Index(None));
                    self.bind(rest, part, by_value);
                } else if rest.is_some() {
                    self.bind_rest(rest, &base);
                }
            }
            PatKind::IterSeq { items, next } => {
                self.check_starts(next, u64::MAX, q.span);
                if let Callee::Fn { def: f, args } | Callee::Trait { method: f, args, .. } = next {
                    let taken = self.p.fns[&f].ret.subst(args);
                    if self.reach && self.is_linear(taken) {
                        self.report_items_lost(q.span, taken);
                    }
                }
                let given = self.item_given_by(q.ty);
                for x in &self.b.pat_lists[items] {
                    let val = self.items_for(*x, pl.val, q.ty);
                    let item = self.behind_a_place(Place { val, ..pl }, val, given, true);
                    self.bind(*x, item, !given.is_some_and(is_lent));
                }
            }
            PatKind::Or(l) => {
                let (joining, apart, first) = (self.joining, self.apart, self.bound.len());
                for x in &self.b.pat_lists[l] {
                    self.bind(*x, pl, owned);
                    self.joining = true;
                    self.apart = apart.min(first);
                }
                (self.joining, self.apart) = (joining, apart);
            }
        }
    }
    fn opened(&mut self, pl: Place, t: Ty) -> Place {
        if is_view(t) && !pl.viewed { self.pointee(pl.val, t, pl.expr) } else { pl }
    }
    fn pattern_elements(&mut self, pl: Place, t: Ty) -> Place {
        match t.kind() {
            TyKind::Slice(_) | TyKind::Str if pl.sliced => {
                let val = self.inside(pl.val, t);
                Place { val, behind: true, viewed: false, ..pl }
            }
            TyKind::Slice(_) | TyKind::Str => {
                let p = self.pointee(pl.val, t, pl.expr);
                Place { viewed: false, ..p }
            }
            TyKind::View(x) => {
                let p = self.opened(pl, t);
                self.pattern_elements(Place { viewed: false, ..p }, x)
            }
            TyKind::Adt(..) => {
                let val = self.behind(pl.val);
                Place { val, behind: true, ..pl }
            }
            _ => pl,
        }
    }
    fn bind_rest(&mut self, rest: PatId, base: &Place) {
        let q = self.b.pats[rest];
        let view = self.as_view(base, content_of(q.ty), base.reach == Reach::Exclusive);
        match q.kind {
            PatKind::Bind { local, .. } => {
                let borrowed = self.b.locals[local].kind == LocalKind::MutBorrow;
                if borrowed {
                    self.sliced.insert(local.0 as usize);
                }
                let cell = if borrowed { Cell { place: view.top, val: Val { deep: view.deep, home: view.home, beside: view.beside, ..Val::NONE }, ..Cell::default() } } else { Cell { val: view, ..Cell::default() } };
                self.declare(local, cell);
            }
            PatKind::Wild => {}
            _ => {
                let pl = Place { root: NOWHERE, path: Path::ROOT, skipped: Some(0), lent: view.top, val: view, reach: Reach::Shared, behind: true, viewed: false, sliced: false, lasting: false, expr: base.expr };
                self.bind(rest, pl, false);
            }
        }
    }

    fn bind_fields(&mut self, pl: &Place, q: Pat, variant: u32, fields: dream_base::List<(u32, PatId)>, owned: bool) {
        let list = &self.b.field_pats[fields];
        for (i, x) in list {
            let mut part = self.step(pl, Step::Field(*i));
            let stored = self.stored_field(q.ty, variant, *i);
            part = self.behind_a_place(part, pl.val, stored, owned);
            if self.is_lasting(q.ty, variant, *i) {
                (part.val, part.lasting) = (Val::NONE, true);
            }
            if let Some(TyKind::Ptr(_)) = stored.map(|t| t.kind()) {
                part.val.top = self.union(part.val.top, part.val.owned);
            }
            part.viewed = is_view(self.b.pats[*x].ty) && !stored.is_some_and(is_view);
            self.a_step_in(*i, |c| c.bind(*x, part, owned && !stored.is_some_and(is_lent)));
        }
        if owned && self.reach && self.is_linear(q.ty) {
            self.check_fields_consumed(q, variant, list);
        }
    }
    pub fn behind_a_place(&mut self, part: Place, whole: Val, stored: Option<Ty>, owned: bool) -> Place {
        let Some(TyKind::MutRef(t)) = stored.map(|t| t.kind()) else { return part };
        let val = self.inside(part.val, t);
        let sliced = matches!(t.kind(), TyKind::Slice(_));
        if owned {
            let kept = if self.copies_owners(t) { self.regions(val.owned) } else { Set::EMPTY };
            return Place { root: NOWHERE, path: Path::ROOT, skipped: Some(0), lent: whole.top, val: Val { owned: kept, ..val }, reach: Reach::Exclusive, behind: true, viewed: false, sliced, lasting: false, expr: part.expr };
        }
        Place { lent: self.union(part.lent, whole.top), val, behind: true, sliced: sliced || part.sliced, ..part }
    }
    fn stored_part(&self, t: Ty, i: usize) -> Option<Ty> {
        let mut t = t;
        while let TyKind::View(x) | TyKind::MutRef(x) = t.kind() {
            t = x;
        }
        if let TyKind::Tuple(all) = t.kind() { all.get(i).copied() } else { None }
    }
    fn stored_field(&self, t: Ty, variant: u32, i: u32) -> Option<Ty> {
        let mut t = t;
        while let TyKind::View(x) | TyKind::MutRef(x) = t.kind() {
            t = x;
        }
        let (d, args) = t.as_adt()?;
        Some(self.p.adts.get(&d)?.variants.get(variant as usize)?.fields.get(i as usize)?.ty.subst(args))
    }
    fn check_fields_consumed(&mut self, q: Pat, variant: u32, list: &[(u32, PatId)]) {
        let Some((d, args)) = q.ty.as_adt() else { return };
        let Some(v) = self.p.adts.get(&d).and_then(|a| a.variants.get(variant as usize)) else { return };
        for (i, f) in v.fields.iter().enumerate() {
            let t = f.ty.subst(args);
            if !list.iter().any(|x| x.0 == i as u32) && self.is_linear(t) {
                self.report_field_ignored(q.span, f.name, t);
            }
        }
    }

    fn check_elements_consumed(&mut self, q: Pat, named: u64) {
        let TyKind::Array(t, n) = q.ty.kind() else { return };
        if n.as_const().is_none_or(|n| n > named as i128) {
            self.report_elements_ignored(q.span, t);
        }
    }

    fn bind_local(&mut self, pat: PatId, l: LocalId, pl: &Place, owned: bool) {
        let local = &self.b.locals[l];
        let (t, span) = (local.ty, self.b.pats[pat].span);
        let cell = match local.kind {
            LocalKind::Borrow => Cell { place: self.borrow(pl, false), val: self.mask(pl.val, t), ..Cell::default() },
            LocalKind::MutBorrow => {
                self.access(pl, Access::Borrow, span);
                let mut val = pl.val;
                if pl.lasting && !self.reported.contains(&("E0507", self.span(pl.expr))) {
                    self.report_lasting_lent(local.name.to_string(), span);
                }
                let pl = &Place { lasting: false, ..*pl };
                if pl.reach == Reach::Shared && self.reach {
                    self.report_immutable(pl, pl.expr);
                }
                if pl.sliced {
                    self.sliced.insert(l.0 as usize);
                    val = Val { top: crate::sets::Set::EMPTY, deep: self.kept_behind(val, content_of(t)), ..val };
                }
                let is_named = self.name_of_a_place(l, pl);
                let place = self.borrow(pl, true);
                if !is_named {
                    self.name_of_what_a_call_gives(l, pl, place);
                }
                Cell { place, val: self.mask(val, t), ..Cell::default() }
            }
            _ => {
                let val = if is_view(t) && pl.viewed {
                    let v = self.as_view(pl, content_of(t), false);
                    self.mask(v, t)
                } else if pl.sliced {
                    let val = self.inside(pl.val, t);
                    self.as_view(&Place { val, ..*pl }, content_of(t), false)
                } else if owned || self.is_copy(t) {
                    let v = self.mask(pl.val, t);
                    if self.props(t) & props::ITERATOR != 0 { v } else { self.only_what_fits(v, t) }
                } else {
                    self.note_emptying(pl);
                    let val = self.move_out(pl, t, span);
                    if let Some(homes) = self.homes.as_mut() {
                        homes.moving = false;
                    }
                    val
                };
                Cell { val, ..Cell::default() }
            }
        };
        self.declare(l, cell);
    }
}
