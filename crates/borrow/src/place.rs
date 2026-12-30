use crate::check::{Access, Checker, Place, Reach};
use crate::token::Token;
use crate::flow;
use crate::path::{Path, Step};
use crate::sets::Set;
use crate::state::Val;
use crate::token::NOWHERE;
use dream_thir::order::{self, Turn};
use dream_sema::owned;
use dream_thir::*;

impl<'a> Checker<'a> {
    pub fn is_place(&self, e: ExprId) -> bool {
        match self.b.exprs[e].kind {
            ExprKind::Local(_) => true,
            ExprKind::Const(..) | ExprKind::Comptime(_) => !self.is_copy(self.ty(e)),
            ExprKind::Field(b, _) => self.is_place(b) || self.gives_a_place(b) || is_view(self.ty(b)),
            ExprKind::Index(b, _) | ExprKind::Slice { base: b, .. } => self.is_place(b) || self.gives_a_place(b) || matches!(self.ty(b).kind(), TyKind::Slice(_) | TyKind::Str | TyKind::View(_)),
            ExprKind::Coerce(Coercion::Through, _) => true,
            ExprKind::Coerce(c, b) => self.reborrows(c, e, b) && self.is_place(b),
            _ => false,
        }
    }
    pub fn gives_a_place(&self, e: ExprId) -> bool {
        matches!(self.ty(e).kind(), TyKind::MutRef(t) if !matches!(t.kind(), TyKind::Slice(_))) && !matches!(self.b.exprs[e].kind, ExprKind::Intrinsic { op: Intrinsic::RefPlace, .. })
    }
    pub fn reborrows(&self, c: Coercion, e: ExprId, b: ExprId) -> bool {
        !matches!(c, Coercion::StrToString | Coercion::SliceToVec) && self.lends_place(c, e, b)
    }
    fn lends_place(&self, c: Coercion, e: ExprId, b: ExprId) -> bool {
        if c == Coercion::Behind {
            return !is_view(self.ty(b));
        }
        if matches!(c, Coercion::ToMut | Coercion::Through) {
            return false;
        }
        matches!(c, Coercion::ArrayToSlice | Coercion::VecToSlice | Coercion::StringToStr) || is_view(self.ty(e)) != is_view(self.ty(b)) && c != Coercion::NeverToAny
    }

    pub fn place(&mut self, e: ExprId) -> Place {
        match self.b.exprs[e].kind {
            ExprKind::Local(l) => self.local_place(l, e),
            ExprKind::Const(..) => {
                self.check_what_a_constant_keeps(e);
                self.static_place(e)
            }
            ExprKind::Comptime(x) => {
                self.at_compile_time(x);
                self.static_place(e)
            }
            ExprKind::Field(b, i) => {
                let base = self.place_or_temp(b);
                let base = self.through_view(base, b);
                let mut pl = self.step(&base, Step::Field(i));
                pl.expr = e;
                if self.field_is_mut_ref(b, i) && !matches!(self.ty(e).kind(), TyKind::MutRef(_)) {
                    pl.lent = self.union(pl.lent, base.val.top);
                    pl.val = self.inside(pl.val, self.ty(e));
                    pl.behind = true;
                    pl.sliced = matches!(self.ty(e).kind(), TyKind::Slice(_));
                    if base.reach != Reach::Shared || self.is_self_place(&base) {
                        pl.reach = Reach::Exclusive;
                    }
                }
                if self.is_lasting(self.ty(b), 0, i) {
                    (pl.val, pl.lasting) = (Val::NONE, true);
                }
                let stored = self.field_type(b, i);
                if matches!(stored.map(|t| t.kind()), Some(TyKind::Ptr(_))) {
                    pl.val.top = self.union(pl.val.top, pl.val.owned);
                }
                pl.viewed = is_view(self.ty(e)) && !stored.is_some_and(is_view);
                pl
            }
            ExprKind::Index(b, i) => {
                let at = self.constant(i);
                let base = self.indexed(e);
                let mut pl = self.step(&base, Step::Index(at));
                pl.expr = e;
                pl.viewed = is_view(self.ty(e)) && !matches!(self.ty(b).kind(), TyKind::Slice(x) | TyKind::Array(x, _) if is_view(x));
                pl
            }
            ExprKind::Slice { lo, .. } => {
                let first = if lo.is_some() { self.constant(lo) } else { Some(0) };
                let mut pl = self.indexed(e);
                pl.expr = e;
                pl.sliced = true;
                pl.skipped = pl.skipped.zip(first).and_then(|(a, b)| a.checked_add(b));
                pl
            }
            ExprKind::Coerce(Coercion::Behind, b) if !is_view(self.ty(b)) => {
                self.check_starts_behind(self.ty(b), self.ty(e), self.span(b));
                self.check_slices_behind(self.ty(b), self.ty(e), b);
                let mut pl = self.place_or_temp(b);
                (pl.viewed, pl.expr) = (is_view(self.ty(e)), e);
                if !pl.behind && !self.ty(e).is_lent_behind() {
                    let here = self.kept_in_function(e, b);
                    pl.lent = self.union(pl.lent, here);
                }
                pl
            }
            ExprKind::Coerce(Coercion::Through, b) if self.is_place(b) => {
                let base = self.place(b);
                let val = self.inside(base.val, self.ty(e));
                let reach = if base.reach == Reach::Shared { Reach::Shared } else { Reach::Exclusive };
                Place { lent: self.union(base.lent, base.val.top), val, reach, behind: true, sliced: matches!(self.ty(e).kind(), TyKind::Slice(_)), expr: e, ..base }
            }
            ExprKind::Coerce(Coercion::Through, b) => {
                let sliced = matches!(self.ty(e).kind(), TyKind::Slice(_));
                Place { sliced, expr: e, ..self.given_place(b) }
            }
            ExprKind::Coerce(c, b) if self.reborrows(c, e, b) => {
                if is_view(self.ty(b)) && !is_view(self.ty(e)) && !matches!(self.ty(e).kind(), TyKind::Slice(_) | TyKind::Str) {
                    let pl = self.place_or_temp(b);
                    self.through_view(pl, b)
                } else if is_view(self.ty(e)) && !is_view(self.ty(b)) {
                    let mut pl = self.place_or_temp(b);
                    (pl.viewed, pl.expr) = (true, e);
                    pl
                } else {
                    let mut pl = self.elements(e);
                    pl.expr = e;
                    pl
                }
            }
            _ => self.temp(e),
        }
    }
    pub fn kept_in_function(&mut self, e: ExprId, b: ExprId) -> Set {
        if dream_sema::any::widens(content_of(self.ty(b)), content_of(self.ty(e))) {
            return Set::EMPTY;
        }
        let root = self.temp_root(e, false);
        let site = self.span(b);
        self.token(Token::Loan { root, path: Path::ROOT, exclusive: false, site, within: self.closure_run() })
    }
    fn constant(&self, e: ExprId) -> Option<u64> {
        if let ExprKind::Int(n) = self.b.exprs[e].kind { u64::try_from(n).ok() } else { None }
    }
    fn indexed(&mut self, e: ExprId) -> Place {
        order::turns(self.b, e, &mut |_, turn, x| {
            if turn == Turn::Elements {
                let pl = self.elements(x);
                self.hold_address(pl, Mode::Read, pl.expr);
            } else {
                self.read(x);
            }
        });
        let op = self.pending.pop().unwrap();
        self.check_operand(&op);
        op.place.unwrap()
    }
    fn is_self_place(&self, pl: &Place) -> bool {
        pl.root != NOWHERE && self.is_body_local(pl.root) && self.is_handler_self(LocalId(pl.root))
    }

    fn local_place(&mut self, l: LocalId, e: ExprId) -> Place {
        let c = self.s.state.cells[l.0 as usize];
        let reach = match self.b.locals[l].kind {
            LocalKind::Param(Mode::Read) if self.is_a_copy_in_a_closure(l) => Reach::Owned,
            LocalKind::Param(Mode::Read) | LocalKind::Borrow | LocalKind::Result | LocalKind::Quant => Reach::Shared,
            LocalKind::Param(Mode::Mut) | LocalKind::MutBorrow => Reach::Exclusive,
            LocalKind::Param(Mode::Move) | LocalKind::Var => Reach::Owned,
        };
        Place { root: l.0, path: Path::ROOT, skipped: Some(0), lent: c.place, val: c.val, reach, behind: false, viewed: false, sliced: self.is_sliced(l), lasting: false, expr: e }
    }
    pub fn place_or_temp(&mut self, e: ExprId) -> Place {
        let projection = matches!(self.b.exprs[e].kind, ExprKind::Field(..) | ExprKind::Index(..) | ExprKind::Slice { .. });
        let leads_to_the_pointer = matches!(self.b.exprs[e].kind, ExprKind::Coerce(c, b) if b == self.addressed && self.reborrows(c, e, b));
        if projection || leads_to_the_pointer || self.is_place(e) {
            self.place(e)
        } else if self.is_static(e) {
            self.check_what_a_constant_keeps(e);
            self.static_place(e)
        } else if self.addressed == e
            && let ExprKind::Intrinsic { args, .. } = self.b.exprs[e].kind
        {
            let pointer = self.read(self.b.expr_lists[args][0]);
            Place { reach: Reach::Exclusive, ..self.pointee(pointer, self.ty(e), e) }
        } else if self.gives_a_place(e) {
            self.given_place(e)
        } else {
            self.temp(e)
        }
    }
    pub fn addressed_through_a_pointer(&self, mut e: ExprId) -> ExprId {
        while let ExprKind::Field(b, _) | ExprKind::Index(b, _) | ExprKind::Coerce(_, b) = self.b.exprs[e].kind {
            e = b;
        }
        let lends = match self.b.exprs[e].kind {
            ExprKind::Intrinsic { op: Intrinsic::PtrPeek, .. } => true,
            ExprKind::Intrinsic { op: Intrinsic::PtrLoad, .. } => matches!(self.ty(e).kind(), TyKind::MutRef(_) | TyKind::View(_)),
            _ => false,
        };
        if lends { e } else { ExprId::NONE }
    }
    fn given_place(&mut self, e: ExprId) -> Place {
        let given = self.expr(e);
        if self.has_no_origin(given.top) {
            self.of_no_origin.insert(e.0 as usize);
        }
        let given = if self.reach && given.is_none() { Val { top: self.places_known_here(), ..given } } else { given };
        let val = self.inside(Val { owned: Set::EMPTY, ..given }, self.ty(e));
        Place { root: NOWHERE, path: Path::ROOT, skipped: Some(0), lent: given.top, val: Val { home: given.home, ..val }, reach: Reach::Exclusive, behind: true, viewed: false, sliced: false, lasting: false, expr: e }
    }
    fn static_place(&self, e: ExprId) -> Place {
        Place { root: NOWHERE, path: Path::ROOT, skipped: Some(0), lent: Set::EMPTY, val: Val::NONE, reach: Reach::Shared, behind: false, viewed: false, sliced: false, lasting: false, expr: e }
    }
    fn is_static(&self, e: ExprId) -> bool {
        match self.b.exprs[e].kind {
            ExprKind::Const(..) => true,
            ExprKind::Array(l) => l.is_empty(),
            _ => false,
        }
    }
    pub fn temp(&mut self, e: ExprId) -> Place {
        let val = self.expr(e);
        if self.reach && self.is_linear(self.ty(e)) {
            self.report_dropped(e);
        }
        self.temp_place(e, val)
    }
    pub fn temp_place(&mut self, e: ExprId, val: Val) -> Place {
        let root = self.temp_root(e, false);
        self.held_at(root, val, e)
    }
    pub fn item_place(&mut self, iter: ExprId, val: Val) -> Place {
        let tokens = &mut self.s.tokens;
        let root = *self.items.entry(iter).or_insert_with(|| tokens.new_root());
        self.locals.push(root);
        self.held_at(root, val, iter)
    }
    fn held_at(&self, root: u32, val: Val, e: ExprId) -> Place {
        Place { root, path: Path::ROOT, skipped: Some(0), lent: Set::EMPTY, val, reach: Reach::Owned, behind: false, viewed: false, sliced: false, lasting: false, expr: e }
    }
    fn is_handed_in(&self, t: Ty) -> bool {
        matches!(t.kind(), TyKind::Param(i, _) if i < 64 && self.flow.is_some_and(|f| f.fresh >> i & 1 == 0))
    }
    pub fn pointee(&mut self, pointer: Val, t: Ty, e: ExprId) -> Place {
        let mut val = self.inside(Val { owned: Set::EMPTY, ..pointer }, t);
        if self.is_handed_in(content_of(t)) {
            let tokens = &self.s.tokens;
            val.top = self.s.sets.filter(val.deep, |t| !matches!(tokens.all[t as usize], Token::Param { slot, .. } if slot as usize == flow::OWNED));
            val.deep = val.top;
        }
        Place { root: NOWHERE, path: Path::ROOT, skipped: Some(0), lent: pointer.top, val, reach: Reach::Shared, behind: true, viewed: true, sliced: false, lasting: false, expr: e }
    }
    pub fn through_view(&mut self, pl: Place, e: ExprId) -> Place {
        let pl = if pl.reach == Reach::Owned && crate::pattern::is_lent(self.ty(e)) { Place { reach: Reach::Exclusive, ..pl } } else { pl };
        if pl.viewed || !is_view(self.ty(e)) {
            return pl;
        }
        self.access(&pl, Access::Read, self.span(e));
        self.pointee(pl.val, self.ty(e), e)
    }

    pub fn elements(&mut self, e: ExprId) -> Place {
        let pl = self.elements_of(e);
        Place { sliced: matches!(self.ty(e).kind(), TyKind::Slice(_) | TyKind::Str), ..pl }
    }
    pub fn at_compile_time(&mut self, e: ExprId) {
        let was = std::mem::replace(&mut self.lasts_forever, true);
        self.expr(e);
        self.lasts_forever = was;
    }
    fn owner_of(&self, mut e: ExprId) -> ExprId {
        while !self.temps.contains_key(&e) {
            e = match self.b.exprs[e].kind {
                ExprKind::Field(x, _) | ExprKind::Index(x, _) | ExprKind::Slice { base: x, .. } | ExprKind::Coerce(_, x) => x,
                _ => break,
            };
        }
        e
    }
    fn elements_of(&mut self, e: ExprId) -> Place {
        match (self.b.exprs[e].kind, self.ty(e).kind()) {
            (ExprKind::Coerce(c @ (Coercion::VecToSlice | Coercion::StringToStr | Coercion::ArrayToSlice), b), _) => {
                let mut pl = self.place_or_temp(b);
                if c != Coercion::ArrayToSlice && self.temps.get(&self.owner_of(b)) == Some(&pl.root) {
                    if self.lasts_forever {
                        (pl.root, pl.reach) = (NOWHERE, Reach::Exclusive);
                    } else {
                        self.shown_behind.insert(pl.root);
                    }
                }
                let mut pl = self.through_view(pl, b);
                if c != Coercion::ArrayToSlice {
                    pl.val = self.behind(pl.val);
                    pl.behind = true;
                }
                pl.viewed = false;
                pl
            }
            (ExprKind::Slice { .. } | ExprKind::Coerce(Coercion::Through, _), _) => self.place(e),
            (ExprKind::Local(l), TyKind::Slice(_)) if self.is_sliced(l) => {
                let mut pl = self.local_place(l, e);
                pl.val = self.inside(pl.val, self.ty(e));
                pl.behind = true;
                pl
            }
            (ExprKind::Field(b, i), TyKind::Slice(_)) if self.field_is_mut_ref(b, i) => {
                let mut pl = self.place(e);
                pl.val = self.inside(pl.val, self.ty(e));
                pl
            }
            (_, TyKind::Slice(_) | TyKind::Str) => {
                let v = self.read(e);
                let mut pl = self.pointee(v, self.ty(e), e);
                pl.viewed = false;
                pl
            }
            _ => {
                let pl = self.place_or_temp(e);
                self.through_view(pl, e)
            }
        }
    }
    pub fn element_place(&mut self, iter: ExprId) -> Place {
        let pl = self.elements(iter);
        if matches!(self.ty(iter).kind(), TyKind::Adt(..)) {
            let val = self.behind(pl.val);
            return Place { val, behind: true, ..pl };
        }
        pl
    }

    pub fn field_type(&self, b: ExprId, i: u32) -> Option<Ty> {
        let mut t = self.ty(b);
        while let TyKind::View(x) | TyKind::MutRef(x) = t.kind() {
            t = x;
        }
        match t.kind() {
            TyKind::Adt(d, args) => self.p.adts.get(&d)?.variants.first()?.fields.get(i as usize).map(|f| f.ty.subst(args)),
            TyKind::Tuple(ts) => ts.get(i as usize).copied(),
            _ => None,
        }
    }
    pub fn field_of(&self, mut t: Ty, variant: u32, i: u32) -> Option<&'a Field> {
        while let TyKind::View(x) | TyKind::MutRef(x) = t.kind() {
            t = x;
        }
        self.p.adts.get(&t.as_adt()?.0)?.variants.get(variant as usize)?.fields.get(i as usize)
    }
    pub fn is_lasting(&self, t: Ty, variant: u32, i: u32) -> bool {
        self.lasting_field(t, variant, i).is_some()
    }
    pub fn lasting_field(&self, mut holder: Ty, variant: u32, i: u32) -> Option<owned::Field> {
        let span = self.field_of(holder, variant, i).filter(|f| f.lasting)?.span;
        while let TyKind::View(x) | TyKind::MutRef(x) = holder.kind() {
            holder = x;
        }
        Some(owned::Field { holder, variant, index: i, span })
    }
    pub fn field_is_mut_ref(&self, b: ExprId, i: u32) -> bool {
        matches!(self.field_type(b, i).map(|t| t.kind()), Some(TyKind::MutRef(_)))
    }
    pub fn exclusive_slice(&self, e: ExprId) -> bool {
        matches!(self.ty(e).kind(), TyKind::Slice(_))
            && match self.b.exprs[e].kind {
                ExprKind::Local(l) => self.is_sliced(l),
                ExprKind::Field(b, i) => self.field_is_mut_ref(b, i),
                _ => false,
            }
    }

    pub fn load(&mut self, pl: &Place, e: ExprId) -> Val {
        let t = self.ty(e);
        let kept_there = t == Ty::STR && matches!(self.b.exprs[e].kind, ExprKind::Coerce(Coercion::Through, _));
        let elements = !kept_there && matches!(self.b.exprs[e].kind, ExprKind::Slice { .. } | ExprKind::Coerce(..)) && matches!(t.kind(), TyKind::Slice(_) | TyKind::Str);
        if pl.viewed && is_view(t) || elements || is_view(t) && matches!(self.b.exprs[e].kind, ExprKind::Coerce(..)) {
            let v = self.as_view(pl, content_of(t), false);
            return self.mask(v, t);
        }
        if self.exclusive_slice(e) {
            let val = self.inside(pl.val, t);
            return self.as_view(&Place { val, ..*pl }, content_of(t), false);
        }
        self.mask(pl.val, t)
    }
}

pub fn element_of(t: Ty) -> Option<Ty> {
    match t.kind() {
        TyKind::View(x) | TyKind::MutRef(x) => element_of(x),
        TyKind::Slice(x) | TyKind::Array(x, _) => Some(x),
        TyKind::Adt(_, &[x]) => Some(x),
        _ => None,
    }
}
pub fn is_view(t: Ty) -> bool {
    matches!(t.kind(), TyKind::View(_))
}
pub fn content_of(t: Ty) -> Ty {
    match t.kind() {
        TyKind::Slice(x) | TyKind::View(x) | TyKind::MutRef(x) | TyKind::Ptr(x) => x,
        _ => t,
    }
}
