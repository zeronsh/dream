use crate::call::Operand;
use crate::cx::{Cx, OwnHeap, Returning, Told};
use crate::fx::*;
use crate::layout::Lay;
use crate::scan::Until;
use crate::ssa::*;
use crate::turns::Owns;
use dream_base::{Diag, Span};
use dream_borrow::Whose;
use dream_ir::{Global, Inst, Mem, Value};
use dream_thir::*;

const TABLE_BYTES: u64 = 8192 * 16 + 16;
const MAKER_WORD: i32 = 161;
const SHARES_WORD: i32 = 162;

#[derive(Clone, Copy)]
pub enum Kept {
    Made { heap: Value, size: Value },
    Other,
}

impl Cx<'_> {
    fn lasts(&self, t: Ty, open: &mut Vec<Ty>) -> Option<Ty> {
        if self.owns(t) == Owns::Nothing || open.contains(&t) || open.len() > 60 {
            return None;
        }
        open.push(t);
        match t.kind() {
            TyKind::Array(x, _) => self.lasts(x, open),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().find_map(|t| self.lasts(*t, open)),
            TyKind::Adt(d, args) => {
                let lang = &self.lang;
                let a = self.p.adts.get(&d)?;
                if d == lang.string || a.linear {
                    return None;
                }
                if [lang.vec, lang.map, lang.deque].contains(&d) || self.p.gives_back.get(&d).is_some() {
                    return args.iter().find_map(|t| self.lasts(*t, open));
                }
                if self.is_a_handle_of_its_own(d, t) {
                    return a.variants.iter().flat_map(|v| &v.fields).any(|f| matches!(f.ty.kind(), TyKind::Ptr(_))).then_some(t);
                }
                a.variants.iter().flat_map(|v| &v.fields).find_map(|f| self.lasts(self.mono(f.ty, args), open))
            }
            _ => None,
        }
    }
    fn shows_what_it_does_not_own(&self, t: Ty, open: &mut Vec<Ty>) -> bool {
        if open.contains(&t) || open.len() > 60 {
            return false;
        }
        open.push(t);
        match t.kind() {
            TyKind::Str | TyKind::Slice(_) | TyKind::View(_) => true,
            TyKind::Array(x, _) => self.shows_what_it_does_not_own(x, open),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().any(|t| self.shows_what_it_does_not_own(*t, open)),
            TyKind::Adt(d, args) => {
                let Some(a) = self.p.adts.get(&d) else { return false };
                let own = |t: Ty| matches!(self.mono(t, args).kind(), TyKind::Adt(d, _) if self.p.gives_back.contains_key(&d));
                if self.p.gives_back.contains_key(&d) || a.variants.iter().flat_map(|v| &v.fields).any(|f| own(f.ty)) {
                    return false;
                }
                args.iter().any(|t| self.shows_what_it_does_not_own(*t, open)) || a.variants.iter().flat_map(|v| &v.fields).any(|f| self.shows_what_it_does_not_own(self.mono(f.ty, args), open))
            }
            _ => false,
        }
    }
}

impl<'a> Cx<'a> {
    fn may_be_a_text(&self, t: Ty) -> bool {
        let TyKind::Adt(d, _) = t.kind() else { return false };
        self.p.is_std(d) && self.owns(t) != Owns::Nothing && self.p.adts.get(&d).is_some_and(|a| a.is_enum && a.variants.iter().flat_map(|v| &v.fields).any(|f| f.ty == Ty::STR))
    }
    pub fn is_a_handle_of_its_own(&self, d: DefId, t: Ty) -> bool {
        d != self.lang.string && self.p.is_trusted(d) && (dream_sema::resolve::is_copy(self.p, t) || self.p.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| matches!(f.ty.kind(), TyKind::Ptr(_)))))
    }
}

impl Cx<'_> {
    pub fn may_tell_leaks(&self) -> bool {
        match self.opts.tells_leaks {
            Told::Nothing => false,
            Told::WhatStays => self.opts.returning != Returning::Never && (self.opts.heap != OwnHeap::Always || self.provides_heaps()),
            Told::WhatMayStay => true,
        }
    }
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    #[inline(always)]
    pub fn tells_leaks(&self) -> bool {
        self.may_tell_leaks && (self.tells_all() || self.alloc_of_std_takes_back() || self.frames[self.fr].out_of_reach.is_some() && self.a_heap_of_std_is_out_of_reach())
    }
    #[cold]
    fn a_heap_of_std_is_out_of_reach(&self) -> bool {
        self.out_of_reach().and_then(|r| self.cx.allocator(r)).is_some_and(|d| self.cx.p.is_std(d))
    }
    fn out_of_reach(&self) -> Option<Ty> {
        self.frames[self.fr].out_of_reach.filter(|_| self.current_alloc().is_none())
    }
    fn why_out_of_reach(&self) -> Option<String> {
        self.out_of_reach().map(|_| "the `Heap` belongs to one thread and this runs on another: write `provide Alloc = SharedHeap {}`, or send the value back".to_string())
    }
    fn is_of_the_user(&self, d: DefId) -> bool {
        !self.cx.p.is_std(d) || self.cx.p.defs[d].kind == DefKind::Test || self.cx.bodies.body(d).is_some_and(|b| b.stmts.raw.iter().any(|s| matches!(s.kind, StmtKind::Provide { service, .. } if matches!(service.kind(), TyKind::Service(d, _) if d == self.cx.lang.alloc))))
    }
    pub fn tell_kept(&mut self, span: Span, what: &str, ty: Ty) {
        if self.b.dead() || self.is_never_owned(ty) || !self.tells_leaks() || !self.is_of_the_user(self.frames[self.fr].def) {
            return;
        }
        let f = &self.frames[self.fr];
        if self.holds_nothing(ty) || self.may_be_lent_an_alloc() {
            return;
        }
        if self.cx.opts.tells_leaks == Told::WhatStays && f.info.raw.as_ref().is_some_and(|r| r.is_freed_by_hand()) {
            return;
        }
        let name = self.cx.p.defs[f.def].name;
        let why = match self.current_alloc() {
            None if self.out_of_reach().is_some() => self.why_out_of_reach().unwrap(),
            Some(record) if !self.cx.takes_single_values_back(record) => return,
            None if !self.cx.provides_heaps() => return,
            None => format!("`{name}` has no allocator to give it back to: add `needs Alloc`"),
            Some(_) if !f.info.plain => format!("`{name}` uses raw pointers, and what they have seen is not given back by itself: call `free`"),
            Some(_) => "it is not certain here that nobody else has it".to_string(),
        };
        let ty = self.cx.p.ty_str(ty);
        let head = format!("the memory of {what}, a `{ty}`, is not given back to the `Heap` before that ends");
        crate::told::tell(Diag::warning("W0526", span, head).note(why));
    }
    pub fn tells_all(&self) -> bool {
        self.cx.opts.tells_leaks == Told::WhatMayStay
    }
    fn may_be_lent_an_alloc(&self) -> bool {
        let f = &self.frames[self.fr];
        let own = self.cx.generic_count(f.def).min(f.args.len());
        !f.is_lent && self.cx.lets_go(f.def, intern_tys(&f.args[..own]))
    }
    pub fn tell_not_lent(&mut self, call: ExprId, def: DefId, is_of_this_alloc: bool) {
        let name = self.cx.p.defs[def].name;
        self.tell_dropped(call, &format!("`{name}`"), "it is not certain that all of it was made with the `Alloc` of this place", is_of_this_alloc);
    }
    pub fn tell_dropped(&mut self, call: ExprId, who: &str, why: &str, is_of_this_alloc: bool) {
        let is_heap = !is_of_this_alloc && self.an_outer_alloc_takes_back() || match self.current_alloc() {
            Some(record) => self.cx.takes_single_values_back(record),
            None => self.out_of_reach().is_some() || self.cx.provides_heaps() && !self.may_be_lent_an_alloc(),
        };
        let ExprKind::Call { args, .. } = self.kind(call) else { return };
        let is_heap = is_heap && self.body().args[args].iter().any(|a| a.mode != Mode::Read && self.holds_memory(a.value) || a.mode == Mode::Read && self.hands_memory_out(a.value) || self.is_a_callback_that_gives_memory(a.value));
        let f = &self.frames[self.fr];
        if !is_heap || !self.tells_leaks() || self.b.dead() || !self.is_of_the_user(f.def) {
            return;
        }
        let head = format!("what {who} drops here is not given back to the `Heap` before that ends");
        crate::told::tell(Diag::warning("W0526", self.body().exprs[call].span, head).note(why));
    }
    fn hands_memory_out(&mut self, e: ExprId) -> bool {
        let ty = self.type_of(e);
        self.cx.hands_memory_out(ty)
    }
    fn is_a_callback_that_gives_memory(&mut self, e: ExprId) -> bool {
        match self.type_of(e).erase_views().kind() {
            TyKind::Closure(d, id, args) if d.is_some() => {
                let c = self.cx.shape(d, id);
                [c.ret].iter().chain(&c.fails).any(|t| self.cx.owns_in_place(self.cx.mono_in_closure(d, id, *t, args)))
            }
            TyKind::Fn(f) => [f.ret].iter().chain(f.fails).any(|t| self.cx.owns_in_place(*t)),
            _ => false,
        }
    }
    fn holds_memory(&mut self, e: ExprId) -> bool {
        let ty = self.type_of(e);
        let gives = matches!(ty.kind(), TyKind::Opaque(d, args) if self.cx.owns_in_place(self.cx.item_type(d, args)));
        gives || self.cx.owns_in_place(ty) && !self.holds_nothing(ty)
    }
    fn holds_nothing(&self, ty: Ty) -> bool {
        if matches!(ty.kind(), TyKind::Opaque(..)) { !self.cx.ends(ty) } else { self.cx.holds_only_iterators_without_memory(ty) }
    }
    fn keeps_what_it_got(&self, ty: Ty, is_lent: bool) -> bool {
        let TyKind::Opaque(d, args) = ty.kind() else { return false };
        let sig = self.cx.p.sig(d);
        let holds = |t: Ty| self.cx.owns_in_place(t) && !matches!(t.kind(), TyKind::Opaque(..));
        let own = self.cx.generic_count(d).min(args.len());
        !is_lent && self.cx.lets_go(d, intern_tys(&args[..own])) || self.cx.p.is_std(d) && !self.cx.info(d).plain && !(is_lent && self.cx.roles.empties_by_and_by.contains(&d)) && sig.params.iter().any(|p| p.mode == Mode::Move && holds(self.cx.mono(p.ty, args)))
    }
    pub fn is_read_raw(&self, e: ExprId) -> bool {
        matches!(self.kind(e), ExprKind::Intrinsic { op: dream_thir::Intrinsic::PtrLoad, .. })
    }
    #[inline]
    pub fn tell_kept_temporary(&mut self, e: ExprId, l: Lay) {
        if self.frames[self.fr].info.lent.contains(e.0 as usize) && (self.tells_all() || !self.is_read_raw(e)) {
            self.tell_what_is_kept(e, l);
        }
    }
    pub fn takes_a_part(&self, pat: PatId) -> bool {
        crate::pat::binds(self.body(), pat, &mut |l| {
            let local = &self.body().locals[l];
            local.kind == LocalKind::Var && !dream_sema::resolve::is_copy(self.cx.p, local.ty)
        })
    }
    pub fn tell_left_to_nobody(&mut self, e: ExprId, l: Lay) {
        let is_shown = matches!(self.kind(e), ExprKind::Tuple(_)) || matches!(self.type_of(e).kind(), TyKind::View(_) | TyKind::MutRef(_));
        if self.tells_all() && !is_shown && !self.is_place(e) && !self.homes_here().as_ref().as_ref().is_some_and(|h| h.is_made_elsewhere(e)) {
            self.tell_what_is_kept(e, l);
        }
    }
    pub fn tell_what_is_kept(&mut self, e: ExprId, l: Lay) {
        if self.takes_apart != Some((self.fr, e)) && self.tells_leaks() && !matches!(l.ty.kind(), TyKind::Opaque(..)) && !self.only_shows(e, 0) && !self.is_held(e, l) {
            self.tell_kept(self.body().exprs[e].span, "this value", l.ty);
            if self.frames[self.fr].info.lent.contains(e.0 as usize) || self.loose_whole(e).is_some() || self.env_of_the_unnamed(e, l).is_none() {
                self.tell_kept_from_outside(e, l.ty);
            }
        }
    }
    pub fn tell_kept_from_outside(&mut self, e: ExprId, ty: Ty) {
        let is_unseen = self.tells_all() && self.cx.provides_heaps() && self.current_alloc().is_some() && !self.alloc_takes_back();
        if !is_unseen || self.b.dead() || self.is_never_owned(ty) || !self.is_of_the_user(self.frames[self.fr].def) || !self.homes_here().as_ref().as_ref().is_some_and(|h| h.is_made_elsewhere(e)) {
            return;
        }
        self.tell_from_outside(self.body().exprs[e].span, "this value", ty);
    }
    pub fn tell_from_outside(&mut self, span: Span, what: &str, ty: Ty) {
        if self.b.dead() || !self.tells_all() || !self.cx.provides_heaps() || self.holds_nothing(ty) || !self.is_of_the_user(self.frames[self.fr].def) {
            return;
        }
        let head = format!("the memory of {what}, a `{}`, is not given back to the `Heap` before that ends", self.cx.p.ty_str(ty));
        crate::told::tell(Diag::warning("W0526", span, head).note("it is made with an `Alloc` that lies outside of the one here: drop it where that one is the nearest"));
    }
    pub fn tell_dropped_from_outside(&mut self, e: ExprId, ty: Ty) {
        if !self.alloc_takes_back() {
            return self.tell_kept_from_outside(e, ty);
        }
        let is_made_elsewhere = self.tells_all() && self.homes_here().as_ref().as_ref().is_some_and(|h| h.is_made_elsewhere(e));
        if is_made_elsewhere && self.cx.owns(ty) != Owns::Nothing {
            self.tell_kept(self.body().exprs[e].span, "this value", ty);
        }
    }
    fn is_held(&mut self, e: ExprId, l: Lay) -> bool {
        let info = self.frames[self.fr].info;
        let ends_with_the_heap = self.loose_whole(e).is_some_and(|until| !self.lasts_less(until));
        (ends_with_the_heap || self.uses_itself_up(l).is_some() || info.held.values().any(|h| h.iter().any(|h| h.value == e))) && self.is_ours(e, l)
    }
    fn only_shows(&mut self, e: ExprId, depth: u32) -> bool {
        match self.kind(e) {
            ExprKind::PropagateOption(x) | ExprKind::ElseOption { value: x, .. } => self.only_shows(x, depth),
            ExprKind::Local(l) => depth < 4 && self.is_only_shown(l, depth + 1),
            ExprKind::Call { callee: Callee::Fn { def, .. }, .. } => {
                let sig = self.cx.p.sig(def);
                let is_a_handle = matches!(sig.ret.kind(), TyKind::Adt(d, _) if self.stays_until_the_heap_ends(d, sig.ret));
                (is_a_handle || !sig.from.is_empty()) && sig.needs.is_empty() && sig.params.iter().all(|q| q.mode == Mode::Read && !matches!(q.ty.kind(), TyKind::Fn(_) | TyKind::Param(..)))
            }
            ExprKind::Adt { fields, base, .. } => base.is_none() && self.body().field_inits[fields].iter().all(|f| self.is_nothing_or_shown(f.value, depth)),
            ExprKind::Tuple(xs) | ExprKind::Array(xs) => self.body().expr_lists[xs].iter().all(|x| self.is_nothing_or_shown(*x, depth)),
            _ => false,
        }
    }
    fn is_nothing_or_shown(&mut self, e: ExprId, depth: u32) -> bool {
        self.cx.owns(self.type_of(e)) == Owns::Nothing || self.only_shows(e, depth)
    }
    fn is_filled(&self, l: LocalId) -> bool {
        let b = self.body();
        let is_it = |e: ExprId| crate::scan::root_local(b, e) == Some(l);
        b.args.raw.iter().any(|a| a.mode == Mode::Mut && is_it(a.value))
            || b.closures.iter().any(|c| c.captures.iter().any(|x| x.local == l && x.mode == Mode::Mut))
            || b.exprs.raw.iter().any(|x| matches!(x.kind, ExprKind::Assign { place, .. } if is_it(place) && !matches!(b.exprs[place].kind, ExprKind::Local(_))))
    }
    fn is_only_shown(&mut self, l: LocalId, depth: u32) -> bool {
        let b = self.body();
        if self.is_filled(l) {
            return false;
        }
        let binds = |pat: PatId| {
            let mut found = vec![];
            crate::pat::locals_of(b, pat, &mut found);
            found.contains(&l)
        };
        let mut sources = vec![];
        for s in b.stmts.raw.iter() {
            if let StmtKind::Let { pat, init, .. } = s.kind
                && binds(pat)
            {
                sources.push(init);
            }
        }
        for x in b.exprs.raw.iter() {
            match x.kind {
                ExprKind::Is(value, _, pat) | ExprKind::For { iter: value, pat, .. } if binds(pat) => sources.push(value),
                ExprKind::Match { scrut, arms, .. } if b.arms[arms].iter().any(|a| binds(a.pat)) => sources.push(scrut),
                ExprKind::Assign { place, value } if crate::scan::root_local(b, place) == Some(l) => sources.push(value),
                _ => {}
            }
        }
        !sources.is_empty() && sources.iter().all(|e| e.is_some() && self.only_shows(*e, depth))
    }
    pub fn tell_kept_iterator(&mut self, ty: Ty, lent: Option<EnvNode>) {
        let lang = &self.cx.lang;
        let is_lent = lent.and_then(|n| self.cx.allocator(n.ty)).is_some_and(|d| [lang.heap, lang.shared_heap, lang.heap_elsewhere, lang.lent].contains(&d));
        if !self.tells_leaks() || self.b.dead() || !self.keeps_what_it_got(ty, is_lent) {
            return;
        }
        let is_heap = self.current_alloc().map_or_else(|| self.cx.provides_heaps() && !self.may_be_lent_an_alloc(), |r| self.cx.takes_single_values_back(r));
        let Some(span) = self.maker().filter(|_| is_heap) else { return };
        let head = "what this iterator holds is not given back to the `Heap` before that ends";
        crate::told::tell(Diag::warning("W0526", span, head).note("only a `for` that takes the items one by one where the iterator is made gives them back"));
    }
    pub fn tell_made_without_an_owner(&mut self, e: ExprId, def: DefId) {
        if !self.tells_leaks() || !self.frees_all() || self.b.dead() || !self.cx.p.is_std(def) || !self.is_of_the_user(self.frames[self.fr].def) {
            return;
        }
        let ty = self.type_of(e);
        if self.cx.opts.tells_leaks == Told::WhatMayStay && self.makes_what_is_copied(def) && self.needs_alloc(def) {
            let shown = self.cx.p.ty_str(ty);
            let head = format!("the memory of this `{shown}` is not given back to the `Heap` before that ends");
            return crate::told::tell(Diag::warning("W0526", self.body().exprs[e].span, head).note(format!("a `{shown}` can be known elsewhere as well and stays until the allocator ends")));
        }
        let is_shown = self.cx.shows_what_it_does_not_own(ty, &mut vec![]);
        let is_read_here = self.tells_all() && self.needs_alloc(def) && self.cx.may_be_a_text(ty);
        let may_be_a_text = !is_shown && self.cx.may_be_a_text(ty) && matches!(self.kind(e), ExprKind::Call { args, .. } if self.body().args[args].first().is_some_and(|a| self.only_shows(a.value, 0)));
        if !is_read_here && (!is_shown && !may_be_a_text || !self.cx.makes_what_nobody_owns(def)) {
            return;
        }
        let (name, shown) = (self.cx.p.defs[def].name, self.cx.p.ty_str(ty));
        let head = format!("what `{name}` may make for this `{shown}` is not given back to the `Heap` before that ends");
        let note = if is_shown {
            "a `str` or a slice does not own what it shows: take a `String` or a `Vec` that does, or do this in an `Arena` that ends with it"
        } else {
            "a list or an object goes back as a whole, but a text on its own that needs room, as one with an escape, has no owner: read or keep that as a `String`"
        };
        crate::told::tell(Diag::warning("W0526", self.body().exprs[e].span, head).note(note));
    }
    pub fn tell_items_left(&mut self, e: ExprId, def: DefId, targs: Tys, args: &[Arg]) {
        if def != self.cx.lang.vec_free || !self.tells_leaks() || self.b.dead() || !self.is_of_the_user(self.frames[self.fr].def) {
            return;
        }
        let is_heap = self.current_alloc().map_or(self.cx.provides_heaps(), |r| self.cx.takes_single_values_back(r));
        if !is_heap || self.is_never_owned(targs[0]) || self.holds_nothing(targs[0]) || !self.tells_all() && !self.is_only_filled(args[0].value) {
            return;
        }
        let (name, items) = (&self.cx.p.defs[def].name, self.cx.p.ty_str(targs[0]));
        let head = format!("what the items of this list own, each a `{items}`, is not given back to the `Heap` before that ends");
        let note = format!("`{name}` gives back the list alone here: it is not certain that all in it was made with the `Alloc` of this place, or that nobody else has it");
        crate::told::tell(Diag::warning("W0526", self.body().exprs[e].span, head).note(note));
    }
    fn is_only_filled(&self, list: ExprId) -> bool {
        let ExprKind::Local(l) = self.kind(list) else { return false };
        let b = self.body();
        let changes = |e: ExprId| crate::scan::root_local(b, e) == Some(l);
        let fills = |def: DefId| self.cx.p.is_std(def) && ["push", "insert", "extend", "reserve"].contains(&self.cx.p.defs[def].name.as_str());
        self.frames[self.fr].info.plain
            && b.exprs.iter().all(|x| match &x.kind {
                ExprKind::Call { callee, args, .. } => {
                    let fills = matches!(callee, Callee::Fn { def, .. } if fills(*def));
                    b.args[*args].iter().all(|a| a.mode == Mode::Read || a.value == list || fills || !changes(a.value))
                }
                ExprKind::Assign { place, .. } => !changes(*place),
                _ => true,
            })
    }
    pub fn note_text(&mut self, e: ExprId, scratch: bool) {
        if scratch || self.type_of(e) != Ty::STR || !self.tells_leaks() || !self.frees_all() || !self.is_of_the_user(self.frames[self.fr].def) {
            return;
        }
        let ends_with_the_heap = |(until, made): &(Until, Vec<ExprId>)| made.contains(&e) && !self.lasts_less(*until);
        let info = self.frames[self.fr].info;
        let ends_with_the_block = |h: &crate::scan::Held| h.is_an_asked_text && h.value == e && h.is_last;
        if self.loose_whole(e).is_some_and(|until| !self.lasts_less(until)) || info.loose_in_branches.values().any(ends_with_the_heap) || self.gives_back_what(true) && info.held.values().flatten().any(ends_with_the_block) {
            return;
        }
        self.texts.push((self.fr, e));
    }
    pub fn note_owned_text(&mut self, e: ExprId) {
        self.texts.retain(|x| *x != (self.fr, e));
    }
    pub fn tell_kept_texts(&mut self) {
        for (frame, e) in std::mem::take(&mut self.texts) {
            let head = "the memory of this text is not given back to the `Heap` before that ends";
            let span = self.frames[frame].body.exprs[e].span;
            let is_walked_through = self.frames[frame].body.closures.iter().any(|c| matches!(c.ret.kind(), TyKind::Opaque(..)));
            let d = Diag::warning("W0526", span, head).note("a `str` does not own what it shows: `.to_string()` here makes a `String`, which is given back when it dies. What keeps it or hands it on is a `String` then too, `best = t.to_string()` or `-> String`");
            crate::told::tell(if is_walked_through { d.note("where a closure gives an iterator over the text, as for `flat_map`, go over the texts with a `for` instead: the iterator cannot own them") } else { d });
        }
    }
    pub fn tell_given_up(&mut self, e: ExprId, to: Option<(Callee, usize)>) {
        if self.body().closures.raw.is_empty() || !self.tells_leaks() || self.b.dead() {
            return;
        }
        let homes = self.homes_here();
        let closure = if let ExprKind::Closure(id) = self.kind(e) { Some(id) } else { None };
        if let Some(id) = closure.filter(|id| crate::begun::begun_of(self.body(), *id).is_some()) {
            return self.tell_what_cannot_give_back(id);
        }
        let key = closure.map_or(e, |id| self.body().closures[id].body);
        let to_a_task = match self.body().exprs[e].ty.kind() {
            TyKind::Closure(_, id, _) if homes.iter().any(|h| h.goes_with_a_task(e)) => Some(ClosureId(id)),
            _ => None,
        };
        let beside = self.cx.closures_that_run_beside(self.frames[self.fr].def);
        let runs_beside = |id: ClosureId| beside.iter().any(|r| r.closure == id);
        let mut given_up = homes.iter().flat_map(|h| h.given_up()).filter(|g| g.0 == key).peekable();
        let is_once = closure.is_some_and(|id| self.body().closures[id].kind == FnKind::Once);
        let may_go_to_no_task = is_once && given_up.peek().is_some() && to.is_some_and(|(callee, i)| self.cx.turns.may_go_to_no_task(callee, i));
        for (_, l) in given_up {
            if to_a_task.is_none() && closure.is_some_and(|id| self.body().closures[id].kind == FnKind::Once && homes.iter().any(|h| h.over_with(id).any(|x| x.0 == *l))) && !may_go_to_no_task {
                continue;
            }
            let is_used_up_there = |id: ClosureId| homes.iter().any(|h| to_a_task.is_some() || runs_beside(id) || h.is_used_up_by_a_task(id, *l));
            let gets_its_alloc = |id: ClosureId| homes.iter().any(|h| if h.is_captured_from_elsewhere(id, *l) { h.whose_captured(id, *l).is_some_and(|w| self.gets_the_alloc_of(id, w)) } else { self.gets_our_alloc(id) });
            if !may_go_to_no_task && to_a_task.or(closure).is_some_and(|id| is_used_up_there(id) && gets_its_alloc(id)) {
                continue;
            }
            let (name, ty) = (self.body().locals[*l].name, self.body().locals[*l].ty);
            let ty = self.mono(ty);
            if matches!(ty.kind(), TyKind::Closure(d, ..) if d.is_some()) && self.cx.owns_in_place(ty) {
                self.tell_closure(*l, "it goes into another closure, and it is not certain when that is over");
                continue;
            }
            let (span, what) = (self.body().exprs[e].span, format!("`{name}`"));
            let id = to_a_task.or(closure);
            match id.and_then(|id| homes.iter().find_map(|h| h.whose_captured(id, *l))).and_then(|w| self.env_with(w)) {
                Some(of) => self.beside(Some(of), |s| s.tell_kept(span, &what, ty)),
                None if id.is_some_and(|id| homes.iter().any(|h| h.is_captured_from_elsewhere(id, *l))) => self.beside_an_alloc_that_takes_back(|s| s.tell_kept(span, &what, ty)),
                None => self.tell_kept(span, &what, ty),
            }
        }
    }
    fn tell_what_cannot_give_back(&mut self, by: ClosureId) {
        let b = self.body();
        for q in b.closures[by].captures.iter().filter(|q| q.mode == Mode::Move && !q.ghost) {
            let TyKind::Closure(d, id, _) = b.locals[q.local].ty.kind() else { continue };
            let ty = self.mono(b.locals[q.local].ty);
            if d == self.frames[self.fr].def && b.closures[ClosureId(id)].moves && self.cx.owns_in_place(ty) && !self.gets_our_alloc(ClosureId(id)) {
                self.tell_closure(q.local, "it goes into another closure, which has no `Alloc` for it");
            }
        }
    }
    pub fn gets_the_alloc_of(&self, id: ClosureId, whose: Whose) -> bool {
        let f = &self.frames[self.fr];
        let by = match whose {
            Whose::Caller => Provider::Caller,
            Whose::Handler(h) => Provider::Handler(h),
            Whose::Each => return false,
        };
        self.cx.outer_allocs_of_closure(f.def, id.0, f.args).iter().any(|o| o.1 == by)
    }
    fn gets_our_alloc(&self, id: ClosureId) -> bool {
        let f = &self.frames[self.fr];
        let service = self.cx.alloc_service();
        self.current_alloc().is_some_and(|ours| self.cx.takes_single_values_back(ours) && self.cx.closure_services(f.def, id.0, f.args).iter().any(|s| s.0 == service && (s.1 == ours || s.1 == self.cx.elsewhere_record())))
    }
    pub fn tell_what_a_closure_puts(&mut self, e: ExprId, l: LocalId, ty: Ty) {
        let f = &self.frames[self.fr];
        if self.cx.p.defs[f.def].kind != DefKind::Test && f.info.lasting.contains(l.0 as usize) {
            return;
        }
        let what = format!("what `{}` gets here", self.body().locals[l].name);
        self.tell_kept(self.body().exprs[e].span, &what, ty);
    }
    pub fn tell_kept_locals(&mut self, locals: &[LocalId]) {
        if !self.tells_leaks() {
            return;
        }
        let is_test = self.cx.p.defs[self.frames[self.fr].def].kind == DefKind::Test;
        for l in locals {
            let local = &self.body().locals[*l];
            let ty = self.mono(local.ty);
            if self.cx.keeps_a_closure_that_owns(ty, &mut vec![]) && self.homes_here().as_ref().as_ref().is_some_and(|h| h.may_run_later(*l)) {
                self.tell_kept_closure(*l);
                continue;
            }
            if self.is_never_owned(ty) {
                continue;
            }
            let is_left = matches!(local.kind, LocalKind::Var | LocalKind::Param(Mode::Move)) && self.homes_here().as_ref().as_ref().is_none_or(|h| h.is_left(*l));
            let ends_with_the_heap = !is_test && self.frames[self.fr].info.lasting.contains(l.0 as usize) && !self.homes_here().as_ref().as_ref().is_some_and(|h| h.may_be_from_elsewhere(*l) || h.whose(*l).is_some());
            if !is_left || ends_with_the_heap {
                continue;
            }
            if self.is_handed_on(*l, ty) {
                continue;
            }
            if !self.may_die(*l) {
                if self.is_only_shown(*l, 0) {
                    continue;
                }
                let (span, what) = (local.span, if local.name.as_str().is_empty() { "what is taken apart here".to_string() } else { format!("`{}`", local.name) });
                if self.env_of(*l).is_none() {
                    self.tell_from_outside(span, &what, ty);
                } else if self.is_below_another_alloc() && self.homes_here().as_ref().as_ref().is_some_and(|h| h.may_be_from_elsewhere(*l)) {
                    self.beside_an_alloc_that_takes_back(|s| s.tell_kept(span, &what, ty));
                } else if self.is_apart && self.fr == 0 && self.current_alloc().is_some() && !self.alloc_takes_back() && self.homes_here().as_ref().as_ref().is_some_and(|h| h.may_be_from_elsewhere(*l)) {
                    self.tell_from_outside(span, &what, ty);
                } else {
                    self.beside_its_alloc(*l, |s| s.tell_kept(span, &what, ty));
                }
            } else if let Some(lasting) = self.cx.lasts(ty, &mut vec![])
                && self.is_of_the_user(self.frames[self.fr].def)
                && !self.is_only_shown(*l, 0)
            {
                let (name, whole, part) = (local.name, self.cx.p.ty_str(ty), self.cx.p.ty_str(lasting));
                let head = format!("the memory of `{name}`, a `{whole}`, is not given back to the `Heap` before that ends");
                crate::told::tell(Diag::warning("W0526", local.span, head).note(format!("a `{part}` can be known elsewhere as well and stays until the allocator ends")));
            }
        }
    }
    fn tell_kept_closure(&mut self, l: LocalId) {
        let local = &self.body().locals[l];
        let is_left = matches!(local.kind, LocalKind::Var | LocalKind::Param(Mode::Move)) && self.homes_here().as_ref().as_ref().is_none_or(|h| h.is_left(l));
        if is_left {
            self.tell_closure(l, "it goes into a call that may run it later: a thread, a task, a handler or a function that is not known. A thread or a task gives it back when it is over if it alone gets the closure: write it in the call itself, as in `Io.spawn(move || ..)`, or do not use the name for anything else");
        }
    }
    pub fn tell_closure(&mut self, l: LocalId, why: &str) {
        let local = &self.body().locals[l];
        let takes_back = match self.current_alloc() {
            Some(record) => self.cx.takes_single_values_back(record),
            None => self.cx.provides_heaps(),
        };
        if !takes_back || self.b.dead() || !self.tells_leaks() || self.may_be_lent_an_alloc() || !self.is_of_the_user(self.frames[self.fr].def) {
            return;
        }
        let head = format!("the memory of a closure in `{}` is not given back to the `Heap` before that ends", local.name);
        crate::told::tell(Diag::warning("W0526", local.span, head).note(why.to_string()));
    }
    pub fn took_memory(&mut self, id: ClosureId) -> bool {
        let taken: Vec<Ty> = self.body().closures[id].captures.iter().filter(|q| !q.ghost && q.mode == Mode::Move).map(|q| self.body().locals[q.local].ty).collect();
        taken.into_iter().any(|t| self.cx.owns(self.mono(t)) != Owns::Nothing)
    }
    fn takes_what_an_outer_alloc_made(&mut self, id: ClosureId) -> bool {
        let taken: Vec<(LocalId, Ty)> = self.body().closures[id].captures.iter().filter(|q| !q.ghost && q.mode == Mode::Move).map(|q| (q.local, self.body().locals[q.local].ty)).collect();
        let homes = self.homes_here();
        let Some(homes) = homes.as_ref() else { return false };
        let here = self.frames[self.fr].env;
        taken.into_iter().any(|(l, t)| self.cx.owns(self.mono(t)) != Owns::Nothing && self.env_of_captured(homes, id, l, false).map_or_else(|| homes.is_captured_from_elsewhere(id, l), |of| of != here))
    }
    pub fn tell_what_shows_for_good(&mut self, e: ExprId, id: ClosureId, is_boxed: bool) -> bool {
        let f = &self.frames[self.fr];
        if !self.cx.shape(f.def, id.0).stays {
            return false;
        }
        let noticed = self.cx.noticed(f.def);
        self.tell_what_a_closure_shows(e, id, is_boxed, noticed.closures_that_stay.iter().find(|x| x.0 == id).unwrap().1);
        true
    }
    pub fn tell_what_it_shows_to_a_test(&mut self, name: LocalId, id: ClosureId) {
        let f = &self.frames[self.fr];
        let ends_with_the_heap = f.info.lasting.contains(name.0 as usize);
        if !ends_with_the_heap || self.cx.p.defs[f.def].kind != DefKind::Test || !self.tells_leaks() || self.cx.shape(f.def, id.0).stays {
            return;
        }
        let b = self.body();
        let Some(l) = self.cx.noticed(f.def).closures_that_show.iter().find(|x| x.0 == id).map(|x| x.1) else { return };
        if self.cx.owns(self.mono(b.locals[l].ty)) != Owns::Nothing
            && let Some(e) = b.exprs.iter().position(|x| matches!(x.kind, ExprKind::Closure(c) if c == id))
        {
            self.tell_what_a_closure_shows(ExprId(e as u32), id, false, l);
        }
    }
    fn tell_what_a_closure_shows(&mut self, e: ExprId, id: ClosureId, is_boxed: bool, l: LocalId) {
        let takes_back = match self.current_alloc() {
            Some(record) => self.cx.takes_single_values_back(record),
            None => self.cx.provides_heaps(),
        } || !is_boxed && self.an_outer_alloc_takes_back() && self.takes_what_an_outer_alloc_made(id);
        if (is_boxed || self.took_memory(id)) && !self.is_held_in_a_box(id) && takes_back && !self.b.dead() && self.tells_leaks() && !self.may_be_lent_an_alloc() && self.is_of_the_user(self.frames[self.fr].def) {
            let name = self.body().locals[l].name;
            let head = format!("the memory of this closure is not given back to the `Heap` before that ends: what it gives shows its `{name}`");
            let note = format!("make the view before it, as in `let v = {name}[..]`, and use `v` in it, or let it give a copy: `.to_vec()`, `.to_string()`");
            crate::told::tell(Diag::warning("W0526", self.body().exprs[e].span, head).note(note));
        }
    }
    fn is_freed_by_hand(&self, l: LocalId) -> bool {
        self.cx.freed_by_hand(self.frames[self.fr].def, self.body()).contains(l.0 as usize)
    }
    pub fn tell_kept_place(&mut self, e: ExprId, ty: Ty) {
        let place = if let ExprKind::Assign { place, .. } = self.kind(e) { place } else { e };
        if self.tells_leaks() && !self.is_never_owned(ty) && !crate::scan::root_local(self.body(), place).is_some_and(|l| self.is_freed_by_hand(l)) && !matches!(self.kind(place), ExprKind::Local(l) if self.is_only_shown(l, 0)) {
            self.tell_kept(self.body().exprs[e].span, "what is replaced here", ty);
        }
    }
    fn is_handed_on(&self, l: LocalId, ty: Ty) -> bool {
        if self.is_freed_by_hand(l) {
            return true;
        }
        let (b, homes) = (self.body(), self.homes_here());
        let Some(homes) = homes.as_ref() else { return false };
        let def = self.frames[self.fr].def;
        if self.cx.roles.manages.contains(&def) {
            return true;
        }
        if !self.frames[self.fr].info.plain || self.cx.p.frees_by_hand(def) {
            return b.exprs.iter_enumerated().any(|(e, _)| homes.takes_away(e) && crate::scan::root_local(b, e) == Some(l));
        }
        let TyKind::Adt(d, args) = ty.kind() else { return false };
        let Some(adt) = self.cx.p.adts.get(&d).filter(|a| !a.is_enum) else { return false };
        let goes = |i: usize| b.exprs.iter_enumerated().any(|(e, x)| matches!(x.kind, ExprKind::Field(of, k) if k as usize == i && matches!(b.exprs[of].kind, ExprKind::Local(m) if m == l)) && homes.takes_a_part(e));
        let owns = |t: Ty| self.cx.owns(self.cx.mono(t, args)) != Owns::Nothing;
        let fields = || adt.variants.iter().flat_map(|v| &v.fields).enumerate();
        adt.linear || fields().any(|(_, f)| owns(f.ty)) && fields().all(|(i, f)| !owns(f.ty) || goes(i))
    }
    fn needs_alloc(&self, def: DefId) -> bool {
        self.cx.p.sig(def).needs.iter().any(|n| matches!(n.kind(), TyKind::Service(d, _) if d == self.cx.lang.alloc))
    }
    fn makes_what_is_copied(&self, def: DefId) -> bool {
        let p = self.cx.p;
        p.fns.get(&def).is_some_and(|s| matches!(s.ret.kind(), TyKind::Adt(d, _) if self.has_an_address(d) && dream_sema::resolve::is_copy(p, s.ret) || self.stays_until_the_heap_ends(d, s.ret)))
    }
    fn has_an_address(&self, d: DefId) -> bool {
        self.cx.p.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| matches!(f.ty.kind(), TyKind::Ptr(_))))
    }
    fn stays_until_the_heap_ends(&self, d: DefId, t: Ty) -> bool {
        let lang = &self.cx.lang;
        let goes_back = [lang.string, lang.vec, lang.map, lang.deque, lang.boxed].contains(&d) || self.cx.p.gives_back.contains_key(&d);
        !goes_back && self.cx.p.is_std(d) && self.has_an_address(d) && self.cx.p.adts.get(&d).is_some_and(|a| !a.linear && !a.is_enum) && !dream_sema::resolve::is_copy(self.cx.p, t)
    }
    pub fn is_never_owned(&self, ty: Ty) -> bool {
        self.cx.owns(ty) == Owns::Nothing || dream_sema::resolve::is_copy(self.cx.p, ty)
    }
    fn makes_a_handle(&self, def: DefId) -> bool {
        self.cx.p.fns.get(&def).is_some_and(|s| matches!(s.ret.kind(), TyKind::Adt(d, _) if self.cx.p.is_handle(d) && dream_sema::resolve::is_copy(self.cx.p, s.ret)))
    }
    fn maker(&self) -> Option<Span> {
        let (mut at, mut span, mut is_new) = (self.fr, self.b.span, true);
        while !self.is_of_the_user(self.frames[at].def) {
            is_new &= self.cx.is_generator(self.frames[at].def);
            if at == 0 || !is_new {
                return None;
            }
            span = self.frames[at].site;
            at -= 1;
        }
        Some(span)
    }
    pub fn note_maker(&mut self, def: DefId, env: &[EnvNode]) -> Vec<(i32, Value)> {
        let lang = &self.cx.lang;
        let allocates = |s: &Self| env.iter().any(|n| matches!(n.service.kind(), TyKind::Service(d, _) if d == lang.alloc) && !s.cx.is_arena(n.ty));
        if !self.cx.opts.leaks || self.jumping || self.b.dead() || !(allocates(self) || self.is_of_the_heap(def)) {
            return vec![];
        }
        let mut before = vec![];
        if self.cx.p.is_std(def)
            && let Some(span) = self.maker()
        {
            let text = format!("{}\n", self.cx.place_of(span));
            let maker = self.bytes_value(text.as_bytes())[0];
            before.push(self.note(MAKER_WORD, maker));
        }
        if self.makes_a_handle(def) {
            let yes = self.b.iconst(self.b.pointer(), 1);
            before.push(self.note(SHARES_WORD, yes));
        }
        before
    }
    fn note(&mut self, word: i32, v: Value) -> (i32, Value) {
        let before = self.noted(word);
        self.set_noted(word, v);
        (word, before)
    }
    pub fn forget_maker(&mut self, before: Vec<(i32, Value)>) {
        if !self.b.dead() {
            before.into_iter().for_each(|(word, v)| self.set_noted(word, v));
        }
    }
    pub fn maker_word(&mut self) -> Value {
        self.noted(MAKER_WORD)
    }
    pub fn set_maker(&mut self, maker: Value) {
        self.set_noted(MAKER_WORD, maker);
    }
    fn noted(&mut self, word: i32) -> Value {
        let thread = self.b.ins(Inst::ThreadPtr);
        self.b.load(self.b.pointer(), thread, self.b.word_at(word), Mem::natural(self.b.word()))
    }
    fn set_noted(&mut self, word: i32, v: Value) {
        let thread = self.b.ins(Inst::ThreadPtr);
        self.b.store(v, thread, self.b.word_at(word), Mem::natural(self.b.word()));
    }
    fn is_of_the_heap(&self, def: DefId) -> bool {
        let lang = &self.cx.lang;
        [lang.heap_alloc, lang.heap_alloc_zeroed, lang.heap_grow, lang.heap_free, lang.heap_free_spoiled, lang.heap_elsewhere_free, lang.heap_elsewhere_free_spoiled, lang.heap_release].contains(&def)
    }
    fn is_of_the_watcher(&self, def: DefId) -> bool {
        let lang = &self.cx.lang;
        [lang.watch_alloc, lang.watch_alloc_written, lang.watch_grow, lang.watch_grow_written, lang.watch_free].contains(&def)
    }
    fn tell(&mut self, what: DefId, args: &[Value]) {
        let table = self.cx.global(Global { name: "std.leaks.table".into(), zeroed: TABLE_BYTES, align_log2: 4, writable: true, ..Global::default() });
        let table = self.b.ins(Inst::GlobalAddr(table, 0));
        let (word, pointer, unit) = (self.lay(Ty::USIZE), self.lay(Ty::ptr(Ty::USIZE)), self.lay(Ty::UNIT));
        let mut ops = vec![Operand { place: Place::Val(Vals::of(&[table])), lay: pointer, mode: Mode::Read }];
        for v in args {
            let v = if self.b.ty(*v).is_ptr() { self.b.number_of(*v) } else { *v };
            ops.push(Operand { place: Place::Val(Vals::of(&[v])), lay: word, mode: Mode::Read });
        }
        self.call_def(what, &[], ops, unit, None, 0);
    }
    pub fn note_that_a_heap_begins(&mut self, at: Addr) {
        if self.cx.opts.leaks && !self.b.dead() {
            let (heap, is_told) = (self.pointer(at), self.b.size(0));
            self.tell(self.cx.lang.leaks_ended, &[heap, is_told]);
        }
    }
    pub fn before_heap(&mut self, def: DefId, ops: &[Operand], env: &[EnvNode]) -> Kept {
        if !self.cx.opts.leaks || self.b.dead() {
            return Kept::Other;
        }
        let (p, lang) = (self.cx.p, self.cx.lang);
        let (direct, watched) = (self.is_of_the_heap(def), self.is_of_the_watcher(def));
        let Some(caller) = self.frames.get(self.fr).map(|f| f.def) else { return Kept::Other };
        let is_inside = p.defs[caller].parent == p.defs[lang.heap_free].parent || [lang.heap_free_spoiled, lang.heap_elsewhere_free_spoiled].contains(&caller) || self.is_of_the_watcher(caller);
        if !direct && !watched || is_inside {
            return Kept::Other;
        }
        let (heap, rest) = if direct {
            (ops[0].place.clone(), &ops[1..])
        } else {
            let Some(node) = env.iter().find(|n| self.cx.is_heap(n.ty) || n.ty == self.cx.elsewhere_record()) else { return Kept::Other };
            (self.handler_value(*node).0, ops)
        };
        let Place::Mem(heap) = heap else { return Kept::Other };
        let heap = self.pointer(heap);
        let mut given = |i: usize| self.read(rest[i].place.clone(), rest[i].lay)[0];
        if def == lang.heap_release {
            let is_told = self.b.size(std::mem::take(&mut self.ending) as i64);
            self.tell(lang.leaks_ended, &[heap, is_told]);
        } else if [lang.heap_free, lang.heap_free_spoiled, lang.heap_elsewhere_free, lang.heap_elsewhere_free_spoiled, lang.watch_free].contains(&def) {
            let (at, size) = (given(0), given(1));
            self.tell(lang.leaks_freed, &[heap, at, size]);
        } else if [lang.heap_grow, lang.watch_grow, lang.watch_grow_written].contains(&def) {
            let (at, before, size) = (given(0), given(1), given(2));
            self.tell(lang.leaks_freed, &[heap, at, before]);
            return Kept::Made { heap, size };
        } else {
            return Kept::Made { heap, size: given(0) };
        }
        Kept::Other
    }
    pub fn after_heap(&mut self, kept: Kept, made: Place, l: Lay) -> Place {
        let Kept::Made { heap, size } = kept else { return made };
        if self.b.dead() {
            return made;
        }
        let at = self.read(made, l);
        self.tell(self.cx.lang.leaks_made, &[heap, at[0], size]);
        Place::Val(at)
    }
}
