use crate::check::{Checker, Operand};
use crate::flow::{Builder, Flows};
use crate::props;
use crate::sets::Set;
use crate::shown::{Question, aside};
use crate::shared::content;
use crate::state::Val;
use crate::token::Token;
use dream_base::{Diag, Span, Symbol, sym};
use dream_base::walk::Walk;
use dream_thir::*;

fn names(t: Ty, i: u32) -> bool {
    t.any(&mut |x| matches!(x.kind(), TyKind::Param(j, _) if j == i))
}
fn is_bare(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Param(..) | TyKind::Assoc { .. })
}

impl Checker<'_> {
    fn is_a_contract(&self, d: DefId) -> bool {
        let parent = self.p.defs[d].parent;
        self.p.traits.contains_key(&parent) || self.p.services.contains_key(&parent) || Flows::contract(self.p, d).0 != d
    }
    fn mixes_in_a_body(&self, callee: Callee) -> bool {
        let (method, of) = match callee {
            Callee::Fn { def, .. } => return self.flows.mixes_by_its_body(self.p, def),
            Callee::Trait { method, self_ty, .. } => (method, Some(self_ty)),
            Callee::Service { method, .. } => (method, None),
            Callee::Value(_) => return false,
        };
        self.flows.shown_by_its_bodies(self.p, method, of, Question::Mixes).mixes
    }
    fn links_what_it_gives(&self, callee: Callee, i: usize) -> bool {
        let of = |method, of| self.flows.shown_by_its_bodies(self.p, method, of, Question::WhatItGives).own;
        let (own, i) = match callee {
            Callee::Fn { def, .. } => (self.flows.links_what_it_gives(self.p, def), i),
            Callee::Trait { self_ty, .. } if i == 0 && self_ty.has(flags::PARAM) => return false,
            Callee::Trait { method, self_ty, .. } => (of(method, Some(self_ty)), i),
            Callee::Service { method, .. } => (of(method, None), i + 1),
            Callee::Value(_) => return false,
        };
        own.checked_shr(i as u32).is_some_and(|own| own & 1 != 0)
    }
    fn links_in_itself(&mut self, callee: Callee, i: usize, t: Ty) -> bool {
        if !self.holds_cells(t) {
            return false;
        }
        let of = |method, of| self.flows.shown_by_its_bodies(self.p, method, of, Question::InItself).own;
        let (own, i) = match callee {
            Callee::Fn { def, .. } => (self.flows.links_in_itself(self.p, def), i),
            Callee::Trait { method, self_ty, .. } => (of(method, Some(self_ty)), i),
            Callee::Service { method, .. } => (of(method, None), i + 1),
            Callee::Value(_) => return false,
        };
        own >> i.min(31) & 1 != 0 && self.holds_a_view_beside_a_cell(t)
    }
    fn holds_a_view_beside_a_cell(&mut self, t: Ty) -> bool {
        self.props(t) & props::V1 != 0 && Builder { p: self.p, props: &mut self.s.props }.has_views_for_cells(t)
    }
    fn links_through_a_trait(&mut self, callee: Callee, sig: Option<&FnSig>, op: &Operand, i: usize) -> bool {
        self.traits_asked(callee, sig, op, i).into_iter().any(|(t, d)| {
            let Some(tr) = self.p.traits.get(&d) else { return false };
            tr.methods.iter().filter(|(_, m)| self.p.sig(*m).has_self).any(|(_, m)| self.flows.shown_by_its_bodies(self.p, *m, Some(t), Question::WhatItGives).own & 1 != 0)
        })
    }
    pub fn check_what_it_gives(&mut self, callee: Callee, sig: Option<&FnSig>, i: usize, op: &Operand, is_told: bool, span: Span) {
        if !self.reach || sig.and_then(|s| s.params.get(i)).is_none_or(|q| q.mode != Mode::Mut) {
            return;
        }
        let hides = self.leads_to_any(content(op.ty));
        let op = &if hides { self.with_what_it_is_part_of(op) } else { *op };
        if op.val.is_none() {
            return;
        }
        let given = Operand { ty: self.behind_what_hides(op), ..*op };
        let mut cells = self.cells_handed_out_by(given.ty).to_vec();
        cells.retain(|t| !self.leads_to_any(*t));
        let holds = match hides {
            true => self.holds_cells(op.ty) && !self.is_judged_by_who_knows_it(op) && !self.hides_who_fills(callee, sig, op, i),
            false => !is_told && self.holds_cells(op.ty),
        };
        let knows_none = !holds && !hides && cells.iter().all(|t| self.p.is_std(self.def) && crate::shared::is_generic(*t));
        if knows_none || !self.links_what_it_gives(callee, i) && (cells.is_empty() || op.ty.has(flags::PARAM) || !self.links_through_a_trait(callee, sig, op, i)) {
            return;
        }
        if self.leads_to_any(content(given.ty)) {
            self.gives_what_its_params_give(&given);
            self.shown.mixes |= self.has_what_is_open(op);
        }
        if holds {
            self.check_parts_where(op, span, &mut |_| true);
        }
        if !cells.is_empty() && !self.only_makes_cells(&given) {
            self.share_with_what_it_hands_out(given, &cells, &mut |c, t| c.what_goes_into_its_cells(&given, t), span);
        }
    }
    fn with_what_it_is_part_of(&mut self, op: &Operand) -> Operand {
        let mut val = op.val;
        if let Some(place) = op.place.filter(|_| val.is_none()) {
            let lent = self.s.sets.get(place.lent).to_vec();
            for t in lent {
                if let Token::Loan { root, .. } = self.s.tokens.all[t as usize]
                    && self.is_body_local(root)
                {
                    let of = self.s.state.cells[root as usize].val;
                    val = self.join(val, of);
                }
            }
        }
        Operand { val, ..*op }
    }
    fn has_what_is_open(&mut self, op: &Operand) -> bool {
        let all = op.val.all(&mut self.s.sets);
        self.s.sets.get(all).iter().any(|t| matches!(self.s.tokens.all[*t as usize], Token::Param { local, .. } if self.b.locals[local].ty.has(flags::PARAM)))
    }
    fn is_judged_by_who_knows_it(&mut self, op: &Operand) -> bool {
        let all = op.val.all(&mut self.s.sets);
        self.s.sets.get(all).iter().all(|t| matches!(self.s.tokens.all[*t as usize], Token::Param { local, .. } if self.b.locals[local].ty.has(flags::PARAM)))
    }
    fn gives_what_its_params_give(&mut self, op: &Operand) {
        let mut all = op.val.all(&mut self.s.sets);
        if let Some(place) = op.place {
            all = self.union(all, place.lent);
        }
        let mut from: Vec<LocalId> = self.s.sets.get(all).iter().filter_map(|t| match self.s.tokens.all[*t as usize] {
            Token::Param { local, .. } => Some(local),
            _ => None,
        }).collect();
        from.extend(op.place.map(|p| LocalId(p.root)));
        for l in from {
            if self.kind_of(l.0) == Some(LocalKind::Param(Mode::Mut))
                && let Some(i) = self.param_index(l).filter(|i| *i < 28)
            {
                self.shown.own |= 1 << i;
            }
        }
    }
    fn what_goes_into_its_cells(&mut self, op: &Operand, stored: Ty) -> Val {
        let v = self.kept_of(op.val, stored);
        let only_in_one = self.s.sets.get(op.val.beside);
        let news: Vec<u32> = self.s.sets.get(v.top).iter().copied().filter(|t| !matches!(self.s.tokens.all[*t as usize], Token::Loan { .. }) || only_in_one.contains(t)).collect();
        let views = self.s.sets.intern(&news);
        let v = Val { top: views, deep: views, ..v };
        let all = op.val.all(&mut self.s.sets);
        let owned = self.regions(all);
        self.mask(Val { owned, ..v }, stored)
    }
    fn links_in_a_contract(&self, callee: Callee) -> bool {
        let (method, of) = match callee {
            Callee::Fn { def, .. } => return self.is_a_contract(def) && !self.p.is_std(def) && self.flows.links_by_its_body(self.p, def),
            Callee::Trait { method, self_ty, .. } => (method, Some(self_ty)),
            Callee::Service { method, .. } => (method, None),
            Callee::Value(_) => return false,
        };
        self.flows.shown_by_its_bodies(self.p, method, of, Question::LinksOfOurs).links
    }
    fn mixed_through_bounds(&mut self, sig: &FnSig, targs: Tys) -> Vec<usize> {
        let mut mixed: Vec<u32> = vec![];
        for b in (Builder { p: self.p, props: &mut self.s.props }).with_promises(&sig.generics.bounds) {
            let mut asked = Walk::from([b.trait_.def]);
            let mut is_mixing = false;
            while let Some(d) = asked.next().filter(|_| !is_mixing) {
                let Some(tr) = self.p.traits.get(&d) else { continue };
                asked.extend(tr.supers.iter().map(|s| s.def));
                is_mixing = tr.methods.iter().any(|(_, m)| {
                    let of = Some(b.ty.subst(targs));
                    self.flows.shown_by_its_bodies(self.p, *m, of, Question::MixesOfOurs).mixes || !is_bare(b.ty) && self.flows.shown_by_its_bodies(self.p, *m, of, Question::LinksOfOurs).links
                });
            }
            if is_mixing {
                let all = std::iter::once(b.ty).chain(b.trait_.args.iter().copied());
                let all: Vec<Ty> = all.collect();
                mixed.extend((0..sig.generics.params.len() as u32).filter(|i| all.iter().any(|t| names(*t, *i))));
            }
        }
        (0..sig.params.len()).filter(|k| mixed.iter().any(|i| names(sig.params[*k].ty, *i))).collect()
    }
    fn is_open(&mut self, t: Ty) -> bool {
        t.has(flags::PARAM) && self.props(t) & props::GENERIC != 0
    }
    fn holds_cells(&mut self, t: Ty) -> bool {
        self.props(t) & (props::REFS | props::CHANNELS) != 0
    }
    pub fn may_mix(&self, callee: Callee, sig: Option<&FnSig>) -> bool {
        match (callee, sig) {
            (Callee::Fn { def, .. }, Some(sig)) => !sig.generics.params.is_empty() || !sig.generics.bounds.is_empty() || self.is_a_contract(def),
            _ => true,
        }
    }
    pub fn check_mixed(&mut self, callee: Callee, sig: Option<&FnSig>, targs: Tys, given: &[Operand], span: Span) {
        if !self.reach {
            return;
        }
        let holds = given.iter().any(|op| self.holds_cells(op.ty));
        let opens = !holds && given.iter().any(|op| self.is_open(op.ty));
        if holds || opens && given.iter().any(|op| !self.of_this_call(op.val).is_none()) {
            self.link_what_is_mixed(callee, sig, targs, given, span);
        } else if opens && self.tells_cells && !self.shown.mixes {
            aside(|| self.link_what_is_mixed(callee, sig, targs, given, span));
        }
    }
    fn link_what_is_mixed(&mut self, callee: Callee, sig: Option<&FnSig>, targs: Tys, given: &[Operand], span: Span) {
        let is_address = matches!(callee, Callee::Value(f) if self.called_type(f).is_address());
        let all = is_address && given.iter().any(|op| self.is_open(op.ty)) || self.mixes_in_a_body(callee);
        let mixed: Vec<usize> = match sig {
            _ if all => (0..given.len()).collect(),
            Some(sig) if !sig.generics.bounds.is_empty() => self.mixed_through_bounds(sig, targs),
            _ => vec![],
        };
        if !mixed.is_empty() {
            let mixed: Vec<Operand> = mixed.into_iter().filter_map(|i| given.get(i).copied()).collect();
            self.link_all(&mixed, span);
        }
        let composed: Vec<Operand> = given.iter().enumerate().filter(|(i, op)| (*i > 0 || op.mode == Mode::Mut) && !is_bare(op.ty)).map(|(_, op)| *op).collect();
        for op in composed {
            if self.is_open(op.ty) && self.links_in_a_contract(callee) {
                self.link_all(&[op], span);
            }
        }
    }
    fn link_all(&mut self, given: &[Operand], span: Span) {
        let mut all = Val::NONE;
        for op in given {
            all = self.join(all, op.val);
        }
        let deep = all.views(&mut self.s.sets);
        let all = Val { top: Set::EMPTY, deep, ..all };
        for op in given {
            let is_open = self.is_open(op.ty);
            let put = if is_open { self.of_this_call(all) } else { all };
            self.shown.mixes |= is_open;
            let into = if is_open { Operand { val: self.of_who_may_own_cells(op.val), ..*op } } else { *op };
            let own = self.shown.own;
            let is_refused = (is_open || self.holds_cells(op.ty)) && !self.puts_in(&into, put, span);
            if is_open {
                self.shown.own = own;
            }
            if is_refused {
                return;
            }
        }
    }
    pub fn was_asked_where_it_was_taken(&mut self, f: ExprId, given: &[Ty]) -> bool {
        let holds = props::REFS | props::CHANNELS | props::LINKS | props::GENERIC | props::V0 | props::V1 | props::O;
        let those: Vec<Ty> = given.iter().copied().filter(|t| self.props(*t) & holds != 0).collect();
        self.called_type(f).is_address() && those.iter().all(|t| !self.is_open(*t) && !Builder { p: self.p, props: &mut self.s.props }.may_mix_cells(*t)) && those.len() < 2
    }
    fn is_linked_where_it_is_called(&mut self, t: Ty) -> bool {
        let is_known = !self.is_open(t) && !self.leads_to_any(t) && self.cells_handed_out_by(t).is_empty() && !self.holds_a_view_beside_a_cell(t);
        is_known && self.holds_cells(t) && Builder { p: self.p, props: &mut self.s.props }.may_mix_cells(t)
    }
    fn of_who_may_own_cells(&mut self, v: Val) -> Val {
        let mut owned = self.s.sets.get(v.owned).to_vec();
        owned.retain(|t| match self.s.tokens.all[*t as usize] {
            Token::Param { local, .. } => self.props(self.b.locals[local].ty) & (props::REFS | props::CHANNELS | props::GENERIC) != 0,
            _ => true,
        });
        Val { owned: self.s.sets.intern(&owned), ..v }
    }
    fn of_this_call(&mut self, v: Val) -> Val {
        let views = v.views(&mut self.s.sets);
        let [owned, deep] = [v.owned, views].map(|set| {
            let kept: Vec<u32> = self.s.sets.get(set).iter().copied().filter(|t| match self.s.tokens.all[*t as usize] {
                Token::Param { local, .. } => self.param_index(local).is_none(),
                Token::Caller { .. } => false,
                _ => true,
            }).collect();
            self.s.sets.intern(&kept)
        });
        Val { owned, deep, ..Val::NONE }
    }
    pub fn check_mixing_value(&mut self, callee: Callee, sig: &FnSig, targs: Tys, span: Span) {
        if !self.reach || !sig.params.iter().any(|q| { let t = q.ty.subst(targs); self.holds_cells(t) || self.is_open(t) || q.mode == Mode::Mut && self.hands_out_cells(t) }) {
            return;
        }
        if self.mixes_in_a_body(callee) || !self.mixed_through_bounds(sig, targs).is_empty() || (0..sig.params.len()).any(|i| self.links_what_it_gives(callee, i) && !self.is_linked_where_it_is_called(sig.params[i].ty.subst(targs)) || self.links_in_itself(callee, i, sig.params[i].ty.subst(targs))) {
            let (Callee::Fn { def, .. } | Callee::Trait { method: def, .. }) = callee else { return };
            let name = self.p.defs[def].name;
            let d = Diag::error("E0505", span, format!("`{name}` may store one of its arguments in another, which its type does not say"));
            let d = d.note(format!("call `{name}` itself, where the arguments are known"));
            let in_itself = (0..sig.params.len()).find(|i| self.links_in_itself(callee, *i, sig.params[*i].ty.subst(targs)));
            let apart = in_itself.and_then(|i| self.cell_and_text_of(sig.params[i].ty.subst(targs)));
            let d = match in_itself {
                Some(i) => {
                    let ty = |t: Ty| self.p.ty_str(t);
                    d.note(match apart {
                        Some([(cell, c), (text, t)]) => format!("or let `{name}` take `{0}.{cell}` and `{0}.{text}` as two parameters, where the type can say it: `static fn({cell}: {1} from {text}, {text}: {2})`", sig.params[i].name, ty(c), ty(t)),
                        None => "or take the cell and what goes into it as two parameters, where the type can say it: `static fn(cell: Ref<str> from text, text: str)`".into(),
                    })
                }
                None => d,
            };
            self.report(d);
        }
    }
    fn cell_and_text_of(&mut self, t: Ty) -> Option<[(Symbol, Ty); 2]> {
        let (d, args) = t.as_adt().filter(|(d, _)| !self.p.is_std(*d))?;
        let [v] = &self.p.adts.get(&d)?.variants[..] else { return None };
        let fields: Vec<(Symbol, Ty)> = v.fields.iter().filter(|_| !v.tuple).map(|f| (f.name, f.ty.subst(args))).collect();
        let (cells, rest): (Vec<_>, Vec<_>) = fields.into_iter().partition(|f| self.holds_cells(f.1));
        let seen: Vec<_> = rest.into_iter().filter(|f| self.props(f.1) & (props::V0 | props::V1) != 0).collect();
        let ([cell], [text]) = (&cells[..], &seen[..]) else { return None };
        matches!(cell.1.kind(), TyKind::Adt(_, &[x]) if x == text.1).then_some([*cell, *text])
    }
    pub fn check_mixing_handler(&mut self, service: Ty, value: ExprId) {
        let handler = self.ty(value);
        if !self.reach || !self.holds_cells(handler) {
            return;
        }
        let Some((im, args)) = self.handler_of(service, handler) else { return };
        for m in self.p.impls[&im].methods.values().copied().collect::<Vec<_>>() {
            let sig = self.p.sig(m);
            if self.flows.mixes_by_its_body(self.p, m) || !self.mixed_through_bounds(sig, args).is_empty() {
                let d = Diag::error("E0520", self.span(value), format!("`{}` of this handler may put something in a cell that the handler holds, and both may not live equally long", self.p.defs[m].name));
                let name = self.p.ty_str(service);
                return self.report(d.note(format!("who calls it through `{name}` cannot see that: let the handler hold an index or an owned copy instead of the cell")));
            }
        }
    }
    fn hides_a_cell(&mut self, declared: Ty, here: Ty) -> bool {
        if declared == here && !matches!(here.kind(), TyKind::Param(..) | TyKind::Assoc { .. }) || !self.holds_cells(here) && !self.hands_out_cells(here) {
            return false;
        }
        match (declared.kind(), here.kind()) {
            (TyKind::Adt(d, a), TyKind::Adt(..)) if self.p.lang.items.get(&sym::REF) == Some(&d) || self.p.is_handle(d) && self.holds_cells(Ty::adt(d, &vec![Ty::UNIT; a.len()])) => false,
            (TyKind::Adt(d, a), TyKind::Adt(e, b)) if d == e => a.iter().zip(b).any(|(a, b)| self.hides_a_cell(*a, *b)),
            (TyKind::Tuple(a), TyKind::Tuple(b)) => a.iter().zip(b).any(|(a, b)| self.hides_a_cell(*a, *b)),
            (TyKind::Slice(a) | TyKind::View(a) | TyKind::MutRef(a), TyKind::Slice(b) | TyKind::View(b) | TyKind::MutRef(b)) | (TyKind::Array(a, _), TyKind::Array(b, _)) => self.hides_a_cell(a, b),
            (TyKind::Param(..) | TyKind::Assoc { .. }, _) => true,
            _ => declared.has(flags::PARAM),
        }
    }
    pub fn is_seen_as_a_cell(&mut self, l: LocalId, v: Val, takes_what_is_moved: bool, span: Span) -> bool {
        let (contract, is_handler) = Flows::contract(self.p, self.def);
        let Some(at) = self.param_index(l).filter(|_| contract != self.def) else { return true };
        let Some(declared) = at.checked_sub(is_handler as usize).and_then(|at| self.p.sig(contract).params.get(at)) else { return true };
        if !self.hides_a_cell(declared.ty, self.b.locals[l].ty) {
            return true;
        }
        let views = v.views(&mut self.s.sets);
        let other = self.s.sets.get(views).iter().copied().find(|t| matches!(self.s.tokens.all[*t as usize], Token::Param { local, .. } if local != l && self.param_index(local).is_some() && !(takes_what_is_moved && self.kind_of(local.0) == Some(LocalKind::Param(Mode::Move)))));
        let Some(t) = other else { return true };
        let Token::Param { local, .. } = self.s.tokens.all[t as usize] else { return true };
        let (into, from) = (self.root_text(l.0), self.root_text(local.0));
        let shown = self.p.ty_str(declared.ty);
        let of = self.p.defs[self.p.defs[contract].parent].name;
        let d = Diag::error("E0505", span, format!("this stores a view from `{from}` in a cell of `{into}`, and `{of}` does not say that there is one"));
        self.report(d.note(format!("who calls it through `{of}` sees only `{shown}` and cannot check how long the cell lives: name it there, as in `Ref<..>`; or do it in a method of the type itself, which is called directly")));
        false
    }
}
