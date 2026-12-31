use crate::apart::Touched;
use crate::check::{Access, Checker, Deferred, Iterated, Late, Loop, Operand, Place, Reach, Scope};
use crate::flow::{self, contains};
use crate::path::Path;
use crate::place::content_of;
use crate::props::{self, is_scalar};
use crate::regions::{EndsWith, Leaving};
use crate::sets::Set;
use crate::state::{Cell, Delta, Mark, Val};
use crate::token::{Death, ITSELF, NOWHERE, Token};
use dream_base::{Diag, List, Span, sym};
use dream_sema::owned;
use dream_thir::order::{self, Turn};
use dream_thir::*;

impl<'a> Checker<'a> {
    pub fn expr(&mut self, e: ExprId) -> Val {
        if self.outlived.is_some() {
            return Val::NONE;
        }
        let mut v = self.evaluate(e);
        if self.homes.is_some() {
            v.home = self.with_what_closures_brought(v.home, self.ty(e));
            if self.reach {
                self.note_made(e, v.home);
            }
        }
        v
    }
    fn evaluate(&mut self, e: ExprId) -> Val {
        let x = self.b.exprs[e];
        let must_hold = std::mem::take(&mut self.must_hold);
        let names_stay = std::mem::replace(&mut self.names_stay, ExprId::NONE) == e;
        match x.kind {
            ExprKind::Error | ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Char(_) | ExprKind::Str(_) | ExprKind::Bytes(_) | ExprKind::Wide(_) => Val::NONE,
            ExprKind::Const(..) | ExprKind::Comptime(_) if !self.is_copy(x.ty) => self.place_value(e),
            ExprKind::Const(..) | ExprKind::ConstParam(_) | ExprKind::Quant { .. } | ExprKind::Old(_) => {
                self.check_what_a_constant_keeps(e);
                Val::NONE
            }
            ExprKind::FnItem(def, args) => {
                let of_trait = self.p.traits.contains_key(&self.p.defs[def].parent);
                let callee = if of_trait { Callee::Trait { method: def, self_ty: args[0], args } } else { Callee::Fn { def, args } };
                self.check_linear_arguments(callee, x.span);
                self.check_starts(callee, u64::MAX, x.span);
                self.check_shared_arguments(callee, x.span);
                self.check_mixing_value(callee, self.p.sig(def), args, x.span);
                self.check_what_its_callbacks_keep(callee, args, None, x.span);
                self.check_what_an_address_keeps(callee, x.ty, x.span);
                self.check_slices_kept(callee, self.p.sig(def), args, x.span);
                let sig = self.p.sig(def);
                let given = self.flows.given(self.p, callee);
                if given.crosses() {
                    self.check_shared_by_threads(sig, &given, args, x.span);
                }
                Val::NONE
            }
            ExprKind::Comptime(e) => {
                self.at_compile_time(e);
                Val::NONE
            }
            ExprKind::Local(_) | ExprKind::Field(..) | ExprKind::Index(..) | ExprKind::Slice { .. } => self.place_value(e),
            ExprKind::Unary(_, _, a) | ExprKind::Cast(a) => {
                self.read(a);
                Val::NONE
            }
            ExprKind::Len(a) => {
                self.look(a);
                Val::NONE
            }
            ExprKind::Binary(..) => {
                self.both(e);
                Val::NONE
            }
            ExprKind::Logic(op, a, b) => {
                let both_hold = must_hold && op == LogicOp::And;
                let from = self.locals.len();
                self.must_hold = both_hold;
                self.condition(a, op == LogicOp::And);
                self.must_hold = both_hold;
                self.maybe(|c| c.condition(b, op == LogicOp::And));
                if !names_stay {
                    self.end_named(from..self.locals.len(), x.span);
                }
                Val::NONE
            }
            ExprKind::Coerce(c, a) => self.coerce(e, c, a),
            ExprKind::Is(a, mode, pat) => {
                let from = self.locals.len();
                self.scrutinee(a, if self.b.steps(pat) { Mode::Mut } else { mode }, |c, pl, owned| {
                    if c.b.steps(pat) && !owned {
                        c.start_iterator(&pl, a);
                        c.access(&pl, Access::Write, c.span(a));
                    }
                    c.bind_opened(pat, pl, owned);
                    if owned && !must_hold && c.reach && c.is_linear(c.ty(a)) && !c.is_irrefutable(pat) && !c.rejects_only_plain(pat) {
                        c.report_dropped(a);
                    }
                });
                if !names_stay {
                    self.end_named(from..self.locals.len(), x.span);
                }
                Val::NONE
            }
            ExprKind::Range { .. } => {
                let base = self.pending.len();
                order::turns(self.b, e, &mut |_, _, x| self.operand_value(x));
                let v = self.collect(base);
                self.mask(v, x.ty)
            }
            ExprKind::Interp { parts, scratch } => self.interp(e, parts, scratch),
            ExprKind::Adt { variant, fields, base } => self.adt(e, variant, fields, base),
            ExprKind::Tuple(_) | ExprKind::Array(_) => {
                let base = self.pending.len();
                order::turns(self.b, e, &mut |_, _, x| self.operand_value(x));
                self.collect(base)
            }
            ExprKind::Repeat(v, _) => self.expr(v),
            ExprKind::VecLit(l) => {
                let base = self.pending.len();
                order::turns(self.b, e, &mut |_, _, x| self.operand_value(x));
                let v = self.collect(base);
                if l.is_empty() { Val::NONE } else { self.boxed(v, e) }
            }
            ExprKind::VecRepeat(..) => {
                let base = self.pending.len();
                order::turns(self.b, e, &mut |k, _, x| {
                    if k == 0 {
                        self.operand_value(x);
                    } else {
                        self.read(x);
                    }
                });
                let v = self.collect(base);
                self.boxed(v, e)
            }
            ExprKind::Call { callee, args, .. } => self.call(e, callee, args).0,
            ExprKind::Intrinsic { op, args, .. } => self.intrinsic(e, op, args),
            ExprKind::Block { stmts, tail } => self.block(e, stmts, tail),
            ExprKind::If { cond, then, els } => {
                let from = self.locals.len();
                self.condition(cond, true);
                let named = from..self.locals.len();
                let m = self.s.state.mark();
                let before = self.reach;
                let known = self.facts.len();
                self.learn(cond, true);
                self.forget_unmatched(cond, true);
                let a = self.expr(then);
                let a = self.end_named_beside(named.clone(), a, then);
                self.facts.truncate(known);
                self.passed = (self.reach || els.is_some()).then_some(ExprId::NONE).unwrap_or(e);
                let left = self.leave_branch(m, before);
                self.learn(cond, false);
                self.forget_unmatched(cond, false);
                self.end_named(named, self.span(cond));
                let b = if els.is_some() { self.expr(els) } else { Val::NONE };
                self.facts.truncate(known);
                let right = self.leave_branch(m, before);
                self.meet(m, left, right);
                self.join_apart(a, b)
            }
            ExprKind::Match { scrut, mode, arms } => {
                let mut out = Val::NONE;
                let parts = self.parts.count();
                if mode == Mode::Read {
                    self.asks_for_a_part(scrut);
                }
                let steps = mode == Mode::Mut && self.b.arms[arms].iter().any(|a| self.b.steps(a.pat));
                self.scrutinee(scrut, mode, |c, pl, owned| {
                    if steps && !owned {
                        c.start_iterator(&pl, scrut);
                        c.access(&pl, Access::Write, c.span(scrut));
                    }
                    out = c.arms(arms, pl, owned)
                });
                self.parts_end_with(parts, e);
                out
            }
            ExprKind::Loop { id, body, invariants, decreases } => self.run_loop(id, self.pending.len(), |c, _| {
                c.stated_at_the_head(invariants);
                c.stated_at_the_head(decreases);
                c.expr(body);
                None
            }),
            ExprKind::While { id, cond, body, invariants, decreases } => self.run_loop(id, self.pending.len(), |c, m| {
                c.stated_at_the_head(invariants);
                c.stated_at_the_head(decreases);
                c.open();
                let from = c.scratch.len();
                c.condition(cond, true);
                let ended = c.s.state.mark();
                c.free_text(from, c.span(cond));
                c.forget_unmatched(cond, false);
                for k in c.scopes.last().unwrap().linears as usize..c.linears.len() {
                    c.check_consumed(c.linears[k], c.span(cond));
                }
                let out = c.reach.then(|| c.s.state.capture(m));
                c.s.state.undo(ended);
                c.s.state.unmark();
                c.forget_unmatched(cond, true);
                c.expr(body);
                c.close(Span::NONE);
                out
            }),
            ExprKind::For { id, pat, iter, source, mode, body, invariants } => self.for_loop(id, pat, iter, source, mode, body, invariants),
            ExprKind::Break { id, value } => {
                let parts = self.parts.count();
                let v = if value.is_some() { self.expr(value) } else { Val::NONE };
                self.parts_end_with(parts, value);
                self.leave_loop(id, Some(v), if value.is_some() { value } else { e }, x.span);
                Val::NONE
            }
            ExprKind::Continue { id } => {
                self.leave_loop(id, None, e, x.span);
                Val::NONE
            }
            ExprKind::Return(v) => {
                let parts = self.parts.count();
                let val = if v.is_some() { self.expr(v) } else { Val::NONE };
                self.parts_end_with(parts, v);
                self.leave_fn(val, if v.is_some() { v } else { e }, false);
                Val::NONE
            }
            ExprKind::Fail { value, .. } => {
                let parts = self.parts.count();
                let val = self.expr(value);
                self.parts_end_with(parts, value);
                self.leave_fn(val, value, true);
                Val::NONE
            }
            ExprKind::Yield(v) => {
                let parts = self.parts.count();
                let out = self.yields(v);
                self.parts_end_with(parts, v);
                out
            }
            ExprKind::Propagate { call, map } => {
                let (ok, err) = self.fallible(call);
                if self.homes.is_some() && self.reach {
                    self.note_tried(call, ok.home);
                }
                if self.homes.is_some() && self.raised {
                    self.note_failing(call, err.home);
                }
                self.check_map(map, x.span);
                let returns = std::mem::replace(&mut self.reach, self.raised);
                self.may_leave(ok, err, e, true);
                self.reach = returns;
                ok
            }
            ExprKind::PropagateOption(v) => {
                let val = self.expr(v);
                self.may_leave(val, Val::NONE, e, false);
                self.mask(val, x.ty)
            }
            ExprKind::PropagateResult { value, map } => {
                let val = self.expr(value);
                self.check_map(map, x.span);
                let err = self.mask(val, self.part(value, 1));
                self.may_leave(val, err, e, true);
                self.mask(val, x.ty)
            }
            ExprKind::ToResult(v) => {
                self.check_errors_are_here(v, "try", x.span);
                let (ok, err) = self.fallible(v);
                if self.homes.is_some() && self.reach {
                    self.note_tried(v, ok.home);
                }
                if self.homes.is_some() && self.raised {
                    self.note_failing(v, err.home);
                }
                self.reach = self.raised;
                self.join(ok, err)
            }
            ExprKind::Catch { value, arms } => {
                self.check_errors_are_here(value, "catch", x.span);
                let (ok, err) = self.fallible(value);
                if self.homes.is_some() && self.reach {
                    self.note_made(value, ok.home);
                }
                self.check_kept(value, self.ty(value), x.ty);
                let returns = std::mem::replace(&mut self.reach, self.raised);
                if self.homes.is_some() && self.reach {
                    self.note_caught(value, self.errors_of(value), err.home);
                }
                self.recover(value, ok, err, arms, returns)
            }
            ExprKind::CatchResult { value, arms } => {
                let v = self.expr(value);
                let ok = self.mask(v, x.ty);
                self.check_kept(value, self.part(value, 0), x.ty);
                let err = self.mask(v, self.part(value, 1));
                self.recover(value, ok, err, arms, self.reach)
            }
            ExprKind::ElseFail { value, block } => {
                self.check_errors_are_here(value, "else", x.span);
                let (ok, err) = self.fallible(value);
                if self.homes.is_some() && self.reach {
                    self.note_made(value, ok.home);
                }
                self.check_kept(value, self.ty(value), x.ty);
                let returns = std::mem::replace(&mut self.reach, self.raised);
                if self.homes.is_some() && self.reach {
                    self.note_caught(value, self.errors_of(value), err.home);
                }
                self.check_kept(value, self.errors_of(value), Ty::UNIT);
                self.otherwise(ok, block, returns)
            }
            ExprKind::ElseOption { value, block } | ExprKind::ElseResult { value, block } => {
                let v = self.expr(value);
                let ok = self.mask(v, x.ty);
                self.check_kept(value, self.part(value, 0), x.ty);
                if matches!(x.kind, ExprKind::ElseResult { .. }) {
                    self.check_kept(value, self.part(value, 1), Ty::UNIT);
                }
                self.otherwise(ok, block, self.reach)
            }
            ExprKind::Closure(c) => {
                let (mut v, err) = self.closure(e, c, None, (Callbacks::IN_TURN, None), None);
                if let Some(end) = self.end_of_a_box(e) {
                    (v.owned, v.deep) = (self.union(v.owned, end), self.union(v.deep, end));
                }
                self.with_errors(v, err)
            }
            ExprKind::Assign { place, .. } => self.assign(e, place, x.span),
            ExprKind::AssignOp { place, .. } => {
                self.acts += 1;
                order::turns(self.b, e, &mut |_, turn, x| {
                    if turn == Turn::Place {
                        let pl = self.place(x);
                        self.hold_address(pl, Mode::Mut, x);
                    } else {
                        self.read(x);
                    }
                });
                let op = self.pending.pop().unwrap();
                self.check_operand(&op);
                let pl = op.place.unwrap();
                self.require_mutable(&pl, place);
                self.access(&pl, Access::Read, x.span);
                self.access(&pl, Access::Write, x.span);
                Val::NONE
            }
        }
    }

    fn place_value(&mut self, e: ExprId) -> Val {
        let pl = self.place_or_temp(e);
        self.take_value(&pl, e)
    }
    pub fn take_value(&mut self, pl: &Place, e: ExprId) -> Val {
        let t = self.ty(e);
        if is_scalar(t) {
            self.access(pl, Access::Read, self.span(e));
            return if self.props(t) != 0 { self.load(pl, e) } else { Val::NONE };
        }
        if self.is_copy(t) || self.exclusive_slice(e) {
            self.access(pl, Access::Read, self.span(e));
            return self.load(pl, e);
        }
        self.note_moving(pl, e);
        self.check_callback_put_away(pl, e);
        let v = self.move_out(pl, t, self.span(e));
        if let Some(homes) = self.homes.as_mut() {
            homes.moving = false;
        }
        v
    }
    pub fn read(&mut self, e: ExprId) -> Val {
        if !self.is_place(e) {
            return self.expr(e);
        }
        let pl = self.place(e);
        self.access(&pl, Access::Read, self.span(e));
        self.load(&pl, e)
    }
    pub fn look(&mut self, e: ExprId) -> Place {
        let pl = if matches!(self.b.exprs[e].kind, ExprKind::Coerce(..)) { self.elements(e) } else { self.place_or_temp(e) };
        self.access(&pl, Access::Read, self.span(e));
        pl
    }
    fn both(&mut self, e: ExprId) {
        let base = self.pending.len();
        let mut first = (ExprId::NONE, 0);
        order::turns(self.b, e, &mut |k, _, x| {
            let v = self.read(x);
            if k == 0 {
                first = (x, self.acts);
                if !v.is_none() {
                    self.hold(v, x);
                }
            }
        });
        if self.acts > first.1 {
            self.copy_without_origin(first.0);
        }
        self.collect(base);
    }
    fn copy_what_changed(&mut self, k: usize) {
        let op = self.pending[k];
        let token = self.events[op.poison as usize].token;
        if op.poison != 0 && op.place.is_some_and(|p| token == ITSELF || self.s.sets.get(p.lent).contains(&token)) {
            self.copied_before.insert(op.expr.0 as usize);
            self.pending[k].poison = 0;
        }
    }
    fn can_be_kept(&self, t: Ty) -> bool {
        !is_scalar(t) && !matches!(t.kind(), TyKind::Slice(_) | TyKind::Str) && self.is_copy(t)
    }
    pub fn copy_without_origin(&mut self, mut e: ExprId) {
        while let ExprKind::Coerce(Coercion::ArrayToSlice, x) = self.b.exprs[e].kind {
            e = x;
        }
        let t = if let TyKind::View(x) = self.ty(e).kind() { x } else { self.ty(e) };
        if self.is_of_no_origin(e) && self.can_be_kept(t) {
            self.copied_before.insert(e.0 as usize);
        }
    }
    pub fn has_no_origin(&self, s: Set) -> bool {
        self.s.sets.get(s).iter().all(|t| !matches!(self.s.tokens.all[*t as usize], Token::Loan { .. }))
    }
    pub fn is_of_no_origin(&self, mut e: ExprId) -> bool {
        loop {
            e = match self.b.exprs[e].kind {
                ExprKind::Field(x, _) | ExprKind::Index(x, _) | ExprKind::Coerce(_, x) => x,
                ExprKind::Local(l) => {
                    let c = self.s.state.cells[l.0 as usize];
                    return self.b.locals[l].kind == LocalKind::MutBorrow && self.has_no_origin(c.place) && self.has_no_origin(c.val.top);
                }
                _ => return self.of_no_origin.contains(e.0 as usize),
            }
        }
    }

    pub fn hold(&mut self, val: Val, e: ExprId) {
        let ty = self.ty(e);
        let linear = self.is_linear(ty);
        self.pending.push(Operand { place: None, mode: Mode::Move, sliced: false, running: false, val, expr: e, ty, linear, called: false, poison: 0 });
    }
    pub fn hold_place(&mut self, pl: Place, mode: Mode, e: ExprId) {
        let ty = if e.is_some() { self.ty(e) } else { Ty::UNIT };
        if mode == Mode::Mut && e.is_some() && self.homes.is_some() && self.reach {
            self.note_changed(e, &pl);
        }
        self.pending.push(Operand { place: Some(pl), mode, sliced: false, running: false, val: pl.val, expr: e, ty, linear: false, called: false, poison: 0 });
    }
    pub fn hold_address(&mut self, pl: Place, mode: Mode, e: ExprId) {
        if (mode != Mode::Mut || pl.behind) && pl.root != NOWHERE && self.reach {
            if mode == Mode::Read && pl.expr.is_some() {
                self.touched = Touched::WhereElementsAre(pl.expr);
            }
            self.disturb(pl.root, pl.path, Access::Read, self.span(e));
            self.touched = Touched::Unknown;
        }
        self.hold_place(pl, mode, e);
    }
    pub fn operand_value(&mut self, e: ExprId) {
        let v = self.expr(e);
        self.hold(v, e);
    }
    pub fn check_operand(&mut self, op: &Operand) {
        if op.poison != 0 && self.reach {
            self.report_operand(op);
        }
    }
    pub fn collect(&mut self, base: usize) -> Val {
        let mut v = Val::NONE;
        for i in base..self.pending.len() {
            let op = self.pending[i];
            self.check_operand(&op);
            v = self.join_apart(v, op.val);
        }
        self.pending.truncate(base);
        v
    }
    fn boxed(&mut self, v: Val, e: ExprId) -> Val {
        let deep = v.views(&mut self.s.sets);
        let region = self.allocate(self.span(e));
        Val { owned: self.union(v.owned, region), top: Set::EMPTY, deep, home: self.union(v.home, region), beside: v.beside }
    }

    fn coerce(&mut self, e: ExprId, c: Coercion, a: ExprId) -> Val {
        if matches!(c, Coercion::Boxed | Coercion::Behind) {
            self.check_starts_behind(self.ty(a), self.ty(e), self.span(a));
            self.check_slices_behind(self.ty(a), self.ty(e), a);
        }
        if c == Coercion::Reveal {
            self.check_made_by_hand(self.ty(a), self.span(a));
            if let TyKind::Fn(ft) = self.ty(e).kind()
                && self.reach
            {
                match self.closure_given_by(a) {
                    Some(c) => self.check_place_shown_by_one_run(c, self.span(a)),
                    None if self.may_show_what_it_took(ft) => self.report_result_of_one_run(a),
                    None => {}
                }
            }
        }
        match c {
            Coercion::NeverToAny => {
                self.expr(a);
                Val::NONE
            }
            Coercion::ToGhost | Coercion::FromGhost => {
                self.stated(a);
                Val::NONE
            }
            Coercion::Closure => {
                self.keeps_alloc = self.closure_in(a).map(|(c, _)| c);
                let v = if self.runs_once(self.ty(a)) { self.callee_value(a) } else { self.expr(a) };
                let v = Val { home: self.with_what_closures_hold(v.home, self.ty(a)), ..v };
                if let TyKind::Fn(ft) = self.ty(e).kind() {
                    self.check_reuse_when_kept(a, ft.kind);
                    self.check_owned_origins(a, ft);
                }
                if let (TyKind::Fn(ft), Some(c)) = (self.ty(e).kind(), self.closure_given_by(a))
                    && ft.kind == FnKind::Single
                    && self.reach
                {
                    self.check_place_shown_by_one_run(c, self.span(a));
                }
                let is_all_its_own = self.took_nothing_to_give_back(self.ty(a));
                let v = if is_all_its_own && self.homes.is_some() { Val { home: Set::EMPTY, ..v } } else { v };
                if v.is_none() && self.boxes_nothing(a) {
                    return v;
                }
                let v = if is_all_its_own { Val { home: Set::EMPTY, ..v } } else { v };
                let from = self.allocate(self.span(e));
                let end = self.end_of_a_box(e).unwrap_or(Set::EMPTY);
                let region = self.union(from, end);
                let deep = if self.shows_its_own_memory(self.ty(a), v) { self.union(v.deep, region) } else { v.deep };
                Val { owned: self.union(v.owned, region), deep, home: if is_all_its_own || self.homes.is_some() { self.union(v.home, from) } else { v.home }, ..v }
            }
            Coercion::Boxed => {
                let v = self.expr(a);
                let v = Val { home: self.with_what_closures_hold(v.home, self.ty(a)), ..v };
                self.check_hides_nothing_shared(self.ty(a), self.ty(e), self.span(a));
                self.check_what_an_object_hides(self.ty(a), self.ty(e), self.span(a));
                if self.reach && self.is_linear(self.ty(a)) {
                    self.report_hidden(a);
                }
                let v = self.shares_nothing_behind(v, self.ty(a), self.ty(e));
                if dream_sema::any::widens(self.ty(a), self.ty(e)) { v } else { self.boxed(v, e) }
            }
            Coercion::Behind if self.hides_what_is_shared(self.ty(a), self.ty(e)) => {
                self.check_hides_nothing_shared(self.ty(a), self.ty(e), self.span(a));
                Val::NONE
            }
            Coercion::Behind if matches!(self.ty(a).kind(), TyKind::View(_)) => {
                let v = self.expr(a);
                let here = self.kept_in_function(e, a);
                Val { top: self.union(v.top, here), ..v }
            }
            Coercion::ToMut => {
                let sliced = matches!(self.ty(a).kind(), TyKind::Slice(_));
                let pl = if sliced { self.elements(a) } else { self.place_or_temp(a) };
                self.require_mutable(&pl, a);
                self.access(&pl, Access::Borrow, self.span(a));
                self.start_iterator(&pl, a);
                let v = self.as_view(&pl, self.ty(a), true);
                if self.props(self.ty(e)) & props::V1 == 0 { Val { deep: Set::EMPTY, ..v } } else { v }
            }
            Coercion::Through => {
                let pl = self.place(e);
                self.take_value(&pl, e)
            }
            _ if self.reborrows(c, e, a) => {
                let pl = self.place(e);
                self.take_value(&pl, e)
            }
            Coercion::StrToString if !self.ends_with.is_empty() => {
                let v = self.expr(a);
                if self.shows_a_text_that_ends(v) {
                    self.report(Diag::error("E0502", self.span(a), "this text is what the `String` owns"));
                }
                v
            }
            _ => self.expr(a),
        }
    }
    fn shows_its_own_memory(&mut self, t: Ty, v: Val) -> bool {
        match t.kind() {
            TyKind::Closure(d, c, _) if d == self.def => !self.shows_what_it_took[c as usize].is_empty(),
            _ => !v.views(&mut self.s.sets).is_empty(),
        }
    }
    fn shows_a_text_that_ends(&mut self, v: Val) -> bool {
        let held = v.all(&mut self.s.sets);
        self.s.sets.get(held).iter().any(|t| matches!(self.s.tokens.all[*t as usize], Token::Loan { root, .. } if self.text_roots.values().any(|r| *r == root)))
    }

    fn interp(&mut self, e: ExprId, parts: List<InterpPart>, scratch: bool) -> Val {
        let from = self.pending.len();
        order::parts(&self.b.interp[parts], &mut |_, _, x| {
            let pl = self.look(x);
            if !is_scalar(self.ty(x)) {
                self.hold_place(pl, Mode::Read, x);
            }
        });
        (from..self.pending.len()).for_each(|k| self.copy_without_origin(self.pending[k].expr));
        self.acts += (self.pending.len() > from) as u32;
        self.collect(from);
        if scratch && !self.runs_while_compiling() {
            let root = self.temp_root(e, true);
            let top = self.token(Token::Loan { root, path: Path::ROOT, exclusive: false, site: self.span(e), within: self.closure_run() });
            return Val { top, ..Val::NONE };
        }
        let region = self.allocate(self.span(e));
        let top = match self.ends_with.get(&e).copied() {
            Some(with) => {
                let root = match with {
                    EndsWith::Name(l) => Some(l.0),
                    EndsWith::BlockOf { root, .. } => self.text_roots.get(&root).copied(),
                };
                let Some(root) = root.filter(|r| self.locals.contains(r) || matches!(with, EndsWith::Name(_))) else {
                    self.report(Diag::error("E0502", self.span(e), "this text is not made in a block that ends"));
                    return Val { owned: region, top: region, deep: Set::EMPTY, home: region, beside: Set::EMPTY };
                };
                let shown = self.token(Token::Loan { root, path: Path::ROOT, exclusive: false, site: self.span(e), within: self.closure_run() });
                self.union(region, shown)
            }
            None => region,
        };
        self.mask(Val { owned: region, top, deep: Set::EMPTY, home: region, beside: Set::EMPTY }, self.ty(e))
    }

    fn adt(&mut self, e: ExprId, variant: u32, fields: List<FieldInit>, base: ExprId) -> Val {
        let from = self.pending.len();
        self.check_slices_in(e);
        order::turns(self.b, e, &mut |_, turn, x| {
            let v = if turn == Turn::Place {
                let pl = self.element_or_place(x);
                self.require_mutable(&pl, x);
                self.access(&pl, Access::Borrow, self.span(x));
                self.start_iterator(&pl, x);
                self.as_view(&pl, content_of(self.ty(x)), true)
            } else if x == base {
                self.rest_of(x, fields)
            } else {
                let v = self.expr(x);
                let field = self.b.field_inits[fields].iter().find(|f| f.value == x).map(|f| f.field);
                let written = field.and_then(|f| self.field_of(self.ty(e), variant, f));
                if let Some(f) = field.filter(|_| written.is_some_and(|f| f.lasting)).and_then(|f| self.lasting_field(self.ty(e), variant, f)) {
                    self.check_lasts(v, f, x);
                    Val::NONE
                } else if written.is_some_and(|f| holds_address(self.p, f.ty)) { self.kept_address(v, self.ty(x), self.span(x)) } else { v }
            };
            self.hold(v, x);
        });
        let v = self.collect(from);
        self.mask(v, self.ty(e))
    }
    fn lasting_part(&self, mut place: ExprId) -> Option<owned::Field> {
        loop {
            place = match self.b.exprs[place].kind {
                ExprKind::Field(x, i) => match self.lasting_field(self.ty(x), 0, i) {
                    None => x,
                    found => return found,
                },
                ExprKind::Index(x, _) | ExprKind::Coerce(_, x) => x,
                _ => return None,
            }
        }
    }
    fn check_lasts(&mut self, v: Val, field: owned::Field, value: ExprId) {
        let held = v.all(&mut self.s.sets);
        if self.reach && !self.lasts_forever && !self.runs_while_compiling() && let Some(t) = self.s.sets.get(held).first().copied() {
            self.report_too_short(t, crate::check::Lasting::Field(field), value);
        }
    }
    pub fn is_in_a_field(&self, mut place: ExprId) -> bool {
        loop {
            place = match self.b.exprs[place].kind {
                ExprKind::Field(x, _) if content_of(self.ty(x)).as_adt().is_some() => return true,
                ExprKind::Field(x, _) | ExprKind::Index(x, _) => x,
                _ => return false,
            }
        }
    }
    pub fn kept_address(&mut self, v: Val, t: Ty, span: Span) -> Val {
        if !holds_address(self.p, t) {
            return v;
        }
        let is_lent = |t: &u32| match self.s.tokens.all[*t as usize] {
            Token::Loan { .. } => true,
            Token::Param { slot, .. } => slot as usize != flow::OWNED,
            _ => false,
        };
        let own = self.s.sets.get(v.owned);
        if self.reach && let Some(t) = self.s.sets.get(v.top).iter().copied().find(|t| is_lent(t) && !own.contains(t)) {
            self.report_kept(t, span);
            return Val { top: Set::EMPTY, ..v };
        }
        Val { owned: self.union(v.owned, v.top), top: Set::EMPTY, ..v }
    }
    fn rest_of(&mut self, base: ExprId, given: List<FieldInit>) -> Val {
        if !self.is_place(base) || self.is_copy(self.ty(base)) {
            let v = self.expr(base);
            if self.replaces_linear(self.ty(base), given) && self.reach {
                self.report_dropped(base);
            }
            return if self.rest_holds_nothing(self.ty(base), given) { Val::NONE } else { v };
        }
        let pl = self.place(base);
        let TyKind::Adt(d, args) = self.ty(base).kind() else { return self.expr(base) };
        let adt = &self.p.adts[&d];
        let mut v = Val::NONE;
        let mut moved = vec![];
        for (i, f) in adt.variants[0].fields.iter().enumerate() {
            if self.b.field_inits[given].iter().any(|g| g.field == i as u32) {
                continue;
            }
            let t = f.ty.subst(args);
            let part = self.step(&pl, crate::path::Step::Field(i as u32));
            let got = if f.lasting {
                self.access(&part, Access::Read, self.span(base));
                Val::NONE
            } else if self.is_copy(t) {
                self.access(&part, Access::Read, self.span(base));
                self.mask(part.val, t)
            } else {
                moved.push(part);
                self.note_part_moving(&part);
                let v = self.move_out(&part, t, self.span(base));
                if let Some(homes) = self.homes.as_mut() {
                    homes.moving = false;
                }
                v
            };
            v = self.join_apart(v, got);
        }
        if self.reach {
            moved.iter().for_each(|m| self.stays_in_place(&v, m, self.span(base)));
        }
        v
    }
    fn rest_holds_nothing(&mut self, t: Ty, given: List<FieldInit>) -> bool {
        let Some((d, args)) = t.as_adt() else { return false };
        let fields = &self.p.adts[&d].variants[0].fields;
        let left = fields.iter().enumerate().filter(|(i, _)| !self.b.field_inits[given].iter().any(|g| g.field == *i as u32));
        fields.iter().any(|f| f.lasting) && left.map(|(_, f)| f.held().subst(args)).collect::<Vec<_>>().into_iter().all(|t| self.props(t) & props::SLOTS == 0)
    }
    fn replaces_linear(&mut self, t: Ty, given: List<FieldInit>) -> bool {
        if !self.is_linear(t) {
            return false;
        }
        let Some((d, args)) = t.as_adt() else { return true };
        let adt = &self.p.adts[&d];
        adt.linear || self.b.field_inits[given].iter().any(|g| self.is_linear(adt.variants[0].fields[g.field as usize].ty.subst(args)))
    }
    pub fn element_or_place(&mut self, e: ExprId) -> Place {
        if matches!(self.ty(e).kind(), TyKind::Slice(_)) { self.elements(e) } else { self.place_or_temp(e) }
    }

    fn check_map(&mut self, map: ErrorMap, span: Span) {
        if let ErrorMap::From { def, args } = map {
            self.check_starts(Callee::Fn { def, args }, u64::MAX, span);
            self.check_what_its_callbacks_keep(Callee::Fn { def, args }, args, None, span);
        }
    }
    fn assign(&mut self, e: ExprId, place: ExprId, span: Span) -> Val {
        if self.reach && let Some(x) = self.iterated.iter().find(|x| self.b.is_inside(x.iter, place) || self.b.is_inside(place, x.iter)) {
            self.report_given_anew(x.iter, span);
        }
        let (mut target, mut lent, mut acts) = (None, false, 0);
        let cell = self.ref_behind(place);
        let around = std::mem::replace(&mut self.stored_through, (cell, None));
        order::turns(self.b, e, &mut |_, turn, x| {
            if turn == Turn::Place {
                target = Some(self.place(x));
            } else if self.is_place(x) && self.can_be_kept(self.ty(x)) {
                let pl = self.place(x);
                let v = self.take_value(&pl, x);
                self.hold_place(Place { val: Val::NONE, ..pl }, Mode::Read, x);
                self.hold(v, x);
                (lent, acts) = (true, self.acts);
            } else {
                self.operand_value(x);
            }
        });
        if lent {
            let k = self.pending.len() - 2;
            self.copy_what_changed(k);
            if self.acts > acts {
                self.copy_without_origin(self.pending[k].expr);
            }
            self.pending.remove(k);
        }
        self.acts += 1;
        let (_, through) = std::mem::replace(&mut self.stored_through, around);
        let pl = target.unwrap();
        let v = self.pending.last().unwrap().val;
        self.require_assignable(&Place { lasting: false, ..pl }, place);
        if self.exclusive_slice(place) {
            self.report_slice_replaced(place);
        }
        let t = self.ty(place);
        if self.reach && self.is_linear(t) {
            self.check_overwritten(&pl, place, span);
        }
        self.check_replaced(&pl, t, span);
        if self.homes.is_some() && self.reach {
            let shared = through.is_some() || self.ref_behind(place).is_some();
            self.note_written(e, &pl, shared);
        }
        self.access(&pl, Access::Write, span);
        let op = self.pending.pop().unwrap();
        self.check_operand(&op);
        let v = if let Some(f) = self.lasting_part(place).filter(|_| pl.lasting) {
            let ExprKind::Assign { value, .. } = self.b.exprs[e].kind else { return Val::NONE };
            self.check_lasts(v, f, value);
            Val::NONE
        } else if self.is_in_a_field(place) {
            self.kept_address(v, t, span)
        } else {
            v
        };
        self.stores_in = Some((t, false));
        if let Some(target) = through {
            self.link(&target, v, span);
        } else {
            self.store(&pl, v, true, span);
        }
        self.stores_in = None;
        Val::NONE
    }
    fn ref_behind(&self, mut place: ExprId) -> ExprId {
        loop {
            place = match self.b.exprs[place].kind {
                ExprKind::Field(x, _) | ExprKind::Index(x, _) => x,
                ExprKind::Intrinsic { op: Intrinsic::RefPlace, .. } => return place,
                _ => return ExprId::NONE,
            }
        }
    }

    fn block(&mut self, e: ExprId, stmts: List<Stmt>, tail: ExprId) -> Val {
        let mut body = self.runs.last().map_or(self.b.value.0, |r| self.b.closures[r.closure].body);
        while let ExprKind::Coerce(_, x) = self.b.exprs[body].kind {
            body = x;
        }
        let is_body = e == body;
        self.open();
        let known = self.facts.len();
        for s in &self.b.stmts[stmts] {
            if !self.ends_with.is_empty() {
                order::stmt_children(s, &mut |x| self.open_texts_of(x));
            }
            self.stmt(s);
            if let StmtKind::Expr(x) = s.kind
                && self.passed == x
                && let ExprKind::If { cond, .. } = self.b.exprs[x].kind
            {
                self.learn(cond, false);
            }
        }
        if tail.is_some() && !self.ends_with.is_empty() {
            self.open_texts_of(tail);
        }
        let before = self.locals.len();
        let v = if tail.is_some() { self.tail(tail) } else { Val::NONE };
        self.facts.truncate(known);
        if v.is_none() && !(tail.is_some() && self.is_linear(self.ty(tail))) {
            self.close(if tail.is_some() { self.span(tail) } else { Span::NONE });
            return v;
        }
        self.hold(v, tail);
        let outliving = if is_body { vec![] } else { self.take_outliving(before) };
        if is_body && let Some(run) = self.runs.last_mut() {
            let first = self.scopes.last().map_or(0, |s| s.locals as usize);
            run.ended.extend(self.locals[first..].iter().filter(|r| **r as usize >= self.b.locals.len()));
        }
        self.end_scope(!is_body, self.span(tail));
        self.locals.extend(outliving);
        let op = self.pending.pop().unwrap();
        self.check_operand(&op);
        if op.poison != 0 { Val::NONE } else { v }
    }
    fn owns_nothing(&mut self, t: Ty) -> bool {
        self.is_copy(t) || self.props(t) & (props::O | props::LINEAR | props::ITERATOR | props::GENERIC | props::STORES_LINEAR) == 0
    }
    fn take_outliving(&mut self, from: usize) -> Vec<u32> {
        let mut kept = vec![];
        for k in (from..self.locals.len()).rev() {
            let root = self.locals[k];
            if (root as usize) < self.b.locals.len() || !self.s.tokens.is_lent(root) {
                continue;
            }
            if let Some(e) = self.temps.iter().find(|t| *t.1 == root).map(|t| *t.0)
                && (self.shown_behind.contains(&root) || self.owns_nothing(self.ty(e)))
            {
                kept.push(self.locals.remove(k));
            }
        }
        kept
    }
    fn tail(&mut self, tail: ExprId) -> Val {
        let from = self.scratch.len();
        let v = self.expr(tail);
        if self.props(self.ty(tail)) & props::SLOTS == 0 {
            self.end_text(from, self.span(tail));
        }
        v
    }
    fn stmt(&mut self, s: &Stmt) {
        let (base, parts) = (self.scratch.len(), self.parts.count());
        match s.kind {
            StmtKind::Let { pat, init, els, mode } => self.let_stmt(pat, init, els, mode),
            StmtKind::Expr(e) => self.discard(e),
            StmtKind::Ghost(e) => self.ghost(e),
            StmtKind::Provide { service, handler, value } => {
                let mut val = self.expr(value);
                let given = val;
                for used in self.captured_services(service, self.ty(value)) {
                    self.use_service(used, self.span(value));
                    let seen = self.service_views(used);
                    val.top = self.union(val.top, seen);
                }
                let known = self.diags.len();
                self.check_captured_shared(service, self.ty(value), self.span(value));
                self.check_starts_in_handler(service, self.ty(value), self.span(value));
                self.check_provided_sharing(service, value, val);
                if self.diags.len() == known {
                    self.check_provided_memory(service, value, given);
                    self.check_provided_storage(service, value, val.home);
                }
                self.store_in_places_provided(value, val);
                self.check_release(value, val);
                self.check_mixing_handler(service, value);
                self.declare(handler, Cell { val, ..Cell::default() });
                self.provide(service, handler);
            }
            StmtKind::Defer(e) => self.wait_for_the_end(Late::Run(e)),
            StmtKind::Assert { cond, .. } | StmtKind::Expect(cond) => {
                self.must_hold = true;
                self.only_states = if matches!(s.kind, StmtKind::Assert { .. }) { cond } else { ExprId::NONE };
                self.condition(cond, true);
                self.only_states = ExprId::NONE;
                self.must_hold = false;
                self.learn(cond, true);
            }
            StmtKind::Assume(cond) => {
                self.must_hold = true;
                self.condition(cond, true);
                self.must_hold = false;
            }
        }
        self.parts_are_used_up(parts, !self.reach);
        self.end_text(base, s.span);
    }
    fn stated_at_the_head(&mut self, invariants: List<ExprId>) {
        if invariants.is_empty() || !self.reach {
            return;
        }
        let head = self.s.state.mark();
        let from = self.scratch.len();
        self.only_reads = true;
        for e in &self.b.expr_lists[invariants] {
            self.stated(*e);
        }
        self.only_reads = false;
        self.end_text(from, Span::NONE);
        self.s.state.undo(head);
        self.s.state.unmark();
    }
    fn stated(&mut self, e: ExprId) {
        if self.is_place(e) {
            self.look(e);
            return;
        }
        self.must_hold = true;
        self.expr(e);
        self.must_hold = false;
    }
    fn ghost(&mut self, e: ExprId) {
        let ExprKind::Assign { place, value } = self.b.exprs[e].kind else { return };
        self.stated(value);
        let mut at = place;
        loop {
            at = match self.b.exprs[at].kind {
                ExprKind::Coerce(Coercion::FromGhost, x) => {
                    let pl = self.place(x);
                    self.require_mutable(&pl, x);
                    return self.access(&pl, Access::Write, self.span(place));
                }
                ExprKind::Index(x, i) => {
                    self.stated(i);
                    x
                }
                ExprKind::Field(x, _) | ExprKind::Coerce(_, x) => x,
                _ => return,
            }
        }
    }
    pub fn discard(&mut self, e: ExprId) {
        if self.is_place(e) {
            self.look(e);
            return;
        }
        self.expr(e);
        if self.reach && self.is_linear(self.ty(e)) {
            self.report_dropped(e);
        }
    }
    fn let_stmt(&mut self, pat: PatId, init: ExprId, els: ExprId, mode: Mode) {
        if init.is_none() {
            if let PatKind::Bind { local, .. } = self.b.pats[pat].kind {
                let mut c = Cell::default();
                self.take(&mut c, Path::ROOT, self.b.pats[pat].span, true);
                self.declare(local, c);
            }
            return;
        }
        let copied = matches!(self.b.pats[pat].kind, PatKind::Bind { local, sub } if sub.is_none() && els.is_none() && self.b.locals[local].kind == LocalKind::Var);
        if mode == Mode::Mut || mode == Mode::Read && !copied && self.is_place(init) {
            return self.scrutinee(init, mode, |c, pl, owned| {
                if mode == Mode::Mut && c.b.steps(pat) && !owned {
                    c.start_iterator(&pl, init);
                    c.access(&pl, Access::Write, c.span(init));
                }
                if els.is_some() {
                    c.maybe(|c| c.expr(els));
                }
                c.bind_opened(pat, pl, owned);
                if mode == Mode::Mut
                    && let PatKind::Bind { local, sub } = c.b.pats[pat].kind
                    && sub.is_none()
                    && let Some(name) = c.named.get_mut(&local.0)
                {
                    name.whole = true;
                }
            });
        }
        if els.is_some() {
            let v = self.expr(init);
            self.hold(v, init);
            if self.rejects_only_plain(pat) {
                self.pending.last_mut().unwrap().linear = false;
            }
            self.maybe(|c| c.expr(els));
            self.pending.pop();
            let pl = self.temp_place(init, v);
            self.bind(pat, pl, true);
            return;
        }
        match self.b.pats[pat].kind {
            PatKind::Bind { local, sub } if sub.is_none() => {
                self.hands_on = self.callback_named_by(init);
                let val = self.expr(init);
                self.declare(local, Cell { val, ..Cell::default() });
            }
            _ => {
                let v = self.expr(init);
                let pl = self.temp_place(init, v);
                self.bind(pat, pl, true);
            }
        }
    }

    pub fn open(&mut self) {
        self.scopes.push(Scope {
            locals: self.locals.len() as u32,
            defers: self.defers.len() as u32,
            linears: self.linears.len() as u32,
            holders: self.holders.len() as u32,
            provides: self.provides.len() as u32,
        });
    }
    pub fn close(&mut self, span: Span) {
        self.end_scope(true, span);
    }
    fn end_scope(&mut self, results: bool, span: Span) {
        let s = *self.scopes.last().unwrap();
        if self.reach {
            self.finish_scope(self.scopes.len() - 1, true, results, span);
        }
        self.scopes.pop();
        self.locals.truncate(s.locals as usize);
        self.defers.truncate(s.defers as usize);
        self.linears.truncate(s.linears as usize);
        self.holders.truncate(s.holders as usize);
        self.provides.truncate(s.provides as usize);
    }
    pub fn wait_for_the_end(&mut self, what: Late) {
        self.defers.push(Deferred { what, locals: self.locals.len() as u32, provided: self.provides.len() as u32 });
    }
    fn finish_scope(&mut self, i: usize, kill: bool, results: bool, span: Span) {
        let s = self.scopes[i];
        let upper = |v: fn(&Scope) -> u32, len: usize, c: &Self| c.scopes.get(i + 1).map_or(len, |n| v(n) as usize);
        let ending = s.locals as usize..upper(|s| s.locals, self.locals.len(), self);
        let ended = if self.homes.is_some() && self.reach { self.note_ending(ending.clone()) } else { vec![] };
        let defers = upper(|s| s.defers, self.defers.len(), self);
        let provided = upper(|s| s.provides, self.provides.len(), self);
        let kill = kill || defers + provided > 0;
        let mut alive = ending.end;
        if defers > s.defers as usize || provided > s.provides as usize {
            let all = self.provides.clone();
            self.provides.truncate(provided);
            for d in (s.defers as usize..defers).rev() {
                let Deferred { what, locals, provided } = self.defers[d];
                self.end_down_to(&mut alive, locals as usize, provided, results, span);
                let e = match what {
                    Late::Run(e) => e,
                    Late::Close(l) => {
                        self.check_closed(l, span);
                        continue;
                    }
                };
                let tail = self.defers.split_off(d);
                let from = self.scratch.len();
                self.discard(e);
                self.end_text(from, self.span(e));
                self.defers.extend(tail);
            }
            self.note_deferred(ending.clone(), &ended);
            self.end_down_to(&mut alive, ending.start, s.provides, results, span);
            self.provides = all;
        }
        let linears = upper(|s| s.linears, self.linears.len(), self);
        for k in s.linears as usize..linears {
            let l = self.linears[k];
            if !self.quits_test {
                self.check_consumed(l, span);
            }
        }
        if kill {
            self.end_locals(ending.start..alive, results, span);
        }
    }
    fn end_down_to(&mut self, alive: &mut usize, locals: usize, provided: u32, results: bool, span: Span) {
        while self.provides.len() > provided as usize {
            let handler = self.provides.last().unwrap().1;
            if !self.s.state.cells[handler.0 as usize].val.is_none()
                && self.releases(self.b.locals[handler].ty)
                && let Some(at) = self.locals[locals..*alive].iter().rposition(|l| *l == handler.0)
            {
                self.end_locals(locals + at + 1..*alive, results, span);
                *alive = locals + at;
            }
            self.release_handler(handler, span);
            self.provides.pop();
            if self.s.tokens.is_lent(handler.0) {
                self.end_local(handler.0, results, span);
            }
        }
        self.end_locals(locals..*alive, results, span);
        *alive = locals;
    }
    fn condition(&mut self, e: ExprId, names_stay: bool) {
        self.names_stay = if names_stay { e } else { ExprId::NONE };
        self.expr(e);
    }
    fn end_named(&mut self, named: std::ops::Range<usize>, span: Span) {
        for k in named {
            let l = self.locals[k];
            if self.s.tokens.is_lent(l) && self.kind_of(l).is_some_and(|k| k != LocalKind::MutBorrow) {
                self.end_local(l, true, span);
            }
        }
    }
    fn end_named_beside(&mut self, named: std::ops::Range<usize>, v: Val, e: ExprId) -> Val {
        if named.is_empty() || !self.reach {
            return v;
        }
        self.hold(v, e);
        self.end_named(named, self.span(e));
        let op = self.pending.pop().unwrap();
        self.check_operand(&op);
        if op.poison != 0 { Val::NONE } else { v }
    }
    fn end_locals(&mut self, locals: std::ops::Range<usize>, results: bool, span: Span) {
        for k in locals {
            let r = self.locals[k];
            if self.s.tokens.is_lent(r) && self.kind_of(r) != Some(LocalKind::MutBorrow) {
                self.end_local(r, results, span);
            }
            for l in self.places_that_end_with(r) {
                self.end_local(l, results, span);
            }
        }
    }
    fn places_that_end_with(&self, r: u32) -> Vec<u32> {
        let b = self.b;
        let Some(local) = b.locals.raw.get(r as usize).filter(|l| l.ty.has(flags::CLOSURE) && matches!(l.kind, LocalKind::Var | LocalKind::Param(Mode::Move))) else { return vec![] };
        let mut ending = vec![];
        if self.s.state.cells[r as usize].gone.is_empty() {
            local.ty.any(&mut |t| {
                if let TyKind::Closure(d, c, _) = t.kind()
                    && d == self.def
                    && self.places_shown.get(c as usize).is_some_and(|x| x.is_some())
                    && b.closures[ClosureId(c)].moves
                {
                    let taken = b.closures[ClosureId(c)].captures.iter().filter(|q| !q.ghost && !self.is_copy(b.locals[q.local].ty) && self.s.tokens.is_lent(q.local.0));
                    ending.extend(taken.map(|q| q.local.0));
                }
                false
            });
        }
        ending
    }
    fn end_local(&mut self, r: u32, results: bool, span: Span) {
        let floor = self.floor;
        if !results {
            self.floor = self.pending.len();
        }
        self.kill(r, Path::ROOT, Death::ScopeEnd, span);
        self.floor = floor;
    }
    fn leave_scopes(&mut self, down_to: usize, pending: usize, (value, e): (Val, ExprId), leaves: bool, span: Span) {
        self.hold(value, e);
        self.pending.last_mut().unwrap().linear = false;
        let floor = std::mem::replace(&mut self.floor, self.pending.len() - 1);
        for i in (down_to..self.scopes.len()).rev() {
            self.finish_scope(i, true, false, span);
            if leaves || i > down_to {
                self.check_iterated(i, span);
            }
        }
        self.floor = floor;
        let after = self.pending.pop().unwrap();
        self.check_operand(&after);
        for k in pending..self.pending.len() {
            let op = self.pending[k];
            if op.linear && self.reach && !self.quits_test {
                self.report_lost_operand(&op, span);
            }
        }
    }

    fn free_text_left(&mut self, from: usize, span: Span) {
        let floor = std::mem::replace(&mut self.floor, self.pending.len());
        self.free_text(from, span);
        self.floor = floor;
    }

    pub fn leave_branch(&mut self, m: Mark, before: bool) -> Option<Delta> {
        let d = self.reach.then(|| self.s.state.capture(m));
        self.s.state.undo(m);
        self.reach = before;
        d
    }
    pub fn meet(&mut self, _m: Mark, a: Option<Delta>, b: Option<Delta>) {
        let d = self.s.state.merge(a, b, &mut self.s.sets);
        self.reach = d.is_some();
        if let Some(d) = d {
            self.s.state.apply(d);
        }
        self.s.state.unmark();
    }

    fn run_loop(&mut self, id: LoopId, given: usize, mut once: impl FnMut(&mut Self, Mark) -> Option<Delta>) -> Val {
        if !self.reach {
            self.loops.push(Loop { id, mark: Mark { trail: 0, born: 0 }, scope: self.scopes.len() as u32, pending: self.pending.len() as u32, given: given as u32, scratch: self.scratch.len() as u32, breaks: None, continues: None, value: Val::NONE });
            let m = self.s.state.mark();
            once(self, m);
            self.s.state.undo(m);
            self.s.state.unmark();
            self.loops.pop();
            self.reach = false;
            return Val::NONE;
        }
        let m = self.s.state.mark();
        if let Some(i) = self.heads.iter().position(|h| h.0 == id) {
            for k in 0..self.heads[i].1.len() {
                let (cell, seen) = self.heads[i].1[k];
                self.s.state.absorb(cell, seen, &mut self.s.sets);
            }
        }
        let mut grew_ever = false;
        let done = loop {
            let head = self.s.state.here(m);
            self.loops.push(Loop { id, mark: head, scope: self.scopes.len() as u32, pending: self.pending.len() as u32, given: given as u32, scratch: self.scratch.len() as u32, breaks: None, continues: None, value: Val::NONE });
            let exit = once(self, head);
            let l = self.loops.pop().unwrap();
            self.end_text(l.scratch as usize, Span::NONE);
            let back = self.reach.then(|| self.s.state.capture(head));
            let back = self.s.state.merge(back, l.continues, &mut self.s.sets);
            self.s.state.undo(head);
            self.reach = true;
            let grew = back.is_some_and(|d| self.s.state.widen(d, &mut self.s.sets));
            if !grew {
                break (self.s.state.merge(l.breaks, exit, &mut self.s.sets), l.value);
            }
            grew_ever = true;
        };
        if grew_ever && !self.loops.is_empty() {
            let head = self.s.state.cells_since(m);
            self.heads.retain(|h| h.0 != id);
            self.heads.push((id, head));
        } else if self.loops.is_empty() {
            self.heads.clear();
        }
        let (d, value) = done;
        self.reach = d.is_some();
        if let Some(d) = d {
            self.s.state.apply(d);
        }
        self.s.state.unmark();
        value
    }
    fn leave_loop(&mut self, id: LoopId, value: Option<Val>, e: ExprId, span: Span) {
        if !self.reach {
            return;
        }
        let Some(i) = self.loops.iter().rposition(|l| l.id == id) else { return };
        let (scope, mark) = (self.loops[i].scope as usize, self.loops[i].mark);
        let pending = if value.is_some() { self.loops[i].given } else { self.loops[i].pending } as usize;
        self.leave_scopes(scope, pending, (value.unwrap_or(Val::NONE), e), value.is_some(), span);
        if let Some(v) = value {
            self.check_break_value(v, scope, self.loops[i].scratch as usize, span);
        }
        self.free_text_left(self.loops[i].scratch as usize, span);
        let d = self.s.state.capture(mark);
        let l = &mut self.loops[i];
        match value {
            Some(v) => {
                l.value = if self.s.state.has_cells { l.value.join_apart(v, &mut self.s.sets) } else { l.value.join(v, &mut self.s.sets) };
                l.breaks = self.s.state.merge(l.breaks.take(), Some(d), &mut self.s.sets);
            }
            None => l.continues = self.s.state.merge(l.continues.take(), Some(d), &mut self.s.sets),
        }
        self.reach = false;
    }
    fn check_break_value(&mut self, v: Val, scope: usize, text: usize, span: Span) {
        let from = self.scopes.get(scope).map_or(self.locals.len(), |s| s.locals as usize);
        let all = v.all(&mut self.s.sets);
        let escaping = self.s.sets.get(all).iter().copied().find(|t| {
            let r = self.s.tokens.root(*t);
            r != NOWHERE && self.kind_of(r) != Some(LocalKind::MutBorrow) && (self.locals[from..].contains(&r) || self.scratch[text..].contains(&r))
        });
        if let Some(t) = escaping {
            self.report_escape(t, flow::DEEP, span, "the loop");
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn for_loop(&mut self, id: LoopId, pat: PatId, iter: ExprId, source: IterSource, mode: Mode, body: ExprId, invariants: List<ExprId>) -> Val {
        let cell = self.b.locals.len() + 1 + id.0 as usize;
        self.s.state.grow(cell + 1);
        self.s.tokens.ensure_root(cell as u32);
        let mut item = Place { root: NOWHERE, path: Path::ROOT, skipped: Some(0), lent: Set::EMPTY, val: Val::NONE, reach: Reach::Owned, behind: false, viewed: false, sliced: false, lasting: false, expr: iter };
        let mut held = Cell::default();
        let mut owned = true;
        match source {
            IterSource::Range => {
                self.read(iter);
            }
            IterSource::Slice | IterSource::Array if mode != Mode::Move => {
                let pl = self.element_place(iter);
                if mode == Mode::Mut {
                    self.require_mutable(&pl, iter);
                }
                self.access(&pl, if mode == Mode::Mut { Access::Borrow } else { Access::Read }, self.span(iter));
                held.place = self.borrow(&pl, mode == Mode::Mut);
                held.val = pl.val;
                item.lent = held.place;
                item.val = pl.val;
                item.behind = pl.behind;
                item.reach = if mode == Mode::Mut { Reach::Exclusive } else { Reach::Shared };
                item.viewed = !crate::place::is_view(self.b.pats[pat].ty);
                owned = false;
            }
            IterSource::Slice | IterSource::Array => {
                let v = self.expr(iter);
                let inline = matches!(self.ty(iter).kind(), TyKind::Array(..));
                held.val = v;
                item.val = if inline { v } else { self.behind(v) };
            }
            IterSource::Generator | IterSource::Next { .. } => {
                if let IterSource::Next { method, args } = source {
                    let callee = Callee::Fn { def: method, args };
                    self.check_starts(callee, u64::MAX, self.span(iter));
                    self.check_slices_kept(callee, self.p.sig(method), args, self.span(iter));
                    self.check_what_its_callbacks_keep(callee, args, None, self.span(iter));
                }
                let v = if mode == Mode::Mut {
                    let pl = self.place_or_temp(iter);
                    self.require_mutable(&pl, iter);
                    self.access(&pl, Access::Borrow, self.span(iter));
                    self.start_iterator(&pl, iter);
                    held.place = self.borrow(&pl, true);
                    pl.val
                } else {
                    if source != IterSource::Generator && !self.runs_to_its_end(self.ty(iter)) {
                        self.check_kept(iter, self.ty(iter), Ty::UNIT);
                    }
                    self.consume_iterator(iter)
                };
                if let IterSource::Next { method, args } = source {
                    self.check_parts_of_items(iter, (method, args), v);
                }
                self.runs_within(v, self.ty(iter), iter);
                held.val = v;
                item.val = self.items_for(pat, v, self.ty(iter));
                if mode != Mode::Mut && self.homes.is_some() && self.reach {
                    self.note_made(iter, item.val.home);
                }
                let made = item.val.all(&mut self.s.sets);
                if let Some(given) = self.item_given_by(self.ty(iter)).filter(|t| self.props(*t) & (props::REFS | props::CHANNELS) != 0)
                    && self.may_be_made_by_a_callback(made)
                {
                    item.val = self.with_what_cells_may_get(item.val, given);
                }
            }
        }
        self.s.state.declare(cell, held);
        let holders = self.holders.len();
        self.holders.push(cell as u32);
        let closed = matches!(source, IterSource::Generator | IterSource::Next { .. }) && mode != Mode::Mut;
        if closed {
            self.iterated.push(Iterated { cell: cell as u32, iter, scope: self.scopes.len() as u32 });
        }
        let given_item = match source {
            IterSource::Slice | IterSource::Array => crate::place::element_of(self.ty(iter)),
            _ => self.item_given_by(self.ty(iter)),
        };
        let given = self.pending.len();
        if owned && self.is_linear(self.ty(iter)) {
            self.hold(Val::NONE, iter);
        }
        let acts = self.acts;
        let v = self.run_loop(id, given, |c, m| {
            let now = c.s.state.cells[cell];
            if now.poison != 0 && c.reach {
                c.report_iterated(iter, now.poison);
            }
            let out = c.reach.then(|| c.s.state.capture(m));
            c.forget_names_of_places();
            c.open();
            let item = if owned { c.item_place(iter, item.val) } else { item };
            let item = c.behind_a_place(item, item.val, given_item, owned);
            c.bind(pat, item, owned && !given_item.is_some_and(crate::pattern::is_lent));
            c.stated_at_the_head(invariants);
            let known = c.facts.len();
            if source == IterSource::Range {
                c.learn_range(pat, iter);
            }
            c.expr(body);
            c.facts.truncate(known);
            c.close(Span::NONE);
            out
        });
        if self.acts > acts && mode == Mode::Read && matches!(source, IterSource::Slice | IterSource::Array) {
            self.copy_without_origin(iter);
        }
        self.pending.truncate(given);
        self.holders.truncate(holders);
        if closed {
            self.iterated.pop();
        }
        v
    }
    pub fn may_be_made_by_a_callback(&self, homes: Set) -> bool {
        let is_known = |t: u32| matches!(self.s.tokens.all[t as usize], Token::Param { local, .. } if !self.is_callback(self.b.locals[local].ty));
        self.s.sets.get(homes).iter().any(|t| !is_known(*t))
    }
    pub fn item_given_by(&self, t: Ty) -> Option<Ty> {
        if !matches!(t.kind(), TyKind::Param(..)) {
            return self.item_of(t);
        }
        self.item_given(&self.sig?.generics, t)
    }
    pub fn item_given(&self, g: &Generics, t: Ty) -> Option<Ty> {
        let TyKind::Param(i, _) = t.kind() else { return self.item_of(t) };
        if let GenericKind::Implicit(b) = g.params.get(i as usize)?.kind {
            return b.as_adt().and_then(|(_, args)| args.first().copied());
        }
        let iter = *self.p.lang.items.get(&dream_base::sym::ITER)?;
        let item = self.p.traits.get(&iter)?.assoc.first().copied()?;
        let given = Ty::new(TyKind::Assoc { of: t, trait_: iter, args: &[], name: item });
        Some(dream_sema::resolve::normalize_in(self.p, &g.bounds, given)).filter(|x| *x != given)
    }
    fn forget_names_of_places(&mut self) {
        for h in 0..self.holders.len() {
            let i = self.holders[h] as usize;
            let c = self.s.state.cells[i];
            let [place, top, deep] = [c.place, c.val.top, c.val.deep].map(|s| {
                let (tokens, b, locals) = (&self.s.tokens, self.b, &self.locals);
                self.s.sets.filter(s, |t| match tokens.all[t as usize] {
                    Token::Loan { root, .. } => b.locals.raw.get(root as usize).is_none_or(|l| l.kind != LocalKind::MutBorrow) || locals.contains(&root),
                    _ => true,
                })
            });
            if (place, top, deep) != (c.place, c.val.top, c.val.deep) {
                self.s.state.set(i, Cell { place, val: Val { top, deep, ..c.val }, ..c });
            }
        }
    }
    fn consume_iterator(&mut self, iter: ExprId) -> Val {
        if let ExprKind::Local(l) = self.b.exprs[iter].kind {
            let i = l.0 as usize;
            let c = self.s.state.cells[i];
            if c.started {
                self.s.state.set(i, Cell { started: false, ..c });
            }
        }
        self.expr(iter)
    }
    pub fn items_for(&mut self, pat: PatId, v: Val, t: Ty) -> Val {
        let lent = self.item_given_by(t).filter(|t| crate::pattern::is_lent(*t));
        self.items_of(v, t, lent.unwrap_or(self.b.pats[pat].ty))
    }
    pub fn items_of(&mut self, v: Val, t: Ty, item: Ty) -> Val {
        let views = if matches!(t.kind(), TyKind::Opaque(..) | TyKind::Param(..)) { v.deep } else { v.views(&mut self.s.sets) };
        if views.is_empty() {
            return Val { top: views, deep: views, ..v };
        }
        let seen = self.viewed(item);
        let top = self.supplying(views, &seen.top, &seen.open[0]);
        let deep = self.supplying(views, &seen.deep, &seen.open.concat());
        Val { top, deep, ..v }
    }
    pub fn only_what_fits(&mut self, v: Val, t: Ty) -> Val {
        if v.top.is_empty() && v.deep.is_empty() {
            return v;
        }
        let seen = self.viewed(t);
        if self.may_view_anything(&seen.open[0]) {
            return v;
        }
        let top = self.supplying(v.top, &seen.top, &seen.open[0]);
        let deep = self.supplying(v.deep, &seen.deep, &seen.open[1]);
        Val { top, deep, ..v }
    }
    pub fn may_view_anything(&self, open: &[Ty]) -> bool {
        let built = self.flow.map_or(!0, |f| f.built);
        open.iter().any(|t| !matches!(t.kind(), TyKind::Param(i, _) if i < 64 && built >> i & 1 == 0))
    }
    fn supplying(&mut self, from: Set, wanted: &[Ty], open: &[Ty]) -> Set {
        if self.may_view_anything(open) {
            return from;
        }
        let (p, b, tokens) = (self.p, self.b, &self.s.tokens);
        self.s.sets.filter(from, |t| {
            let root = match tokens.all[t as usize] {
                Token::Loan { root, .. } => root,
                Token::Param { local, slot } if slot as usize == flow::PLACE => local.0,
                Token::Param { local, slot } if slot as usize == flow::TOP && matches!(b.locals[local].ty.kind(), TyKind::Slice(_) | TyKind::View(_)) => local.0,
                _ => return true,
            };
            let Some(l) = b.locals.raw.get(root as usize) else { return wanted.iter().any(|w| *w != Ty::ERROR) };
            wanted.iter().any(|w| *w != Ty::ERROR && contains(p, if matches!(l.ty.kind(), TyKind::Slice(_)) { l.ty } else { content_of(l.ty) }, *w, true))
        })
    }
    pub fn is_running(&mut self, pl: &Place) -> bool {
        if pl.root == NOWHERE {
            return pl.behind;
        }
        if self.kind_of(pl.root) != Some(LocalKind::MutBorrow) {
            return self.is_body_local(pl.root) && self.s.state.cells[pl.root as usize].started;
        }
        let roots = self.lent_from(pl.root);
        roots.is_empty() || roots.into_iter().any(|r| self.s.state.cells[r as usize].started)
    }
    fn lent_from(&mut self, borrow: u32) -> Vec<u32> {
        let (mut seen, mut left, mut out) = (vec![], vec![borrow], vec![]);
        while let Some(at) = left.pop() {
            if seen.contains(&at) {
                continue;
            }
            seen.push(at);
            if self.kind_of(at) != Some(LocalKind::MutBorrow) {
                if !self.is_body_local(at) {
                    return vec![];
                }
                if self.holds_iterator(self.b.locals[LocalId(at)].ty) {
                    out.push(at);
                }
                continue;
            }
            let c = self.s.state.cells[at as usize];
            for set in [c.place, c.val.top] {
                for i in 0..self.s.sets.get(set).len() {
                    let t = self.s.sets.get(set)[i];
                    match self.s.tokens.all[t as usize] {
                        Token::Loan { root, .. } if root != NOWHERE => left.push(root),
                        Token::Param { local, .. } => left.push(local.0),
                        _ => return vec![],
                    }
                }
            }
        }
        out
    }
    pub fn start_iterator(&mut self, pl: &Place, e: ExprId) {
        let mut e = e;
        while let ExprKind::Coerce(_, x) = self.b.exprs[e].kind {
            e = x;
        }
        if pl.root != NOWHERE && !self.is_body_local(pl.root) || !self.holds_iterator(self.ty(e)) {
            return;
        }
        if pl.root == NOWHERE {
            if self.reach && pl.behind && !self.p.is_trusted(self.def) && !self.p.is_std(self.def) && !self.can_move_running(self.ty(e)) {
                self.report_buried_iterator(e);
            }
            return;
        }
        let kind = self.kind_of(pl.root);
        let is_borrowed = kind == Some(LocalKind::MutBorrow);
        let roots = if is_borrowed { self.lent_from(pl.root) } else { vec![pl.root] };
        let is_buried = is_borrowed || pl.behind && kind != Some(LocalKind::Param(Mode::Mut));
        if self.reach && is_buried && !self.can_move_running(self.ty(e)) && (roots.is_empty() || self.closes_itself(self.ty(e))) {
            self.report_buried_iterator(e);
        }
        for r in roots.into_iter().chain([pl.root]) {
            let c = self.s.state.cells[r as usize];
            self.s.state.set(r as usize, Cell { started: true, ..c });
        }
    }

    fn arms(&mut self, arms: List<Arm>, pl: Place, owned: bool) -> Val {
        let m = self.s.state.mark();
        let mut start = m;
        let before = self.reach;
        let mut out = Val::NONE;
        let mut merged = None;
        for arm in &self.b.arms[arms] {
            self.open();
            self.bind_opened(arm.pat, pl, owned);
            let mut fell = None;
            if arm.guard.is_some() {
                let siblings = self.siblings;
                self.hold_place(pl, Mode::Read, pl.expr);
                self.siblings = self.pending.len();
                let bound = self.scopes.last().unwrap().locals as usize..self.locals.len();
                let from = self.locals.len();
                self.condition(arm.guard, true);
                self.siblings = siblings;
                self.check_guard_kept(bound);
                let matched = self.pending.pop().unwrap();
                self.check_operand(&matched);
                let holds = self.s.state.mark();
                self.end_named(from..self.locals.len(), self.span(arm.guard));
                fell = self.reach.then(|| self.s.state.capture(m));
                self.s.state.undo(holds);
                self.s.state.unmark();
            }
            let from = self.locals.len();
            let v = self.expr(arm.body);
            self.hold(v, arm.body);
            let outliving = self.take_outliving(from);
            self.close(self.span(arm.body));
            self.locals.extend(outliving);
            let op = self.pending.pop().unwrap();
            self.check_operand(&op);
            out = self.join_apart(out, v);
            let d = self.reach.then(|| self.s.state.capture(m));
            self.s.state.undo(start);
            self.reach = before;
            merged = self.s.state.merge(merged, d, &mut self.s.sets);
            if let Some(f) = fell {
                self.s.state.widen(f, &mut self.s.sets);
                start = self.s.state.here(m);
            }
        }
        self.s.state.undo(m);
        self.reach = merged.is_some();
        if let Some(d) = merged {
            self.s.state.apply(d);
        }
        self.s.state.unmark();
        out
    }
    fn check_guard_kept(&mut self, bound: std::ops::Range<usize>) {
        for k in bound {
            let root = self.locals[k];
            if self.reach && self.is_body_local(root) && let Some(g) = self.s.sets.get(self.s.state.cells[root as usize].gone).first() {
                self.report_moved_by_guard(LocalId(root), self.s.tokens.gone[*g as usize]);
            }
        }
    }
    fn recover(&mut self, value: ExprId, ok: Val, err: Val, arms: List<Arm>, returns: bool) -> Val {
        let m = self.s.state.mark();
        let before = self.reach;
        let pl = self.temp_place(value, err);
        let v = self.arms(arms, pl, true);
        let left = self.leave_branch(m, before);
        let right = returns.then(Delta::default);
        self.meet(m, left, right);
        self.join_apart(ok, v)
    }
    fn part(&self, e: ExprId, i: usize) -> Ty {
        self.ty(e).as_adt().and_then(|(_, args)| args.get(i).copied()).unwrap_or(Ty::UNIT)
    }
    fn errors_of(&self, e: ExprId) -> Ty {
        match self.b.exprs[e].kind {
            ExprKind::Call { fails, .. } => fails,
            ExprKind::Coerce(_, x) => self.errors_of(x),
            _ => Ty::UNIT,
        }
    }
    fn check_kept(&mut self, e: ExprId, given: Ty, used: Ty) {
        if self.reach && self.is_linear(given) && !self.is_linear(used) {
            self.report_lost(e, given);
        }
    }
    fn otherwise(&mut self, ok: Val, block: ExprId, returns: bool) -> Val {
        let v = if returns { self.maybe(|c| c.expr(block)) } else { self.expr(block) };
        self.join_apart(ok, v)
    }

    fn scrutinee(&mut self, e: ExprId, mode: Mode, f: impl FnOnce(&mut Self, Place, bool)) {
        if mode == Mode::Read
            && let ExprKind::Tuple(l) = self.b.exprs[e].kind
            && self.b.expr_lists[l].iter().any(|x| self.is_place(*x) && !self.is_copy(self.ty(*x)))
        {
            let pl = self.borrowed_tuple(e);
            return f(self, pl, false);
        }
        if mode == Mode::Move || !self.is_place(e) {
            let v = self.expr(e);
            let pl = self.temp_place(e, v);
            return f(self, pl, true);
        }
        let pl = self.place(e);
        let pl = self.through_view(pl, e);
        if mode == Mode::Mut {
            self.require_mutable(&pl, e);
        }
        self.access(&pl, Access::Read, self.span(e));
        f(self, pl, false);
    }

    fn borrowed_tuple(&mut self, e: ExprId) -> Place {
        let base = self.pending.len();
        order::turns(self.b, e, &mut |_, _, x| {
            if self.is_place(x) && !self.is_copy(self.ty(x)) {
                let pl = self.place(x);
                self.access(&pl, Access::Read, self.span(x));
                self.hold_place(pl, Mode::Read, x);
            } else {
                self.operand_value(x);
            }
        });
        let mut lent = Set::EMPTY;
        for i in base..self.pending.len() {
            if let Some(pl) = self.pending[i].place {
                let s = self.borrow(&pl, false);
                lent = self.union(lent, s);
            }
        }
        let val = self.collect(base);
        Place { root: NOWHERE, path: Path::ROOT, skipped: Some(0), lent, val, reach: Reach::Shared, behind: true, viewed: false, sliced: false, lasting: false, expr: e }
    }

    fn may_leave(&mut self, ok: Val, value: Val, e: ExprId, failing: bool) {
        if !self.reach {
            return;
        }
        let scope = self.runs.last().map_or(0, |r| r.scope as usize);
        let base = self.runs.last().map_or(0, |r| r.pending as usize);
        let quiet = value.is_none() && self.homes.is_none() && self.iterated.is_empty() && self.sig.is_none_or(|s| s.generator.is_none()) && self.once_params == 0 && self.defers.len() == self.scopes[scope].defers as usize && self.linears.len() == self.scopes[scope].linears as usize && self.provides.len() == self.scopes[scope].provides as usize && self.runs.is_empty();
        if quiet && !self.pending[base..].iter().any(|o| o.linear) {
            return;
        }
        self.hold(ok, e);
        self.pending.last_mut().unwrap().linear = false;
        self.maybe(|c| c.leave_fn(value, e, failing));
        self.pending.pop();
    }
    pub fn leave_fn(&mut self, v: Val, e: ExprId, failing: bool) {
        if !self.reach {
            return;
        }
        let span = self.span(e);
        let was = std::mem::replace(&mut self.fails, failing);
        match self.runs.last() {
            None => {
                let v = if !failing && self.sig.is_some_and(|s| s.ret == Ty::UNIT) { Val::NONE } else { v };
                self.hold(v, e);
                self.pending.last_mut().unwrap().linear = false;
                let n = self.pending.len() - 1;
                self.leave_with_value(0, 0, n, span);
                self.note_skipped_callbacks();
                self.note_shown(v, failing);
                self.check_handed_by_handler(v, e);
                if let Some(f) = self.flow
                    && (failing || self.when == Leaving::Anyhow)
                {
                    let out = self.sig.map_or(Ty::ERROR, |s| if failing { Ty::error_set(&s.fails) } else { s.ret });
                    self.check_sink(v, if failing { f.error } else { f.result }, out, e, failing);
                    if failing {
                        self.check_error_sources(v, e);
                    }
                    if !failing && self.sig.is_some_and(|s| s.generator.is_none()) {
                        let item = match self.sig.map(|s| s.ret.kind()) {
                            Some(TyKind::Opaque(d, _)) => self.p.opaque.get(&d).map(|o| o.item),
                            _ => None,
                        };
                        self.check_result_sources(v, e, item);
                    }
                }
                self.check_filled(span);
            }
            Some(r) => {
                let (scope, pending, mark, text) = (r.scope as usize, r.pending as usize, r.mark, r.scratch as usize);
                let v = self.without_copied_numbers(v, e);
                let v = self.at_home_of_params(v);
                self.check_closure_exit(v, e, failing);
                let closure = &self.b.closures[self.runs.last().unwrap().closure];
                let v = self.without_given(v, closure);
                let quits = std::mem::replace(&mut self.quits_test, !failing && self.b.stops_a_test.contains(&e));
                self.leave_scopes(scope, pending, (v, e), true, span);
                self.quits_test = quits;
                self.end_copies_of_closures(span);
                self.free_text_left(text, span);
                self.check_filled_params(span);
                self.note_filled_params(span);
                let d = self.s.state.capture(mark);
                let r = self.runs.last_mut().unwrap();
                r.returns = self.s.state.merge(r.returns.take(), Some(d), &mut self.s.sets);
                if failing {
                    r.error = if self.s.state.has_cells { r.error.join_apart(v, &mut self.s.sets) } else { r.error.join(v, &mut self.s.sets) };
                } else {
                    r.value = if self.s.state.has_cells { r.value.join_apart(v, &mut self.s.sets) } else { r.value.join(v, &mut self.s.sets) };
                }
            }
        }
        self.fails = was;
        self.reach = false;
    }
    fn note_filled_params(&mut self, span: Span) {
        let run = self.runs.last().unwrap();
        let (given, mut filled) = (run.given, run.filled);
        for q in self.b.closures[run.closure].params.iter().filter(|q| q.mode == Mode::Mut) {
            let home = self.s.state.cells[q.local.0 as usize].val.home;
            let known = self.s.sets.get(given).to_vec();
            let brought = self.s.sets.filter(home, |t| !known.contains(&t));
            filled = self.union(filled, brought);
        }
        self.runs.last_mut().unwrap().filled = filled;
        self.check_made_with_handed(filled, span);
    }
    fn check_filled(&mut self, span: Span) {
        for o in self.flow.map_or(&[][..], |f| &f.from).iter().filter(|o| o.is_filled()) {
            let Some(l) = self.b.params.get(o.into as usize).copied() else { continue };
            let poison = self.s.state.cells[l.0 as usize].poison;
            if poison != 0 && !self.told_of_a_store() {
                self.report_poisoned(l, poison, span);
            }
        }
    }
    fn told_of_a_store(&self) -> bool {
        self.diags.iter().any(|d| d.code == "E0505")
    }
    fn check_filled_params(&mut self, span: Span) {
        let params = &self.b.closures[self.runs.last().unwrap().closure].params;
        for q in params.iter().filter(|q| q.mode == Mode::Mut) {
            let poison = self.s.state.cells[q.local.0 as usize].poison;
            if poison != 0 && !self.told_of_a_store() && self.s.tokens.root(self.events[poison as usize].token) != q.local.0 {
                self.report_poisoned(q.local, poison, span);
            }
        }
    }
    fn leave_with_value(&mut self, scope: usize, pending: usize, value: usize, span: Span) {
        let floor = std::mem::replace(&mut self.floor, value);
        let op = self.pending[value];
        self.quits_test = self.p.defs[self.def].kind == DefKind::Test;
        for i in (scope..self.scopes.len()).rev() {
            self.finish_scope(i, false, false, span);
            self.check_iterated(i, span);
        }
        self.check_handed_out();
        self.floor = floor;
        for k in pending..value {
            let lost = self.pending[k];
            if lost.linear && !self.quits_test {
                self.report_lost_operand(&lost, span);
            }
        }
        self.quits_test = false;
        let after = self.pending.pop().unwrap();
        if after.poison != op.poison {
            self.check_operand(&after);
        }
    }

    fn may_end_here(&mut self, span: Span) {
        if self.defers.is_empty() && self.provides.is_empty() && self.iterated.is_empty() || self.is_run_to_its_end() {
            return;
        }
        self.maybe(|c| {
            let floor = std::mem::replace(&mut c.floor, c.pending.len());
            let quits = std::mem::replace(&mut c.quits_test, true);
            for i in (0..c.scopes.len()).rev() {
                c.finish_scope(i, false, false, span);
                c.check_iterated(i, span);
            }
            c.check_handed_out();
            c.quits_test = quits;
            c.floor = floor;
            c.reach = false;
        });
    }
    fn yields(&mut self, v: ExprId) -> Val {
        let val = if self.is_place(v) && !self.is_copy(self.ty(v)) { self.place_value(v) } else { self.expr(v) };
        let known = self.diags.len();
        if let (Some(f), true) = (self.flow, self.reach) {
            self.check_sink(val, f.item, self.ty(v), v, false);
            self.check_result_sources(val, v, None);
        }
        let kept = self.diags.len() == known;
        if self.reach {
            self.check_handed_out();
            if kept {
                self.note_handed_out(val);
            }
            self.note_suspension();
            if self.homes.is_some() {
                self.note_ending(0..self.locals.len());
            }
            self.check_filled(self.span(v));
            self.check_held_across_yield(self.span(v));
            self.may_end_here(self.span(v));
        }
        if let Some(handler) = self.p.handler_that_waits(self.def)
            && self.changes_between_items(handler)
        {
            self.kill(self.b.params[0].0, Path::ROOT, Death::Waited, self.span(v));
        }
        Val::NONE
    }

    pub fn allocate(&mut self, span: Span) -> Set {
        if !self.runs.is_empty() && let Some(d) = self.p.lang.items.get(&dream_base::sym::ALLOC) {
            self.use_service(Ty::new(TyKind::Service(*d, &[])), span);
        }
        self.alloc_region()
    }
    pub fn provide(&mut self, service: Ty, handler: LocalId) {
        let is_alloc = matches!(service.kind(), TyKind::Service(d, _) if self.p.lang.items.get(&dream_base::sym::ALLOC) == Some(&d));
        if is_alloc && !self.alloc_handlers.contains(&handler) {
            self.alloc_handlers.push(handler);
        }
        self.provides.push((service, handler));
    }
    pub fn alloc_region(&mut self) -> Set {
        let alloc = self.p.lang.items.get(&dream_base::sym::ALLOC).copied();
        let local = self.provides.iter().rev().find(|(s, _)| matches!(s.kind(), TyKind::Service(d, _) if Some(d) == alloc)).map(|x| x.1);
        match local {
            Some(handler) => self.token(Token::Region { handler }),
            None => self.token(Token::Caller { alloc: true }),
        }
    }
    fn release_handler(&mut self, h: LocalId, span: Span) {
        let c = self.s.state.cells[h.0 as usize];
        if c.poison != 0 && self.releases(self.b.locals[h].ty) {
            self.report_poisoned(h, c.poison, span);
        }
    }
    fn releases(&self, t: Ty) -> bool {
        let Some(tr) = self.p.lang.items.get(&dream_base::Symbol::intern("Release")) else { return false };
        self.impl_of(*tr, t, &[]).is_some()
    }
}

fn holds_address(p: &Program, t: Ty) -> bool {
    match t.kind() {
        TyKind::Ptr(_) => true,
        TyKind::Array(x, _) => holds_address(p, x),
        TyKind::Tuple(ts) => ts.iter().any(|x| holds_address(p, *x)),
        TyKind::Adt(d, args) => p.lang.items.get(&sym::OPTION) == Some(&d) && holds_address(p, args[0]),
        _ => false,
    }
}
