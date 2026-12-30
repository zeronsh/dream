use crate::call::Operand;
use crate::cx::{InstKey, Part};
use crate::fx::*;
use crate::layout::*;
use crate::scan;
use crate::ssa::*;
use crate::turns::Owns;
use dream_ir::{BinOp as B, Cc, Hint, TrapCode};
use dream_thir::*;

const MAX_UNROLLED: u32 = 4000;
const DUPLICATE: u32 = 240;

#[derive(Clone, Copy)]
struct Consumer {
    id: LoopId,
    pat: PatId,
    body: ExprId,
    invariants: dream_base::List<ExprId>,
    owned: bool,
    rest: Option<Var>,
    lent: ExprId,
    ours: bool,
    of: Option<u32>,
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    pub fn for_loop(&mut self, e: ExprId) {
        let ExprKind::For { id, pat, iter, source, mode, body, invariants } = self.kind(e) else { panic!("not a loop") };
        let ours = matches!(source, IterSource::Generator | IterSource::Next { .. }) && mode != Mode::Mut && self.gives_what_is_ours(iter);
        let of = if !ours && matches!(source, IterSource::Generator | IterSource::Next { .. }) && mode != Mode::Mut && !matches!(self.body().pats[pat].kind, PatKind::Bind { .. }) { self.env_of_what_a_loop_gets(iter) } else { None };
        let c = Consumer { id, pat, body, invariants, ours, of, owned: mode != Mode::Mut, rest: None, lent: if mode == Mode::Mut && matches!(source, IterSource::Slice | IterSource::Array) { iter } else { ExprId::NONE } };
        match source {
            IterSource::Range => self.for_range(c, iter),
            IterSource::Slice | IterSource::Array => {
                let loose = self.loose.len();
                let (p, l) = match mode {
                    Mode::Mut => self.changeable_sequence(iter),
                    _ => self.sequence(iter),
                };
                let p = match (mode, self.kind(iter)) {
                    (Mode::Move, _) => self.stays_as_it_is(iter, p, l, body),
                    (Mode::Read, ExprKind::Coerce(Coercion::ArrayToSlice, x)) => self.kept_from_changes(x, p, l, ExprId::NONE),
                    (Mode::Read, _) => self.kept_from_changes(iter, p, l, ExprId::NONE),
                    _ => p,
                };
                let adopts = self.adopts(iter, mode, p);
                let depth = self.scopes.len();
                let of = if adopts && self.is_left(iter, loose) { self.env_of_the_unnamed(iter, l) } else { None };
                let is_ours = of.is_some() || adopts && self.is_left_to_us(iter, l, loose);
                if adopts && !is_ours && self.is_left(iter, loose) {
                    self.beside_an_alloc_that_takes_back(|s| s.tell_dropped_from_outside(iter, l.ty));
                    if !self.takes_a_part(pat) {
                        self.tell_left_to_nobody(iter, l);
                    }
                }
                let (c, p) = if is_ours { self.beside(of, |s| s.keep_the_rest(Consumer { of, ..c }, p, l)) } else { (c, p) };
                self.for_elements(c, p, l, adopts);
                self.close_scopes(depth);
                let unit = self.lay(Ty::UNIT);
                self.give_back_loose(e, loose, Self::unit(), unit, None);
            }
            IterSource::Generator | IterSource::Next { .. } => {
                let l = self.lay_of(iter);
                let loose = self.loose.len();
                let p = if self.is_place(iter) { self.place(iter) } else { self.eval(iter, None) };
                if self.b.dead() {
                    return;
                }
                let (p, l) = self.through(p, l);
                match source {
                    IterSource::Next { method, args } if !matches!(l.ty.kind(), TyKind::Opaque(..)) => {
                        let args = self.mono_list(args);
                        self.for_next(c, p, l, Some((method, args)));
                    }
                    _ if matches!(p, Place::Known(_)) || matches!(l.ty.kind(), TyKind::Opaque(..)) => self.for_generator(c, p, l),
                    _ => {
                        let method = self.next_method(l.ty);
                        self.for_next(c, p, l, method);
                    }
                }
                let unit = self.lay(Ty::UNIT);
                self.give_back_loose(e, loose, Self::unit(), unit, None);
            }
        }
    }

    fn stays_as_it_is(&mut self, iter: ExprId, p: Place, l: Lay, body: ExprId) -> Place {
        let Place::Mem(a) = p else { return p };
        let is_copied = !a.temp && matches!(l.kind, Kind::Array { .. }) && dream_sema::resolve::is_copy(self.cx.p, l.ty);
        if !a.refilled && !is_copied || self.b.dead() {
            return p;
        }
        let b = self.body();
        let is_still = scan::root_local(b, iter).is_some_and(|x| if is_copied { !b.locals[x].mutable && b.locals[x].kind == LocalKind::Var || !scan::mentions(b, body, x) } else { !scan::assigns_to(b, body, x) });
        if is_still {
            return Place::Mem(Addr { refilled: false, ..a });
        }
        let t = self.temp(l).kept();
        self.copy(t, a, l, false);
        Place::Mem(t)
    }
    fn keep_the_rest(&mut self, c: Consumer, p: Place, l: Lay) -> (Consumer, Place) {
        let is_list = matches!(l.ty.kind(), TyKind::Adt(d, _) if d == self.cx.lang.vec);
        if !is_list && !(matches!(l.kind, Kind::Array { .. }) && matches!(p, Place::Mem(_)) && self.cx.owns(l.ty) != Owns::Nothing) {
            return (c, p);
        }
        let list = if !is_list {
            p
        } else if l.ssa {
            Place::Val(self.read(p, l))
        } else {
            let t = self.temp(l).kept();
            self.put(t, p, l);
            Place::Mem(t)
        };
        let zero = self.b.size(0);
        let from = self.b.new_var(self.b.word(), zero);
        self.defer(Action::DisposeRest { list: Bind { place: list, lay: l }, from });
        (Consumer { rest: Some(from), ..c }, list)
    }
    fn consume(&mut self, c: Consumer, item: Place, l: Lay, moved: bool, brk: Option<JoinId>, cont: JoinId) {
        let names = self.frames[self.fr].names.len();
        self.bind(c.pat, item, l, moved, &[]);
        if c.lent.is_some() {
            self.name_a_place(c.pat, c.lent, true);
        }
        let ours = c.of.or(self.here_if(c.rest.is_some() || c.ours));
        self.drop_unbound(ours, c.pat, item, l, &[]);
        self.claim_all(&self.body().expr_lists[c.invariants]);
        let unit = self.lay(Ty::UNIT);
        self.push_scope(Scope::Loop { frame: self.fr, id: c.id, brk, cont: Some(cont), dst: None, lay: unit });
        let owned = self.dying(c.pat);
        self.with_scratch(c.body, |s| s.while_owned(owned, unit, None, |s, d| s.eval_turn(c.body, d)));
        self.frames[self.fr].names.truncate(names);
        self.b.goto(cont, &[]);
        self.scopes.pop();
        self.b.seal(cont);
    }

    fn only_thinks(&self, e: ExprId) -> bool {
        let ExprKind::Block { stmts, tail } = self.kind(e) else { return false };
        tail.is_none()
            && self.body().stmts[stmts].iter().all(|s| match s.kind {
                StmtKind::Ghost(_) => true,
                StmtKind::Assert { cond, .. } => !self.cx.opts.check_facts && self.fact(cond, fact::HOLDS) || scan::only_states(self.cx.p, self.body(), cond),
                StmtKind::Let { init, els, .. } => init.is_some() && els.is_none() && self.cx.is_ghost(self.body().exprs[init].ty),
                _ => false,
            })
    }

    fn for_range(&mut self, c: Consumer, iter: ExprId) {
        let (lo, hi, inclusive, tl) = match self.kind(iter) {
            ExprKind::Range { lo, hi, inclusive } if lo.is_some() => {
                let tl = self.lay_of(lo);
                let a = self.scalar(lo);
                let b = if hi.is_some() { Some(self.scalar(hi)) } else { None };
                (a, b, inclusive, tl)
            }
            _ => {
                let (p, l) = self.operand(iter);
                let inclusive = matches!(l.ty.kind(), TyKind::Adt(d, _) if d == self.cx.lang.range_inclusive);
                let v = self.read(p, l);
                if self.b.dead() {
                    return;
                }
                (v[0], v.get(1).copied(), inclusive, l.fields()[0].lay)
            }
        };
        if self.b.dead() || hi.is_some() && self.only_thinks(c.body) {
            return;
        }
        let signed = matches!(tl.ty.kind(), TyKind::Int(i) if i.signed());
        let ty = tl.comps[0].ty;
        let brk = self.b.join(0);
        if let Some(hi) = hi
            && inclusive
        {
            let enter = self.b.join(0);
            let some = self.b.cmp(if signed { Cc::Sle } else { Cc::Ule }, lo, hi);
            self.b.branch(some, enter, brk, Hint::None);
            self.b.seal(enter);
            if self.b.dead() {
                self.b.seal(brk);
                return;
            }
        }
        let iv = self.b.new_var(ty, lo);
        self.b.loop_begin();
        let cont = self.b.join(0);
        let i = self.b.get(iv);
        if let Some(hi) = hi
            && !inclusive
        {
            let enter = self.b.join(0);
            let more = self.b.cmp(if signed { Cc::Slt } else { Cc::Ult }, i, hi);
            self.b.branch(more, enter, brk, Hint::None);
            self.b.seal(enter);
        }
        if !self.b.dead() {
            self.consume(c, Place::Val(Vals::of(&[i])), tl, true, Some(brk), cont);
        } else {
            self.b.seal(cont);
        }
        if !self.b.dead() {
            if let Some(hi) = hi
                && inclusive
            {
                let step = self.b.join(0);
                let last = self.b.cmp(Cc::Eq, i, hi);
                self.b.branch(last, brk, step, Hint::None);
                self.b.seal(step);
            }
            let one = self.b.iconst(ty, 1);
            let next = match hi {
                _ if matches!(tl.ty.kind(), TyKind::Int(IntTy::Usize)) => self.b.word_arithmetic(dream_ir::CkOp::UAdd, i, one, hi.is_none().then_some(TrapCode::Overflow)),
                Some(_) => self.b.bin(B::Add, i, one),
                None => self.b.checked(if signed { dream_ir::CkOp::SAdd } else { dream_ir::CkOp::UAdd }, i, one, TrapCode::Overflow),
            };
            self.b.set(iv, next);
        }
        self.b.loop_end();
        self.b.seal(brk);
    }

    fn for_elements(&mut self, c: Consumer, p: Place, l: Lay, moved: bool) {
        if self.b.dead() {
            return;
        }
        let (ptr, n, el) = self.elements(p, l);
        self.assume_mapped(ptr, n, el);
        let zero = self.b.size(0);
        let brk = self.b.join(0);
        let iv = self.b.new_var(self.b.word(), zero);
        self.b.loop_begin();
        let cont = self.b.join(0);
        let i = self.b.get(iv);
        let enter = self.b.join(0);
        let more = self.b.cmp(Cc::Ult, i, n);
        self.b.branch(more, enter, brk, Hint::None);
        self.b.seal(enter);
        if self.b.dead() {
            self.b.seal(cont);
        } else {
            let a = self.elem_addr(ptr, i, el);
            if let Some(rest) = c.rest {
                let one = self.b.size(1);
                let next = self.b.word_arithmetic(dream_ir::CkOp::UAdd, i, one, None);
                self.b.set(rest, next);
            }
            self.consume(c, Place::Mem(a), el, moved, Some(brk), cont);
        }
        if !self.b.dead() {
            let one = self.b.size(1);
            let next = self.b.word_arithmetic(dream_ir::CkOp::UAdd, i, one, None);
            self.b.set(iv, next);
        }
        self.b.loop_end();
        self.b.seal(brk);
    }

    fn for_generator(&mut self, c: Consumer, p: Place, l: Lay) {
        let Place::Known(k) = p else { return self.for_next(c, p, l, None) };
        let cost = self.consumer_cost(c.body);
        if !self.runs_in_place(k, cost) {
            let p = self.settle(p, l);
            return self.for_next(c, p, l, None);
        }
        let env = self.frames[self.fr].env;
        self.run_generator(k, YieldTo::Body { frame: self.fr, env, id: c.id, pat: c.pat, body: c.body, cost, ours: c.ours, of: c.of });
    }
    fn runs_in_place(&mut self, k: u32, cost: u32) -> bool {
        let Known::Iter { def, args, .. } = self.known[k as usize] else { panic!("iterating over a closure") };
        let first = &self.frames[0];
        let holds_itself = matches!(first.yields, Some(YieldTo::State)) && first.def == def && first.args == self.cx.args_when_kept(def, args);
        let copies = self.cx.face(def).yields.saturating_sub(1);
        let inside_itself = self.active.iter().filter(|d| **d == def).count();
        let boxed = inside_itself > 0 && self.cx.is_boxed(Ty::new(TyKind::Opaque(def, self.cx.args_when_kept(def, args))));
        if holds_itself || boxed || copies * cost > DUPLICATE || self.active.len() > 60 || inside_itself > 6 || inside_itself > 0 && self.unrolled > MAX_UNROLLED {
            return false;
        }
        self.unrolled += (inside_itself > 0) as u32;
        true
    }
    fn consumer_cost(&self, body: ExprId) -> u32 {
        let outer = match self.frames[self.fr].yields {
            Some(YieldTo::Body { cost, .. }) => cost,
            _ => 12,
        };
        let (mut size, mut yields) = (0, 0);
        self.measure(body, &mut size, &mut yields);
        size + yields * outer
    }
    fn measure(&self, e: ExprId, size: &mut u32, yields: &mut u32) {
        if *size > 2 * DUPLICATE {
            return;
        }
        *size += 1;
        *yields += matches!(self.kind(e), ExprKind::Yield(_)) as u32;
        scan::children(self.body(), e, &mut |c| self.measure(c, size, yields));
    }

    pub fn run_generator(&mut self, k: u32, to: YieldTo) {
        let Known::Iter { def, mut args, mut params, mut env, ours, lent, near, arena, .. } = self.known[k as usize].clone() else { unreachable!() };
        let unit = self.lay(Ty::UNIT);
        let over = self.b.join(0);
        self.count_splice();
        if let YieldTo::Body { frame, id, .. } = to {
            self.push_scope(Scope::Loop { frame, id, brk: Some(over), cont: None, dst: None, lay: unit });
        }
        let depth = self.scopes.len();
        let near = near.filter(|_| lent.is_none() && matches!(to, YieldTo::Body { ours: true, .. }) && !self.cx.has_its_own_alloc(def));
        let lends = near.is_some();
        let is_emptied = self.cx.roles.empties_by_and_by.contains(&def);
        let lent_to_empty = lent.filter(|_| is_emptied && ours.is_none()).map(|n| (self.fr, self.env_push(env, n.service, n.ty, n.addr)));
        let ours = ours.filter(|_| !lends && lent.is_none() || !self.cx.info(def).plain).or(lent_to_empty);
        let given = ours.and_then(|of| self.keep_what_is_not_given(&mut params[0].0, of));
        let arena = arena.filter(|_| ours.is_none() && lent.is_none());
        if let Some(of) = arena {
            self.give_back_when_it_ends(&mut params[0].0, of);
        }
        let ends = ours.is_some() || arena.is_some();
        let brk = if ends { self.b.join(0) } else { over };
        self.push_scope(Scope::Body { join: Some(brk), dst: None, lay: unit });
        let ret = self.scopes.len() - 1;
        let (caller, span) = (self.fr, self.b.span);
        let out = self.frames[caller].out;
        if let Some(n) = lent {
            args = self.full_args(args, &[n]);
            env = self.env_push(env, n.service, n.ty, n.addr);
        } else if let Some(of) = near {
            env = self.env_push(env, of.service, of.ty, of.addr);
        }
        let frame = self.new_frame(def, args, env, ret, out);
        self.go(frame);
        self.frames[self.fr].is_lent |= lends;
        self.frames[self.fr].yields = Some(to);
        self.frames[self.fr].given = given;
        self.active.push(def);
        let body = self.body();
        for (l, (b, mode)) in body.params.iter().zip(&params) {
            self.declare(*l, b.place, b.lay, *mode == Mode::Move);
        }
        self.eval_owning(&body.params, body.value.0, None);
        self.b.goto(brk, &[]);
        self.active.pop();
        self.go(caller);
        self.b.span = span;
        self.scopes.pop();
        if ends {
            self.b.seal(brk);
            self.close_scopes(depth);
            self.b.goto(over, &[]);
        }
        if let YieldTo::Body { .. } = to {
            self.scopes.pop();
        }
        self.b.seal(over);
    }
    fn gives_what_is_ours(&mut self, iter: ExprId) -> bool {
        self.frees_here() && !self.is_seen_by_a_pointer(iter) && self.homes_here().as_ref().as_ref().is_some_and(|h| h.is_ours(iter))
    }
    fn stay_as_it_came(&mut self, list: &mut Bind) {
        list.place = if list.lay.ssa {
            Place::Val(self.read(list.place, list.lay))
        } else {
            let t = self.temp(list.lay).kept();
            self.put(t, list.place, list.lay);
            Place::Mem(t)
        };
    }
    fn give_back_when_it_ends(&mut self, list: &mut Bind, arena: EnvNode) {
        self.stay_as_it_came(list);
        let (frame, base) = (self.fr, self.b.base());
        let env = self.env_push(self.frames[frame].env, arena.service, arena.ty, arena.addr);
        self.push_scope(Scope::Defer { frame, env, action: Action::GiveBack(*list), base, exits: vec![] });
    }
    fn keep_what_is_not_given(&mut self, list: &mut Bind, of: (usize, u32)) -> Option<Var> {
        self.stay_as_it_came(list);
        self.let_go_of_what_is_not_given(*list, of)
    }
    pub fn let_go_of_what_is_not_given(&mut self, list: Bind, (frame, env): (usize, u32)) -> Option<Var> {
        let holds_what_owns = match list.lay.ty.kind() {
            TyKind::Adt(d, args) => d == self.cx.lang.vec || self.cx.roles.lets_go_of_the_rest.contains_key(&d) && (self.cx.p.gives_back.contains_key(&d) || args.iter().any(|t| self.cx.owns(*t) != Owns::Nothing)),
            TyKind::Array(t, _) => self.cx.owns(t) != Owns::Nothing,
            _ => false,
        };
        let zero = self.b.size(0);
        let from = holds_what_owns.then(|| self.b.new_var(self.b.word(), zero));
        let base = self.b.base();
        let action = match from {
            Some(from) => Action::DisposeRest { list, from },
            None => Action::GiveBack(list),
        };
        self.push_scope(Scope::Defer { frame, env, action, base, exits: vec![] });
        from
    }

    fn count_given(&mut self) {
        let Some(given) = self.frames[self.fr].given else { return };
        let (n, one) = (self.b.get(given), self.b.size(1));
        let next = self.b.bin(B::Add, n, one);
        self.b.set(given, next);
    }
    pub fn yield_value(&mut self, v: ExprId) {
        let to = self.frames[self.fr].yields.expect("yield outside of a generator");
        let l = self.lay_of(v);
        match to {
            YieldTo::Body { frame, env, id, pat, body, ours, of, .. } => {
                let p = self.eval(v, None);
                if self.b.dead() {
                    return;
                }
                self.count_given();
                let cont = self.b.join(0);
                let here = (self.fr, self.b.span);
                let old = std::mem::replace(&mut self.frames[frame].env, env);
                self.go(frame);
                self.consume(Consumer { id, pat, body, invariants: dream_base::List::EMPTY, owned: true, rest: None, lent: ExprId::NONE, of, ours }, p, l, true, None, cont);
                self.frames[frame].env = old;
                self.go(here.0);
                self.b.span = here.1;
            }
            YieldTo::Collect { items, stride, count, want, room: spare, scope } => {
                let p = self.eval(v, None);
                let p = self.settle(p, l);
                if self.b.dead() {
                    return;
                }
                self.count_given();
                let n = self.b.get(count);
                let limit = self.b.size(want as i64);
                let (room, full) = (self.b.join(0), self.b.join(0));
                let c = self.b.cmp(Cc::Ult, n, limit);
                self.b.branch(c, room, full, Hint::None);
                self.b.seal(full);
                if spare > want {
                    self.put(items.add(want * stride), p, l);
                }
                let more = self.b.size(want as i64 + 1);
                self.b.set(count, more);
                self.exit(Exit::Break(scope), &[]);
                self.b.seal(room);
                if self.b.dead() {
                    return;
                }
                let base = self.pointer(items);
                let at = self.b.addr(base, n, stride, 0);
                self.put(Addr::ptr(at), p, l);
                let one = self.b.size(1);
                let next = self.b.bin(B::Add, n, one);
                self.b.set(count, next);
            }
            YieldTo::State => {
                self.count_given();
                self.suspend(v, l)
            }
        }
    }

    pub fn call_next(&mut self, p: Place, l: Lay, method: Option<(DefId, Tys)>) -> (Place, Lay) {
        let out = self.frames[self.fr].out;
        let p = if let Place::Mem(a) = p { Place::Mem(a.kept()) } else { p };
        match (method, l.ty.kind()) {
            (_, TyKind::Opaque(def, args)) => {
                if self.cx.lacks_handlers(def, args) {
                    let ol = self.lay(self.cx.next_result(def, args));
                    self.b.trap(TrapCode::Unreachable);
                    return (self.dead_place(ol), ol);
                }
                let key = InstKey { def, part: Part::Next, args };
                let ol = self.lay(self.cx.next_result(def, args));
                if self.suspends.state.is_some() {
                    let id = self.cx.inst(key).0;
                    self.suspends.asked.push(id);
                }
                (self.call_inst(key, &[Operand { place: p, lay: l, mode: Mode::Mut }], &[], ol, None, out), ol)
            }
            (Some((m, args)), _) => {
                let (d, a) = if self.cx.p.traits.contains_key(&self.cx.p.defs[m].parent) { self.resolve_trait(m, args).expect("an iterator without `next`") } else { (m, args) };
                let ol = self.lay(self.cx.mono(self.cx.p.sig(d).ret, a));
                (self.call_def(d, a, vec![Operand { place: p, lay: l, mode: Mode::Mut }], ol, None, out), ol)
            }
            _ => panic!("{} is not an iterator", self.cx.p.ty_str(l.ty)),
        }
    }
    fn for_next(&mut self, c: Consumer, p: Place, l: Lay, method: Option<(DefId, Tys)>) {
        if self.b.dead() {
            return;
        }
        let p = match p {
            Place::Val(v) => self.new_vars(l, &v),
            p => p,
        };
        let depth = self.scopes.len();
        if c.owned {
            self.close_later(p, l);
        }
        let brk = self.b.join(0);
        self.b.loop_begin();
        let cont = self.b.join(0);
        let (r, ol) = self.call_next(p, l, method);
        let some = self.b.join(0);
        self.switch_variant(r, ol, &[(1, some)], Some(brk));
        self.b.seal(some);
        if self.suspends.state.is_some() && !self.b.dead() {
            self.suspends.given.push(self.b.cur);
        }
        if self.b.dead() {
            self.b.seal(cont);
        } else {
            let (item, il) = self.variant_field(r, ol, 1, 0);
            self.consume(c, item, il, true, Some(brk), cont);
        }
        self.b.loop_end();
        self.b.seal(brk);
        self.close_scopes(depth);
    }

    pub fn gather(&mut self, p: Place, l: Lay, n: u32) -> Option<(Vec<Place>, Lay, dream_ir::Value)> {
        if self.b.dead() {
            return None;
        }
        let (p, l) = self.through(p, l);
        let (item, method) = match (p, l.ty.kind()) {
            (Place::Known(k), _) => {
                let Known::Iter { def, args, .. } = self.known[k as usize] else { panic!("matching a closure") };
                (self.cx.item_type(def, args), None)
            }
            (_, TyKind::Opaque(def, args)) => (self.cx.item_type(def, args), None),
            _ => {
                let m = self.next_method(l.ty).unwrap();
                (m.1[1], Some(m))
            }
        };
        let el = self.lay(item);
        let el = self.solid(el);
        let stride = el.stride();
        let room = n + (self.holds_parts(el)) as u32;
        let items = Addr::slot(self.b.slot(stride as u64 * room.max(1) as u64, el.align)).kept();
        let zero = self.b.size(0);
        let count = self.b.new_var(self.b.word(), zero);
        let unit = self.lay(Ty::UNIT);
        let over = self.b.join(0);
        let mut closed = None;
        let known = if let Place::Known(k) = p { Some(k) } else { None };
        if let Some(k) = known
            && self.runs_in_place(k, 0)
        {
            self.push_scope(Scope::Loop { frame: usize::MAX, id: LoopId(0), brk: Some(over), cont: None, dst: None, lay: unit });
            let scope = self.scopes.len() - 1;
            self.run_generator(k, YieldTo::Collect { items, stride, count, want: n, room, scope });
            self.scopes.pop();
        } else {
            let p = match self.settle(p, l) {
                Place::Val(v) => self.new_vars(l, &v),
                p => p,
            };
            if let Place::Mem(a) = p
                && self.ends(l)
                && (known.is_some() || self.is_only_run_here(p))
            {
                closed = Some((l.ty, a));
            }
            for i in 0..=n {
                let (r, ol) = self.call_next(p, l, method);
                let some = self.b.join(0);
                self.switch_variant(r, ol, &[(1, some)], Some(over));
                self.b.seal(some);
                if self.b.dead() {
                    break;
                }
                if i < room {
                    let (q, ql) = self.variant_field(r, ol, 1, 0);
                    self.put(items.add(i * stride), q, ql);
                }
                let have = self.b.size(i as i64 + 1);
                self.b.set(count, have);
            }
        }
        self.b.goto(over, &[]);
        self.b.seal(over);
        if self.b.dead() {
            return None;
        }
        if let Some((ty, at)) = closed {
            self.close_iterator(ty, at);
        }
        if room > n {
            let place = Place::Mem(items.add(n * stride));
            self.if_item(count, n, |s| s.let_go_of(Bind { place, lay: el }));
        }
        Some(((0..n).map(|i| Place::Mem(items.add(i * stride))).collect(), el, self.b.get(count)))
    }
    fn if_item(&mut self, count: Var, i: u32, run: impl FnOnce(&mut Self)) {
        let (have, at) = (self.b.get(count), self.b.size(i as i64));
        let is_there = self.b.cmp(Cc::Ugt, have, at);
        let is_there = self.b.new_var(dream_ir::Type::B1, is_there);
        self.if_set(is_there, run);
    }
    pub fn let_go_of_items(&mut self, places: &[Place], l: Lay, count: dream_ir::Value) {
        if !self.holds_parts(l) || self.b.dead() {
            return;
        }
        let count = self.b.new_var(self.b.word(), count);
        for (i, place) in places.iter().enumerate() {
            self.if_item(count, i as u32, |s| s.let_go_of(Bind { place: *place, lay: l }));
        }
    }
    fn next_method(&self, t: Ty) -> Option<(DefId, Tys)> {
        if matches!(t.kind(), TyKind::Opaque(..)) {
            return None;
        }
        let p = self.cx.p;
        let trait_ = &p.traits[&self.cx.lang.iter];
        let next = trait_.methods.iter().find(|m| m.0.as_str() == "next").unwrap().1;
        let item = dream_sema::resolve::candidates(p, self.cx.lang.iter, t).find_map(|d| match p.impls[&d].of {
            ImplOf::Trait(r) => {
                let mut binds = vec![dream_sema::resolve::UNBOUND; p.impls[&d].generics.params.len()];
                dream_sema::resolve::match_ty(p.impls[&d].ty, t, &mut binds).then(|| r.args[0].subst(&binds))
            }
            _ => None,
        });
        Some((next, intern_tys(&[t, item.expect("not an iterator")])))
    }
}
