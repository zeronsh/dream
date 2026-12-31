use crate::homes::Mark;
use crate::fx::*;
use crate::cx::Returning;
use crate::layout::*;
use crate::points::Event;
use crate::scan::{self, Until};
use crate::ssa::*;
use dream_ir::{BinOp as B, CastOp, Cc, CkOp, Fcc, Hint, Inst, TrapCode, Type, UnOp as U, Value};
use dream_obj::{Arch, Form, Os, Target};
use dream_thir::order::{self, Turn};
use dream_thir::*;

const WORTH_BUILDING_IN_PLACE: u64 = 128;
const MOST_COMPARED_WHOLE: u64 = 128;

pub fn on_target(op: Intrinsic, target: Target, card: bool) -> Option<bool> {
    match op {
        Intrinsic::OnCard => Some(card),
        Intrinsic::OnWindows => Some(target.os == Os::Windows),
        Intrinsic::OnX64 => Some(target.arch == Arch::X64 && !target.is_wasm()),
        Intrinsic::OnMacos => Some(target.os.is_apple()),
        Intrinsic::OnIos => Some(target.os.is_ios()),
        Intrinsic::OnAndroid => Some(target.os == Os::Android),
        Intrinsic::OnFreebsd => Some(target.os == Os::FreeBsd),
        Intrinsic::OnBsd => Some(target.os.is_bsd()),
        Intrinsic::OnArm => Some(target.arch == Arch::A64),
        Intrinsic::OnRiscv => Some(target.arch == Arch::Rv64),
        Intrinsic::OnWasm => Some(target.arch == Arch::Wasm32),
        Intrinsic::OnWeb => Some(target.os == Os::Web),
        Intrinsic::OnCores => Some(target.moves_tasks),
        Intrinsic::OnBare => Some(target.is_bare()),
        Intrinsic::InLibrary => Some(target.form == Form::Library),
        _ => None,
    }
}

const SMALL_COPY: u64 = 64;

impl<'a, 'c: 'a> Fx<'a, 'c> {
    pub fn dead_place(&mut self, l: Lay) -> Place {
        if l.ssa { Place::Val(Vals::dead(l.n())) } else { Place::Mem(Addr::ptr(Value::NONE)) }
    }
    pub fn unit() -> Place {
        Place::Val(Vals::EMPTY)
    }

    pub fn value(&mut self, e: ExprId) -> Vals {
        let l = self.lay_of(e);
        let p = self.eval(e, None);
        self.read(p, l)
    }
    pub fn scalar(&mut self, e: ExprId) -> Value {
        self.value(e).first().copied().unwrap_or(Value::NONE)
    }
    pub fn effect(&mut self, e: ExprId) {
        self.eval(e, None);
    }
    pub fn eval_held(&mut self, e: ExprId, d: Addr) {
        self.eval(e, Some(d));
        let l = self.lay_of(e);
        self.hold_in_hand(e, Place::Mem(d), l);
    }
    pub fn eval_into(&mut self, e: ExprId, d: Addr) {
        self.eval(e, Some(d));
    }
    pub fn eval(&mut self, e: ExprId, dst: Option<Addr>) -> Place {
        if let Some(d) = dst.filter(|d| d.loose)
            && let l = self.lay_of(e)
            && !l.ssa
        {
            let made = self.eval(e, None);
            self.put(d, made, l);
            return Place::Mem(d);
        }
        let r = self.eval_where_it_stands(e, dst);
        let Place::Mem(a) = r else { return r };
        let l = self.lay_of(e);
        if dst.is_some() || a.temp || matches!(a.base, Base::Global(_)) || l.ssa || self.b.dead() || !self.is_a_value_of_its_own(e) || !dream_sema::resolve::is_copy(self.cx.p, l.ty) {
            return r;
        }
        let t = self.temp(l);
        self.copy(t, a, l, false);
        Place::Mem(t)
    }
    fn eval_where_it_stands(&mut self, e: ExprId, dst: Option<Addr>) -> Place {
        let l = self.lay_of(e);
        if self.b.dead() {
            return self.dead_place(l);
        }
        let x = &self.body().exprs[e];
        let old = self.enter(x.span);
        self.reach(e.0, Event::Runs);
        if self.cx.opts.check_facts && self.fact(e, fact::UNREACHABLE) {
            let never = self.b.iconst(Type::B1, 0);
            self.b.emit(Inst::Check(never, TrapCode::Unreachable));
        }
        let (loose, branches) = (self.loose.len(), self.open_branches(e));
        let (frame, names) = (self.fr, self.frames[self.fr].names.len());
        let r = if l.ssa && l.size > WIDEST_VECTOR && matches!(l.ty.kind(), TyKind::Simd(..)) {
            self.unsupported_vector(l);
            self.dead_place(l)
        } else {
            self.node(e, l, dst)
        };
        if matches!(x.kind, ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::While { .. }) {
            self.frames[frame].names.truncate(names);
        }
        self.b.span = old;
        if self.b.dead() {
            self.loose.truncate(loose);
            self.close_branches(branches, false);
            return self.dead_place(l);
        }
        self.check_takers(e);
        self.close_branches(branches, true);
        if let Some(kept) = self.keep_for_the_branch(e, &r, l, dst.is_some()) {
            return kept;
        }
        if let Some(until) = self.loose_whole(e) {
            if dst.is_none() && self.lasts_less(until) && self.is_ours(e, l) {
                let place = if l.ssa { Place::Val(self.read(r, l)) } else { self.settle(r, l) };
                self.loosen(until, Action::Dispose(Bind { place, lay: l }));
                return place;
            }
            if (dst.is_none() || matches!(l.ty.kind(), TyKind::Str)) && let Some(until) = self.frames[self.fr].info.loose.get(&e).copied() && self.lasts_less(until) && self.gives_back_what(self.frames[self.fr].info.fresh.contains(e.0 as usize)) {
                self.note_owned_text(e);
                self.tell_kept_from_outside(e, l.ty);
                if self.tells_all() && self.cx.owns(l.ty) == crate::turns::Owns::Nested {
                    self.tell_kept(self.body().exprs[e].span, "what lies in this value", l.ty);
                }
                let place = Place::Val(self.read(r, l));
                self.loosen(until, Action::GiveBack(Bind { place, lay: l }));
                return dst.map_or(place, |d| {
                    self.put(d, place, l);
                    Place::Mem(d)
                });
            }
            if self.tells_all() && dst.is_none() && self.lasts_less(until) && !self.frames[self.fr].info.lent.contains(e.0 as usize) {
                self.tell_what_is_kept(e, l);
            }
        }
        self.tell_kept_temporary(e, l);
        match dst {
            None if l.ssa && matches!(r, Place::Mem(_)) => Place::Val(self.read(r, l)),
            None => r,
            Some(d) => {
                let r = self.settle(r, l);
                if !matches!(r, Place::Mem(a) if (a.base, a.off) == (d.base, d.off)) {
                    self.put(d, r, l);
                }
                Place::Mem(d)
            }
        }
    }
    fn is_a_value_of_its_own(&self, mut e: ExprId) -> bool {
        while let ExprKind::Field(x, _) = self.kind(e) {
            e = x;
        }
        self.hands_on(e) && !self.gives_its_own_local(e)
    }
    fn hands_on(&self, e: ExprId) -> bool {
        matches!(self.kind(e), ExprKind::Block { .. } | ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Loop { .. } | ExprKind::PropagateOption(_) | ExprKind::PropagateResult { .. } | ExprKind::ElseOption { .. } | ExprKind::ElseResult { .. } | ExprKind::ElseFail { .. } | ExprKind::Catch { .. } | ExprKind::CatchResult { .. })
    }
    fn gives_its_own_local(&self, e: ExprId) -> bool {
        let ExprKind::Block { stmts, tail } = self.kind(e) else { return false };
        if tail.is_none() {
            return false;
        }
        let ExprKind::Local(l) = self.kind(tail) else { return false };
        let b = self.body();
        b.locals[l].kind == LocalKind::Var && b.stmts[stmts].iter().any(|s| matches!(s.kind, StmtKind::Let { pat, .. } if matches!(b.pats[pat].kind, PatKind::Bind { local, .. } if local == l)))
    }
    pub fn error_dst(&mut self, l: Lay, dst: Option<Addr>) -> Option<Addr> {
        if l.ssa { None } else { Some(dst.unwrap_or_else(|| self.temp(l))) }
    }
    pub fn deliver(&mut self, j: JoinId, p: Place, l: Lay, dst: Option<Addr>) {
        if self.b.dead() {
            return;
        }
        match dst {
            Some(d) if !l.ssa => {
                let p = self.settle(p, l);
                self.put(d, p, l);
                self.b.goto(j, &[]);
            }
            _ => {
                let v = self.read(p, l);
                self.b.goto(j, &v);
            }
        }
    }
    pub fn deliver_success(&mut self, j: JoinId, p: Place, from: Lay, l: Lay, dst: Option<Addr>) {
        if l.ty != Ty::UNIT {
            self.deliver(j, p, from, dst);
        } else if !self.b.dead() {
            self.b.goto(j, &[]);
        }
    }
    pub fn let_fall(&mut self, value: ExprId, p: Place, from: Lay, into: Lay, ours: bool) {
        if into.ty != Ty::UNIT || from.ty == Ty::UNIT || self.b.dead() || self.is_place(value) {
            return;
        }
        if ours {
            self.dispose_of(p, from);
        } else if self.loose_whole(value).is_none() {
            self.tell_kept(self.body().exprs[value].span, "what is ignored here", from.ty);
        }
    }
    pub fn merge_args(l: Lay) -> usize {
        if l.ssa { l.n() } else { 0 }
    }
    pub fn collect(&mut self, j: JoinId, dst: Option<Addr>) -> Place {
        let v = self.b.seal(j);
        match dst {
            Some(d) => Place::Mem(d),
            None => Place::Val(v),
        }
    }

    fn node(&mut self, e: ExprId, l: Lay, dst: Option<Addr>) -> Place {
        let body = self.body();
        let one = |v: Value| Place::Val(Vals::of(&[v]));
        if self.ends_here(e) && self.end_here(e) == Some(crate::parts::End::Part(e)) {
            return self.give_address(e, l);
        }
        match body.exprs[e].kind {
            ExprKind::Error => {
                self.unsupported("this expression");
                self.dead_place(l)
            }
            ExprKind::Int(v) => {
                if crate::half::float_of(l.ty).is_some() {
                    return one(self.float(l, v as f64));
                }
                one(self.b.iconst(l.comps[0].ty, v as i64))
            }
            ExprKind::Float(bits) => one(self.float(l, f64::from_bits(bits))),
            ExprKind::Bool(v) => one(self.b.iconst(Type::B1, v as i64)),
            ExprKind::Char(c) => one(self.b.iconst(Type::I32, c as i64)),
            ExprKind::Str(s) => Place::Val(self.str_value(s.as_str())),
            ExprKind::Bytes(s) => Place::Val(self.bytes_value(&latin(s.as_str()))),
            ExprKind::Wide(s) => Place::Val(self.wide_value(s.as_str())),
            ExprKind::Field(..) if self.takes_from_what_nobody_named(e) => self.take_part(e, l),
            ExprKind::Local(_) | ExprKind::Field(..) | ExprKind::Index(..) | ExprKind::Slice { .. } | ExprKind::Coerce(Coercion::Through, _) => {
                let lent = self.lent.len();
                if l.ssa {
                    self.lend_to_a_read(e);
                }
                let p = self.place(e);
                self.lent.truncate(lent);
                match p {
                    Place::Vars(_) | Place::Packed(..) => Place::Val(self.read(p, l)),
                    Place::Mem(_) if l.ssa => Place::Val(self.read(p, l)),
                    _ => p,
                }
            }
            ExprKind::Const(d, args) => {
                let args = self.mono_list(args);
                self.constant(d, args, l)
            }
            ExprKind::ConstParam(p) => {
                let n = self.mono(p).as_const().expect("a constant parameter without a value");
                one(self.b.iconst(l.comps[0].ty, n as i64))
            }
            ExprKind::Comptime(x) => self.comptime(x, l),
            ExprKind::FnItem(d, args) => {
                if self.is_of_another_processor(d, "passes on") {
                    return self.dead_place(l);
                }
                let args = self.mono_list(args);
                self.fn_item(d, args, l)
            }
            ExprKind::Interp { parts, scratch } => {
                self.note_text(e, scratch);
                let loose = self.loose.len();
                let r = self.interp(parts, scratch, l, dst);
                self.give_back_loose(e, loose, r, l, dst)
            }
            ExprKind::Unary(op, ov, a) => one(self.unary(e, op, ov, a)),
            ExprKind::Binary(op, ov, a, b) => {
                let ta = self.type_of(a);
                let loose = self.loose.len();
                let mut sides = [(Self::unit(), self.lay_of(a)), (Self::unit(), self.lay_of(b))];
                order::turns(body, e, &mut |k, _, x| {
                    let (p, l) = self.operand(x);
                    sides[k] = (if l.ssa { Place::Val(self.read(p, l)) } else { p }, l);
                });
                let [(pa, la), (pb, lb)] = sides;
                if self.b.dead() {
                    return self.dead_place(l);
                }
                if !matches!(la.kind, Kind::Scalar) || la.n() != 1 {
                    let r = one(self.compare(op, pa, la, pb, lb));
                    return self.give_back_loose(e, loose, r, l, None);
                }
                let x = self.read(pa, la)[0];
                let y = self.read(pb, lb)[0];
                one(self.binary(e, op, ov, ta, x, y))
            }
            ExprKind::Logic(op, a, b) => {
                if op == LogicOp::And && self.joins_values(a, b) {
                    let x = self.scalar(a);
                    let y = self.scalar(b);
                    return one(self.b.bin(B::And, x, y));
                }
                if op == LogicOp::Or && self.joins_values(a, b) {
                    let x = self.scalar(a);
                    let y = self.scalar(b);
                    return one(self.b.bin(B::Or, x, y));
                }
                self.truth(e)
            }
            ExprKind::Is(..) => self.truth(e),
            ExprKind::Cast(a) => {
                let from = self.type_of(a);
                let to = l.ty;
                let Some(&v) = self.value(a).first() else {
                    let zero = self.b.iconst(l.comps[0].ty, 0);
                    return one(zero);
                };
                let r = self.numeric_cast(v, from, to);
                if self.cx.opts.check_facts && self.fact(e, fact::CAST_EXACT) {
                    self.check_exact_cast(v, from, r, to);
                }
                one(r)
            }
            ExprKind::Coerce(c, a) => self.coerce(c, a, l, dst),
            ExprKind::Len(a) => {
                let loose = self.loose.len();
                let (p, al) = self.operand(a);
                let n = one(self.length(p, al));
                self.give_back_loose(e, loose, n, l, None)
            }
            ExprKind::Adt { variant, fields, base } => self.construct(e, l, variant, fields, base, dst),
            ExprKind::Tuple(items) => {
                if l.ssa {
                    let mut parts = vec![Vals::EMPTY; body.expr_lists[items].len()];
                    let loose = self.loose.len();
                    order::turns(body, e, &mut |k, _, i| {
                        parts[k] = self.value(i);
                        let l = self.lay_of(i);
                        self.hold_in_hand(i, Place::Val(parts[k].clone()), l);
                    });
                    self.let_go(loose);
                    return Place::Val(parts.iter().flat_map(|v| v.iter().copied()).collect());
                }
                let d = self.place_to_build_in(e, l, dst);
                let loose = self.loose.len();
                order::turns(body, e, &mut |k, _, i| self.eval_held(i, d.add(l.fields()[k].off)));
                self.let_go(loose);
                Place::Mem(d)
            }
            ExprKind::Array(items) => {
                let Kind::Array { elem, .. } = l.kind else { panic!("array literal of type {:?}", l.ty) };
                let items = &body.expr_lists[items];
                if l.zero() {
                    order::turns(body, e, &mut |_, _, i| self.effect(i));
                    return Self::unit();
                }
                if items.len() >= 4
                    && let Some(g) = self.static_array(items, elem)
                {
                    return Place::Mem(Addr::global(g));
                }
                let d = self.place_to_build_in(e, l, dst);
                let loose = self.loose.len();
                order::turns(body, e, &mut |k, _, i| self.eval_held(i, d.add(k as u32 * elem.stride())));
                self.let_go(loose);
                Place::Mem(d)
            }
            ExprKind::Repeat(v, _) => {
                let Kind::Array { elem, count } = l.kind else { panic!("array literal of type {:?}", l.ty) };
                if l.zero() {
                    self.effect(v);
                    return Self::unit();
                }
                let d = dst.unwrap_or_else(|| self.temp(l));
                if !elem.ssa && !self.b.dead() && !self.is_watched() && self.is_all_zeros(v, elem) {
                    let p = self.pointer(d);
                    let (zero, bytes) = (self.b.iconst(Type::I8, 0), self.b.i64(l.size as i64));
                    self.b.emit(Inst::MemSet(p, zero, bytes, l.align.trailing_zeros() as u8));
                    return Place::Mem(d);
                }
                let x = self.eval(v, None);
                let p = self.pointer(d);
                let n = self.b.size(count as i64);
                self.fill(p, x, elem, n);
                Place::Mem(d)
            }
            ExprKind::VecLit(items) => self.vec_literal(e, &body.expr_lists[items], l),
            ExprKind::VecRepeat(..) => self.vec_repeat(e, l, dst),
            ExprKind::Range { .. } => {
                let mut ends = [Vals::EMPTY; 2];
                order::turns(body, e, &mut |k, _, x| ends[k] = self.value(x));
                Place::Val(ends.iter().flat_map(|v| v.iter().copied()).collect())
            }
            ExprKind::Call { .. } => {
                let out = self.frames[self.fr].out;
                self.call(e, l, dst, out)
            }
            ExprKind::Intrinsic { op, targs, args } => {
                let targs = self.mono_list(targs);
                let args: Vec<ExprId> = body.expr_lists[args].to_vec();
                self.intrinsic(op, targs, &args, l, dst)
            }
            ExprKind::Block { stmts, tail } => self.block(stmts, tail, l, dst),
            ExprKind::If { cond, then, els } if self.known(cond).is_some() => match self.known(cond) {
                Some(true) => self.eval(then, dst),
                _ if els.is_some() => self.eval(els, dst),
                _ => Self::unit(),
            },
            ExprKind::If { cond, then, els } => {
                let d = self.error_dst(l, dst);
                let end = self.b.join(Self::merge_args(l));
                self.await_held(cond);
                [then, els].into_iter().for_each(|arm| self.claim_what_an_arm_reads(arm));
                let (t, f) = (self.b.join(0), self.b.join(0));
                self.cond(cond, t, f);
                self.b.seal(t);
                let held = self.held_by_condition(cond);
                let p = self.while_owned(held, l, d, |s, d| s.eval(then, d));
                self.deliver(end, p, l, d);
                self.b.seal(f);
                let p = if els.is_some() { self.eval(els, d) } else { Self::unit() };
                self.deliver(end, p, l, d);
                self.collect(end, d)
            }
            ExprKind::Match { scrut, mode, arms } => {
                let d = self.error_dst(l, dst);
                let loose = self.loose.len();
                let lent = self.lent.len();
                let stays = self.lend_to_a_match(e);
                let (p, sl) = match mode {
                    Mode::Move => self.moved(scrut),
                    Mode::Mut => self.operand_to_change(scrut),
                    Mode::Read => self.operand(scrut),
                };
                self.lent.truncate(lent);
                let p = self.apart_from_what_comes(mode, p, sl);
                let adopts = self.adopts(scrut, mode, p);
                let is_new = mode == Mode::Read && !p.is_refilled() && !self.is_place(scrut);
                let ours = self.goes_to(adopts || is_new, scrut, sl, loose, |s| s.body().arms[arms].iter().any(|a| s.takes_a_part(a.pat)));
                self.keeps_next_ways = self.keeps_ways_of(scrut);
                self.match_arms(p, sl, arms, l, d, mode, adopts || stays, ours)
            }
            ExprKind::Loop { id, body: inner, invariants, .. } => {
                let d = self.error_dst(l, dst);
                let brk = self.b.join(Self::merge_args(l));
                self.b.loop_begin();
                self.claim_all(&body.expr_lists[invariants]);
                let cont = self.b.join(0);
                self.push_scope(Scope::Loop { frame: self.fr, id, brk: Some(brk), cont: Some(cont), dst: d, lay: l });
                self.with_scratch(inner, |s| s.eval_turn(inner, None));
                self.b.goto(cont, &[]);
                self.scopes.pop();
                self.b.seal(cont);
                self.b.loop_end();
                self.collect(brk, d)
            }
            ExprKind::While { .. } | ExprKind::For { .. } if let Some(alike) = self.turns_alike(e) => {
                self.in_turns_alike(e, alike, |s| _ = s.eval(e, None));
                Self::unit()
            }
            ExprKind::While { id, cond, body: inner, invariants, .. } => {
                let brk = self.b.join(0);
                self.b.loop_begin();
                self.claim_all(&body.expr_lists[invariants]);
                let cont = self.b.join(0);
                self.await_held(cond);
                let from = self.made_in_branches.len();
                let held = self.prepare_to_hold(cond);
                let enter = self.b.join(0);
                let whole = self.scopes.len();
                held.iter().for_each(|a| self.defer(*a));
                let out = if held.is_empty() { brk } else { self.b.join(0) };
                let texts = self.uses_scratch(cond).then(|| (self.scratch_mark(), self.texts_apart(e)));
                if let Some((start, apart)) = texts {
                    let leave = self.b.join(0);
                    if apart.is_some() {
                        self.push_scope(Scope::Scratch { start, apart });
                        self.cond(cond, enter, leave);
                        self.scopes.pop();
                    } else {
                        self.cond(cond, enter, leave);
                    }
                    self.b.seal(leave);
                    self.end_texts(start, apart);
                    self.b.goto(out, &[]);
                } else {
                    self.cond(cond, enter, out);
                }
                self.made_in_branches.truncate(from);
                self.forget_scopes(whole);
                if !held.is_empty() {
                    self.b.seal(out);
                    if !self.b.dead() {
                        held.iter().rev().for_each(|a| self.run_action(self.fr, self.frames[self.fr].env, *a));
                        self.b.goto(brk, &[]);
                    }
                }
                self.b.seal(enter);
                self.push_scope(Scope::Loop { frame: self.fr, id, brk: Some(brk), cont: Some(cont), dst: None, lay: l });
                let depth = self.scopes.len();
                held.iter().for_each(|a| self.defer(*a));
                self.scopes.extend(texts.map(|(start, apart)| Scope::Scratch { start, apart }));
                let held = self.held_by_condition(cond);
                self.with_scratch(inner, |s| s.while_owned(held, l, None, |s, d| s.eval_turn(inner, d)));
                self.close_scopes(depth);
                self.b.goto(cont, &[]);
                self.scopes.pop();
                self.b.seal(cont);
                self.b.loop_end();
                self.b.seal(brk);
                Self::unit()
            }
            ExprKind::For { .. } => {
                self.for_loop(e);
                Self::unit()
            }
            ExprKind::Break { id, value } => {
                let s = self.find_loop(id, true);
                let Scope::Loop { dst: d, lay, .. } = self.scopes[s] else { unreachable!() };
                let mut args = Vals::EMPTY;
                if value.is_some() {
                    match d {
                        Some(d) => self.eval_into(value, d),
                        None => args = self.value(value),
                    }
                }
                args = if lay.ssa && !self.b.dead() { args } else { Vals::EMPTY };
                self.exit(Exit::Break(s), &args);
                self.dead_place(l)
            }
            ExprKind::Continue { id } => {
                let s = self.find_loop(id, false);
                self.exit(Exit::Continue(s), &[]);
                self.dead_place(l)
            }
            ExprKind::Return(v) => {
                match self.jump_in(v) {
                    Some(call) => self.jump(call),
                    None => self.return_value(v),
                }
                self.dead_place(l)
            }
            ExprKind::Fail { value, .. } => {
                let vl = self.lay_of(value);
                let p = self.eval(value, None);
                let p = self.settle(p, vl);
                let set = Ty::error_set(&[vl.ty]);
                let sl = self.lay(set);
                let target = self.frames[self.fr].fail;
                let p = if sl.ty == vl.ty { p } else { self.as_single(p, vl) };
                self.raise(p, sl, target);
                self.dead_place(l)
            }
            ExprKind::Yield(v) => {
                self.yield_value(v);
                Self::unit()
            }
            ExprKind::Propagate { call, map } => self.propagate(call, map, dst),
            ExprKind::PropagateOption(v) => {
                let vl = self.lay_of(v);
                let p = self.eval(v, None);
                let (some, none) = (self.b.join(0), self.b.join(0));
                self.switch_variant(p, vl, &[(1, some)], Some(none));
                self.b.seal(none);
                let Scope::Body { lay: rl, dst: rd, .. } = self.scopes[self.frames[self.fr].ret] else { unreachable!() };
                let r = self.make_variant(rl, 0, &[], rd);
                self.return_place(r);
                self.b.seal(some);
                self.variant_field(p, vl, 1, 0).0
            }
            ExprKind::PropagateResult { value, map } => {
                let vl = self.lay_of(value);
                let p = self.eval(value, None);
                let (ok, err) = (self.b.join(0), self.b.join(0));
                self.switch_variant(p, vl, &[(0, ok)], Some(err));
                self.b.seal(err);
                let (ep, el) = self.variant_field(p, vl, 1, 0);
                self.propagate_result_error(ep, el, map);
                self.b.seal(ok);
                self.variant_field(p, vl, 0, 0).0
            }
            ExprKind::ToResult(call) => self.to_result(call, l, dst),
            ExprKind::Catch { value, arms } => self.catch(value, arms, l, dst),
            ExprKind::CatchResult { value, arms } => {
                let d = self.error_dst(l, dst);
                let (vl, loose) = (self.lay_of(value), self.loose.len());
                let p = self.eval(value, None);
                let ours = !p.is_refilled() && self.is_left_to_us(value, vl, loose);
                let end = self.b.join(Self::merge_args(l));
                let (ok, err) = (self.b.join(0), self.b.join(0));
                self.switch_variant(p, vl, &[(0, ok)], Some(err));
                self.b.seal(ok);
                let (v, vfl) = self.variant_field(p, vl, 0, 0);
                self.let_fall(value, v, vfl, l, ours);
                self.deliver_success(end, v, vfl, l, d);
                self.b.seal(err);
                let (ep, el) = self.variant_field(p, vl, 1, 0);
                let r = self.match_arms(ep, el, arms, l, d, Mode::Move, !ep.is_refilled(), self.here_if(ours));
                self.deliver(end, r, l, d);
                self.collect(end, d)
            }
            ExprKind::ElseFail { value, block } => {
                let d = self.error_dst(l, dst);
                let end = self.b.join(Self::merge_args(l));
                let (join, scope) = self.push_catch(value);
                let (el, sd) = self.caught(scope);
                let (vl, loose) = (self.lay_of(value), self.loose.len());
                let p = self.failing(value, if l.ty == Ty::UNIT { None } else { d }, scope);
                self.scopes.pop();
                let ours = !p.is_refilled() && self.is_left_to_us(value, vl, loose);
                self.let_fall(value, p, vl, l, ours);
                self.deliver_success(end, p, l, l, d);
                let v = self.b.seal(join);
                let error = sd.map_or(Place::Val(v), Place::Mem);
                if self.b.dead() {
                } else if !error.is_refilled() && self.fails_with_ours(value, el) {
                    self.dispose_of(error, el);
                } else if self.tells_all() {
                    self.tell_kept(body.exprs[value].span, "an error that is ignored here", el.ty);
                }
                let p = self.eval(block, d);
                self.deliver(end, p, l, d);
                self.collect(end, d)
            }
            ExprKind::ElseOption { value, block } => self.else_variant(value, 1, block, l, dst),
            ExprKind::ElseResult { value, block } => self.else_variant(value, 0, block, l, dst),
            ExprKind::Closure(id) => {
                self.note_what_a_closure_takes(e, id, l.is_owned_fn());
                self.copy_for(id);
                if l.is_owned_fn() {
                    return self.owned_closure(id, l.ty);
                }
                let env = self.frames[self.fr].env;
                self.frames[self.fr].closures_made.insert(id, env);
                self.known.push(Known::Closure { frame: self.fr, id, env, ty: l.ty });
                Place::Known(self.known.len() as u32 - 1)
            }
            ExprKind::Assign { place, value } => {
                self.assign(e, place, value);
                if !self.b.dead() {
                    self.note_written(place);
                }
                Self::unit()
            }
            ExprKind::AssignOp { op, ov, place, .. } => {
                let ty = self.type_of(place);
                let pl = self.lay(ty);
                let (mut p, mut y) = (Self::unit(), Value::NONE);
                order::turns(body, e, &mut |_, turn, x| if turn == Turn::Place { p = self.place(x) } else { y = self.scalar(x) });
                let x = self.read(p, pl);
                if !self.b.dead() {
                    let r = self.binary(e, op, ov, ty, x[0], y);
                    self.write(p, pl, &[r]);
                }
                Self::unit()
            }
            ExprKind::Quant { forall, var, lo, hi, body } => one(self.quantifier(forall, var, lo, hi, body)),
            ExprKind::Old(_) => {
                self.unsupported("`old` in an assertion that needs a check at run time");
                self.dead_place(l)
            }
        }
    }

    fn else_variant(&mut self, value: ExprId, good: u32, block: ExprId, l: Lay, dst: Option<Addr>) -> Place {
        let d = self.error_dst(l, dst);
        let (vl, loose) = (self.lay_of(value), self.loose.len());
        let p = self.eval(value, None);
        let ours = !p.is_refilled() && self.is_left_to_us(value, vl, loose);
        let p = if ours { self.settle(p, vl) } else { p };
        let end = self.b.join(Self::merge_args(l));
        let (ok, bad) = (self.b.join(0), self.b.join(0));
        self.switch_variant(p, vl, &[(good, ok)], Some(bad));
        self.b.seal(ok);
        let (v, vfl) = self.variant_field(p, vl, good, 0);
        self.let_fall(value, v, vfl, l, ours);
        self.deliver_success(end, v, vfl, l, d);
        self.b.seal(bad);
        if ours {
            self.dispose_of_whole(p, vl);
        }
        let r = self.eval(block, d);
        self.deliver(end, r, l, d);
        self.collect(end, d)
    }

    pub fn as_single(&mut self, p: Place, vl: Lay) -> Place {
        if vl.ssa { Place::Val(self.read(p, vl)) } else { p }
    }

    pub fn find_loop(&self, id: LoopId, brk: bool) -> usize {
        self.scopes
            .iter()
            .rposition(|s| matches!(s, Scope::Loop { frame, id: i, brk: b, cont: c, .. } if *frame == self.fr && *i == id && if brk { b.is_some() } else { c.is_some() }))
            .expect("jump out of a loop that is not open")
    }

    pub fn return_value(&mut self, v: ExprId) {
        let s = self.frames[self.fr].ret;
        let Scope::Body { dst, lay, .. } = self.scopes[s] else { unreachable!() };
        let p = if v.is_some() { self.eval(v, dst) } else { Self::unit() };
        if self.b.dead() {
            return;
        }
        self.keep_result(p, lay, Mark::Returns);
        let args = if lay.ssa && v.is_some() { self.read(p, lay) } else { Vals::EMPTY };
        self.exit(Exit::Return(s), &args);
    }
    pub fn return_place(&mut self, p: Place) {
        let s = self.frames[self.fr].ret;
        let Scope::Body { dst, lay, .. } = self.scopes[s] else { unreachable!() };
        let mut args = Vals::EMPTY;
        self.keep_result(p, lay, Mark::Returns);
        match dst {
            Some(d) => self.put(d, p, lay),
            None => args = self.read(p, lay),
        }
        self.exit(Exit::Return(s), &args);
    }

    pub fn operand(&mut self, e: ExprId) -> (Place, Lay) {
        self.operand_to(e, None)
    }
    pub fn operand_to(&mut self, e: ExprId, want: Option<Ty>) -> (Place, Lay) {
        let l = self.lay_of(e);
        let lent = self.lent.len();
        if l.ssa {
            self.lend_to_a_read(e);
        }
        let p = match self.is_place(e) {
            false => self.eval(e, None),
            true if self.lent.len() == lent => self.place(e),
            true => {
                let p = self.place(e);
                Place::Val(self.read(p, l))
            }
        };
        self.lent.truncate(lent);
        if self.b.dead() {
            return (self.dead_place(l), l);
        }
        self.through_to(p, l, want)
    }
    fn operand_to_change(&mut self, e: ExprId) -> (Place, Lay) {
        if !self.is_part_of_what_is_held(e) {
            return self.operand(e);
        }
        let (p, l) = (self.place(e), self.lay_of(e));
        if self.b.dead() { (self.dead_place(l), l) } else { self.through(p, l) }
    }
    pub fn moved(&mut self, e: ExprId) -> (Place, Lay) {
        let l = self.lay_of(e);
        let p = self.eval(e, None);
        if self.b.dead() {
            return (self.dead_place(l), l);
        }
        self.through(p, l)
    }
    fn apart_from_what_comes(&mut self, mode: Mode, p: Place, l: Lay) -> Place {
        let Place::Mem(a) = p else { return p };
        if mode != Mode::Move || !a.refilled || self.b.dead() || !self.frees_here() || self.cx.owns(l.ty) == crate::turns::Owns::Nothing || dream_sema::resolve::is_copy(self.cx.p, l.ty) {
            return p;
        }
        let t = self.temp(l).kept();
        self.copy(t, a, l, false);
        Place::Mem(t)
    }
    pub fn adopts(&mut self, e: ExprId, mode: Mode, p: Place) -> bool {
        let t = self.type_of(e);
        mode == Mode::Move && !p.is_refilled() && !dream_sema::resolve::is_copy(self.cx.p, t)
    }
    fn lies_still(&mut self, pat: PatId, init: ExprId, l: Lay) -> bool {
        let (b, def) = (self.body(), self.frames[self.fr].def);
        let PatKind::Bind { local, sub: PatId::NONE } = b.pats[pat].kind else { return false };
        if l.size <= SMALL_COPY || b.locals[local].mutable || !dream_sema::resolve::is_copy(self.cx.p, l.ty) || self.cx.p.is_trusted(def) {
            return false;
        }
        let mut at = init;
        let root = loop {
            match b.exprs[at].kind {
                ExprKind::Local(root) => break root,
                ExprKind::Field(x, _) | ExprKind::Index(x, _) if !matches!(self.type_of(x).kind(), TyKind::Ptr(_) | TyKind::MutRef(_)) => at = x,
                ExprKind::Coerce(Coercion::VecToSlice | Coercion::ArrayToSlice, x) => at = x,
                _ => return false,
            }
        };
        let handles = self.cx.p.impls.get(&self.cx.p.defs[def].parent).is_some_and(|i| matches!(i.of, dream_thir::ImplOf::Service(..)));
        b.locals[root].kind == LocalKind::Param(Mode::Read) && at != init && !handles && b.closures.raw.iter().all(|c| c.captures.iter().all(|x| x.local != root || x.mode == Mode::Read))
    }
    pub fn is_place(&mut self, e: ExprId) -> bool {
        match self.kind(e) {
            ExprKind::Local(_) => true,
            ExprKind::Field(x, _) => self.is_place(x) || matches!(self.type_of(x).kind(), TyKind::View(_) | TyKind::MutRef(_)),
            ExprKind::Index(..) | ExprKind::Intrinsic { op: Intrinsic::PtrPeek, .. } | ExprKind::Coerce(Coercion::Through, _) => true,
            _ => false,
        }
    }

    pub fn viewed(&mut self, l: Lay) -> Lay {
        if let TyKind::View(t) = l.ty.kind() { self.lay(t) } else { l }
    }
    pub fn place(&mut self, e: ExprId) -> Place {
        let want = self.lay_of(e);
        if self.b.dead() {
            return self.dead_place(want);
        }
        let here = self.body().exprs[e].span;
        let old = self.enter(here);
        self.reach(e.0, Event::Runs);
        let p = match self.kind(e) {
            ExprKind::Local(l) => {
                self.note_taken(l, e);
                self.keep_taken(e);
                let b = self.bind_of(l);
                if self.replaced_as_a_whole != Some((self.fr, e)) {
                    self.watch_a_view(l, b.place, b.lay);
                }
                self.fit(b.place, b.lay, want)
            }
            ExprKind::Field(x, i) => {
                let loose = self.loose.len();
                let xl = self.lay_of(x);
                let p = if self.hands_on(x) { self.eval_where_it_stands(x, None) } else { self.place(x) };
                let (p, l) = self.through(p, xl);
                if self.b.dead() {
                    self.loose.truncate(loose);
                    return self.dead_place(want);
                }
                let p = self.settle(p, l);
                let (p, fl) = if l.is_enum() { self.variant_field(p, l, 0, i) } else { self.field(p, l, i) };
                let r = self.fit(p, fl, want);
                self.note_part_taken(e);
                self.keep_taken(e);
                self.give_back_loose(e, loose, r, want, None)
            }
            ExprKind::Index(of, _) => {
                let loose = self.loose.len();
                let ((p, l), [i64_, _]) = self.indexed(e);
                if self.b.dead() {
                    self.loose.truncate(loose);
                    return self.dead_place(want);
                }
                let (ptr, n, el) = self.elements(p, l);
                let guard = self.guard(e, fact::IN_BOUNDS, TrapCode::Bounds);
                let has_neighbours = matches!(self.kind(of), ExprKind::Field(..)) && self.b.as_const(n).is_some();
                if guard.is_some() || has_neighbours && self.b.as_const(i64_).is_none() {
                    let c = self.b.cmp(Cc::Ult, i64_, n);
                    match guard {
                        Some(code) => self.b.check(c, code),
                        None => self.claimed(c),
                    }
                }
                let a = self.elem_addr(ptr, i64_, el);
                let r = self.fit(Place::Mem(a), el, want);
                self.give_back_loose(e, loose, r, want, None)
            }
            ExprKind::Slice { lo, hi, inclusive, .. } => {
                let ((p, l), [lo_v, hi_v]) = self.indexed(e);
                let lo_v = lo.is_some().then_some(lo_v);
                let hi_v = hi.is_some().then_some(hi_v);
                if self.b.dead() {
                    return self.dead_place(want);
                }
                let (ptr, n, el) = self.elements(p, l);
                let guard = self.guard(e, fact::IN_BOUNDS, TrapCode::Bounds);
                let hi_v = match hi_v {
                    Some(h) if inclusive => {
                        if let Some(code) = guard {
                            let c = self.b.cmp(Cc::Ult, h, n);
                            self.b.check(c, code);
                        }
                        let one = self.b.size(1);
                        Some(self.b.bin(B::Add, h, one))
                    }
                    Some(h) => {
                        if let Some(code) = guard {
                            let c = self.b.cmp(Cc::Ule, h, n);
                            self.b.check(c, code);
                        }
                        Some(h)
                    }
                    None => None,
                };
                let end = hi_v.unwrap_or(n);
                if l.ty == Ty::STR && !self.fact(e, fact::BETWEEN_CHARS) {
                    self.between_chars(ptr, n, lo_v, hi_v);
                }
                match lo_v {
                    None => Place::Val(self.pair(ptr, end)),
                    Some(s) => {
                        if let Some(code) = guard {
                            let c = self.b.cmp(Cc::Ule, s, end);
                            self.b.check(c, code);
                        }
                        let a = self.elem_addr(ptr, s, el);
                        let q = self.pointer(a);
                        let len = self.b.bin(B::Sub, end, s);
                        Place::Val(self.pair(q, len))
                    }
                }
            }
            ExprKind::Intrinsic { op: Intrinsic::PtrPeek, args, .. } => {
                let at = self.body().expr_lists[args][0];
                let from = self.scalar(at);
                if let TyKind::Ptr(t) = self.type_of(at).kind()
                    && !self.b.dead()
                {
                    self.watch_value(from, t);
                }
                let p = Place::Mem(Addr::ptr(from));
                let shown = if self.type_of(at) == Ty::ptr(want.ty) { want } else { self.viewed(want) };
                self.fit(p, shown, want)
            }
            ExprKind::Coerce(Coercion::Through, a) => {
                let l = self.lay_of(a);
                let p = self.eval(a, None);
                if self.b.dead() { self.dead_place(want) } else { self.through_to(p, l, Some(want.ty)).0 }
            }
            ExprKind::Const(d, args) if self.laid == Some(e) => {
                let args = self.mono_list(args);
                self.constant_where_it_lies(d, args, want)
            }
            _ => self.eval(e, None),
        };
        self.b.span = old;
        if let Place::Mem(a) = p { Place::Mem(self.known_place(e, a)) } else { p }
    }
    fn between_chars(&mut self, text: Value, len: Value, lo: Option<Value>, hi: Option<Value>) {
        let zero = self.b.size(0);
        let ends: Vec<Value> = [lo, hi].into_iter().flatten().filter(|v| self.b.as_const(*v) != Some(0) && *v != len).collect();
        if ends.is_empty() || self.b.dead() {
            return;
        }
        let bad = self.b.join(0);
        self.b.set_cold(bad);
        for at in ends {
            let (inside, whole) = (self.b.join(0), self.b.join(0));
            let c = self.b.cmp(Cc::Ult, at, len);
            self.b.branch(c, inside, whole, Hint::None);
            self.b.seal(inside);
            let index = self.b.wide(at);
            let p = self.b.addr(text, index, 1, 0);
            let byte = self.b.load(Type::I8, p, 0, dream_ir::Mem::align(1));
            let first = self.b.iconst(Type::I8, -64);
            let c = self.b.cmp(Cc::Sge, byte, first);
            self.b.branch(c, whole, bad, Hint::Likely);
            self.b.seal(whole);
        }
        let next = self.b.join(0);
        self.b.goto(next, &[]);
        self.b.seal(bad);
        let known = |s: &mut Self, vals: &[Value], t: Ty| crate::call::Operand { place: Place::Val(Vals::of(vals)), lay: s.lay(t), mode: Mode::Read };
        let ops = vec![known(self, &[text, len], Ty::STR), known(self, &[lo.unwrap_or(zero)], Ty::USIZE), known(self, &[hi.unwrap_or(len)], Ty::USIZE)];
        let (unit, out) = (self.lay(Ty::UNIT), self.frames[self.fr].out);
        self.call_def(self.cx.lang.cut_inside, &[], ops, unit, None, out);
        self.b.trap(TrapCode::Panic);
        self.b.seal(next);
    }
    pub fn pair(&mut self, a: Value, b: Value) -> Vals {
        Vals::of(&[a, b])
    }
    pub fn fit(&mut self, p: Place, l: Lay, want: Lay) -> Place {
        if l.ty == want.ty || matches!(want.ty.kind(), TyKind::MutRef(_)) && !matches!(l.ty.kind(), TyKind::MutRef(t) if matches!(t.kind(), TyKind::MutRef(_))) || l.ssa && want.ssa && l.n() == want.n() && !matches!(l.ty.kind(), TyKind::MutRef(_) | TyKind::View(_)) {
            return p;
        }
        let (p, l) = self.through_to(p, l, Some(want.ty));
        if let TyKind::View(t) = want.ty.kind()
            && t == l.ty
            && !l.ssa
        {
            let Place::Mem(a) = self.settle(p, l) else { return self.dead_place(want) };
            return Place::Val(Vals::of(&[self.pointer(a)]));
        }
        p
    }
    fn index_value(&mut self, e: ExprId) -> Value {
        let t = self.type_of(e);
        let v = self.scalar(e);
        self.to_index(v, t)
    }
    pub fn to_index(&mut self, v: Value, t: Ty) -> Value {
        let signed = matches!(t.kind(), TyKind::Int(i) if i.signed());
        if !self.b.f.attrs.narrow || self.b.dead() || self.b.ty(v).scalar_bits() <= 32 {
            return self.b.resize(v, self.b.word(), signed);
        }
        let most = self.b.i64(u32::MAX as i64);
        let v = self.b.bin(B::UMin, v, most);
        self.b.resize(v, Type::I32, false)
    }
    fn indexed(&mut self, e: ExprId) -> ((Place, Lay), [Value; 2]) {
        let mut base = None;
        let mut at = [Value::NONE; 2];
        order::turns(self.body(), e, &mut |k, turn, x| {
            if turn == Turn::Elements {
                let (p, l) = self.sequence(x);
                let view = matches!(l.ty.kind(), TyKind::Slice(_) | TyKind::Str);
                base = Some((if view { Place::Val(self.read(p, l)) } else { p }, l));
            } else {
                at[k - 1] = self.index_value(x);
            }
        });
        (base.expect("an index without a sequence"), at)
    }
    pub fn sequence(&mut self, x: ExprId) -> (Place, Lay) {
        let (p, l) = match self.kind(x) {
            ExprKind::Coerce(Coercion::ArrayToSlice, a) => self.operand(a),
            _ => self.operand(x),
        };
        (self.settle(p, l), l)
    }
    pub fn changeable_sequence(&mut self, x: ExprId) -> (Place, Lay) {
        let (p, l) = self.sequence(x);
        (self.own(p, l), l)
    }
    pub fn elements(&mut self, p: Place, l: Lay) -> (Value, Value, Lay) {
        match (&l.kind, l.ty.kind()) {
            (Kind::Array { elem, count }, _) => {
                let ptr = match p {
                    Place::Mem(a) => self.pointer(a),
                    _ => self.dangling(elem),
                };
                (ptr, self.b.size(*count as i64), self.solid(elem))
            }
            (_, TyKind::Slice(t)) => {
                let v = self.read(p, l);
                let e = self.lay(t);
                (v[0], v[1], self.solid(e))
            }
            (_, TyKind::Str) => {
                let v = self.read(p, l);
                let e = self.lay(Ty::U8);
                (v[0], v[1], e)
            }
            (_, TyKind::Adt(d, args)) if d == self.cx.lang.vec => {
                let v = self.vec_parts(p, l);
                let e = self.lay(args[0]);
                (v.0, v.1, self.solid(e))
            }
            _ => panic!("{} is not a sequence", self.cx.p.ty_str(l.ty)),
        }
    }
    fn claim_what_an_arm_reads(&mut self, arm: ExprId) {
        let mut at = arm;
        while at.is_some() {
            at = match self.kind(at) {
                ExprKind::Block { stmts, tail } if stmts.is_empty() => tail,
                ExprKind::Field(x, _) => x,
                ExprKind::Index(x, _) if matches!(self.kind(x), ExprKind::Local(_)) => {
                    let l = self.lay_of(x);
                    if matches!(l.ty.kind(), TyKind::Slice(_) | TyKind::Str) {
                        let p = self.place(x);
                        if matches!(p, Place::Val(_) | Place::Vars(_)) {
                            let (ptr, n, el) = self.elements(p, l);
                            self.assume_mapped(ptr, n, el);
                        }
                    }
                    return;
                }
                _ => return,
            };
        }
    }
    pub fn assume_mapped(&mut self, ptr: Value, n: Value, el: Lay) {
        if el.zero() || self.b.dead() || self.b.as_const(n).is_some() {
            return;
        }
        let n = self.b.wide(n);
        self.b.emit(dream_ir::Inst::Valid(ptr, n, el.size as u32));
    }
    pub fn assume_whole(&mut self, at: Addr, l: Lay) {
        if !(3..=MOST_COMPARED_WHOLE).contains(&l.size) || self.b.dead() {
            return;
        }
        let (p, one) = (self.pointer(at), self.b.iconst(Type::I64, 1));
        self.b.emit(dream_ir::Inst::Valid(p, one, l.size as u32));
    }
    fn vec_parts(&mut self, p: Place, l: Lay) -> (Value, Value) {
        let (a, al) = self.field(p, l, 0);
        let (b, bl) = self.field(p, l, 1);
        let x = self.read(a, al);
        let y = self.read(b, bl);
        if self.b.dead() { (Value::NONE, Value::NONE) } else { (x[0], y[0]) }
    }
    pub fn dangling(&mut self, l: Lay) -> Value {
        self.b.iconst(self.b.pointer(), l.align.max(1) as i64)
    }
    pub fn elem_addr(&mut self, ptr: Value, i: Value, el: Lay) -> Addr {
        if el.zero() {
            return Addr::ptr(ptr);
        }
        let i = self.b.wide(i);
        if let Some(c) = self.b.as_const(i)
            && let Ok(off) = i32::try_from(c as i128 * el.size as i128)
            && off <= i32::MAX - el.size as i32
        {
            return Addr { off, ..Addr::ptr(ptr) };
        }
        Addr::ptr(self.b.addr(ptr, i, el.stride(), 0))
    }
    pub fn length(&mut self, p: Place, l: Lay) -> Value {
        if self.b.dead() {
            return Value::NONE;
        }
        self.elements(p, l).1
    }

    pub fn bytes_value(&mut self, b: &[u8]) -> Vals {
        let ptr = if b.is_empty() {
            self.b.iconst(self.b.pointer(), 1)
        } else {
            let g = self.cx.bytes_global(b);
            self.b.ins(dream_ir::Inst::GlobalAddr(g, 0))
        };
        let n = self.b.size(b.len() as i64);
        self.pair(ptr, n)
    }
    fn wide_value(&mut self, s: &str) -> Vals {
        let data: Vec<u8> = s.encode_utf16().flat_map(u16::to_le_bytes).collect();
        let n = self.b.size(data.len() as i64 / 2);
        let g = self.cx.global(dream_ir::Global { align_log2: 1, data, ..Default::default() });
        let ptr = self.b.ins(dream_ir::Inst::GlobalAddr(g, 0));
        self.pair(ptr, n)
    }
    pub fn str_value(&mut self, s: &str) -> Vals {
        self.bytes_value(s.as_bytes())
    }

    fn joins_values(&self, a: ExprId, b: ExprId) -> bool {
        self.cx.opts.points.is_none() && self.trivial(b) && self.gives_no_names(a)
    }
    fn gives_no_names(&self, e: ExprId) -> bool {
        match self.kind(e) {
            ExprKind::Is(_, _, pat) => self.names_nothing(pat),
            ExprKind::Logic(_, a, b) => {
                let known = &self.frames[self.fr].nameless;
                if let Some(answer) = known.borrow().get(&e) {
                    return *answer;
                }
                let answer = self.gives_no_names(a) && self.gives_no_names(b);
                known.borrow_mut().insert(e, answer);
                answer
            }
            ExprKind::Unary(UnOp::Not, _, a) => self.gives_no_names(a),
            _ => true,
        }
    }
    fn trivial(&self, e: ExprId) -> bool {
        match self.kind(e) {
            ExprKind::Bool(_) | ExprKind::Int(_) | ExprKind::Char(_) => true,
            ExprKind::Local(l) => matches!(self.frames[self.fr].binds.get(l), Some(Bind { place: Place::Val(_) | Place::Vars(_), .. })),
            ExprKind::Unary(UnOp::Not, _, a) => self.trivial(a),
            ExprKind::Binary(op, _, a, b) => {
                matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or | BinOp::Xor)
                    && self.trivial(a)
                    && self.trivial(b)
                    && !matches!(self.body().exprs[a].ty.kind(), TyKind::Str | TyKind::Slice(_) | TyKind::Param(..) | TyKind::Assoc { .. })
            }
            _ => false,
        }
    }
    fn truth(&mut self, e: ExprId) -> Place {
        let end = self.b.join(1);
        let (t, f) = (self.b.join(0), self.b.join(0));
        self.closed_cond(e, t, f);
        for (j, v) in [(t, 1), (f, 0)] {
            self.b.seal(j);
            let c = self.b.iconst(Type::B1, v);
            self.b.goto(end, &[c]);
        }
        Place::Val(self.b.seal(end))
    }
    pub fn known_number(&mut self, e: ExprId) -> Option<i128> {
        match self.kind(e) {
            ExprKind::Int(n) => Some(n as i128),
            ExprKind::ConstParam(p) => self.mono(p).as_const().map(|n| n as i128),
            _ => None,
        }
    }
    pub fn io_here(&self) -> Option<Ty> {
        let io = *self.cx.p.lang.items.get(&dream_base::Symbol::intern("Io"))?;
        self.env_type(Ty::new(TyKind::Service(io, &[])))
    }
    pub fn is_by_cores(&self) -> bool {
        self.io_here().is_some_and(|r| crate::crossing::is_of_cores(self.cx, r))
    }
    fn known(&mut self, e: ExprId) -> Option<bool> {
        if !self.cx.opts.target.moves_tasks && crate::scan::asks_for_cores(self.cx.p, self.body(), e) {
            return Some(false);
        }
        let of_types = |op: Intrinsic| matches!(op, Intrinsic::ByCores | Intrinsic::WaitsElsewhere | Intrinsic::MayWait | Intrinsic::IsAssociative | Intrinsic::OrdersNumbers | Intrinsic::OrdersByNumber | Intrinsic::OrdersFloats | Intrinsic::OrdersByText);
        let (op, first) = match self.kind(e) {
            ExprKind::Binary(op, _, a, b) => {
                let (a, b) = (self.known_number(a)?, self.known_number(b)?);
                return match op {
                    BinOp::Eq => Some(a == b),
                    BinOp::Ne => Some(a != b),
                    BinOp::Lt => Some(a < b),
                    BinOp::Le => Some(a <= b),
                    BinOp::Gt => Some(a > b),
                    BinOp::Ge => Some(a >= b),
                    _ => None,
                };
            }
            ExprKind::Intrinsic { op, args, .. } if of_types(op) => (op, self.body().expr_lists[args].first().copied()),
            ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } if self.cx.p.fns.get(&def)?.intrinsic.is_some_and(of_types) => (self.cx.p.fns[&def].intrinsic?, self.body().args[args].first().map(|a| a.value)),
            ExprKind::Unary(UnOp::Not, _, a) => return Some(!self.known(a)?),
            _ => return self.cx.settled(self.frames[self.fr].def, self.body(), e, 4),
        };
        if op == Intrinsic::ByCores {
            return Some(self.is_by_cores());
        }
        let of = self.type_of(first?);
        if op == Intrinsic::WaitsElsewhere {
            return Some(crate::crossing::waits_elsewhere(self.cx, of));
        }
        if op == Intrinsic::MayWait {
            return Some(crate::crossing::may_wait(self.cx, of));
        }
        if op == Intrinsic::IsAssociative {
            return Some(crate::laws::associative(self.cx, of));
        }
        if op == Intrinsic::OrdersByText {
            return Some(crate::laws::order_of_texts(self.cx, of).is_some());
        }
        Some(crate::laws::order_of_numbers(self.cx, of).is_some_and(|o| o.answers(op)))
    }
    pub fn cond(&mut self, e: ExprId, t: JoinId, f: JoinId) {
        if self.b.dead() {
            return;
        }
        match self.kind(e) {
            ExprKind::Logic(op, a, b) => {
                if op != LogicOp::Implies && self.joins_values(a, b) {
                    let v = self.eval(e, None);
                    let v = self.read(v, self.cx.layout(Ty::BOOL));
                    return self.b.branch(v[0], t, f, Hint::None);
                }
                let mid = self.b.join(0);
                match op {
                    LogicOp::And => self.cond(a, mid, f),
                    LogicOp::Or => self.closed_cond(a, t, mid),
                    LogicOp::Implies => self.cond(a, mid, t),
                }
                self.b.seal(mid);
                match op {
                    LogicOp::And => match self.awaited_in(a) {
                        held if held.is_empty() => self.cond(b, t, f),
                        held => self.cond_beside(held, b, t, f),
                    },
                    LogicOp::Or => self.closed_cond(b, t, f),
                    LogicOp::Implies => self.cond(b, t, f),
                }
            }
            ExprKind::Unary(UnOp::Not, _, a) => self.closed_cond(a, f, t),
            _ => {
                if self.cx.opts.points.is_some()
                    && let Some(always) = self.known(e)
                {
                    return self.b.goto(if always { t } else { f }, &[]);
                }
                let ways = (self.reach_way(e, true, t), self.reach_way(e, false, f));
                self.one_cond(e, ways.0, ways.1);
                self.pass_way(e, true, ways.0, t);
                self.pass_way(e, false, ways.1, f);
            }
        }
    }
    fn one_cond(&mut self, e: ExprId, t: JoinId, f: JoinId) {
        let loose = self.loose.len();
        let keeps = std::mem::replace(&mut self.b.keeps_ways, false);
        match self.kind(e) {
            ExprKind::Is(x, mode, pat) => {
                let loose = self.loose.len();
                let (p, l) = if mode == Mode::Mut { self.operand_to_change(x) } else { self.operand(x) };
                let p = if mode == Mode::Mut || self.is_place(x) { p } else { self.apart_from_what_comes(Mode::Move, p, l) };
                let goes = !p.is_refilled() && !self.is_place(x) && self.splits(pat);
                let ours = self.goes_to(goes, x, l, loose, |s| s.takes_a_part(pat));
                self.b.keeps_ways = self.keeps_ways_of(x);
                self.test_pattern(p, l, pat, t, f, false, ours);
            }
            ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } if matches!(self.cx.p.fns.get(&def).and_then(|s| s.intrinsic), Some(Intrinsic::Likely | Intrinsic::Unlikely)) => {
                let likely = self.cx.p.sig(def).intrinsic == Some(Intrinsic::Likely);
                let v = self.scalar(self.body().args[args][0].value);
                self.b.keeps_ways = self.keeps_ways_of(e);
                self.b.branch(v, t, f, if likely { Hint::Likely } else { Hint::Unlikely });
            }
            _ => {
                let v = self.scalar(e);
                self.b.keeps_ways = self.keeps_ways_of(e);
                self.b.branch(v, t, f, Hint::None);
            }
        }
        self.b.keeps_ways = keeps;
        self.loose.truncate(loose);
    }

    fn built_in_place(&mut self, stmts: dream_base::List<Stmt>, tail: ExprId, l: Lay, dst: Option<Addr>) -> Option<(usize, ExprId, LocalId, Addr)> {
        let d = dst.filter(|d| !l.ssa && l.size > WORTH_BUILDING_IN_PLACE && !matches!(d.base, Base::Global(_)))?;
        let body = self.body();
        let ExprKind::Local(result) = body.exprs[tail.is_some().then_some(tail)?].kind else { return None };
        let stmts = &body.stmts[stmts];
        let (at, init) = stmts.iter().enumerate().find_map(|(i, s)| match s.kind {
            StmtKind::Let { pat, init, els, .. } if init.is_some() && els.is_none() => match body.pats[pat].kind {
                PatKind::Bind { local, sub } if local == result && sub.is_none() => Some((i, init)),
                _ => None,
            },
            _ => None,
        })?;
        let local = &body.locals[result];
        if local.kind != LocalKind::Var || self.mono(local.ty) != l.ty || self.type_of(init) != l.ty {
            return None;
        }
        let mut leaves = false;
        stmts[at + 1..].iter().for_each(|s| scan::stmt_children(s, &mut |e| leaves = leaves || scan::leaves_with_value(body, e)));
        (!leaves).then_some((at, init, result, Addr { header: false, refilled: false, ..d.kept() }))
    }
    fn block(&mut self, stmts: dream_base::List<Stmt>, tail: ExprId, l: Lay, dst: Option<Addr>) -> Place {
        let body = self.body();
        let (depth, env, names) = (self.scopes.len(), self.frames[self.fr].env, self.frames[self.fr].names.len());
        let deferred = body.stmts[stmts].iter().any(|s| match s.kind {
            StmtKind::Defer(_) => true,
            StmtKind::Provide { .. } => true,
            StmtKind::Let { pat, .. } => self.may_start(pat) || !self.dropped(s).is_empty() || self.viewer(s).is_some(),
            StmtKind::Expect(cond) | StmtKind::Assert { cond, .. } => !self.held_by_condition(cond).is_empty(),
            _ => false,
        }) || !(self.frames[self.fr].info.held.is_empty() && self.frames[self.fr].info.copied_for_closures.is_empty()) && {
            let mut holds = tail.is_some() && self.holds_something(tail);
            body.stmts[stmts].iter().for_each(|s| scan::stmt_children(s, &mut |e| holds = holds || self.holds_something(e)));
            holds
        };
        let d = if deferred { self.error_dst(l, dst) } else { dst };
        let built = if deferred { None } else { self.built_in_place(stmts, tail, l, dst) };
        let made_before = self.made_in_branches.len();
        for (i, s) in body.stmts[stmts].iter().enumerate() {
            if self.b.dead() {
                break;
            }
            self.enter(s.span);
            self.reach(s.span.lo, Event::Step);
            let (loose, held) = (self.loose.len(), self.made_in_branches.len());
            scan::stmt_children(s, &mut |e| self.hold_until_the_end(e));
            match built {
                Some((at, init, local, d)) if at == i => {
                    self.with_scratch(init, |s| {
                        let p = s.eval(init, Some(d));
                        if !s.b.dead() {
                            s.declare(local, p, l, true);
                        }
                        Self::unit()
                    });
                }
                _ => self.stmt(s),
            }
            self.keep_only_boxes_of_names(held);
            if !self.b.dead() {
                let is_set = !matches!(s.kind, StmtKind::Let { init: ExprId::NONE, .. });
                self.dropped(s).into_iter().for_each(|l| self.defer_drop(l, is_set));
            }
            if let Some(l) = self.viewer(s) {
                let ending = self.take_loose(loose, Until::EndOf(l));
                if !self.b.dead() {
                    ending.into_iter().for_each(|(env, a)| self.beside(Some(env), |s| s.defer(a)));
                }
            }
            self.loose.truncate(loose);
        }
        let loose = self.loose.len();
        if tail.is_some() {
            self.hold_until_the_end(tail);
        }
        let r = if tail.is_some() && !self.b.dead() { if self.lay_of(tail).zero() || scan::holds_no_text(body.exprs[tail].ty) { self.with_scratch(tail, |s| s.eval(tail, d)) } else { self.eval(tail, d) } } else if self.b.dead() { self.dead_place(l) } else { Self::unit() };
        self.loose.truncate(loose);
        self.made_in_branches.truncate(made_before);
        let r = self.close_with(depth, r, l);
        self.frames[self.fr].env = env;
        self.frames[self.fr].names.truncate(names);
        if self.b.dead() { self.dead_place(l) } else { r }
    }
    pub fn forget_scopes(&mut self, depth: usize) {
        while self.scopes.len() > depth {
            if let Some(Scope::Defer { frame, env, action, base, exits }) = self.scopes.pop() {
                for (ex, j) in exits {
                    let v = self.b.seal(j);
                    self.run_action(frame, env, action);
                    self.exit(ex, &v);
                }
                self.b.done_with(base);
            }
        }
    }
    pub fn close_scopes(&mut self, depth: usize) {
        while self.scopes.len() > depth {
            match self.scopes.pop().unwrap() {
                Scope::Defer { frame, env, action, base, exits } => {
                    let after = self.b.join_at(0, &base);
                    if !matches!(action, Action::TakeBack { fails: true, .. }) {
                        self.run_action(frame, env, action);
                    }
                    self.b.goto(after, &[]);
                    for (ex, j) in exits {
                        let v = self.b.seal(j);
                        self.run_action(frame, env, action);
                        self.exit(ex, &v);
                    }
                    self.b.seal(after);
                    self.b.done_with(base);
                }
                Scope::Scratch { start, apart } => self.end_texts(start, apart),
                _ => panic!("unbalanced scopes"),
            }
        }
    }
    pub fn run_action(&mut self, frame: usize, env: u32, action: Action) {
        if self.b.dead() {
            return;
        }
        let (fr, e) = (self.fr, self.frames[frame].env);
        self.go(frame);
        self.frames[frame].env = env;
        let names = std::mem::take(&mut self.frames[frame].names);
        match action {
            Action::Expr(x) => {
                self.with_scratch(x, |s| s.eval(x, None));
            }
            Action::Release { ty, addr } => self.release_handler(ty, addr),
            Action::GiveBack(b) => self.marked(Mark::LetsGo, |s| s.give_back(b)),
            Action::Dispose(b) => self.marked(Mark::LetsGo, |s| s.dispose_of(b.place, b.lay)),
            Action::EndIfMade { made, value } => self.marked(Mark::LetsGo, |s| s.if_set(made, |s| if value.lay.ty == Ty::STR { s.give_back(value) } else { s.let_go_of(value) })),
            Action::EndBoxIfMade { made, value, of, is_empty } => self.marked(Mark::LetsGo, |s| s.if_set(made, |s| s.end_box(value, of, is_empty))),
            Action::TellIfMade { made, of, ty } => self.if_set(made, |s| {
                let (span, what) = (s.body().locals[of].span, format!("`{}`", s.body().locals[of].name));
                s.beside_an_alloc_that_takes_back(|s| s.tell_kept(span, &what, ty));
            }),
            Action::EndLeftOf { of, made } => self.marked(Mark::LetsGo, |s| s.end_left_of(of, made)),
            Action::DisposeUnlessBegun { mark, closure } => self.marked(Mark::LetsGo, |s| s.dispose_unless_begun(mark, closure)),
            Action::DisposeTaken { by } => self.marked(Mark::LetsGo, |s| s.dispose_taken(by)),
            Action::TellKept { e, ty } => {
                let span = self.body().exprs[e].span;
                self.beside_an_alloc_that_takes_back(|s| s.tell_kept(span, "this value", ty));
            }
            Action::DisposeCaptured(b) => self.marked(Mark::LetsGo, |s| s.dispose_captured(b.place, b.lay, false, None)),
            Action::DisposeHeld(b) => self.marked(Mark::LetsGo, |s| s.let_go_of(b)),
            Action::DisposeSeen(b) => self.marked(Mark::LetsGo, |s| s.dispose_what_it_only_sees(b.place, b.lay)),
            Action::DisposeRest { list, from } => self.marked(Mark::LetsGo, |s| s.dispose_rest(list, from)),
            Action::Drop(l) if self.frames[self.fr].info.rests.contains(l.0 as usize) => self.marked(Mark::LetsGo, |s| s.drop_rest(l)),
            Action::Drop(l) => self.marked(Mark::LetsGo, |s| {
                s.while_it_ends(l, |s| {
                    s.beside_its_alloc(l, |s| {
                        s.if_alive(l, |s| {
                            let b = s.bind_of(l);
                            if (s.frees_all() && !s.may_hold_what_is_of_others(l) || s.dies_in_parts(l) || matches!(b.lay.ty.kind(), TyKind::Opaque(..))) && b.lay.ty != Ty::STR { s.drop_local(l) } else { s.give_back(b) }
                        })
                    });
                });
            }),
            Action::Close { ty, addr } => self.close_iterator(ty, addr),
            Action::EndState { frame, size, align } => self.end_state(frame, size, align),
            Action::TakeBack { from, when, .. } => self.marked(Mark::LetsGo, |s| s.take_back(from, when)),
            Action::EndTurn { at, own, ty } => self.end_turn(at, own, ty),
        }
        self.frames[frame].env = e;
        self.frames[frame].names = names;
        self.go(fr);
    }
    #[inline(always)]
    pub fn alloc_of_env(&self) -> AllocOfEnv {
        let env = self.frames[self.fr].env;
        let (last, known) = self.alloc_of_env.get();
        if last == env { known } else { self.find_alloc_of(env) }
    }
    fn find_alloc_of(&self, env: u32) -> AllocOfEnv {
        let alloc = Ty::new(TyKind::Service(self.cx.lang.alloc, &[]));
        let record = self.env_type(alloc).filter(|t| *t != Ty::UNIT);
        let takes_back = record.is_some_and(|r| self.cx.takes_single_values_back(r));
        let is_of_std = takes_back && record.and_then(|r| self.cx.allocator(r)).is_some_and(|d| self.cx.p.is_std(d));
        let is_the_callers = self.env_look(alloc).is_some_and(|n| n.by == Provider::Caller);
        let found = AllocOfEnv { record, takes_back, is_of_std, an_outer_one_takes_back: self.finds_an_outer_alloc_that_takes_back(env), is_the_callers };
        self.alloc_of_env.set((env, found));
        found
    }
    pub fn alloc_of_std_takes_back(&self) -> bool {
        self.alloc_of_env().is_of_std
    }
    pub fn current_alloc(&self) -> Option<Ty> {
        self.alloc_of_env().record
    }
    pub fn alloc_takes_back(&self) -> bool {
        self.alloc_of_env().takes_back
    }
    pub fn gives_back(&self) -> bool {
        self.current_alloc().is_some_and(|record| self.cx.is_arena(record))
    }
    pub fn gives_back_what(&self, is_made_here: bool) -> bool {
        self.cx.opts.returning != Returning::Never && (self.gives_back() || is_made_here && self.alloc_takes_back())
    }
    fn viewer(&self, s: &Stmt) -> Option<LocalId> {
        let StmtKind::Let { pat, .. } = s.kind else { return None };
        let PatKind::Bind { local, .. } = self.body().pats[pat].kind else { return None };
        (self.frames[self.fr].info.viewing.contains(local.0 as usize) && self.ends_early(local)).then_some(local)
    }
    pub fn lasts_less(&self, until: Until) -> bool {
        !matches!(until, Until::EndOf(l) if !self.ends_early(l))
    }
    fn ends_early(&self, l: LocalId) -> bool {
        !self.frames[self.fr].info.lasting.contains(l.0 as usize) || self.frees_each()
    }
    fn may_hold_what_is_of_others(&self, l: LocalId) -> bool {
        self.homes_here().as_ref().as_ref().is_some_and(|h| h.may_be_from_elsewhere(l) && !h.dies(l))
    }
    fn is_written_here(&self, e: ExprId) -> bool {
        match self.kind(e) {
            ExprKind::VecLit(_) | ExprKind::VecRepeat(..) | ExprKind::Interp { .. } => true,
            ExprKind::Coerce(c, x) if !matches!(c, Coercion::Closure | Coercion::Boxed) => self.is_written_here(x),
            ExprKind::If { then, els, .. } => els.is_some() && self.is_written_here(then) && self.is_written_here(els),
            ExprKind::Match { arms, .. } => self.body().arms[arms].iter().all(|a| self.is_written_here(a.body)),
            ExprKind::Block { tail, .. } => tail.is_some() && self.is_written_here(tail),
            _ => false,
        }
    }
    fn dropped(&mut self, s: &Stmt) -> Vec<LocalId> {
        if let StmtKind::Assert { cond, .. } = s.kind {
            return self.awaited_in(cond);
        }
        if let StmtKind::Expect(cond) = s.kind {
            return self.held_by_condition(cond);
        }
        let StmtKind::Let { pat, init, .. } = s.kind else { return vec![] };
        let dying = self.dying(pat);
        if !dying.is_empty() {
            return dying;
        }
        let b = self.body();
        let PatKind::Bind { local, .. } = b.pats[pat].kind else { return vec![] };
        if !b.closures.is_empty() && self.ends_what_a_closure_took(local) {
            return vec![local];
        }
        let info = &self.frames[self.fr].info;
        let is_released = info.released.contains(local.0 as usize) && !self.cx.roles.manages.contains(&self.frames[self.fr].def);
        if is_released && !self.ends_early(local) {
            self.note_owned_text(init);
        } else if is_released && self.gives_back_what(info.made_here.contains(local.0 as usize)) && (self.gives_back() || !self.may_hold_what_is_of_others(local) || self.is_written_here(init)) {
            self.note_owned_text(init);
            return vec![local];
        }
        vec![]
    }
    fn give_back(&mut self, b: Bind) {
        let Bind { mut place, mut lay } = b;
        if lay.ty == Ty::STR {
            let v = self.read(place, lay);
            (place, lay) = (Place::Val(Vals::of(&[v[0], v[1], v[1]])), self.lay(Ty::adt(self.cx.lang.vec, &[Ty::U8])));
        }
        let TyKind::Adt(d, args) = lay.ty.kind() else { return };
        let lang = &self.cx.lang;
        let drop = if d == lang.vec {
            lang.vec_drop
        } else if d == lang.map {
            lang.map_drop
        } else if d == lang.deque {
            lang.deque_drop
        } else if d == lang.boxed {
            lang.box_drop
        } else {
            let whole = self.cx.p.adts.get(&d).is_some_and(|a| !a.is_enum && !a.linear);
            for k in 0..if whole { lay.fields().len() as u32 } else { 0 } {
                let (place, lay) = self.field(place, lay, k);
                if lay.ty != Ty::STR {
                    self.give_back(Bind { place, lay });
                }
            }
            return;
        };
        let (unit, out) = (self.lay(Ty::UNIT), self.frames[self.fr].out);
        self.call_def(drop, args, vec![crate::call::Operand { place, lay, mode: Mode::Read }], unit, None, out);
    }
    pub fn take_loose(&mut self, from: usize, until: Until) -> Vec<(u32, Action)> {
        if self.loose.len() == from {
            return vec![];
        }
        let mut taken = vec![];
        for x in self.loose.split_off(from) {
            if x.frame == self.fr && x.until == until { taken.push((x.env, x.action)) } else { self.loose.push(x) }
        }
        taken
    }
    pub fn give_back_loose(&mut self, e: ExprId, from: usize, r: Place, l: Lay, dst: Option<Addr>) -> Place {
        let loose = self.take_loose(from, Until::After(e));
        if loose.is_empty() || self.b.dead() {
            return r;
        }
        let r = match r {
            Place::Mem(a) if Some(a) == dst => r,
            _ if l.ssa => Place::Val(self.read(r, l)),
            Place::Mem(a) if a.temp && matches!(a.base, Base::Slot(_)) => r,
            Place::Mem(a) => {
                let t = self.temp(l);
                self.copy(t, a, l, false);
                Place::Mem(t)
            }
            _ => return r,
        };
        for (env, a) in loose.into_iter().rev() {
            self.run_action(self.fr, env, a);
        }
        r
    }
    pub fn defer(&mut self, action: Action) {
        let (frame, env, base) = (self.fr, self.frames[self.fr].env, self.b.base());
        self.push_scope(Scope::Defer { frame, env, action, base, exits: vec![] });
    }

    fn may_start(&mut self, pat: PatId) -> bool {
        let body = self.body();
        crate::pat::binds(body, pat, &mut |l| {
            let local = &body.locals[l];
            local.mutable && local.ty.has(flags::OPAQUE | flags::PARAM) && self.mono(local.ty).has(flags::OPAQUE)
        })
    }
    pub fn stmt(&mut self, s: &Stmt) {
        if let StmtKind::Let { pat, .. } = s.kind
            && self.may_start(pat)
        {
            self.let_stmt(s);
            let mut bound = vec![];
            self.pattern_locals(pat, &mut bound);
            return self.close_bound(&bound);
        }
        self.let_stmt(s)
    }
    fn tell_ignored(&mut self, e: ExprId, ty: Ty) {
        let span = self.body().exprs[e].span;
        let is_sure = !self.is_below_another_alloc() || self.homes_here().as_ref().as_ref().is_some_and(|h| h.is_ours(e));
        if is_sure { self.tell_kept(span, "what is ignored here", ty) } else { self.beside_an_alloc_that_takes_back(|s| s.tell_kept(span, "what is ignored here", ty)) }
    }
    fn tell_put_nowhere(&mut self, e: ExprId, ty: Ty) {
        if self.is_place(e) || self.is_never_owned(ty) || !self.tells_all() && self.is_read_raw(e) {
            return;
        }
        if !self.homes_here().as_ref().as_ref().is_some_and(|h| h.is_made_elsewhere(e)) {
            self.tell_ignored(e, ty);
        }
    }
    fn let_stmt(&mut self, s: &Stmt) {
        match s.kind {
            StmtKind::Expr(e) => {
                self.with_scratch(e, |s| {
                    let p = s.eval(e, None);
                    let l = s.lay_of(e);
                    if !s.b.dead() && !s.is_place(e) {
                        let of = s.env_of_the_unnamed(e, l);
                        if of.is_some() || s.is_ours(e, l) {
                            s.beside(of, |s| s.dispose_of(p, l));
                        } else {
                            s.tell_ignored(e, l.ty);
                        }
                    }
                    Self::unit()
                });
            }
            StmtKind::Let { pat, init, els, mode } => {
                if init.is_none() {
                    return self.declare_empty(pat);
                }
                self.with_scratch(init, |s| {
                    let l = s.lay_of(init);
                    let named = |s: &mut Self| if mode == Mode::Mut { s.operand_to(init, Some(l.ty)).0 } else { s.eval(init, None) };
                    if els.is_none() {
                        if mode != Mode::Mut && let Some(p) = s.load_in_parts(pat, init, l) {
                            s.bind(pat, p, l, false, &[]);
                            return Self::unit();
                        }
                        let loose = s.loose.len();
                        let p = named(s);
                        let p = s.apart_from_what_comes(mode, p, l);
                        let adopts = s.adopts(init, mode, p) || s.lies_still(pat, init, l);
                        if !s.b.dead() {
                            let adopts = adopts && s.is_made_as(p, l);
                            let of = if s.is_left(init, loose) && adopts { s.env_of_the_unnamed(init, l) } else { None };
                            let ours = of.is_some() || adopts && s.is_left_to_us(init, l, loose);
                            let is_named_closure = matches!(l.ty.kind(), TyKind::Closure(..)) && matches!(s.body().pats[pat].kind, PatKind::Bind { sub: PatId::NONE, .. });
                            let p = if ours && !is_named_closure { s.settle(p, l) } else { p };
                            if !ours && matches!(s.body().pats[pat].kind, PatKind::Wild) {
                                s.tell_dropped_from_outside(init, l.ty);
                                if s.is_left(init, loose) {
                                    s.tell_put_nowhere(init, l.ty);
                                }
                            }
                            s.bind(pat, p, l, adopts, &[]);
                            s.note_emptied(pat);
                            if mode == Mode::Mut {
                                s.name_a_place(pat, init, false);
                            }
                            let ours = of.or(s.here_if(ours));
                            s.drop_unbound(ours, pat, p, l, &[]);
                        }
                        return Self::unit();
                    }
                    if s.iter_pattern(pat) {
                        return s.let_iter_seq(pat, init, els);
                    }
                    let loose = s.loose.len();
                    let p = named(s);
                    let p = s.apart_from_what_comes(mode, p, l);
                    let adopts = s.adopts(init, mode, p);
                    let ours = s.goes_to(adopts, init, l, loose, |s| s.takes_a_part(pat));
                    s.open_rests(pat, ours);
                    let (yes, no) = (s.b.join(0), s.b.join(0));
                    s.test_pattern(p, l, pat, yes, no, adopts, ours);
                    s.b.seal(no);
                    s.effect(els);
                    s.b.seal(yes);
                    Self::unit()
                });
            }
            StmtKind::Provide { service, handler, value } => self.provide(service, handler, value),
            StmtKind::Defer(e) => self.defer(Action::Expr(e)),
            StmtKind::Assert { cond, .. } => {
                self.await_held(cond);
                if let Some(code) = self.guard(cond, fact::HOLDS, TrapCode::Assert)
                    && match code {
                        TrapCode::Assert => !crate::scan::only_states(self.cx.p, self.body(), cond),
                        _ => crate::scan::runs(self.cx.p, self.cx.bodies, self.body(), cond, &mut vec![]) && !self.never_ends(cond),
                    }
                {
                    self.require(cond, code, None);
                } else {
                    let held = self.awaited_in(cond);
                    self.forget_awaited(&held);
                }
            }
            StmtKind::Assume(cond) => {
                let relied_on = self.cx.opts.contracts && !self.cx.opts.check_facts && !self.cx.opts.tests;
                let at = cond.0;
                if !relied_on && crate::scan::runs(self.cx.p, self.cx.bodies, self.body(), cond, &mut vec![]) {
                    let said = self.cx.sources.written(self.body().exprs[cond].span);
                    self.require(cond, TrapCode::Assert, Some(&format!("`assume {said}` does not hold")));
                    self.reach(at, Event::Assumed);
                }
            }
            StmtKind::Ghost(_) => {}
            StmtKind::Expect(e) => {
                self.await_held(e);
                self.expect(e, s.span)
            }
        }
    }
    fn load_in_parts(&mut self, pat: PatId, init: ExprId, l: Lay) -> Option<Place> {
        let b = self.body();
        let ExprKind::Intrinsic { op: Intrinsic::PtrLoad, args, .. } = self.kind(init) else { return None };
        if l.ssa || matches!(b.pats[pat].kind, PatKind::Bind { .. }) || !dream_sema::resolve::is_copy(self.cx.p, l.ty) {
            return None;
        }
        let mut locals = vec![];
        self.pattern_locals(pat, &mut locals);
        for x in locals {
            let t = self.mono(b.locals[x].ty);
            if b.locals[x].kind == LocalKind::MutBorrow || !matches!(self.lay(t), l if l.ssa && l.n() <= 2) {
                return None;
            }
        }
        let p = self.scalar(b.expr_lists[args][0]);
        self.watch_value(p, l.ty);
        Some(Place::Mem(Addr { loose: !self.cx.opts.card, ..Addr::ptr(p) }))
    }
    pub fn require(&mut self, cond: ExprId, code: TrapCode, broken: Option<&str>) {
        let (ok, bad) = (self.b.join(0), self.b.join(0));
        self.b.set_cold(bad);
        if broken.is_none() && self.is_simple_condition(cond) {
            let v = self.scalar(cond);
            self.b.check(v, code);
            self.b.goto(ok, &[]);
        } else {
            self.cond(cond, ok, bad);
        }
        self.b.seal(bad);
        match broken {
            Some(why) if self.cx.opts.card && !self.b.dead() => {
                self.cx.say_on_card(self.b.span, why.to_string());
                self.b.trap(TrapCode::Panic);
            }
            Some(why) if !self.b.dead() => {
                let message = crate::call::Operand { place: Place::Val(self.str_value(why)), lay: self.lay(Ty::STR), mode: Mode::Read };
                let (unit, out) = (self.lay(Ty::UNIT), self.frames[self.fr].out);
                self.call_def(self.cx.lang.report, &[], vec![message], unit, None, out);
                self.b.trap(TrapCode::Panic);
            }
            _ => self.b.trap(code),
        }
        self.b.seal(ok);
    }
    fn quantifier(&mut self, forall: bool, var: LocalId, lo: ExprId, hi: ExprId, body: ExprId) -> Value {
        let t = self.mono(self.body().locals[var].ty);
        let l = self.lay(t);
        let (first, end) = if lo.is_some() {
            (self.scalar(lo), self.scalar(hi))
        } else {
            let Kind::Enum { variants, .. } = &l.kind else { panic!("the variants of {t:?}") };
            (self.b.i64(0), self.b.i64(variants.len() as i64))
        };
        if self.b.dead() {
            return Value::NONE;
        }
        let below = if matches!(t.kind(), TyKind::Int(i) if i.signed()) { Cc::Slt } else { Cc::Ult };
        let i = self.b.new_var(self.b.ty(first), first);
        let (done, out) = (self.b.join(1), self.b.join(0));
        self.b.loop_begin();
        let cont = self.b.join(0);
        let (inside, stop) = (self.b.join(0), self.b.join(0));
        let at = self.b.get(i);
        let c = self.b.cmp(below, at, end);
        self.b.branch(c, inside, out, Hint::None);
        self.b.seal(inside);
        let value = match &l.kind {
            Kind::Enum { tag: Tag::Direct { ty }, .. } => Vals::of(&[self.b.cast(CastOp::Trunc, *ty, at)]),
            Kind::Enum { .. } => Vals::EMPTY,
            _ => Vals::of(&[at]),
        };
        self.set_bind(var, Place::Val(value), l);
        let v = self.with_scratch(body, |s| Place::Val(s.value(body)));
        let v = self.read(v, l);
        let next = self.b.join(0);
        let v = v.first().copied().unwrap_or(Value::NONE);
        if forall { self.b.branch(v, next, stop, Hint::None) } else { self.b.branch(v, stop, next, Hint::None) }
        self.b.seal(stop);
        let found = self.b.iconst(Type::B1, !forall as i64);
        self.b.goto(done, &[found]);
        self.b.seal(next);
        let one = self.b.iconst(self.b.ty(first), 1);
        let after = self.b.bin(B::Add, at, one);
        self.b.set(i, after);
        self.b.goto(cont, &[]);
        self.b.seal(cont);
        self.b.loop_end();
        self.b.seal(out);
        let all = self.b.iconst(Type::B1, forall as i64);
        self.b.goto(done, &[all]);
        self.b.seal(done).first().copied().unwrap_or(Value::NONE)
    }
    fn is_simple_condition(&self, e: ExprId) -> bool {
        !matches!(self.kind(e), ExprKind::Logic(..) | ExprKind::Is(..) | ExprKind::Unary(..))
    }
    fn declare_empty(&mut self, pat: PatId) {
        if let PatKind::Bind { local, .. } = self.body().pats[pat].kind {
            let t = self.body().locals[local].ty;
            let t = self.mono(t);
            let l = self.lay(t);
            let pinned = self.frames[self.fr].info.pinned.contains(local.0 as usize);
            let p = if l.ssa && !pinned {
                let v: Vals = l.comps.iter().map(|c| self.zero_of(c.ty)).collect();
                self.new_vars(l, &v)
            } else {
                let at = self.temp(l).kept();
                self.hold_no_iterator(l, at);
                Place::Mem(at)
            };
            self.keeps_empty(local);
            self.set_bind(local, p, l);
        }
    }

    fn may_read(&mut self, e: ExprId, l: LocalId) -> bool {
        if self.frames[self.fr].info.pinned.contains(l.0 as usize) {
            return true;
        }
        let mut named = vec![];
        if !self.locals_in(e, &mut named, &mut 64) {
            return true;
        }
        named.into_iter().any(|x| x == l || self.may_look_into(x))
    }
    fn locals_in(&self, e: ExprId, out: &mut Vec<LocalId>, budget: &mut u32) -> bool {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        if let ExprKind::Local(x) = self.kind(e)
            && !out.contains(&x)
        {
            out.push(x);
        }
        let mut all = true;
        scan::children(self.body(), e, &mut |c| all = all && self.locals_in(c, out, budget));
        all
    }
    fn may_look_into(&mut self, l: LocalId) -> bool {
        let local = &self.body().locals[l];
        match local.kind {
            LocalKind::Param(Mode::Read) if self.body().params.contains(&l) => false,
            LocalKind::Param(_) | LocalKind::Var => {
                let ty = self.mono(local.ty);
                self.cx.holds_views(ty)
            }
            _ => true,
        }
    }
    fn assign(&mut self, e: ExprId, place: ExprId, value: ExprId) {
        let is_a_name = matches!(self.kind(place), ExprKind::Local(l) if !matches!(self.body().locals[l].kind, LocalKind::Borrow | LocalKind::MutBorrow));
        let is_whole = is_a_name && matches!(self.type_of(place).kind(), TyKind::Str | TyKind::Slice(_));
        let before = std::mem::replace(&mut self.replaced_as_a_whole, is_whole.then_some((self.fr, place)));
        self.assign_value(e, place, value);
        self.replaced_as_a_whole = before;
    }
    fn assign_value(&mut self, e: ExprId, place: ExprId, value: ExprId) {
        let body = self.body();
        let (l, loose) = (self.lay_of(place), self.loose.len());
        if l.ssa {
            let mut p = matches!(self.kind(place), ExprKind::Local(_)).then(|| self.place(place));
            let mut v = Vals::EMPTY;
            order::turns(body, e, &mut |_, turn, x| match turn {
                Turn::Place => p = Some(p.unwrap_or_else(|| self.place(x))),
                _ => {
                    v = self.value(x);
                    self.hold_in_hand(x, Place::Val(v.clone()), l);
                }
            });
            self.let_go(loose);
            let p = p.unwrap();
            self.replace(e, p, l);
            return self.write(p, l, &v);
        }
        if self.closes(l) {
            let v = self.eval(value, None);
            let v = self.settle(v, l);
            self.hold_in_hand(value, v, l);
            let at = self.place(place);
            self.let_go(loose);
            if let (Place::Mem(d), Place::Mem(s)) = (at, v) {
                self.close_iterator(l.ty, d);
                self.replace(e, Place::Mem(d), l);
                self.copy(d, s, l, !s.temp);
            }
            return;
        }
        let root = scan::root_local(self.body(), place);
        let direct = !self.is_ours(e, l) && self.env_of_the_replaced(e, l).is_none() && self.is_part_of_a_local(place) && root.is_some_and(|r| !self.may_read(value, r)) && !self.has_calls(value, &mut 64);
        if direct && let Place::Mem(a) = self.place(place) {
            self.replace(e, Place::Mem(a), l);
            return self.eval_into(value, a.kept());
        }
        let mut both = [Self::unit(); 2];
        order::turns(body, e, &mut |k, turn, x| {
            both[k] = match turn {
                Turn::Place => self.place(x),
                _ => {
                    let v = self.eval(x, None);
                    let v = self.settle(v, l);
                    let v = self.kept_from_changes(x, v, l, place);
                    self.hold_in_hand(x, v, l);
                    v
                }
            }
        });
        self.let_go(loose);
        if let [Place::Mem(d), Place::Mem(s)] = both {
            self.replace(e, both[0], l);
            self.copy(d, s, l, !s.temp);
        }
    }
    fn is_part_of_a_local(&self, e: ExprId) -> bool {
        match self.kind(e) {
            ExprKind::Local(_) => true,
            ExprKind::Field(x, _) => self.is_part_of_a_local(x),
            _ => false,
        }
    }
    fn replace(&mut self, e: ExprId, p: Place, l: Lay) {
        if self.b.dead() {
            return;
        }
        self.end_closures_over(e);
        if let Some(of) = self.env_of_the_replaced(e, l) {
            return self.beside(Some(of), |s| s.dispose_of(p, l));
        }
        if !self.is_ours(e, l) {
            if self.is_below_another_alloc() && self.homes_here().as_ref().as_ref().is_some_and(|h| h.whose_replaced(e).is_some()) {
                return self.beside_an_alloc_that_takes_back(|s| s.tell_kept_place(e, l.ty));
            }
            return self.tell_kept_place(e, l.ty);
        }
        let homes = self.homes_here();
        if !homes.as_ref().as_ref().is_some_and(|h| h.is_ours_if_alive(e)) {
            return self.dispose_of(p, l);
        }
        if let ExprKind::Assign { place, .. } = self.kind(e)
            && let Some(x) = scan::root_local(self.body(), place)
        {
            let is_followed = self.dispose_left(x, place, p, l);
            if !is_followed && self.is_apart && self.fr == 0 && homes.as_ref().as_ref().is_some_and(|h| h.fills_what_was_taken_outside(e)) {
                self.tell_what_a_closure_puts(e, x, l.ty);
            }
        }
    }
    fn has_calls(&self, e: ExprId, budget: &mut u32) -> bool {
        if *budget == 0 || matches!(self.kind(e), ExprKind::Return(_) | ExprKind::Catch { .. } | ExprKind::CatchResult { .. } | ExprKind::ElseFail { .. } | ExprKind::ElseOption { .. } | ExprKind::ElseResult { .. } | ExprKind::Propagate { .. } | ExprKind::PropagateOption(_) | ExprKind::PropagateResult { .. } | ExprKind::Fail { .. } | ExprKind::Break { .. } | ExprKind::Continue { .. }) {
            return true;
        }
        *budget -= 1;
        let mut found = false;
        scan::children(self.body(), e, &mut |c| found = found || self.has_calls(c, budget));
        found
    }

    pub fn make_variant(&mut self, l: Lay, v: u32, fields: &[(Place, Lay)], dst: Option<Addr>) -> Place {
        if l.ssa {
            let vals: Vec<Vals> = fields.iter().map(|(p, l)| self.read(*p, l)).collect();
            return Place::Val(self.pack_variant(l, v, &vals));
        }
        let d = dst.unwrap_or_else(|| self.temp(l));
        for (k, (p, fl)) in fields.iter().enumerate() {
            let p = self.settle(*p, fl);
            self.put(d.add(l.variant(v).fields[k].off), p, fl);
        }
        self.set_tag(d, l, v);
        Place::Mem(d)
    }

    fn place_to_build_in(&mut self, e: ExprId, l: Lay, dst: Option<Addr>) -> Addr {
        match dst {
            Some(d) if !self.holds_parts(l) || !scan::leaves_with_value(self.body(), e) => d,
            _ => self.temp(l),
        }
    }
    fn construct(&mut self, e: ExprId, l: Lay, variant: u32, fields: dream_base::List<FieldInit>, base: ExprId, dst: Option<Addr>) -> Place {
        let body = self.body();
        let inits = &body.field_inits[fields];
        let is_enum = l.is_enum();
        let count = if is_enum { l.variant(variant).fields.len() } else { l.fields().len() };
        let lay_at = |i: usize| if is_enum { (l.variant(variant).fields[i].lay, l.variant(variant).fields[i].off) } else { (l.fields()[i].lay, l.fields()[i].off) };
        if l.ssa {
            let mut vals: Vec<Option<Vals>> = vec![None; count];
            let loose = self.loose.len();
            order::turns(body, e, &mut |k, _, x| {
                if let Some(i) = inits.get(k) {
                    let v = self.init_value(i, lay_at(i.field as usize).0);
                    if i.mode != Mode::Mut {
                        self.hold_in_hand(x, Place::Val(v.clone()), lay_at(i.field as usize).0);
                    }
                    vals[i.field as usize] = Some(v);
                    return;
                }
                let (p, bl) = self.operand_to_empty(x, inits);
                for k in 0..count {
                    if vals[k].is_none() {
                        let (q, ql) = self.field(p, bl, k as u32);
                        vals[k] = Some(self.read(q, ql));
                    }
                }
            });
            self.let_go(loose);
            if self.b.dead() {
                return self.dead_place(l);
            }
            let vals: Vec<Vals> = vals.into_iter().enumerate().map(|(k, v)| if lay_at(k).0.zero() { Vals::EMPTY } else { v.unwrap_or_else(|| self.missing_field(e, k)) }).collect();
            if is_enum {
                return Place::Val(self.pack_variant(l, variant, &vals));
            }
            return Place::Val(vals.iter().flat_map(|v| v.iter().copied()).collect());
        }
        let d = self.place_to_build_in(e, l, dst.filter(|_| base.is_none()));
        let place_of = |i: usize| Addr { loose: d.loose || !is_enum && l.fields()[i].is_loose_in(l), ..d.add(lay_at(i).1) };
        let mut done = vec![false; count];
        let base_first = base.is_some() && self.is_plain_place(base) && inits.iter().all(|i| self.changes_nothing(i.value));
        if base_first {
            let (p, bl) = self.operand(base);
            self.put(d, p, bl);
            done.fill(true);
            self.note_rest_taken(base, inits);
        }
        let loose = self.loose.len();
        order::turns(body, e, &mut |k, turn, x| {
            if let Some(i) = inits.get(k) {
                let (fl, at) = (lay_at(i.field as usize).0, place_of(i.field as usize));
                if turn == Turn::Place {
                    let v = self.init_value(i, fl);
                    self.store_all(at, fl, &v);
                } else {
                    self.eval_held(x, at);
                }
                done[i.field as usize] = true;
            } else if !base_first {
                let (p, bl) = self.operand_to_empty(x, inits);
                for (k, done) in done.iter_mut().enumerate().filter(|(_, done)| !**done) {
                    let (q, ql) = self.field(p, bl, k as u32);
                    self.put(place_of(k), q, ql);
                    *done = true;
                }
            }
        });
        self.let_go(loose);
        if let Some(k) = (0..count).position(|k| !done[k] && !lay_at(k).0.zero()) {
            self.missing_field(e, k);
        }
        if is_enum {
            self.set_tag(d, l, variant);
        }
        Place::Mem(d)
    }
    fn operand_to_empty(&mut self, base: ExprId, given: &[FieldInit]) -> (Place, Lay) {
        if self.is_place(base) {
            let r = self.operand(base);
            self.note_rest_taken(base, given);
            return r;
        }
        let loose = self.loose.len();
        let outer = self.takes_apart.replace((self.fr, base));
        let (p, l) = self.operand(base);
        self.takes_apart = outer;
        if self.b.dead() || p.is_refilled() || !self.is_left_to_us(base, l, loose) {
            return (p, l);
        }
        let p = self.settle(p, l);
        for i in given {
            let (p, l) = self.field(p, l, i.field);
            self.dispose_of(p, l);
        }
        (p, l)
    }
    fn is_plain_place(&self, e: ExprId) -> bool {
        match self.kind(e) {
            ExprKind::Local(_) => true,
            ExprKind::Field(x, _) => self.is_plain_place(x),
            _ => false,
        }
    }
    fn changes_nothing(&self, e: ExprId) -> bool {
        use ExprKind::*;
        let mut quiet = matches!(
            self.kind(e),
            Int(_) | Float(_) | Bool(_) | Char(_) | Str(_) | Bytes(_) | Local(_) | Const(..) | ConstParam(_) | FnItem(..) | Unary(..) | Binary(..) | Logic(..) | Cast(_) | Coerce(..) | Field(..) | Index(..) | Len(_) | Tuple(_) | Array(_) | Repeat(..)
        );
        scan::children(self.body(), e, &mut |c| quiet = quiet && self.changes_nothing(c));
        quiet
    }
    fn missing_field(&mut self, e: ExprId, k: usize) -> Vals {
        panic!("field {k} of {} has no initializer", self.cx.p.ty_str(self.body().exprs[e].ty))
    }
    fn init_value(&mut self, i: &FieldInit, fl: Lay) -> Vals {
        if i.mode != Mode::Mut {
            return self.value(i.value);
        }
        let vl = self.lay_of(i.value);
        let p = self.place(i.value);
        if self.b.dead() {
            return Vals::dead(fl.n());
        }
        if fl.n() == 2 {
            let p = self.settle(p, vl);
            let (a, n, _) = self.elements(p, vl);
            return self.pair(a, n);
        }
        match p {
            _ if vl.ty == fl.ty => self.read(p, vl),
            Place::Mem(a) => Vals::of(&[self.pointer(a)]),
            _ => {
                self.unsupported("borrowing this value for a handler field");
                Vals::dead(1)
            }
        }
    }

    fn coerce(&mut self, c: Coercion, a: ExprId, l: Lay, dst: Option<Addr>) -> Place {
        match c {
            Coercion::NeverToAny => {
                self.effect(a);
                self.b.unreachable();
                self.dead_place(l)
            }
            Coercion::ArrayToSlice => {
                let (p, al) = self.operand(a);
                if self.b.dead() {
                    return self.dead_place(l);
                }
                let p = match p {
                    Place::Mem(_) => self.kept_from_changes(a, p, al, ExprId::NONE),
                    _ => self.settle(p, al),
                };
                let (ptr, n, _) = self.elements(p, al);
                Place::Val(self.pair(ptr, n))
            }
            Coercion::VecToSlice => {
                let (p, al) = self.operand(a);
                if self.b.dead() {
                    return self.dead_place(l);
                }
                let (x, y) = self.vec_parts(p, al);
                Place::Val(self.pair(x, y))
            }
            Coercion::StringToStr => {
                let (p, al) = self.operand(a);
                if self.b.dead() {
                    return self.dead_place(l);
                }
                let (p, vl) = self.field(p, al, 0);
                let (x, y) = self.vec_parts(p, vl);
                Place::Val(self.pair(x, y))
            }
            Coercion::ToView => {
                let (p, al) = self.operand_to(a, Some(l.ty));
                self.fit(p, al, l)
            }
            Coercion::StrToString | Coercion::SliceToVec => {
                let v = self.value(a);
                if self.b.dead() {
                    return self.dead_place(l);
                }
                let zero = self.b.size(0);
                Place::Val(Vals::of(&[v[0], v[1], zero]))
            }
            Coercion::Subset => {
                let al = self.lay_of(a);
                let p = self.eval(a, None);
                self.widen(p, al, l, dst)
            }
            Coercion::Behind => {
                let to = self.viewed(l).ty;
                self.lent_behind(a, to, l.ty == to)
            },
            Coercion::Boxed => self.boxed_behind(a, l.ty, dst),
            Coercion::ToMut => {
                let al = self.lay_of(a);
                let p = if self.is_place(a) { self.place(a) } else { self.changeable(a) };
                if self.b.dead() {
                    return self.dead_place(l);
                }
                if matches!(l.ty.kind(), TyKind::MutRef(t) if t.lies_apart()) {
                    return Place::Val(self.read(p, al));
                }
                match self.settle(p, al) {
                    Place::Mem(at) => Place::Val(Vals::of(&[self.pointer(at)])),
                    _ if al.zero() => Place::Val(Vals::of(&[self.dangling(al)])),
                    _ => {
                        if !self.b.dead() {
                            self.start_over_in_memory();
                        }
                        self.dead_place(l)
                    }
                }
            }
            Coercion::ToGhost | Coercion::FromGhost | Coercion::Through => Self::unit(),
            Coercion::Closure | Coercion::Reveal => {
                if l.is_owned_fn()
                    && let ExprKind::Closure(id) = self.kind(a)
                {
                    self.note_what_a_closure_takes(a, id, true);
                    self.copy_for(id);
                    return self.owned_closure(id, l.ty);
                }
                if l.is_owned_fn() {
                    let (p, held) = (self.eval(a, None), self.lay_of(a));
                    if let TyKind::Closure(d, id, _) = held.ty.kind()
                        && d == self.frames[self.fr].def
                        && !self.took_memory(ClosureId(id))
                    {
                        self.tell_what_shows_for_good(a, ClosureId(id), true);
                    }
                    return self.own_held_closure(p, held, l.ty);
                }
                self.eval(a, dst)
            }
        }
    }

    pub fn note_what_a_closure_takes(&mut self, e: ExprId, id: ClosureId, is_boxed: bool) {
        if self.taken_late.last() == Some(&(self.fr, id)) {
            return;
        }
        if !self.tell_what_shows_for_good(e, id, is_boxed) {
            self.tell_given_up(e, None);
        }
        let taken: Vec<&Capture> = self.body().closures[id].captures.iter().filter(|c| c.mode == Mode::Move).collect();
        if !self.frames[self.fr].alive.is_empty() {
            let homes = self.homes_here();
            let stays = |l: LocalId| homes.as_ref().as_ref().is_some_and(|h| h.only_looks_at(id, l));
            for c in taken.iter().filter(|c| !stays(c.local)) {
                if self.parts_it_took(id, c.local).iter().any(|w| w.is_empty()) {
                    self.note_alive(c.local, false);
                }
            }
            self.note_cleared(e);
        }
        self.tell_captured_from_elsewhere(id);
        self.note_used_up(id);
        taken.into_iter().for_each(|c| self.keep_alive(c.local, crate::homes::Presence::Moved));
    }
    fn copy_for(&mut self, id: ClosureId) {
        for &(pat, init) in &self.body().closures[id].copies {
            let l = self.lay_of(init);
            let p = self.eval(init, None);
            let adopts = self.adopts(init, Mode::Move, p);
            if !self.b.dead() {
                let p = match self.keep_for_the_branch(init, &p, l, false) {
                    Some(kept) => kept,
                    None if matches!(self.kind(init), ExprKind::Local(_)) => self.own_copy(p, l),
                    None => p,
                };
                self.bind(pat, p, l, adopts, &[]);
            }
        }
    }
    pub fn own_copy(&mut self, p: Place, l: Lay) -> Place {
        match self.settle(p, l) {
            Place::Mem(a) => {
                let t = self.temp(l).kept();
                self.copy(t, a, l, false);
                Place::Mem(t)
            }
            p @ (Place::Vars(_) | Place::Packed(..)) => {
                let v = self.read(p, l);
                Place::Val(v)
            }
            p => p,
        }
    }

    fn unary(&mut self, e: ExprId, op: UnOp, ov: Overflow, a: ExprId) -> Value {
        let v = self.scalar(a);
        if self.b.dead() {
            return Value::NONE;
        }
        let ty = self.b.ty(v);
        match op {
            UnOp::Not if ty == Type::B1 => self.b.not(v),
            UnOp::Not | UnOp::BitNot => self.b.un(U::Not, v),
            UnOp::Neg if ty.is_float() => self.b.un(U::FNeg, v),
            UnOp::Neg if ty == Type::I16 && crate::half::is_half(self.type_of(a)) => self.half_negated(v),
            UnOp::Neg => {
                if ov == Overflow::Trap {
                    let z = self.b.iconst(ty, 0);
                    return self.trapping(e, CkOp::SSub, z, v);
                }
                self.b.un(U::Neg, v)
            }
        }
    }

    pub fn binary(&mut self, e: ExprId, op: BinOp, ov: Overflow, ty: Ty, x: Value, y: Value) -> Value {
        if self.b.dead() {
            return Value::NONE;
        }
        let t = self.b.ty(x);
        if t.is_float() {
            return self.float_binary(op, x, y);
        }
        if t == Type::I16 && crate::half::is_half(ty) {
            return self.half_binary(op, x, y);
        }
        let signed = matches!(ty.kind(), TyKind::Int(i) if i.signed());
        let trap = ov == Overflow::Trap;
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                let (ck, plain, sat) = match (op, signed) {
                    (BinOp::Add, true) => (CkOp::SAdd, B::Add, B::SAddSat),
                    (BinOp::Add, false) => (CkOp::UAdd, B::Add, B::UAddSat),
                    (BinOp::Sub, true) => (CkOp::SSub, B::Sub, B::SSubSat),
                    (BinOp::Sub, false) => (CkOp::USub, B::Sub, B::USubSat),
                    (_, true) => (CkOp::SMul, B::Mul, B::Mul),
                    (_, false) => (CkOp::UMul, B::Mul, B::Mul),
                };
                match ov {
                    Overflow::Trap if matches!(ty.kind(), TyKind::Int(IntTy::Usize)) && !self.frames[self.fr].states && self.frames[self.fr].beyond.is_none() => {
                        let code = self.guard(e, fact::NO_OVERFLOW, TrapCode::Overflow);
                        self.b.word_arithmetic(ck, x, y, code)
                    }
                    Overflow::Trap => self.trapping(e, ck, x, y),
                    Overflow::Saturate => self.b.bin(sat, x, y),
                    _ => self.b.bin(plain, x, y),
                }
            }
            BinOp::Div | BinOp::Rem => {
                let c = self.b.as_const(y);
                if let Some(code) = self.guard(e, fact::NONZERO, TrapCode::DivZero)
                    && c.is_none_or(|c| c == 0)
                {
                    let z = self.b.iconst(t, 0);
                    let ok = self.b.cmp(Cc::Ne, y, z);
                    self.b.check(ok, code);
                }
                if let Some(code) = self.guard(e, fact::NO_OVERFLOW, TrapCode::Overflow)
                    && signed
                    && c.is_none_or(|c| c == -1)
                {
                    let min = self.b.iconst(t, i64::MIN >> (64 - t.scalar_bits()));
                    let m1 = self.b.iconst(t, -1);
                    let a = self.b.cmp(Cc::Ne, x, min);
                    let b = self.b.cmp(Cc::Ne, y, m1);
                    let ok = self.b.bin(B::Or, a, b);
                    self.b.check(ok, code);
                }
                let o = match (op, signed) {
                    (BinOp::Div, true) => B::SDiv,
                    (BinOp::Div, false) => B::UDiv,
                    (_, true) => B::SRem,
                    (_, false) => B::URem,
                };
                self.b.bin(o, x, y)
            }
            BinOp::Shl | BinOp::Shr => {
                let yt = self.b.ty(y);
                if let Some(code) = self.guard(e, fact::SHIFT_OK, TrapCode::Shift)
                    && trap
                {
                    let n = self.b.iconst(yt, t.scalar_bits() as i64);
                    let ok = if yt.scalar_bits() == 8 && t.scalar_bits() > 127 { self.b.iconst(Type::B1, 1) } else { self.b.cmp(Cc::Ult, y, n) };
                    self.b.check(ok, code);
                }
                let y = self.b.resize(y, t, false);
                self.b.bin(if op == BinOp::Shl { B::Shl } else if signed { B::AShr } else { B::LShr }, x, y)
            }
            BinOp::And => self.b.bin(B::And, x, y),
            BinOp::Or => self.b.bin(B::Or, x, y),
            BinOp::Xor => self.b.bin(B::Xor, x, y),
            _ => {
                let cc = int_cc(op, signed);
                self.b.cmp(cc, x, y)
            }
        }
    }
    fn check_exact_cast(&mut self, v: Value, from: Ty, r: Value, to: Ty) {
        if self.b.dead() {
            return;
        }
        let signed = |t: Ty| matches!(t.kind(), TyKind::Int(i) if i.signed());
        let back = self.b.resize(r, self.b.ty(v), signed(to));
        let same = self.b.cmp(Cc::Eq, back, v);
        self.b.check(same, TrapCode::Unreachable);
        if signed(from) != signed(to) {
            let x = if signed(from) { v } else { r };
            let zero = self.b.iconst(self.b.ty(x), 0);
            let positive = self.b.cmp(Cc::Sge, x, zero);
            self.b.check(positive, TrapCode::Unreachable);
        }
    }
    fn trapping(&mut self, e: ExprId, op: CkOp, x: Value, y: Value) -> Value {
        if self.b.dead() {
            return Value::NONE;
        }
        if self.frames[self.fr].states {
            let (r, over) = self.b.ins2(Inst::Ovf(op, x, y));
            let (goes_on, wraps) = (self.b.join(0), self.b.join(0));
            self.b.branch(over, wraps, goes_on, Hint::Unlikely);
            self.b.seal(wraps);
            self.hook(self.cx.lang.beyond, vec![]);
            self.b.goto(goes_on, &[]);
            self.b.seal(goes_on);
            return r;
        }
        if let Some(beyond) = self.frames[self.fr].beyond {
            let (r, over) = self.b.ins2(Inst::Ovf(op, x, y));
            let goes_on = self.b.join(0);
            self.b.branch(over, beyond, goes_on, Hint::Unlikely);
            self.b.seal(goes_on);
            return r;
        }
        match self.guard(e, fact::NO_OVERFLOW, TrapCode::Overflow) {
            None => self.b.bin(op.wrapping(), x, y),
            Some(code) => self.b.checked(op, x, y, code),
        }
    }
    pub fn float_binary(&mut self, op: BinOp, x: Value, y: Value) -> Value {
        let o = match op {
            BinOp::Add => B::FAdd,
            BinOp::Sub => B::FSub,
            BinOp::Mul => B::FMul,
            BinOp::Div => B::FDiv,
            BinOp::Rem => return self.float_rem(x, y),
            _ => {
                let cc = match op {
                    BinOp::Eq => Fcc::Eq,
                    BinOp::Ne => Fcc::Ne,
                    BinOp::Lt => Fcc::Lt,
                    BinOp::Le => Fcc::Le,
                    BinOp::Gt => Fcc::Gt,
                    _ => Fcc::Ge,
                };
                return self.b.ins(dream_ir::Inst::Fcmp(cc, x, y));
            }
        };
        self.b.bin(o, x, y)
    }

    pub fn numeric_cast(&mut self, v: Value, from: Ty, to: Ty) -> Value {
        if self.b.dead() {
            return Value::NONE;
        }
        if crate::half::is_half(from) {
            if crate::half::is_half(to) {
                return v;
            }
            let wide = self.from_half(from, v);
            return self.numeric_cast(wide, Ty::F32, to);
        }
        if crate::half::is_half(to) {
            let wide = if self.b.ty(v).is_float() { v } else { self.numeric_cast(v, from, Ty::F32) };
            return self.to_half(wide);
        }
        let (ft, tl) = (self.b.ty(v), self.lay(to));
        let tt = tl.comps[0].ty;
        let signed = |t: Ty| matches!(t.kind(), TyKind::Int(i) if i.signed());
        match (ft.is_float(), tt.is_float()) {
            (true, true) => match ft.scalar_bits().cmp(&tt.scalar_bits()) {
                std::cmp::Ordering::Equal => v,
                std::cmp::Ordering::Less => self.b.cast(CastOp::FpExt, tt, v),
                std::cmp::Ordering::Greater => self.b.cast(CastOp::FpTrunc, tt, v),
            },
            (true, false) => self.b.cast(if signed(to) { CastOp::FpToSi } else { CastOp::FpToUi }, tt, v),
            (false, true) => self.b.cast(if signed(from) { CastOp::SiToFp } else { CastOp::UiToFp }, tt, v),
            (false, false) if tt == Type::B1 && ft != Type::B1 => {
                let z = self.b.iconst(ft, 0);
                self.b.cmp(Cc::Ne, v, z)
            }
            (false, false) => self.b.resize(v, tt, signed(from)),
        }
    }
}

pub fn int_cc(op: BinOp, signed: bool) -> Cc {
    match (op, signed) {
        (BinOp::Eq, _) => Cc::Eq,
        (BinOp::Ne, _) => Cc::Ne,
        (BinOp::Lt, true) => Cc::Slt,
        (BinOp::Le, true) => Cc::Sle,
        (BinOp::Gt, true) => Cc::Sgt,
        (BinOp::Ge, true) => Cc::Sge,
        (BinOp::Lt, false) => Cc::Ult,
        (BinOp::Le, false) => Cc::Ule,
        (BinOp::Gt, false) => Cc::Ugt,
        (BinOp::Ge, false) => Cc::Uge,
        _ => panic!("{op:?} is not a comparison"),
    }
}

pub fn latin(s: &str) -> Vec<u8> {
    s.chars().map(|c| c as u8).collect()
}

impl Layout {
    pub fn is_owned_fn(&self) -> bool {
        matches!(self.ty.kind(), TyKind::Fn(f) if f.kind != FnKind::Address)
    }
}
