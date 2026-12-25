use crate::ops::{Frame, Key, Need, Ops, Place, Proj};
use crate::term::{Arena, K, Op, Sort, T};
use crate::visit::Changes;
use dream_base::sym;
use dream_thir::*;

const TABLE: usize = 1100;

const MOST_WAYS: usize = 64;
const MOST_NESTED: usize = 24;

#[derive(Clone, PartialEq)]
pub enum Way {
    First,
    Through(Vec<PatId>),
    Unknown,
}

pub fn ways<'b>(b: &Body, arms: &'b [Arm]) -> Vec<(&'b Arm, Way)> {
    let mut out = Vec::with_capacity(arms.len());
    for a in arms {
        match if a.guard.is_none() || b.decides(a.pat) && Changes::within(b, a.guard).is_empty() { Some(vec![]) } else { b.ways(a.pat, MOST_WAYS) } {
            None => out.push((a, Way::Unknown)),
            Some(all) if all.len() < 2 => out.push((a, Way::First)),
            Some(all) => out.extend(all.into_iter().map(|w| (a, Way::Through(w)))),
        }
    }
    out
}

impl<'p> Ops<'p> {
    pub fn eval(&mut self, fr: &mut Frame<'p>, e: ExprId) -> T {
        let hides = match fr.body.exprs[e].kind {
            ExprKind::Logic(..) | ExprKind::Quant { .. } | ExprKind::If { .. } | ExprKind::Block { .. } | ExprKind::Coerce(..) => false,
            ExprKind::Call { callee: Callee::Fn { def, .. }, .. } => !self.sh.p.states_of_memory(def),
            _ => true,
        };
        let hidden = self.memory.hidden;
        self.memory.hidden |= hides;
        let v = self.eval_here(fr, e);
        self.memory.hidden = hidden;
        v
    }
    fn on_a_way(&mut self, fr: &mut Frame<'p>, given: T, e: ExprId) -> T {
        self.path.push(given);
        let before = self.memory.provided;
        if self.memory.on {
            self.memory.provided = self.ar.and(&[before, given]);
        }
        let v = self.eval(fr, e);
        self.memory.provided = before;
        self.path.pop();
        v
    }
    fn eval_here(&mut self, fr: &mut Frame<'p>, e: ExprId) -> T {
        let b = fr.body;
        let x = b.exprs[e];
        let ty = fr.subst(x.ty);
        match x.kind {
            ExprKind::Int(i) => self.ar.int(i),
            ExprKind::Bool(v) => Arena::boolean(v),
            ExprKind::Char(c) => self.ar.int(c as i128),
            ExprKind::Bytes(s) if !s.as_str().is_ascii() => {
                let bytes: Vec<T> = s.as_str().chars().map(|c| self.ar.int(c as i128)).collect();
                self.sequence(&bytes, ty)
            }
            ExprKind::Str(s) | ExprKind::Bytes(s) => self.ar.str_lit(s),
            ExprKind::Wide(s) => {
                let units: Vec<T> = s.as_str().encode_utf16().map(|u| self.ar.int(u as i128)).collect();
                self.sequence(&units, ty)
            }
            ExprKind::Float(bits) => {
                let n = Ty::const_int(bits as i128);
                self.app(Key::Prim("float", n), &[], K::VAL)
            }
            ExprKind::Local(l) => self.local(fr, l),
            ExprKind::Const(d, a) => {
                let a: Vec<Ty> = a.iter().map(|t| fr.subst(*t)).collect();
                self.constant(d, intern_tys(&a), ty)
            }
            ExprKind::ConstParam(t) => self.const_param(fr.subst(t), ty),
            ExprKind::FnItem(d, a) => {
                let a: Vec<Ty> = a.iter().map(|t| fr.subst(*t)).collect();
                self.app(Key::Fn(d, intern_tys(&a)), &[], K::VAL)
            }
            ExprKind::Unary(op, ov, a) => {
                let v = self.eval(fr, a);
                self.unary(op, ov, v, ty, fr.math)
            }
            ExprKind::Binary(op, ov, p, q) => {
                let (u, v) = (self.eval(fr, p), self.eval(fr, q));
                let operand = fr.ty(p);
                self.site = e;
                self.binary(op, ov, u, v, operand, ty, fr.math)
            }
            ExprKind::Logic(op, p, q) => {
                let u = if op == LogicOp::Implies { self.the_other_way(|s| s.eval(fr, p)) } else { self.eval(fr, p) };
                let given = if op == LogicOp::Or { self.ar.not(u) } else { u };
                let v = self.on_a_way(fr, given, q);
                match op {
                    LogicOp::And => self.ar.and(&[u, v]),
                    LogicOp::Or => self.ar.or(&[u, v]),
                    LogicOp::Implies => self.ar.implies(u, v),
                }
            }
            ExprKind::Cast(a) => {
                let v = self.eval(fr, a);
                let from = fr.ty(a);
                self.cast(v, from, ty)
            }
            ExprKind::Coerce(c, a) => {
                let v = self.eval(fr, a);
                let from = fr.ty(a);
                self.coerce(c, v, from, ty)
            }
            ExprKind::Is(a, _, p) => {
                let v = self.eval(fr, a);
                self.pattern(fr, p, v, None)
            }
            ExprKind::Field(a, i) => {
                let v = self.eval(fr, a);
                let p = self.field_proj(fr.ty(a), 0, i);
                self.get(v, p)
            }
            ExprKind::Len(a) => {
                let v = self.eval(fr, a);
                self.length(v, fr.ty(a), !fr.math)
            }
            ExprKind::Index(a, i) => {
                let (v, i) = (self.eval(fr, a), self.eval(fr, i));
                let n = self.length(v, fr.ty(a), !fr.math);
                let z = self.ar.int(0);
                let ok = [self.ar.le(z, i), self.ar.lt(i, n)];
                let ok = self.ar.and(&ok);
                self.site = e;
                self.need(Need::InBounds, ok);
                self.ar.sel(v, i)
            }
            ExprKind::Slice { base, lo, hi, inclusive } => {
                let v = self.eval(fr, base);
                self.array_len(v, fr.ty(base));
                let n = self.length(v, fr.ty(base), !fr.math);
                let lo = if lo.is_some() { self.eval(fr, lo) } else { self.ar.int(0) };
                let hi = match hi.is_some() {
                    true => {
                        let h = self.eval(fr, hi);
                        if inclusive { self.ar.add_k(h, 1) } else { h }
                    }
                    false => n,
                };
                self.site = e;
                self.range_need(lo, hi, n);
                self.slice(v, lo, hi, n)
            }
            ExprKind::Adt { variant, fields, base } => {
                let vals: Vec<(u32, T)> = b.field_inits[fields].iter().map(|f| (f.field, self.element_of(fr, f.value))).collect();
                let base = if base.is_some() { Some(self.eval(fr, base)) } else { None };
                self.build(ty, variant, &vals, base)
            }
            ExprKind::Tuple(l) => {
                let v: Vec<T> = b.expr_lists[l].iter().map(|x| self.element_of(fr, *x)).collect();
                self.ar.mk(0, 1, &v)
            }
            ExprKind::Array(l) | ExprKind::VecLit(l) => {
                let v: Vec<T> = b.expr_lists[l].iter().map(|x| self.element_of(fr, *x)).collect();
                self.sequence(&v, ty)
            }
            ExprKind::Repeat(a, n) => {
                let v = self.element_of(fr, a);
                let n = self.const_ty(fr.subst(n));
                self.repeat(v, n, ty)
            }
            ExprKind::VecRepeat(a, n) => {
                let (v, n) = (self.element_of(fr, a), self.eval(fr, n));
                self.repeat(v, n, ty)
            }
            ExprKind::Range { lo, hi, .. } => {
                let v: Vec<T> = [lo, hi].into_iter().filter(|e| e.is_some()).map(|e| self.element_of(fr, e)).collect();
                self.ar.mk(0, 1, &v)
            }
            ExprKind::Call { callee: Callee::Fn { def, args: targs }, args, .. } if self.memory.on && self.is_guard(def) => self.guards(fr, &b.args[args], fr.subst(targs[0])),
            ExprKind::Call { callee, args, .. } => {
                let v: Vec<T> = b.args[args].iter().map(|a| self.eval(fr, a.value)).collect();
                if ty == Ty::NEVER {
                    self.site = e;
                    self.need(Need::Ends, Arena::FALSE);
                    return self.fresh(ty, sym::EMPTY);
                }
                let sub = |fr: &Frame<'p>, a: Tys| if fr.targs.is_empty() { a } else { subst_tys(a, fr.targs) };
                self.in_math = fr.math && !self.sh.p.laws.contains_key(&fr.def) && self.sh.p.fns.get(&fr.def).is_some_and(|s| s.flavor == FnFlavor::Ghost);
                self.site = e;
                if let Callee::Fn { def, args } | Callee::Trait { method: def, args, .. } = callee {
                    let math = self.in_math;
                    self.requirements(def, sub(fr, args), &v);
                    (self.in_math, self.site) = (math, e);
                }
                match callee {
                    Callee::Fn { def, args } => self.call(def, sub(fr, args), &v, ty),
                    Callee::Trait { method, args, .. } => {
                        if self.watch.is_some() {
                            self.sh.may_run(method, args).iter().for_each(|d| self.watched(*d, &v));
                        }
                        self.trait_call(method, sub(fr, args), &v, ty)
                    }
                    _ => self.fresh(ty, sym::EMPTY),
                }
            }
            ExprKind::Intrinsic { op: Intrinsic::AddrOf | Intrinsic::AddrOfMut, args, .. } if let Some(p) = self.place_stated(fr, b.expr_lists[args][0]) => p,
            ExprKind::Intrinsic { op, targs, args } => {
                let v: Vec<T> = b.expr_lists[args].iter().map(|a| self.eval(fr, *a)).collect();
                let targs = if fr.targs.is_empty() { targs } else { subst_tys(targs, fr.targs) };
                if matches!(op, Intrinsic::PtrPeek | Intrinsic::PtrLoad)
                    && let Some(r) = self.seen_by_a_rule(v[0], targs[0])
                {
                    return r;
                }
                match self.on_pointers(op, targs, &v).or_else(|| self.intrinsic(op, targs, &v, ty)) {
                    Some(r) => r,
                    None if op == Intrinsic::RefPlace || crate::shared::reads_contents(op) => self.fresh(ty, sym::EMPTY),
                    None => {
                        let k = self.kind(ty);
                        self.app(Key::Prim(op.stated(), Ty::tuple(targs)), &v, k)
                    }
                }
            }
            ExprKind::Block { stmts, tail } => {
                for s in &b.stmts[stmts] {
                    match s.kind {
                        StmtKind::Let { pat, init, .. } if init.is_some() => {
                            let v = self.eval(fr, init);
                            self.pattern(fr, pat, v, None);
                        }
                        StmtKind::Assert { cond, by } => {
                            if self.watch.is_some() && by.is_some() {
                                self.watch_step(fr, cond, by);
                            }
                            if !fr.math {
                                fr.math = true;
                                let c = self.unasked(|o| o.eval(fr, cond));
                                fr.math = false;
                                self.site = e;
                                self.need(Need::Ends, c);
                            }
                        }
                        StmtKind::Expr(e) if self.watch.is_some() || !fr.math => {
                            self.eval(fr, e);
                        }
                        _ => {}
                    }
                }
                if tail.is_some() { self.eval(fr, tail) } else { self.unit() }
            }
            ExprKind::If { cond, then, els } => {
                let hidden = std::mem::replace(&mut self.memory.hidden, true);
                let c = self.eval(fr, cond);
                self.memory.hidden = hidden;
                let a = self.on_a_way(fr, c, then);
                if els.is_none() {
                    return self.unit();
                }
                let n = self.ar.not(c);
                let z = self.on_a_way(fr, n, els);
                self.choose(c, a, z)
            }
            ExprKind::Match { scrut, arms, .. } => {
                let v = self.eval(fr, scrut);
                let arms = &b.arms[arms];
                let depth = self.path.len();
                let mut out = vec![];
                for (i, (a, way)) in ways(b, arms).into_iter().enumerate() {
                    let mut c = self.way(fr, a.pat, v, None, way);
                    if a.guard.is_none() && std::ptr::eq(a, arms.last().unwrap()) {
                        c = Arena::TRUE;
                    }
                    self.path.push(c);
                    if a.guard.is_some() {
                        let g = self.eval(fr, a.guard);
                        c = self.ar.and(&[c, g]);
                        self.path.push(g);
                    }
                    let r = self.eval(fr, a.body);
                    self.path.truncate(depth + i);
                    let n = self.ar.not(c);
                    self.path.push(n);
                    out.push((c, r));
                }
                self.path.truncate(depth);
                let Some((_, mut r)) = out.pop() else { return self.fresh(ty, sym::EMPTY) };
                for (c, v) in out.into_iter().rev() {
                    r = self.choose(c, v, r);
                }
                r
            }
            ExprKind::Quant { forall, var, lo, body, .. } if lo.is_none() => {
                let t = fr.local_ty(var);
                let n = t.as_adt().map_or(0, |(d, _)| self.sh.p.adts[&d].variants.len());
                let mut all = vec![];
                for variant in 0..n as u32 {
                    fr.env[var.0 as usize] = self.build(t, variant, &[], None);
                    all.push(self.eval(fr, body));
                }
                if forall { self.ar.and(&all) } else { self.ar.or(&all) }
            }
            ExprKind::Quant { .. } if self.bound.len() >= MOST_NESTED => {
                self.may_call_anything();
                self.fresh(ty, sym::EMPTY)
            }
            ExprKind::Quant { forall, var, lo, hi, body } => {
                let (lo, hi) = (self.eval(fr, lo), self.eval(fr, hi));
                let i = self.ar.sym(K::MATH, b.locals[var].name);
                fr.env[var.0 as usize] = i;
                self.bound.push(i);
                let within = [self.ar.le(lo, i), self.ar.lt(i, hi)];
                let within = self.ar.and(&within);
                self.path.push(within);
                let p = self.eval(fr, body);
                self.path.pop();
                self.bound.pop();
                let p = if forall { p } else { self.ar.not(p) };
                let q = self.ar.implies(within, p);
                let q = self.quantify(&[i], q);
                if let Some(ns) = &mut self.needs {
                    let mut open = std::mem::take(ns);
                    for n in &mut open {
                        if self.mentions(n.1, &[i]) {
                            n.1 = self.quantify(&[i], n.1);
                        }
                    }
                    self.needs = Some(open);
                }
                if let Some(mut open) = self.gaps.take() {
                    for g in &mut open {
                        if self.mentions(g.cond, &[i]) {
                            g.cond = self.quantify(&[i], g.cond);
                        }
                    }
                    self.gaps = Some(open);
                }
                if forall { q } else { self.ar.not(q) }
            }
            ExprKind::Old(a) => {
                let was = std::mem::replace(&mut fr.in_old, true);
                let blind = std::mem::replace(&mut self.memory.blind, true);
                let v = self.eval(fr, a);
                fr.in_old = was;
                self.memory.blind = blind;
                v
            }
            ExprKind::Comptime(a) if crate::shared::simple(b, a) => self.eval(fr, a),
            _ => self.fresh(ty, sym::EMPTY),
        }
    }
    fn watch_step(&mut self, fr: &mut Frame<'p>, cond: ExprId, by: ExprId) {
        let ExprKind::Call { callee: callee @ (Callee::Fn { def, args: targs } | Callee::Trait { method: def, args: targs, .. }), args, .. } = fr.body.exprs[by].kind else { return };
        let needs = self.needs.take();
        let outer = std::mem::replace(&mut self.watch.as_mut().unwrap().in_a_step, true);
        let calls = self.watch.as_ref().unwrap().calls.len();
        let mut given = vec![];
        if self.speaks_of(fr.body, cond, by) {
            self.one_case(fr, cond, &mut given);
        }
        let depth = self.path.len();
        self.path.append(&mut given);
        self.watch.as_mut().unwrap().calls.truncate(calls);
        let vals: Vec<T> = fr.body.args[args].iter().map(|a| self.eval(fr, a.value)).collect();
        if let Callee::Trait { .. } = callee {
            self.sh.may_run(def, targs).iter().for_each(|d| self.watched(*d, &vals));
        } else {
            self.call(def, targs, &vals, Ty::UNIT);
        }
        self.path.truncate(depth);
        self.watch.as_mut().unwrap().in_a_step = outer;
        self.needs = needs;
    }
    pub fn speaks_of(&self, b: &Body, cond: ExprId, by: ExprId) -> bool {
        let bound = b.stated_of(cond);
        let mut found = matches!(b.exprs[cond].kind, ExprKind::Logic(LogicOp::Implies, ..));
        crate::law::visit(b, by, &mut |x| found |= matches!(b.exprs[x].kind, ExprKind::Local(l) if bound.contains(&l)));
        found
    }
    pub fn one_case(&mut self, fr: &mut Frame<'p>, cond: ExprId, given: &mut Vec<T>) -> ExprId {
        let b = fr.body;
        match b.exprs[cond].kind {
            ExprKind::Quant { forall: true, var, lo, hi, body } => {
                if lo.is_none() {
                    let v = self.fresh(fr.local_ty(var), b.locals[var].name);
                    fr.env[var.0 as usize] = v;
                } else {
                    let (lo, hi) = (self.eval(fr, lo), self.eval(fr, hi));
                    let i = self.ar.sym(K::MATH, b.locals[var].name);
                    fr.env[var.0 as usize] = i;
                    given.push(self.ar.le(lo, i));
                    given.push(self.ar.lt(i, hi));
                }
                self.one_case(fr, body, given)
            }
            ExprKind::Match { scrut, arms, .. } if b.arms[arms].len() == 1 => {
                let v = self.eval(fr, scrut);
                let a = &b.arms[arms][0];
                self.pattern(fr, a.pat, v, None);
                self.one_case(fr, a.body, given)
            }
            ExprKind::Block { stmts, tail } if stmts.is_empty() && tail.is_some() => self.one_case(fr, tail, given),
            ExprKind::Logic(LogicOp::Implies, p, q) => {
                let p = self.eval(fr, p);
                given.push(p);
                self.one_case(fr, q, given)
            }
            _ => cond,
        }
    }
    fn element_of(&mut self, fr: &mut Frame<'p>, e: ExprId) -> T {
        let v = self.eval(fr, e);
        self.stored(v, fr.ty(e), fr.math)
    }
    pub fn quantify(&mut self, vars: &[T], body: T) -> T {
        if self.ar.op(body) == Op::Forall && vars.len() == 1 {
            let (_, n) = self.ar.forall_shape(body);
            let ks = self.ar.bvar_kinds(body);
            if n < 3 {
                let inner: Vec<T> = ks.iter().map(|k| self.ar.sym(*k, sym::EMPTY)).collect();
                let open = self.ar.instantiate(body, &inner);
                let mut all = vars.to_vec();
                all.extend(inner);
                return self.ar.forall(&all, open);
            }
        }
        self.joined(vars, body).unwrap_or_else(|| self.ar.forall(vars, body))
    }
    fn joined(&mut self, vars: &[T], body: T) -> Option<T> {
        if self.ar.op(body) != Op::Or || vars.len() != 1 {
            return None;
        }
        let (inner, rest): (Vec<T>, Vec<T>) = self.ar.args(body).iter().partition(|x| self.ar.op(**x) == Op::Forall);
        let [inner] = inner[..] else { return None };
        if self.ar.forall_shape(inner).1 >= 3 {
            return None;
        }
        let ks = self.ar.bvar_kinds(inner);
        let fresh: Vec<T> = ks.iter().map(|k| self.ar.sym(*k, sym::EMPTY)).collect();
        let open = self.ar.instantiate(inner, &fresh);
        let whole = self.ar.or(&[rest, vec![open]].concat());
        let all = [vars, &fresh].concat();
        let merged = self.ar.forall(&all, whole);
        if self.ar.op(merged) != Op::Forall {
            return None;
        }
        let sets = crate::smt::triggers(&self.ar, merged);
        (!sets.is_empty() && sets.iter().all(|s| s.len() == 1)).then_some(merged)
    }
    pub fn constant(&mut self, d: DefId, targs: Tys, ty: Ty) -> T {
        let p = self.sh.p;
        let given = if p.traits.contains_key(&p.defs[d].parent) { dream_sema::resolve::resolve_method(p, d, targs) } else { Some((d, targs)) };
        let (d, targs) = given.unwrap_or((d, targs));
        if given.is_some()
            && let Some(b) = p.body(d)
            && b.value.0.is_some()
            && b.exprs.len() < if matches!(self.bare(ty).kind(), TyKind::Array(..) | TyKind::Slice(_)) { TABLE } else { 24 }
            && self.depth < 8
            && b.exprs.iter().all(|e| matches!(e.kind, ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Char(_) | ExprKind::Str(_) | ExprKind::Bytes(_) | ExprKind::Binary(..) | ExprKind::Unary(..) | ExprKind::Cast(_) | ExprKind::Const(..) | ExprKind::Block { .. } | ExprKind::If { .. } | ExprKind::Comptime(_) | ExprKind::Coerce(..) | ExprKind::Array(_) | ExprKind::VecLit(_) | ExprKind::Repeat(..) | ExprKind::Adt { base: ExprId::NONE, .. }))
        {
            let mut fr = Frame::new(d, b, targs);
            self.depth += 1;
            let v = self.unasked(|o| o.eval(&mut fr, b.value.0));
            self.depth -= 1;
            if self.ar.as_int(v).is_some() || matches!(self.ar.op(v), Op::True | Op::False | Op::Str | Op::Mk) || self.ar.is_table(v) {
                return v;
            }
        }
        let k = self.kind(ty);
        let r = self.app(Key::Fn(d, targs), &[], k);
        self.array_len(r, ty);
        r
    }
    pub fn choose(&mut self, c: T, a: T, b: T) -> T {
        if self.ar.sort(a) == self.ar.sort(b) { self.ar.ite(c, a, b) } else { a }
    }
    pub fn length(&mut self, v: T, t: Ty, valid: bool) -> T {
        if let TyKind::Array(_, n) = self.bare(t).kind() {
            self.array_len(v, t);
            return self.const_ty(n);
        }
        let s = self.seq_of(v, t);
        if valid { self.ar.seq_len_valid(s) } else { self.ar.seq_len(s) }
    }
    pub fn range_need(&mut self, lo: T, hi: T, n: T) {
        let z = self.ar.int(0);
        let ok = [self.ar.le(z, lo), self.ar.le(lo, hi), self.ar.le(hi, n)];
        let ok = self.ar.and(&ok);
        self.need(Need::InBounds, ok);
    }
    pub fn between_chars(&mut self, text: T, at: T, n: T) -> T {
        let z = self.ar.int(0);
        let (ascii, first) = (self.ar.int(0x80), self.ar.int(0xc0));
        let before = self.ar.add_k(at, -1);
        let (here, before) = (self.ar.sel(text, at), self.ar.sel(text, before));
        let ways = [self.ar.le(at, z), self.ar.le(n, at), self.ar.lt(here, ascii), self.ar.le(first, here), self.ar.lt(before, ascii)];
        self.ar.or(&ways)
    }
    pub fn slice(&mut self, v: T, lo: T, hi: T, n: T) -> T {
        if self.ar.as_int(lo) == Some(0) && hi == n { v } else { self.ar.sub_seq(v, lo, hi) }
    }
    pub fn coerce(&mut self, c: Coercion, v: T, from: Ty, to: Ty) -> T {
        match c {
            Coercion::ArrayToSlice => {
                self.array_len(v, from);
                v
            }
            Coercion::VecToSlice | Coercion::StringToStr => self.seq_of(v, from),
            Coercion::ToGhost | Coercion::FromGhost | Coercion::ToView => v,
            Coercion::Behind | Coercion::Boxed => self.behind(v, from, to),
            Coercion::Subset | Coercion::Reveal | Coercion::Closure if self.ar.sort(v) == Sort::Val => v,
            _ => self.fresh(to, sym::EMPTY),
        }
    }
    pub fn build(&mut self, ty: Ty, variant: u32, vals: &[(u32, T)], base: Option<T>) -> T {
        let n = self.field_count(ty, variant);
        let vec = self.is_vec(ty);
        let mut out = Vec::with_capacity(n as usize);
        for i in 0..n {
            let v = match (vals.iter().find(|x| x.0 == i), base) {
                (Some(x), _) => x.1,
                (None, Some(b)) => {
                    let p = self.field_proj(ty, variant, i);
                    self.get(b, p)
                }
                (None, None) => {
                    let t = self.field_ty(ty, variant, i);
                    self.fresh(t, sym::EMPTY)
                }
            };
            out.push(v);
        }
        if vec {
            let k = self.vec_kind(ty);
            let s = if self.ar.as_int(out[1]) == Some(0) { self.ar.lit(&[], k) } else { self.ar.sym(k, sym::EMPTY) };
            let l = self.ar.seq_len(s);
            let f = self.ar.eq(l, out[1]);
            self.fact(f);
            let rep = self.ar.mk(0, 1, &out);
            return self.ar.mk(0, 1, &[s, rep]);
        }
        let nv = self.variants(ty);
        self.ar.mk(variant, nv, &out)
    }
    fn vec_from(&mut self, s: T, ty: Ty) -> T {
        if !self.is_vec(ty) {
            return s;
        }
        let r = self.ar.sym(K::VAL, sym::EMPTY);
        self.ar.mk(0, 1, &[s, r])
    }
    pub fn sequence(&mut self, v: &[T], ty: Ty) -> T {
        let k = if self.is_vec(ty) { self.vec_kind(ty) } else { self.kind(ty) };
        let s = self.ar.lit(v, k);
        self.vec_from(s, ty)
    }
    pub fn repeat(&mut self, v: T, n: T, ty: Ty) -> T {
        let k = if self.is_vec(ty) { self.vec_kind(ty) } else { self.kind(ty) };
        let shared = match self.bare(ty).kind() {
            TyKind::Adt(_, args) => dream_sema::resolve::is_copy_in(self.sh.p, &self.bounds, args[0]),
            _ => true,
        };
        let s = if shared {
            self.ar.rep(v, n, k)
        } else {
            let clones = self.ar.sym(k, sym::EMPTY);
            let len = self.ar.seq_len(clones);
            let counted = self.ar.eq(len, n);
            self.fact(counted);
            clones
        };
        let top = self.ar.int(dream_base::word::longest());
        let f = self.ar.le(n, top);
        self.fact(f);
        self.vec_from(s, ty)
    }

    pub fn way(&mut self, fr: &mut Frame<'p>, p: PatId, v: T, place: Option<&Place>, way: Way) -> T {
        fr.chosen = match &way {
            Way::Through(all) => all.clone(),
            _ => vec![],
        };
        let c = self.pattern(fr, p, v, place);
        fr.chosen.clear();
        if matches!(way, Way::Unknown) {
            let b = fr.body;
            dream_thir::pat_nodes(b, p, &mut |q| {
                if let PatKind::Bind { local, .. } = b.pats[q].kind
                    && !(place.is_some() && b.locals[local].kind == LocalKind::MutBorrow)
                {
                    let x = self.fresh(fr.local_ty(local), b.locals[local].name);
                    fr.set(local, x);
                }
            });
        }
        c
    }
    pub fn pattern(&mut self, fr: &mut Frame<'p>, p: PatId, v: T, place: Option<&Place>) -> T {
        if p.is_none() {
            return Arena::TRUE;
        }
        let b = fr.body;
        let q = b.pats[p];
        let ty = fr.subst(q.ty);
        match q.kind {
            PatKind::Error | PatKind::Wild => Arena::TRUE,
            PatKind::Bind { local, sub } => {
                match place {
                    Some(pl) if b.locals[local].kind == LocalKind::MutBorrow => {
                        fr.alias.insert(local, pl.clone());
                    }
                    _ => fr.set(local, v),
                }
                self.pattern(fr, sub, v, place)
            }
            PatKind::Lit(e) => {
                let (l, t) = (self.eval(fr, e), fr.ty(e));
                let v = self.seq_of(v, ty);
                self.equal(v, l, t)
            }
            PatKind::Range { lo, hi, inclusive } => {
                let mut c = vec![];
                if lo.is_some() {
                    let (l, t) = (self.eval(fr, lo), fr.ty(lo));
                    c.push(self.binary(BinOp::Le, Overflow::Trap, l, v, t, Ty::BOOL, true));
                }
                if hi.is_some() {
                    let (h, t) = (self.eval(fr, hi), fr.ty(hi));
                    c.push(self.binary(if inclusive { BinOp::Le } else { BinOp::Lt }, Overflow::Trap, v, h, t, Ty::BOOL, true));
                }
                self.ar.and(&c)
            }
            PatKind::Variant { variant, fields } => {
                let n = self.variants(ty);
                let (t, k) = (self.ar.tag(v, n), self.ar.int(variant as i128));
                let mut c = vec![self.ar.eq(t, k)];
                self.fields(fr, ty, variant, &b.field_pats[fields], v, place, &mut c);
                self.ar.and(&c)
            }
            PatKind::Struct { fields } => {
                let mut c = vec![];
                self.fields(fr, ty, 0, &b.field_pats[fields], v, place, &mut c);
                self.ar.and(&c)
            }
            PatKind::Tuple(l) => {
                let fields: Vec<(u32, PatId)> = b.pat_lists[l].iter().enumerate().map(|(i, p)| (i as u32, *p)).collect();
                let mut c = vec![];
                self.fields(fr, ty, 0, &fields, v, place, &mut c);
                self.ar.and(&c)
            }
            PatKind::ErrorCase { ty: case, pat } => {
                let case = fr.subst(case);
                let set = self.bare(ty);
                let (TyKind::ErrorSet(all), TyKind::ErrorSet(some)) = (Ty::error_set(&[set]).kind(), Ty::error_set(&[case]).kind()) else { unreachable!() };
                let c = if all.iter().all(|t| some.contains(t)) {
                    if all.is_empty() { Arena::FALSE } else { Arena::TRUE }
                } else {
                    let each: Vec<T> = some.iter().filter(|t| all.contains(t)).map(|t| self.app(Key::Prim("is error", *t), &[v], K::BOOL)).collect();
                    self.ar.or(&each)
                };
                let k = self.kind(case);
                let x = if case == set { v } else { self.app(Key::Prim("error", case), &[v], k) };
                let d = self.pattern(fr, pat, x, None);
                self.ar.and(&[c, d])
            }
            PatKind::Seq { before, rest, has_rest, after } => {
                let s = self.seq_of(v, ty);
                let n = self.length(v, ty, !fr.math);
                let (nb, na) = (b.pat_lists[before].len() as i128, b.pat_lists[after].len() as i128);
                let want = self.ar.int(nb + na);
                let mut c = vec![if has_rest { self.ar.le(want, n) } else { self.ar.eq(want, n) }];
                let seq_place = place.map(|p| if self.is_vec(ty) { p.then(Proj::VecSeq(self.vec_kind(ty))) } else { p.clone() });
                let items = b.pat_lists[before].iter().enumerate().map(|(i, p)| (i as i128, false, *p)).chain(b.pat_lists[after].iter().enumerate().map(|(i, p)| (i as i128 - na, true, *p)));
                for (i, from_end, p) in items.collect::<Vec<_>>() {
                    let at = if from_end { self.ar.add_k(n, i) } else { self.ar.int(i) };
                    let x = self.element(s, at);
                    let pl = seq_place.as_ref().map(|p| p.then(Proj::Index(at)));
                    c.push(self.pattern(fr, p, x, pl.as_ref()));
                }
                let (lo, hi) = (self.ar.int(nb), self.ar.add_k(n, -na));
                let r = self.slice(s, lo, hi, n);
                let pl = seq_place.map(|p| p.then(Proj::Sub(lo, hi)));
                c.push(self.pattern(fr, rest, r, pl.as_ref()));
                self.ar.and(&c)
            }
            PatKind::IterSeq { items, .. } => {
                for p in &b.pat_lists[items] {
                    let x = self.fresh(fr.subst(b.pats[*p].ty), sym::EMPTY);
                    self.pattern(fr, *p, x, None);
                }
                self.fresh(Ty::BOOL, sym::EMPTY)
            }
            PatKind::Or(l) if fr.chosen.iter().any(|c| b.pat_lists[l].contains(c)) => {
                let c = *fr.chosen.iter().find(|c| b.pat_lists[l].contains(c)).unwrap();
                self.pattern(fr, c, v, place)
            }
            PatKind::Or(l) => {
                let mut arms: Vec<(T, Vec<(LocalId, T)>)> = vec![];
                let mut lent: Vec<(LocalId, Place)> = vec![];
                for p in &b.pat_lists[l] {
                    let c = self.pattern(fr, *p, v, place);
                    let mut bound = vec![];
                    dream_thir::pat_nodes(b, *p, &mut |q| {
                        let PatKind::Bind { local, .. } = b.pats[q].kind else { return };
                        match place {
                            Some(within) if b.locals[local].kind == LocalKind::MutBorrow => {
                                let at = fr.alias[&local].clone();
                                match lent.iter().find(|x| x.0 == local) {
                                    None => lent.push((local, at)),
                                    Some(x) if x.1 == at => {}
                                    Some(_) => {
                                        let k = self.kind(fr.local_ty(local));
                                        fr.alias.insert(local, within.then(Proj::Somewhere(k)));
                                    }
                                }
                            }
                            _ => bound.push((local, fr.env[local.0 as usize])),
                        }
                    });
                    arms.push((c, bound));
                }
                let conds: Vec<T> = arms.iter().map(|a| a.0).collect();
                let Some((_, mut last)) = arms.pop() else { return Arena::FALSE };
                for (c, bound) in arms.into_iter().rev() {
                    for (l, v) in last.iter_mut() {
                        if let Some(x) = bound.iter().find(|x| x.0 == *l) {
                            *v = self.ar.ite(c, x.1, *v);
                        }
                    }
                }
                for (l, v) in last {
                    fr.set(l, v);
                }
                self.ar.or(&conds)
            }
        }
    }
    #[allow(clippy::too_many_arguments)]
    fn fields(&mut self, fr: &mut Frame<'p>, ty: Ty, variant: u32, l: &[(u32, PatId)], v: T, place: Option<&Place>, c: &mut Vec<T>) {
        for &(i, p) in l {
            let proj = self.field_proj(ty, variant, i);
            let x = self.get(v, proj);
            let pl = place.map(|p| p.then(proj));
            c.push(self.pattern(fr, p, x, pl.as_ref()));
        }
    }
}
