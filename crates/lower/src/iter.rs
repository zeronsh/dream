use crate::call::Operand;
use crate::cx::{InstKey, Part};
use crate::fx::*;
use crate::layout::*;
use crate::scan;
use crate::ssa::*;
use dream_ir::{BinOp as B, Cc, Hint};
use dream_thir::*;

const DUPLICATE: u32 = 240;

#[derive(Clone, Copy)]
struct Consumer {
    id: LoopId,
    pat: PatId,
    body: ExprId,
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    pub fn for_loop(&mut self, e: ExprId) {
        let ExprKind::For { id, pat, iter, source, mode, body, .. } = self.kind(e) else { panic!("not a loop") };
        let c = Consumer { id, pat, body };
        match source {
            IterSource::Range => self.for_range(c, iter),
            IterSource::Slice | IterSource::Array => {
                let adopts = self.adopts(iter, mode);
                self.for_elements(c, iter, adopts)
            }
            IterSource::Generator | IterSource::Next { .. } => {
                let l = self.lay_of(iter);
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
            }
        }
    }

    fn consume(&mut self, c: Consumer, item: Place, l: Lay, moved: bool, brk: Option<JoinId>, cont: JoinId) {
        self.bind(c.pat, item, l, moved, &[]);
        let unit = self.lay(Ty::UNIT);
        self.scopes.push(Scope::Loop { frame: self.fr, id: c.id, brk, cont: Some(cont), dst: None, lay: unit });
        self.with_scratch(c.body, |s| s.eval(c.body, None));
        self.b.goto(cont, &[]);
        self.scopes.pop();
        self.b.seal(cont);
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
        if self.b.dead() {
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
                Some(_) => self.b.bin(B::Add, i, one),
                None => self.b.checked(if signed { dream_ir::CkOp::SAdd } else { dream_ir::CkOp::UAdd }, i, one),
            };
            self.b.set(iv, next);
        }
        self.b.loop_end();
        self.b.seal(brk);
    }

    fn for_elements(&mut self, c: Consumer, iter: ExprId, moved: bool) {
        let (p, l) = self.sequence(iter);
        if self.b.dead() {
            return;
        }
        let (ptr, n, el) = self.elements(p, l);
        let zero = self.b.i64(0);
        let brk = self.b.join(0);
        let iv = self.b.new_var(dream_ir::Type::I64, zero);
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
            self.consume(c, Place::Mem(a), el, moved, Some(brk), cont);
        }
        if !self.b.dead() {
            let one = self.b.i64(1);
            let next = self.b.bin(B::Add, i, one);
            self.b.set(iv, next);
        }
        self.b.loop_end();
        self.b.seal(brk);
    }

    fn for_generator(&mut self, c: Consumer, p: Place, l: Lay) {
        let Place::Known(k) = p else { return self.for_next(c, p, l, None) };
        let Known::Iter { def, .. } = self.known[k as usize] else { panic!("iterating over a closure") };
        let cost = self.consumer_cost(c.body);
        let copies = self.cx.info(def).yields.saturating_sub(1);
        if copies * cost > DUPLICATE || self.active.len() > 60 || self.active.iter().filter(|d| **d == def).count() > 6 {
            let p = self.settle(p, l);
            return self.for_next(c, p, l, None);
        }
        let env = self.frames[self.fr].env;
        self.run_generator(k, YieldTo::Body { frame: self.fr, env, id: c.id, pat: c.pat, body: c.body, cost });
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
        let Known::Iter { def, args, params, env } = self.known[k as usize].clone() else { unreachable!() };
        let unit = self.lay(Ty::UNIT);
        let brk = self.b.join(0);
        self.splices += 1;
        if let YieldTo::Body { frame, id, .. } = to {
            self.scopes.push(Scope::Loop { frame, id, brk: Some(brk), cont: None, dst: None, lay: unit });
        }
        self.scopes.push(Scope::Body { join: Some(brk), dst: None, lay: unit });
        let ret = self.scopes.len() - 1;
        let (caller, span) = (self.fr, self.b.span);
        let out = self.frames[caller].out;
        self.fr = self.new_frame(def, args, env, ret, out);
        self.frames[self.fr].yields = Some(to);
        self.active.push(def);
        let body = self.body();
        for (l, (b, mode)) in body.params.iter().zip(&params) {
            self.declare(*l, b.place, b.lay, *mode == Mode::Move);
        }
        self.effect(body.value.0);
        self.b.goto(brk, &[]);
        self.active.pop();
        self.fr = caller;
        self.b.span = span;
        self.scopes.pop();
        if let YieldTo::Body { .. } = to {
            self.scopes.pop();
        }
        self.b.seal(brk);
    }

    pub fn yield_value(&mut self, v: ExprId) {
        let to = self.frames[self.fr].yields.expect("yield outside of a generator");
        let l = self.lay_of(v);
        match to {
            YieldTo::Body { frame, env, id, pat, body, .. } => {
                let p = self.eval(v, None);
                if self.b.dead() {
                    return;
                }
                let cont = self.b.join(0);
                let here = (self.fr, self.b.span);
                let old = std::mem::replace(&mut self.frames[frame].env, env);
                self.fr = frame;
                self.consume(Consumer { id, pat, body }, p, l, true, None, cont);
                self.frames[frame].env = old;
                (self.fr, self.b.span) = here;
            }
            YieldTo::Collect { items, stride, count, want, scope } => {
                let p = self.eval(v, None);
                let p = self.settle(p, l);
                if self.b.dead() {
                    return;
                }
                let n = self.b.get(count);
                let limit = self.b.i64(want as i64);
                let (room, full) = (self.b.join(0), self.b.join(0));
                let c = self.b.cmp(Cc::Ult, n, limit);
                self.b.branch(c, room, full, Hint::None);
                self.b.seal(full);
                self.exit(Exit::Break(scope), &[]);
                self.b.seal(room);
                if self.b.dead() {
                    return;
                }
                let base = self.pointer(items);
                let at = self.b.addr(base, n, stride, 0);
                self.put(Addr::ptr(at), p, l);
                let one = self.b.i64(1);
                let next = self.b.bin(B::Add, n, one);
                self.b.set(count, next);
            }
            YieldTo::State => self.suspend(v, l),
        }
    }

    pub fn call_next(&mut self, p: Place, l: Lay, method: Option<(DefId, Tys)>) -> (Place, Lay) {
        let out = self.frames[self.fr].out;
        match (method, l.ty.kind()) {
            (_, TyKind::Opaque(def, args)) => {
                let key = InstKey { def, part: Part::Next, args };
                let ol = self.lay(self.cx.next_result(def, args));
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
        let p = match p {
            Place::Val(v) => self.new_vars(l, &v),
            p => p,
        };
        let brk = self.b.join(0);
        self.b.loop_begin();
        let cont = self.b.join(0);
        let (r, ol) = self.call_next(p, l, method);
        let some = self.b.join(0);
        self.switch_variant(r, ol, &[(1, some)], Some(brk));
        self.b.seal(some);
        if self.b.dead() {
            self.b.seal(cont);
        } else {
            let (item, il) = self.variant_field(r, ol, 1, 0);
            self.consume(c, item, il, true, Some(brk), cont);
        }
        self.b.loop_end();
        self.b.seal(brk);
    }

    pub fn gather(&mut self, p: Place, l: Lay, n: u32, no: JoinId) -> Option<(Vec<Place>, Lay)> {
        if self.b.dead() {
            return None;
        }
        let (p, l) = self.through(p, l);
        let Place::Known(k) = p else { return self.gather_next(p, l, n, no) };
        let Known::Iter { def, args, .. } = self.known[k as usize] else { panic!("matching a closure") };
        let el = self.lay(self.cx.item_type(def, args));
        let el = self.solid(el);
        let stride = el.stride();
        let items = Addr::slot(self.b.slot(stride as u64 * n.max(1) as u64, el.align)).kept();
        let zero = self.b.i64(0);
        let count = self.b.new_var(dream_ir::Type::I64, zero);
        let unit = self.lay(Ty::UNIT);
        let before = self.b.base();
        let over = self.b.join(0);
        self.scopes.push(Scope::Loop { frame: usize::MAX, id: LoopId(0), brk: Some(over), cont: None, dst: None, lay: unit });
        let scope = self.scopes.len() - 1;
        self.run_generator(k, YieldTo::Collect { items, stride, count, want: n, scope });
        self.scopes.pop();
        if !self.b.dead() {
            let ok = self.b.join(0);
            let have = self.b.get(count);
            let want = self.b.i64(n as i64);
            let c = self.b.cmp(Cc::Eq, have, want);
            self.b.branch(c, ok, no, Hint::None);
            self.b.seal(ok);
        }
        let yes = self.b.join_at(0, &before);
        self.b.goto(yes, &[]);
        self.b.seal(over);
        self.b.goto(no, &[]);
        self.b.seal(yes);
        if self.b.dead() {
            return None;
        }
        Some(((0..n).map(|i| Place::Mem(items.add(i * stride))).collect(), el))
    }
    fn gather_next(&mut self, p: Place, l: Lay, n: u32, no: JoinId) -> Option<(Vec<Place>, Lay)> {
        let method = self.next_method(l.ty);
        let p = match p {
            Place::Val(v) => self.new_vars(l, &v),
            p => p,
        };
        let mut out = vec![];
        let mut el = self.lay(Ty::UNIT);
        for i in 0..=n {
            let (r, ol) = self.call_next(p, l, method);
            let go = self.b.join(0);
            let last = i == n;
            self.switch_variant(r, ol, &[(!last as u32, go)], Some(no));
            self.b.seal(go);
            if self.b.dead() {
                return None;
            }
            if !last {
                let (q, ql) = self.variant_field(r, ol, 1, 0);
                el = ql;
                out.push(q);
            }
        }
        Some((out, el))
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
