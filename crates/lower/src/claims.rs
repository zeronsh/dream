use crate::call::Operand;
use crate::fx::*;
use crate::layout::*;
use dream_ir::{BinOp as B, Cc, Inst, TrapCode, Value};
use dream_thir::*;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Side {
    Low,
    High,
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    pub fn claim_all(&mut self, clauses: &'a [ExprId]) {
        if clauses.is_empty() || !self.frames[self.fr].proven {
            return;
        }
        let lean = self.frames[self.fr].body;
        self.sees_contracts(self.fr);
        if self.cx.opts.check_facts {
            clauses.iter().for_each(|c| self.ask(*c, TrapCode::Unreachable, None));
        } else if self.cx.opts.contracts {
            clauses.iter().for_each(|c| self.claim(*c));
        }
        self.frames[self.fr].body = lean;
    }
    pub fn sees_contracts(&mut self, frame: usize) {
        let def = self.frames[frame].def;
        if let Some(whole) = self.cx.bodies.contract(def) {
            self.frames[frame].body = whole;
        }
    }
    fn ask(&mut self, clause: ExprId, code: TrapCode, broken: Option<&str>) {
        let (body, def) = (self.body(), self.frames[self.fr].def);
        if self.b.dead() || !crate::scan::can_be_asked(self.cx.p, self.cx.bodies, body, clause, def) || code == TrapCode::Unreachable && self.never_ends(clause) {
            return;
        }
        let beyond = self.b.join(0);
        let before = self.frames[self.fr].beyond.replace(beyond);
        self.require(clause, code, broken);
        self.frames[self.fr].beyond = before;
        self.b.goto(beyond, &[]);
        self.b.seal(beyond);
    }
    pub fn never_ends(&self, fact: ExprId) -> bool {
        self.goes_too_far(self.body(), fact, self.frames[self.fr].args, &mut vec![])
    }
    fn known_end(&self, b: &Body, e: ExprId, args: Tys) -> Option<i128> {
        self.cx.fold(b, e, args, 0).or_else(|| match b.exprs[e].kind {
            ExprKind::Const(d, a) => {
                let ty = self.cx.mono(b.exprs[e].ty, args);
                let TyKind::Int(int) = ty.kind() else { return None };
                let bytes = crate::consts::bytes_of(self.cx, (d, self.cx.mono_list(a, args), crate::consts::WHOLE), ty).ok()?;
                let below = int.signed() && bytes.last().is_some_and(|b| *b >= 0x80);
                Some(bytes.iter().rev().fold(if below { -1 } else { 0 }, |v, b| v << 8 | *b as i128))
            }
            ExprKind::Binary(BinOp::Add, _, x, y) => Some(self.known_end(b, x, args)? + self.known_end(b, y, args)?),
            ExprKind::Binary(BinOp::Sub, _, x, y) => Some(self.known_end(b, x, args)? - self.known_end(b, y, args)?),
            _ => None,
        })
    }
    fn goes_too_far(&self, b: &Body, e: ExprId, args: Tys, called: &mut Vec<DefId>) -> bool {
        const MOST_TURNS: i128 = 1 << 24;
        let mut far = match b.exprs[e].kind {
            ExprKind::Quant { lo, hi, .. } if lo.is_some() => {
                let ends = self.known_end(b, lo, args).zip(self.known_end(b, hi, args));
                ends.is_some_and(|(lo, hi)| hi - lo > MOST_TURNS)
            }
            ExprKind::Call { callee: Callee::Fn { def, args: given }, .. } if self.cx.p.fns.get(&def).is_some_and(|s| s.flavor == FnFlavor::Ghost) && !called.contains(&def) => {
                called.push(def);
                let given = self.cx.mono_list(given, args);
                self.cx.bodies.contract(def).filter(|b| b.value.0.is_some()).is_some_and(|of| self.goes_too_far(of, of.value.0, given, called))
            }
            _ => false,
        };
        crate::scan::children(b, e, &mut |x| far = far || self.goes_too_far(b, x, args, called));
        far
    }
    fn may_hide_a_lawless_type(&self, method: DefId, args: Tys) -> bool {
        let p = self.cx.p;
        if !dream_sema::any::dispatches(p, method, args) {
            return false;
        }
        dream_thir::reads::note(dream_thir::reads::Read::around(p.defs[method].parent));
        let relies_on_laws = |i: &DefId| p.impls[i].generics.bounds.iter().any(|b| p.promises_something(b.trait_.def));
        p.impls_of_trait.get(&p.defs[method].parent).is_some_and(|all| all.iter().any(relies_on_laws))
    }
    pub fn ask_results(&mut self, def: DefId, args: Tys, ops: &[Operand], result: Place, lay: Lay) {
        if self.b.dead() || self.frames.get(self.fr).is_none_or(|f| f.states) || matches!(result, Place::Known(_)) {
            return;
        }
        let Some(body) = self.cx.bodies.contract(def).filter(|b| !b.ensures.is_empty()) else { return };
        let hides_a_type = self.may_hide_a_lawless_type(def, args);
        if body.value.0.is_none() && !hides_a_type {
            return;
        }
        let holds = !hides_a_type && self.facts_hold(def, args);
        if holds && !self.cx.opts.check_facts || !holds && self.cx.p.is_std(def) {
            return;
        }
        let gone: Vec<LocalId> = body.params.iter().zip(ops).filter(|(_, o)| o.mode == Mode::Move && !matches!(o.place, Place::Val(_)) || matches!(o.place, Place::Known(_))).map(|(p, _)| *p).collect();
        let (caller, span) = (self.fr, self.b.span);
        let (env, ret, fail) = (self.frames[caller].env, self.frames[caller].ret, self.frames[caller].fail);
        let frame = self.new_frame(def, args, env, ret, fail);
        self.sees_contracts(frame);
        self.go(frame);
        self.frames[self.fr].site = span;
        for (p, o) in body.params.iter().zip(ops) {
            self.set_bind(*p, o.place, o.lay);
        }
        if let Some(own) = body.result_local.0.some() {
            self.set_bind(own, result, lay);
        }
        for clause in &body.ensures {
            if gone.iter().any(|l| crate::scan::mentions(body, *clause, *l)) {
                continue;
            }
            if holds {
                self.ask(*clause, TrapCode::Unreachable, None);
            } else {
                let promised = self.cx.sources.written(body.exprs[*clause].span);
                let unnamed = if hides_a_type { ", which an `impl` for types that keep the laws of their order gives here for a type that breaks them" } else { "" };
                let why = self.cx.lawless(args).map_or(unnamed.to_string(), |t| format!(", which relies on laws that `{}` breaks", self.cx.p.ty_str(t)));
                self.ask(*clause, TrapCode::Assert, Some(&format!("`{}` promises `{promised}`{why}", self.cx.p.defs[def].name)));
            }
        }
        self.go(caller);
        self.b.span = span;
    }

    fn claim(&mut self, e: ExprId) {
        if self.b.dead() {
            return;
        }
        match self.kind(e) {
            ExprKind::Logic(LogicOp::And, a, b) => {
                self.claim(a);
                self.claim(b);
            }
            ExprKind::Binary(op, _, a, b) => {
                let (x, y, cc) = match op {
                    BinOp::Lt => (a, b, Cc::Ult),
                    BinOp::Le => (a, b, Cc::Ule),
                    BinOp::Gt => (b, a, Cc::Ult),
                    BinOp::Ge => (b, a, Cc::Ule),
                    BinOp::Eq if self.is_plain(b) => (a, b, Cc::Eq),
                    BinOp::Eq => (b, a, Cc::Eq),
                    BinOp::Ne => (a, b, Cc::Ne),
                    _ => return,
                };
                let TyKind::Int(int) = self.type_of(x).kind() else { return };
                let signed = int.signed();
                let fits = match cc {
                    _ if signed => self.is_plain(x) && self.is_plain(y),
                    Cc::Eq => self.is_plain(y) && (self.is_exact(x, Side::Low) || self.is_exact(x, Side::High)),
                    Cc::Ne => self.is_plain(x) && self.is_plain(y),
                    _ => self.is_exact(x, Side::Low) && self.is_exact(y, Side::High),
                };
                let says_something = !(self.is_number(x) && self.is_number(y));
                if fits && says_something {
                    let span = self.enter(self.body().exprs[e].span);
                    let (x, y) = (self.exact(x), self.exact(y));
                    let c = self.b.cmp(if signed { signed_like(cc) } else { cc }, x, y);
                    self.claimed(c);
                    self.b.span = span;
                }
            }
            _ => {}
        }
    }

    pub fn claimed(&mut self, c: Value) {
        self.b.emit(if self.cx.opts.check_facts { Inst::Check(c, TrapCode::Unreachable) } else { Inst::Assume(c) });
    }

    fn is_number(&self, e: ExprId) -> bool {
        matches!(self.kind(e), ExprKind::Int(_))
    }

    fn is_plain(&mut self, e: ExprId) -> bool {
        match self.kind(e) {
            ExprKind::Int(_) | ExprKind::ConstParam(_) => true,
            ExprKind::Local(_) => self.is_at_hand(e),
            ExprKind::Field(of, _) | ExprKind::Len(of) => self.is_at_hand(of) || matches!(self.kind(of), ExprKind::Field(..)) && self.is_plain(of),
            ExprKind::Cast(of) => {
                let (from, to) = (self.type_of(of), self.type_of(e));
                match (from.kind(), to.kind()) {
                    (TyKind::Int(a), TyKind::Int(b)) => !a.signed() && !b.signed() && a.bits() <= b.bits() && self.is_plain(of),
                    _ => false,
                }
            }
            ExprKind::Binary(BinOp::Div | BinOp::Rem, _, a, b) => matches!(self.kind(b), ExprKind::Int(1..)) && matches!(self.type_of(a).kind(), TyKind::Int(i) if !i.signed()) && self.is_plain(a),
            _ => false,
        }
    }

    fn is_at_hand(&self, e: ExprId) -> bool {
        let ExprKind::Local(l) = self.kind(e) else { return false };
        matches!(self.frames[self.fr].binds.get(l), Some(Bind { place: Place::Val(_) | Place::Vars(_), .. }))
    }

    fn is_exact(&mut self, e: ExprId, side: Side) -> bool {
        match self.kind(e) {
            ExprKind::Binary(BinOp::Add | BinOp::Mul, _, a, b) => side == Side::Low && self.is_exact(a, side) && self.is_exact(b, side),
            ExprKind::Binary(BinOp::Sub, _, a, b) => side == Side::High && self.is_exact(a, side) && self.is_exact(b, Side::Low),
            _ => self.is_plain(e),
        }
    }

    fn exact(&mut self, e: ExprId) -> Value {
        let op = match self.kind(e) {
            ExprKind::Binary(op @ (BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem), _, a, b) => (op, a, b),
            _ => return self.scalar(e),
        };
        let (x, y) = (self.exact(op.1), self.exact(op.2));
        let op = match op.0 {
            BinOp::Add => B::Add,
            BinOp::Sub => B::Sub,
            BinOp::Mul => B::Mul,
            BinOp::Div => B::UDiv,
            _ => B::URem,
        };
        self.b.bin(op, x, y)
    }

    pub fn claim_results(&mut self, def: DefId, args: Tys, ops: &[Operand], result: Place, lay: Lay) {
        let sig = self.cx.p.sig(def);
        let promises = self.cx.opts.contracts && !self.b.dead() && lay.ssa && sig.params.iter().all(|p| p.mode != Mode::Mut);
        if !promises {
            return;
        }
        let Some(body) = self.cx.bodies.contract(def).filter(|b| !b.ensures.is_empty()) else { return };
        let Some(own) = body.result_local.0.some().filter(|_| !self.may_hide_a_lawless_type(def, args)) else { return };
        let (caller, span) = (self.fr, self.b.span);
        let (env, ret, fail) = (self.frames[caller].env, self.frames[caller].ret, self.frames[caller].fail);
        self.fr = self.new_frame(def, args, env, ret, fail);
        self.sees_contracts(self.fr);
        self.frames[self.fr].site = span;
        for (p, o) in body.params.iter().zip(ops) {
            self.set_bind(*p, o.place, o.lay);
        }
        self.set_bind(own, result, lay);
        self.claim_all(&body.ensures);
        self.fr = caller;
        self.b.span = span;
    }
}

fn signed_like(cc: Cc) -> Cc {
    match cc {
        Cc::Ult => Cc::Slt,
        Cc::Ule => Cc::Sle,
        cc => cc,
    }
}
