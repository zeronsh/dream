use crate::abi::{FnAbi, Pass};
use crate::call::Operand;
use crate::fx::*;
use crate::scan::Until;
use dream_ir::{Callee as Target, Conv, Sig, Value};
use dream_thir::*;

impl<'a, 'c: 'a> Fx<'a, 'c> {
    pub fn jump_in(&self, v: ExprId) -> Option<ExprId> {
        if v.is_none() || self.frames[self.fr].info.jumps == 0 {
            return None;
        }
        let call = if let ExprKind::Propagate { call, .. } = self.kind(v) { call } else { v };
        matches!(self.kind(call), ExprKind::Call { jumps: true, .. }).then_some(call)
    }

    pub fn jump(&mut self, e: ExprId) {
        let Scope::Body { dst, .. } = self.scopes[self.frames[self.fr].ret] else { unreachable!() };
        let (l, out, span) = (self.lay_of(e), self.frames[self.fr].out, self.b.span);
        let ExprKind::Call { args, .. } = self.kind(e) else { unreachable!() };
        let list = &self.body().args[args];
        for a in list.iter().filter(|a| a.mode != Mode::Mut) {
            let al = self.lay_of(a.value);
            let copies = dream_sema::resolve::is_copy(self.cx.p, al.ty);
            if !al.ssa && !al.zero() && (copies || a.mode == Mode::Move) && !self.comes_from_outside(a.value, a.mode) {
                self.stays_behind(a.value, al.size);
                self.b.span = span;
                return;
            }
        }
        self.jumped = (e, self.loose.len());
        let p = self.call(e, l, dst, out);
        self.jumping = false;
        if !self.b.dead() {
            self.return_place(p);
        }
    }
    fn comes_from_outside(&self, e: ExprId, mode: Mode) -> bool {
        match self.kind(e) {
            ExprKind::Local(l) => matches!((self.body().locals[l].kind, mode), (LocalKind::Param(Mode::Move), Mode::Move) | (LocalKind::Param(Mode::Read | Mode::Mut), Mode::Read)),
            ExprKind::Field(x, _) | ExprKind::Index(x, _) if mode == Mode::Read => self.comes_from_outside(x, mode),
            ExprKind::Coerce(Coercion::Reveal, x) => self.comes_from_outside(x, mode),
            ExprKind::Const(..) => true,
            _ => false,
        }
    }
    fn stays_behind(&mut self, e: ExprId, size: u64) {
        let span = self.cx.placed(self.body().exprs[e].span);
        let t = self.type_of(e);
        self.errors += 1;
        self.cx.error("E0307", span, format!("`{}` has {size} bytes and is passed by its address, which ends with this function: a jump can pass on what a parameter holds, or a view of it", self.cx.p.ty_str(t)));
        self.b.trap(dream_ir::TrapCode::Unreachable);
    }

    pub fn lands_behind(&mut self) {
        let span = self.b.span;
        self.errors += 1;
        self.cx.error("E0307", span, "a jump to a method of a value behind a trait: which function it is stands in the table of the value");
        self.b.trap(dream_ir::TrapCode::Unreachable);
    }

    pub fn has_room(&mut self, sig: &Sig) -> bool {
        let has_vectors = self.cx.opts.target.arch != dream_obj::Arch::Rv64;
        let fits = || if has_vectors { Conv::chains(&sig.params) } else { Conv::chains(&sig.without_vectors().params) };
        if sig.conv != Conv::Chain || fits() {
            return true;
        }
        if !self.b.dead() {
            let span = self.b.span;
            self.errors += 1;
            self.cx.error("E0307", span, format!("the functions of a chain of jumps have room for {} whole numbers, {} floats and {} bytes more, and this one takes more than that: pass a struct by `mut`", Conv::CHAIN_WORDS, Conv::CHAIN_VECTORS, Conv::CHAIN_STACK));
            self.b.trap(dream_ir::TrapCode::Unreachable);
        }
        false
    }

    pub fn jump_to(&mut self, target: Target, abi: &FnAbi, ops: &[Operand], env: &[EnvNode], dst: Option<Addr>, on_fail: usize) {
        if self.b.dead() || !self.has_room(&abi.sig) {
            return;
        }
        let first_back = self.writebacks.len();
        let mut args = vec![];
        if abi.ret_ptr.is_some() {
            args.push(self.pointer(dst.expect("a result by address has a place")));
        }
        if abi.err_ptr.is_some() {
            let to = self.error_target(on_fail).2.expect("an error by address has a place");
            args.push(self.pointer(to));
        }
        for (h, n) in abi.handlers.iter().zip(env) {
            if h.at.is_some() {
                args.push(self.pointer(n.addr.unwrap()));
            }
        }
        for (p, o) in abi.params.iter().zip(ops) {
            let place = match o.place {
                Place::Known(_) => self.lend(o.place, p.lay),
                _ if o.mode == Mode::Mut => o.place,
                _ => self.fit(o.place, o.lay, p.lay),
            };
            if p.pass != Pass::Pointer {
                args.extend(self.read(place, p.lay).iter());
                continue;
            }
            match place {
                Place::Mem(a) if !matches!(a.base, Base::Slot(_)) => args.push(self.pointer(a)),
                _ => {
                    let (e, size) = (self.jumped.0, p.lay.size);
                    return self.stays_behind(e, size);
                }
            }
        }
        if self.b.dead() || self.writebacks.len() > first_back {
            self.writebacks.truncate(first_back);
            return self.stays_behind(self.jumped.0, 0);
        }
        let loose = self.take_loose(self.jumped.1, Until::After(self.jumped.0));
        for a in loose.into_iter().rev() {
            self.run_action(self.fr, self.frames[self.fr].env, a);
        }
        let ret = self.frames[self.fr].ret;
        if abi.sig.rets != self.abi.sig.rets || abi.sig.errs != self.abi.sig.errs {
            assert!(abi.ret.dead, "a jump to a function with another result");
            self.b.call(target, &args, &abi.sig.rets);
            return self.b.unreachable();
        }
        if let Target::Indirect(at, _) = target {
            args.push(at);
        }
        self.jumps.push(target);
        self.exit(Exit::Jump(ret, self.jumps.len() as u32 - 1), &args);
    }
    pub fn leave_for(&mut self, k: u32, args: &[Value]) {
        debug_assert!(self.outs.is_empty());
        if self.b.dead() {
            return;
        }
        let (target, args) = match self.jumps[k as usize] {
            Target::Indirect(_, sig) => (Target::Indirect(args[args.len() - 1], sig), &args[..args.len() - 1]),
            t => (t, args),
        };
        self.b.tail_call(target, args);
    }
}
