use crate::call::Operand;
use crate::cx::{Cx, InstKey, Part};
use crate::fx::*;
use crate::layout::*;
use crate::machine::{DONE, Init, LEAVING};
use dream_base::FxHashSet;
use dream_ir::{BinOp, Cc, Hint, Type, Value};
use dream_thir::cycles::{iterators_in, names_itself};
use dream_thir::reads::{replay, tracked};
use dream_thir::*;
use std::cell::RefCell;
use std::sync::Arc;

const MOST_TYPES: usize = 400;

thread_local! {
    static ASKED: RefCell<Vec<Ty>> = const { RefCell::new(vec![]) };
}

impl Cx<'_> {
    pub fn is_boxed(&self, ty: Ty) -> bool {
        let TyKind::Opaque(def, args) = ty.kind() else { return false };
        if self.lacks_handlers(def, args) || !self.needs(def, args).iter().any(|s| matches!(s.kind(), TyKind::Service(d, _) if d == self.lang.alloc)) {
            return false;
        }
        if let Some((known, reads)) = self.t.boxed.lock().unwrap().get(&ty).cloned() {
            replay(&reads);
            return known;
        }
        let (found, reads) = tracked(|| names_itself(self.bodies, def) && self.contains_itself(ty));
        self.t.boxed.lock().unwrap().insert(ty, (found, Arc::new(reads)));
        found
    }
    fn contains_itself(&self, ty: Ty) -> bool {
        let (mut seen, mut left) = (FxHashSet::default(), vec![ty]);
        while let Some(t) = left.pop() {
            let TyKind::Opaque(def, args) = t.kind() else { continue };
            if self.lacks_handlers(def, args) {
                continue;
            }
            let inside = iterators_in(self.bodies, def).into_iter().map(|x| self.mono_inside(def, x, args));
            for x in inside.chain(args.iter().copied()) {
                let mut found = false;
                x.any(&mut |x| {
                    if matches!(x.kind(), TyKind::Opaque(..)) {
                        found |= x == ty;
                        if seen.insert(x) {
                            left.push(x);
                        }
                    }
                    false
                });
                if found {
                    return true;
                }
            }
            if seen.len() > MOST_TYPES {
                return false;
            }
        }
        false
    }
    pub fn may_have_to_end(&self, ty: Ty) -> bool {
        if !matches!(ty.kind(), TyKind::Opaque(..)) {
            return false;
        }
        if let Some((known, reads)) = self.t.ending.lock().unwrap().get(&ty).cloned() {
            replay(&reads);
            return known;
        }
        if ASKED.with_borrow(|asked| asked.contains(&ty)) {
            return true;
        }
        ASKED.with_borrow_mut(|asked| asked.push(ty));
        let (found, reads) = tracked(|| self.finds_what_ends(ty));
        ASKED.with_borrow_mut(|asked| asked.pop());
        self.t.ending.lock().unwrap().insert(ty, (found, Arc::new(reads)));
        found
    }
    fn finds_what_ends(&self, ty: Ty) -> bool {
        let (mut seen, mut left) = (FxHashSet::default(), vec![ty]);
        while let Some(t) = left.pop() {
            let TyKind::Opaque(def, args) = t.kind() else { continue };
            let Some(b) = self.bodies.body(def) else { return true };
            if self.has_its_own_alloc(def) || args.len() != self.generic_count(def) + self.p.sig(def).needs.len() || b.stmts.raw.iter().any(|s| matches!(s.kind, StmtKind::Defer(_))) || seen.len() > MOST_TYPES {
                return true;
            }
            let locals = b.locals.iter().filter(|l| matches!(l.kind, LocalKind::Var | LocalKind::Param(Mode::Move))).map(|l| self.mono(l.ty, args));
            let inside = iterators_in(self.bodies, def).into_iter().map(|x| self.mono_inside(def, x, args));
            for x in locals.chain(inside).chain([self.item_type(def, args)]) {
                if !matches!(x.kind(), TyKind::Opaque(..)) && self.owns_in_place(x) {
                    return true;
                }
                x.any(&mut |x| {
                    if matches!(x.kind(), TyKind::Opaque(..)) && seen.insert(x) {
                        left.push(x);
                    }
                    false
                });
            }
        }
        false
    }
    pub fn stays(&self, ty: Ty) -> bool {
        !self.opts.card && !self.is_boxed(ty) && self.turns.stays(ty)
    }
    pub fn closes(&self, ty: Ty) -> bool {
        if !ty.has(flags::OPAQUE) {
            return false;
        }
        match ty.kind() {
            TyKind::Opaque(def, args) => !self.lacks_handlers(def, args) && (self.is_boxed(ty) || !crate::machine::is_unfinished(ty) && self.machine(ty).closes),
            TyKind::Tuple(ts) => ts.iter().any(|t| self.closes(*t)),
            TyKind::Array(t, _) => self.closes(t),
            TyKind::Adt(d, args) if !self.p.adts[&d].is_enum => self.p.adts[&d].variants[0].fields.iter().any(|f| self.closes(self.mono(f.ty, args))),
            _ => false,
        }
    }
    pub fn ends(&self, ty: Ty) -> bool {
        ty.has(flags::OPAQUE)
            && match ty.kind() {
                TyKind::Opaque(def, args) => !self.lacks_handlers(def, args) && (self.is_boxed(ty) || !crate::machine::is_unfinished(ty) && self.machine(ty).ends),
                TyKind::Tuple(ts) => ts.iter().any(|t| self.ends(*t)),
                TyKind::Array(t, _) => self.ends(t),
                TyKind::Adt(d, args) => self.p.adts[&d].variants.iter().flat_map(|v| &v.fields).any(|f| self.ends(self.mono(f.ty, args))),
                _ => false,
            }
    }
    pub fn holds_inside(&self, d: DefId, i: usize) -> bool {
        let is_it = |x: Ty| matches!(x.kind(), TyKind::Param(k, _) if k as usize == i);
        let mut fields = self.p.adts[&d].variants.iter().flat_map(|v| &v.fields).filter(|f| f.ty.any(&mut |x| is_it(x))).peekable();
        fields.peek().is_some() && !fields.any(|f| f.ty.any(&mut |x| matches!(x.kind(), TyKind::Ptr(t) if t.any(&mut |y| is_it(y)))))
    }
}

pub fn small_layout(head: Layout) -> Layout {
    Layout { size: head.size.next_multiple_of(8) + 8, align: head.align.max(8), ..head }
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    pub fn boxed_next(&mut self, key: InstKey) {
        let (def, args) = (key.def, key.args);
        let ty = Ty::new(TyKind::Opaque(def, args));
        let small = self.solid_lay(ty);
        let machine = self.cx.machine(ty);
        let (size, align) = (machine.lay.size.max(small.size), machine.lay.align.max(small.align));
        let me = Addr::ptr(self.b.param(self.abi.params[0].at as usize));
        let state_at = me.add(small.fields()[0].off);
        let frame_at = me.add(small.size as u32 - 8);
        self.suspends.state = Some(state_at);
        let (n, count) = (self.cx.generic_count(def), self.cx.p.sig(def).params.len());
        let mut env = NO_ENV;
        for (i, s) in self.cx.needs(def, args).iter().enumerate() {
            let (p, l) = self.field(Place::Mem(me), small, (1 + count + i) as u32);
            let addr = self.read(p, l).first().map(|v| Addr::ptr(*v));
            env = self.env_push(env, *s, args[n + i], addr);
        }
        let frame = self.new_frame(def, args, env, 0, 0);
        self.go(frame);

        let state = self.load(state_at, Type::I32);
        let zero = self.b.iconst(Type::I32, 0);
        let (first, begun, running, over) = (self.b.join(0), self.b.join(0), self.b.join(0), self.b.join(0));
        let started = self.b.iconst(Type::I32, !LEAVING);
        let started = self.b.bin(BinOp::And, state, started);
        let is_new = self.b.cmp(Cc::Eq, started, zero);
        self.b.branch(is_new, first, begun, Hint::None);

        self.b.seal(first);
        let made = self.allocate_bytes(size, align);
        let at = Addr::ptr(made);
        self.copy(at, me, small, false);
        for (off, init) in machine.init.iter() {
            let v = match *init {
                Init::Bits(op) => self.b.ins(op),
                Init::Field(ty, from) => self.load(at.add(from), ty),
            };
            self.store(at.add(*off), v);
        }
        self.store(frame_at, made);
        let one = self.b.iconst(Type::I32, 1);
        self.store(state_at, one);
        self.b.goto(running, &[]);

        self.b.seal(begun);
        let ended = self.b.cmp(Cc::Slt, state, zero);
        self.b.branch(ended, over, running, Hint::None);

        self.b.seal(running);
        let p = self.load(frame_at, self.b.pointer());
        let inner = Addr::ptr(p).add(small.fields()[0].off);
        let base = self.b.base();
        self.push_scope(Scope::Defer { frame, env, action: Action::EndState { frame: p, size, align }, base, exits: vec![] });
        let state = self.load(state_at, Type::I32);
        let bit = self.b.iconst(Type::I32, LEAVING);
        let bit = self.b.bin(BinOp::And, state, bit);
        let left = self.b.cmp(Cc::Ne, bit, zero);
        let (leave, go_on) = (self.b.join(0), self.b.join(0));
        self.b.branch(left, leave, go_on, Hint::None);
        let ol = self.abi.ret;
        let me = [Operand { place: Place::Mem(Addr::ptr(p)), lay: small, mode: Mode::Mut }];
        let key = InstKey { part: Part::State, ..key };

        self.b.seal(leave);
        if machine.ends {
            let state = self.load(inner, Type::I32);
            let waiting = self.b.cmp(Cc::Sgt, state, zero);
            let (close, free) = (self.b.join(0), self.b.join(0));
            self.b.branch(waiting, close, free, Hint::None);
            self.b.seal(close);
            let bit = self.b.iconst(Type::I32, LEAVING);
            let state = self.b.bin(BinOp::Or, state, bit);
            self.store(inner, state);
            self.call_inst(key, &me, &[], ol, None, 0);
            self.b.goto(free, &[]);
            self.b.seal(free);
        }
        let done = self.b.iconst(Type::I32, DONE);
        self.store(inner, done);
        let none = self.make_variant(ol, 0, &[], None);
        self.return_place(none);

        self.b.seal(go_on);
        let Scope::Body { dst, .. } = self.scopes[0] else { unreachable!() };
        let r = self.call_inst(key, &me, &[], ol, dst, 0);
        self.return_place(r);
        self.close_scopes(1);

        self.b.seal(over);
        let none = self.make_variant(ol, 0, &[], None);
        self.return_place(none);
    }
    pub fn end_state(&mut self, frame: Value, size: u64, align: u32) {
        let Some(state_at) = self.suspends.state else { return };
        let l = self.solid_lay(Ty::new(TyKind::Opaque(self.frames[self.fr].def, self.frames[self.fr].args)));
        let state = self.load(Addr::ptr(frame).add(l.fields()[0].off), Type::I32);
        let zero = self.b.iconst(Type::I32, 0);
        let ended = self.b.cmp(Cc::Slt, state, zero);
        let (free, on) = (self.b.join(0), self.b.join(0));
        self.b.branch(ended, free, on, Hint::None);
        self.b.seal(free);
        self.free_bytes(frame, size, align);
        let done = self.b.iconst(Type::I32, DONE);
        self.store(state_at, done);
        self.b.goto(on, &[]);
        self.b.seal(on);
    }
}
