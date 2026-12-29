use crate::cx::{Cx, InstKey, Part};
use crate::finish::{finish, successors};
use crate::fx::*;
use crate::layout::*;
use crate::ssa::*;
use crate::told::apart;
use dream_base::{BitSet, FxHashMap, List};
use dream_ir::{BinOp, Block, Cc, Def, FuncId, Function, Hint, Inst, Mem, Slot, Target, Term, TrapCode, Type, Value, visit_direct};
use dream_thir::reads::{Reads, tracked};
use dream_thir::*;
use std::cell::RefCell;

pub const DONE: i64 = -1;
pub const LEAVING: i64 = 1 << 30;
pub const MOVED: i64 = -2;

#[derive(Default)]
pub struct Suspends {
    pub state: Option<Addr>,
    pub points: Vec<(Block, Block)>,
    pub homes: Vec<(Value, u32)>,
    pub closing: Vec<(u32, Block)>,
    pub closes: bool,
    pub given: Vec<Block>,
    pub asked: Vec<FuncId>,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Init {
    Bits(Inst),
    Field(Type, u32),
}

pub struct Machine {
    pub lay: Layout,
    pub init: Vec<(u32, Init)>,
    pub f: Function,
    pub sigs: Vec<dream_ir::Sig>,
    pub reads: Reads,
    pub warnings: Vec<dream_base::Diag>,
    pub closes: bool,
    pub ends: bool,
    pub starts_with_memory: bool,
    pub stateless: bool,
}

thread_local! {
    static OPEN: RefCell<Vec<Ty>> = const { RefCell::new(vec![]) };
}

pub fn alone(ty: Ty, build: impl FnOnce() -> Machine) -> Machine {
    OPEN.with_borrow_mut(|o| o.push(ty));
    let m = build();
    OPEN.with_borrow_mut(|o| o.pop());
    m
}

pub fn is_unfinished(ty: Ty) -> bool {
    OPEN.with_borrow(|o| o.contains(&ty))
}

pub fn frame_layout(cx: &Cx, ty: Ty) -> Layout {
    let TyKind::Opaque(def, args) = ty.kind() else { panic!("not an iterator type") };
    if cx.lacks_handlers(def, args) {
        cx.error("E0900", cx.p.defs[def].span, format!("an iterator from `{}`, which needs services, as part of a kept callback or of another type is not part of this compiler yet", cx.p.path(def)));
        return Layout { size: 8, align: 8, ..empty(ty, false) };
    }
    if cx.is_boxed(ty) {
        return crate::boxed::small_layout(head(cx, ty, def, args));
    }
    if is_unfinished(ty) {
        cx.error("E0901", cx.p.defs[def].span, "this generator runs itself to a depth that is only known when the program runs, so its state has no fixed size; add `needs Alloc`, which gives each run its own memory, or keep the positions still to visit in an array and loop over that");
        return head(cx, ty, def, args);
    }
    let m = alone(ty, || build(cx, ty));
    let lay = Layout { ty, comps: Box::default(), niche: None, kind: m.lay.kind.clone(), reads: Reads::default(), ..m.lay };
    cx.keep_machine(ty, m);
    lay
}

fn head(cx: &Cx, ty: Ty, def: DefId, args: Tys) -> Layout {
    let mut fields = vec![cx.layout(Ty::U32)];
    fields.extend(captured(cx, def, args).iter().map(|t| cx.layout(*t)));
    let lent = cx.lent_record();
    fields.extend(args[cx.generic_count(def)..].iter().map(|h| match cx.layout(*h) {
        l if *h == lent => l,
        l if l.zero() => cx.layout(Ty::UNIT),
        _ => cx.layout(Ty::mut_ref(*h)),
    }));
    let s = structure(ty, &fields);
    Layout { ssa: false, dead: false, comps: Box::default(), niche: None, ..s }
}
pub fn captured(cx: &Cx, def: DefId, args: Tys) -> Vec<Ty> {
    let held = |p: &Param| {
        let t = cx.mono(p.ty, args);
        let whole = cx.keeps_copy(def, p) || p.mode == Mode::Read && matches!(t.kind(), TyKind::Closure(..));
        if whole { t } else { cx.held_type(p.mode, p.ty, t) }
    };
    cx.p.sig(def).params.iter().map(held).collect()
}

pub fn build(cx: &Cx, ty: Ty) -> Machine {
    let ((m, reads), warnings) = apart(|| tracked(|| construct(cx, ty, false).or_else(|| construct(cx, ty, true)).unwrap()));
    Machine { reads, warnings, ..m }
}
fn construct(cx: &Cx, ty: Ty, in_memory: bool) -> Option<Machine> {
    let TyKind::Opaque(def, args) = ty.kind() else { panic!("not an iterator type") };
    let key = InstKey { def, part: Part::Next, args };
    let abi: &'static crate::abi::FnAbi = Box::leak(Box::new(crate::abi::of(cx, key)));
    let mut cache = Cache::default();
    let mut fx = Fx::new(cx, &mut cache, abi);
    fx.in_memory = in_memory;
    fx.frame_moves = true;
    fx.keeps_homes = false;
    let hl: Lay = Box::leak(Box::new(head(cx, ty, def, args)));
    let me = Addr::ptr(fx.b.param(abi.params[0].at as usize));
    let state_at = me.add(hl.fields()[0].off);
    fx.suspends.state = Some(state_at);
    let ol = abi.ret;
    let ret_at = abi.ret_ptr.map(|i| Addr::ptr(fx.b.param(i as usize)));
    fx.push_scope(Scope::Body { join: None, dst: ret_at, lay: ol });
    if cx.bodies.body(def).is_none() {
        fx.unsupported(&format!("an iterator from `{}`, which has no checked body,", cx.p.path(def)));
        let Fx { b, sigs, .. } = fx;
        let (f, forward) = b.take();
        let f = finish(f, &forward, &mut [], &mut vec![]);
        return Some(Machine { init: vec![], stateless: false, lay: head(cx, ty, def, args), f, sigs, reads: Reads::default(), warnings: vec![], closes: false, ends: false, starts_with_memory: false });
    }
    let entry = fx.b.cur;
    let start = fx.b.fresh_block();
    let end = fx.b.join(0);
    let unit = fx.lay(Ty::UNIT);
    fx.push_scope(Scope::Body { join: Some(end), dst: None, lay: unit });
    fx.enter_machine(me, hl, true);
    let (body, depth) = (fx.body(), fx.scopes.len());
    if fx.empties_what_is_ours() {
        let list = fx.bind_of(body.params[0]);
        let here = (fx.fr, fx.frames[fx.fr].env);
        fx.frames[here.0].given = fx.let_go_of_what_is_not_given(list, here);
    }
    fx.eval_owning(&body.params, body.value.0, None);
    fx.close_scopes(depth);
    fx.b.goto(end, &[]);
    fx.b.seal(end);
    if fx.starts_over {
        return None;
    }
    fx.finish_machine(state_at);
    fx.b.cur = entry;
    let home = cx.stays(ty).then(|| hl.size.next_multiple_of(cx.pointer().bytes() as u64));
    let state = fx.load(state_at, Type::I32);
    let when_moved = home.map(|_| fx.say_moved());
    fx.b.cur = entry;
    let closing = std::mem::take(&mut fx.suspends.closing);
    let over = fx.b.fresh_block();
    fx.finish_machine(state_at);
    let unstarted = fx.end_what_never_started(me, state_at, hl);
    let to = |block| Target { block, args: List::EMPTY };
    let points = std::mem::take(&mut fx.suspends.points);
    let mut cases: Vec<(i64, Target)> = points.iter().enumerate().map(|(i, p)| (i as i64 + 1, to(p.1))).collect();
    cases.push((0, to(start)));
    cases.extend(closing.iter().map(|(k, leave)| (LEAVING | *k as i64, to(*leave))));
    cases.extend(unstarted.map(|b| (LEAVING, to(b))));
    cases.extend(when_moved.map(|b| (MOVED, to(b))));
    fx.b.cur = entry;
    let cases = fx.b.f.cases.extend(cases);
    fx.b.term(Term::Switch { val: state, cases, default: to(over) });

    let mut homes = std::mem::take(&mut fx.suspends.homes);
    let left = closing.iter().flat_map(|(k, leave)| [points[*k as usize - 1].0, *leave]);
    let mut tracked: Vec<Block> = std::iter::once(start).chain(points.iter().flat_map(|p| [p.0, p.1])).chain(left).collect();
    let ways = tracked.len();
    tracked.append(&mut fx.suspends.given);
    let asked = std::mem::take(&mut fx.suspends.asked);
    let closes = fx.suspends.closes;
    let Fx { b, sigs, .. } = fx;
    let (f, forward) = b.take();
    let mut f = finish(f, &forward, &mut tracked, &mut homes);
    let (mut size, mut align) = (hl.size, hl.align);
    if let Some(at) = home {
        let word = cx.pointer().bytes();
        (size, align) = (at + word as u64, align.max(word));
    }
    let me = |f: &Function| f.blocks[Function::ENTRY].params[abi.params[0].at as usize];
    let mut init = if tracked[0].is_some() && home.is_none() {
        let stays_apart = |k: usize| unstarted.is_some() || k >= points.len() || closing.iter().any(|c| c.0 as usize == k + 1);
        let mut r = Rotation { state: hl.fields()[0].off as i32, me: me(&f), homes: &homes, size: &mut size, align: &mut align, stays_apart: &stays_apart };
        r.rotate(&mut f, &mut tracked[..ways])
    } else {
        vec![]
    };
    let given = tracked.split_off(ways);
    let mut tracked: Vec<Block> = tracked[1..].chunks(2).filter(|c| c[0].is_some()).flatten().copied().collect();
    let ways = tracked.len();
    tracked.extend(given);
    if !init.is_empty() {
        f = finish(f, &FxHashMap::default(), &mut tracked, &mut homes);
    }
    let pairs: Vec<(Block, Block)> = tracked[..ways].chunks(2).map(|c| (c[0], c[1])).collect();
    init.extend(home.map(|at| (at as u32, Init::Bits(Inst::Iconst(cx.pointer(), 0)))));
    let me = me(&f);
    let (mut f, mut size, align) = split(f, &pairs, &homes, me, size, align);
    let state = hl.fields()[0].off as i32;
    let out = abi.ret_ptr.map(|i| f.blocks[Function::ENTRY].params[i as usize]);
    let stateless = home.is_none() && !cx.is_boxed(ty) && crate::rest::ends_again(&mut f, crate::rest::Own { me, out, state, given: &tracked[ways..], asked: &asked });
    if !stateless {
        let usual = crate::rest::keep_known_states(&mut f, me, state);
        let at = home.map_or(Function::ENTRY, |at| crate::rest::start_at_home(&mut f, me, at as i32, cx.pointer()));
        crate::rest::usual_first(&mut f, at, &usual);
    }
    let mut f = finish(f, &FxHashMap::default(), &mut [], &mut vec![]);
    let is_last = hl.fields().iter().skip(1).all(|l| l.lay.zero() || l.off < state as u32);
    let spare = (hl.size as u32 - state as u32) / align * align;
    if stateless && is_last && spare > 0 && size > hl.size && crate::rest::close_gap(&mut f, me, hl.size as u32, spare) {
        size -= spare as u64;
        init.iter_mut().for_each(|(at, _)| *at -= spare);
    }
    Some(Machine { init, stateless, lay: Layout { ty, size, align, ssa: false, dead: false, comps: Box::default(), niche: None, kind: hl.kind.clone(), endless: hl.endless, reads: Reads::default() }, f, sigs, reads: Reads::default(), warnings: vec![], closes, ends: !closing.is_empty() || unstarted.is_some(), starts_with_memory: unstarted.is_some() })
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    fn enter_machine(&mut self, me: Addr, hl: Lay, is_run: bool) {
        let TyKind::Opaque(def, args) = hl.ty.kind() else { unreachable!() };
        let cx = self.cx;
        let n = cx.generic_count(def);
        let mut env = NO_ENV;
        let needs = cx.needs(def, args);
        let count = cx.p.sig(def).params.len();
        for (i, s) in needs.iter().enumerate() {
            let (p, l) = self.field(Place::Mem(me), hl, (1 + count + i) as u32);
            if args[n + i] == cx.lent_record() {
                let Place::Mem(at) = p else { unreachable!() };
                env = self.env_push(env, *s, args[n + i], Some(at));
                continue;
            }
            let v = self.read(p, l);
            let addr = v.first().map(|v| {
                if is_run {
                    self.suspends.homes.push((*v, hl.fields()[1 + count + i].off));
                }
                Addr::ptr(*v)
            });
            env = self.env_push(env, *s, args[n + i], addr);
        }
        let frame = self.new_frame(def, args, env, 1, 0);
        self.go(frame);
        self.frames[self.fr].yields = Some(YieldTo::State);
        let body = self.body();
        for (i, l) in body.params.iter().enumerate() {
            let sp = &cx.p.sig(def).params[i];
            let want = self.lay(cx.mono(sp.ty, args));
            let off = hl.fields()[1 + i].off;
            let (p, fl) = self.field(Place::Mem(me), hl, 1 + i as u32);
            let pinned = self.frames[self.fr].info.pinned.contains(l.0 as usize);
            let by_ref = fl.ty != want.ty;
            let p = if by_ref || fl.ssa && !pinned {
                let v = self.read(p, fl);
                if is_run {
                    for (v, c) in v.iter().zip(&fl.comps) {
                        self.suspends.homes.push((*v, off + c.off));
                    }
                }
                if by_ref { self.through_to(Place::Val(v), fl, Some(want.ty)).0 } else { Place::Val(v) }
            } else {
                p
            };
            self.declare(*l, p, want, sp.mode == Mode::Move);
        }
    }
    fn set_state(&mut self, me: Addr, k: i64) {
        let v = self.b.iconst(Type::I32, k);
        self.store(me, v);
    }
    fn say_moved(&mut self) -> Block {
        let block = self.b.fresh_block();
        let l = self.lay(Ty::STR);
        let message = crate::call::Operand { place: Place::Val(self.str_value("an iterator that points into itself was moved after it had started")), lay: l, mode: Mode::Read };
        let unit = self.lay(Ty::UNIT);
        self.call_def(self.cx.lang.report, &[], vec![message], unit, None, 0);
        self.b.trap(TrapCode::Panic);
        block
    }
    pub fn end_machine(&mut self) {
        if let Some(me) = self.suspends.state {
            self.set_state(me, DONE);
        }
    }
    fn finish_machine(&mut self, me: Addr) {
        if self.b.dead() {
            return;
        }
        self.set_state(me, DONE);
        let Scope::Body { dst, lay, .. } = self.scopes[0] else { unreachable!() };
        let r = self.make_variant(lay, 0, &[], dst);
        let v = if lay.ssa { self.read(r, lay) } else { Vals::EMPTY };
        self.b.ret(&v);
    }
    pub fn suspend(&mut self, value: ExprId, l: Lay) {
        let Scope::Body { dst, lay, .. } = self.scopes[0] else { unreachable!() };
        let slot = dst.map(|d| d.add(lay.variant(1).fields[0].off));
        let p = self.eval(value, slot);
        let p = self.settle(p, l);
        if self.b.dead() {
            return;
        }
        let args = match dst {
            Some(d) => {
                self.set_tag(d, lay, 1);
                Vals::EMPTY
            }
            None => {
                let r = self.make_variant(lay, 1, &[(p, l)], None);
                self.read(r, lay)
            }
        };
        let k = self.suspends.points.len() as i64 + 1;
        self.set_state(self.suspends.state.unwrap(), k);
        let from = self.b.cur;
        self.b.ret(&args);
        let to = self.b.fresh_block();
        self.suspends.points.push((from, to));
        if !self.scopes[2..].iter().any(|s| matches!(s, Scope::Defer { .. })) {
            return;
        }
        let closes = |a: &Action| match a {
            Action::Close { ty, .. } => self.cx.closes(*ty),
            Action::Expr(_) | Action::Release { .. } => true,
            _ => false,
        };
        self.suspends.closes |= self.scopes[2..].iter().any(|s| matches!(s, Scope::Defer { action, .. } if closes(action)));
        self.suspends.closing.push((k as u32, to));
        let before = self.b.mark();
        self.exit(Exit::Return(1), &[]);
        self.b.rollback(before);
        self.suspends.points.last_mut().unwrap().1 = self.b.fresh_block();
    }
    pub fn closes(&mut self, l: Lay) -> bool {
        l.ty.has(flags::OPAQUE) && {
            self.solid(l);
            self.cx.closes(l.ty)
        }
    }
    pub fn ends(&mut self, l: Lay) -> bool {
        l.ty.has(flags::OPAQUE) && {
            self.solid(l);
            self.cx.ends(l.ty)
        }
    }
    pub fn end_iterator(&mut self, place: Place, l: Lay) {
        if !self.ends(l) {
            return;
        }
        let place = self.settle(place, l);
        if let Place::Mem(at) = place
            && !self.b.dead()
        {
            let l = self.solid(l);
            let may_be_new = self.cx.is_boxed(l.ty) || is_unfinished(l.ty) || self.cx.machine(l.ty).starts_with_memory;
            self.leave_iterator(l, at, if may_be_new { Cc::Sge } else { Cc::Sgt });
        }
    }
    fn empties_what_is_ours(&self) -> bool {
        let f = &self.frames[self.fr];
        self.cx.roles.empties_by_and_by.contains(&f.def) && f.env != NO_ENV && self.envs[f.env as usize].ty == self.cx.lent_record()
    }
    fn end_what_never_started(&mut self, me: Addr, state_at: Addr, hl: Lay) -> Option<Block> {
        let from = self.b.fresh_block();
        self.enter_machine(me, hl, false);
        let mut found = false;
        for l in self.body().params.iter().copied() {
            let b = self.bind_of(l);
            if self.body().locals[l].kind != LocalKind::Param(Mode::Move) {
                continue;
            }
            if (self.frees_here() || self.empties_what_is_ours()) && self.cx.owns_in_place(b.lay.ty) || matches!(b.lay.ty.kind(), TyKind::Opaque(..)) && self.ends(b.lay) {
                self.let_go_of(b);
                found = true;
            }
        }
        self.finish_machine(state_at);
        found.then_some(from)
    }
    pub fn hold_no_iterator(&mut self, l: Lay, at: Addr) {
        if !l.ty.has(flags::OPAQUE) || !self.closes(l) && !self.ends(l) {
            return;
        }
        let l = self.solid(l);
        match &l.kind {
            Kind::Array { elem, count } => self.for_all(elem, *count, at, |s, item| s.hold_no_iterator(elem, item)),
            Kind::Struct(fields) if !matches!(l.ty.kind(), TyKind::Opaque(..)) => fields.iter().for_each(|f| self.hold_no_iterator(f.lay, at.add(f.off))),
            _ if matches!(l.ty.kind(), TyKind::Opaque(..)) => {
                let done = self.b.iconst(Type::I32, DONE);
                self.store(at.add(l.fields()[0].off), done);
            }
            _ => {}
        }
    }
    pub fn close_iterator(&mut self, ty: Ty, at: Addr) {
        let l = self.lay(ty);
        let l = self.solid(l);
        match &l.kind {
            Kind::Array { elem, count } => return self.for_all(elem, *count, at, |s, item| s.close_iterator(elem.ty, item)),
            Kind::Struct(fields) if !matches!(ty.kind(), TyKind::Opaque(..)) => {
                for f in fields {
                    if self.closes(f.lay) {
                        self.close_iterator(f.lay.ty, at.add(f.off));
                    }
                }
                return;
            }
            _ => {}
        }
        self.leave_iterator(l, at, Cc::Sgt);
    }
    fn leave_iterator(&mut self, l: Lay, at: Addr, when: Cc) {
        let state_at = at.add(l.fields()[0].off);
        let state = self.load(state_at, Type::I32);
        let zero = self.b.iconst(Type::I32, 0);
        let running = self.b.cmp(when, state, zero);
        let (leave, over) = (self.b.join(0), self.b.join(0));
        self.b.branch(running, leave, over, Hint::None);
        self.b.seal(leave);
        let bit = self.b.iconst(Type::I32, LEAVING);
        let state = self.b.bin(BinOp::Or, state, bit);
        self.store(state_at, state);
        self.call_next(Place::Mem(at), l, None);
        self.b.goto(over, &[]);
        self.b.seal(over);
    }
    fn for_all(&mut self, elem: Lay, count: u64, at: Addr, mut each: impl FnMut(&mut Self, Addr)) {
        let zero = self.b.size(0);
        let i = self.b.new_var(self.b.word(), zero);
        let over = self.b.join(0);
        self.b.loop_begin();
        let k = self.b.get(i);
        let all = self.b.size(count as i64);
        let more = self.b.cmp(Cc::Ult, k, all);
        let inside = self.b.join(0);
        self.b.branch(more, inside, over, Hint::None);
        self.b.seal(inside);
        let from = self.pointer(at);
        let item = self.b.addr(from, k, elem.stride(), 0);
        each(self, Addr::ptr(item));
        let one = self.b.size(1);
        let next = self.b.bin(BinOp::Add, k, one);
        self.b.set(i, next);
        self.b.loop_end();
        self.b.seal(over);
    }
    pub fn close_later(&mut self, p: Place, l: Lay) {
        if let Place::Mem(addr) = p
            && !self.b.dead()
            && (self.closes(l) || matches!(l.ty.kind(), TyKind::Opaque(..)) && self.ends(l))
        {
            self.defer(Action::Close { ty: l.ty, addr });
        }
    }
    pub fn close_bound(&mut self, locals: &[LocalId]) {
        for l in locals {
            let local = &self.body().locals[*l];
            if local.mutable && matches!(local.kind, LocalKind::Var) {
                let b = self.bind_of(*l);
                if self.closes(b.lay) {
                    self.close_later(b.place, b.lay);
                }
            }
        }
    }
    pub fn is_only_run_here(&self, p: Place) -> bool {
        let Place::Mem(a) = p else { return true };
        let f = &self.frames[self.fr];
        let owner = f.binds.first(|b| matches!(b.place, Place::Mem(x) if x.base == a.base && x.off == a.off)).map(|l| &f.body.locals[l]);
        a.temp || owner.is_some_and(|l| !l.mutable && matches!(l.kind, LocalKind::Var | LocalKind::Param(Mode::Move)))
    }

    pub fn build_iterator(&mut self, def: DefId, args: Tys, params: &[(Bind, Mode)], env: u32, lent: Option<EnvNode>, il: Lay) -> Place {
        let il = self.solid(il);
        self.tell_kept_iterator(il.ty, lent);
        let d = self.temp(il).kept();
        let machine = (!is_unfinished(il.ty) && !self.cx.is_boxed(il.ty)).then(|| self.cx.machine(il.ty));
        if !machine.as_ref().is_some_and(|m| m.stateless) {
            let zero = self.b.iconst(Type::I32, 0);
            self.store(d.add(il.fields()[0].off), zero);
        }
        for (i, (b, mode)) in params.iter().enumerate() {
            let (p, fl) = self.field(Place::Mem(d), il, 1 + i as u32);
            let Place::Mem(at) = p else { unreachable!() };
            let src = self.lend(b.place, b.lay);
            if fl.ty == b.lay.ty || *mode == Mode::Move || fl.n() == 2 {
                self.put(at, src, fl);
                continue;
            }
            let v = match src {
                Place::Mem(a) => self.pointer(a),
                _ => {
                    let is_changed = *mode == Mode::Mut && matches!(src, Place::Vars(_) | Place::Packed(..));
                    let t = if is_changed { self.lies_in_memory_for_the_call(src, b.lay) } else { self.in_temp(src, b.lay) };
                    self.pointer(t)
                }
            };
            self.store(at, v);
        }
        for (off, init) in machine.map_or(vec![], |m| m.init.clone()) {
            let v = match init {
                Init::Bits(op) => self.b.ins(op),
                Init::Field(ty, from) => self.load(d.add(from), ty),
            };
            self.store(d.add(off), v);
        }
        let n = self.cx.generic_count(def);
        let needs = self.cx.needs(def, args);
        for (i, s) in needs.iter().enumerate() {
            if args[n + i] == self.cx.lent_record() {
                let (p, l) = self.field(Place::Mem(d), il, (1 + params.len() + i) as u32);
                let Place::Mem(at) = p else { unreachable!() };
                self.lend_to_a_kept_one(at, l, lent);
                continue;
            }
            let mut e = env;
            while self.envs[e as usize].service != *s {
                e = self.envs[e as usize].parent;
            }
            let node = self.envs[e as usize];
            debug_assert_eq!(node.ty, args[n + i]);
            if let Some(a) = node.addr {
                let (p, _) = self.field(Place::Mem(d), il, (1 + params.len() + i) as u32);
                let Place::Mem(at) = p else { unreachable!() };
                let v = self.pointer(a);
                self.store(at, v);
            }
        }
        Place::Mem(Addr { temp: true, ..d })
    }
    pub fn lent_node(&mut self, lent: Option<EnvNode>) -> EnvNode {
        let (service, ty) = (self.cx.alloc_service(), self.cx.lent_record());
        if let Some(node) = lent.filter(|n| n.ty == ty) {
            return node;
        }
        let l = self.lay(ty);
        if lent.is_none() {
            let nothing = self.cx.global(dream_ir::Global { data: vec![0; l.size as usize], align_log2: l.align.trailing_zeros() as u8, writable: false, ..dream_ir::Global::default() });
            let at = self.b.ins(Inst::GlobalAddr(nothing, 0));
            return EnvNode { service, ty, addr: Some(Addr::ptr(at)), parent: NO_ENV, by: Provider::Caller };
        }
        let at = self.temp(l);
        self.lend_to_a_kept_one(at, l, lent);
        EnvNode { service, ty, addr: Some(at), parent: NO_ENV, by: Provider::Caller }
    }
    fn lend_to_a_kept_one(&mut self, to: Addr, l: Lay, lent: Option<EnvNode>) {
        let heap = lent.and_then(|n| Some((n.addr?, self.cx.allocator(n.ty)?)));
        if let Some((from, d)) = heap
            && d == self.cx.lang.lent
        {
            return self.copy(to, from, l, false);
        }
        let (at, kind) = match heap {
            Some((from, d)) if d == self.cx.lang.heap => (self.pointer(from), 0),
            Some((from, d)) if d == self.cx.lang.shared_heap => (self.pointer(from), 1),
            Some((from, d)) if d == self.cx.lang.heap_elsewhere => (self.pointer(from), 2),
            _ => (self.b.size(0), 0),
        };
        let (record, handler) = self.field(Place::Mem(to), l, 0);
        let kind = self.b.iconst(Type::I8, kind);
        for (i, v) in [at, kind].into_iter().enumerate() {
            let (p, l) = self.field(record, handler, i as u32);
            self.write(p, l, &[v]);
        }
    }
}

struct Step {
    block: Block,
    args: Vec<Value>,
    before: usize,
}
struct Chain {
    steps: Vec<Step>,
    insts: Vec<(dream_ir::InstId, Inst)>,
    walked: Vec<Block>,
}

const EAGER: usize = 12;

fn chain(f: &Function, from: Block, homes: &[(Value, u32)]) -> Chain {
    let mut c = Chain { steps: vec![], insts: vec![], walked: vec![] };
    let mut known: FxHashMap<Value, Value> = FxHashMap::default();
    let mut at = from;
    while !c.walked.contains(&at) {
        let d = &f.blocks[at];
        let ok = |i: &dream_ir::InstId| {
            let op = &f.insts[*i].op;
            op.is_pure() && !op.may_trap() && !op.may_ub() || homes.iter().any(|h| h.0 == f.insts[*i].first)
        };
        let Term::Jump(t) = d.term else { break };
        if !d.insts.iter().all(ok) || c.insts.len() + d.insts.len() > EAGER + homes.len() {
            break;
        }
        c.walked.push(at);
        for i in &d.insts {
            let mut op = f.insts[*i].op;
            visit_direct(&mut op, |o| *o = *known.get(o).unwrap_or(o));
            c.insts.push((*i, op));
        }
        let args: Vec<Value> = f.vals[t.args].iter().map(|v| *known.get(v).unwrap_or(v)).collect();
        for (p, a) in f.blocks[t.block].params.iter().zip(&args) {
            known.insert(*p, *a);
        }
        c.steps.push(Step { block: t.block, args, before: c.insts.len() });
        at = t.block;
    }
    c
}

struct Rotation<'r> {
    state: i32,
    me: Value,
    homes: &'r [(Value, u32)],
    size: &'r mut u64,
    align: &'r mut u32,
    stays_apart: &'r dyn Fn(usize) -> bool,
}
impl Rotation<'_> {
    fn rotate(&mut self, f: &mut Function, tracked: &mut [Block]) -> Vec<(u32, Init)> {
        let first = chain(f, tracked[0], self.homes);
        let chains: Vec<Option<Chain>> = tracked[1..].chunks(2).enumerate().map(|(k, c)| (c[0].is_some() && !(self.stays_apart)(k)).then(|| chain(f, c[1], &[]))).collect();
        let shared = |c: &Chain| c.steps.iter().find(|s| first.steps.iter().any(|x| x.block == s.block)).map(|s| s.block);
        let Some(head) = chains.iter().flatten().find_map(shared) else { return vec![] };
        let entry = first.steps.iter().find(|s| s.block == head).unwrap();
        let mut inits = vec![];
        for v in &entry.args {
            let i = match (self.homes.iter().find(|h| h.0 == *v), f.def_inst(*v)) {
                (Some(h), _) => Init::Field(f.ty(*v), h.1),
                (_, Some(op @ (Inst::Iconst(..) | Inst::Fconst(..)))) => Init::Bits(op),
                _ => return vec![],
            };
            inits.push(i);
        }
        let before = first.steps.iter().position(|s| s.block == head).unwrap() + 1;
        if !self.hoist(f, &first.walked[..before]) {
            return vec![];
        }
        let mut cells = vec![];
        for v in &entry.args {
            let w = f.ty(*v).bytes();
            *self.size = self.size.div_ceil(w as u64) * w as u64;
            *self.align = (*self.align).max(w);
            cells.push(*self.size as u32);
            *self.size += w as u64;
        }
        let resume = f.add_block();
        let mut loads = vec![];
        for (v, at) in entry.args.iter().zip(&cells) {
            let ty = f.ty(*v);
            loads.push(self.append(f, resume, Inst::Load(ty, self.me, *at as i32, Mem::natural(ty).with(Mem::DEREF))));
        }
        let args = f.vals.extend(loads);
        f.blocks[resume].term = Term::Jump(Target { block: head, args });
        let mut merged = vec![0i64];
        for (k, c) in chains.iter().enumerate() {
            let Some(step) = c.as_ref().and_then(|c| c.steps.iter().find(|s| s.block == head)) else { continue };
            let from = tracked[1 + 2 * k];
            let mut made: FxHashMap<Value, Value> = FxHashMap::default();
            if let Some(at) = f.blocks[from].insts.iter().rposition(|i| matches!(f.insts[*i].op, Inst::Store(_, p, off, _) if p == self.me && off == self.state)) {
                f.blocks[from].insts.remove(at);
            }
            for (i, op) in &c.as_ref().unwrap().insts[..step.before] {
                let mut op = *op;
                visit_direct(&mut op, |o| *o = *made.get(o).unwrap_or(o));
                let old = f.insts[*i].first;
                let new = self.append(f, from, op);
                made.insert(old, new);
            }
            for (v, at) in step.args.iter().zip(&cells) {
                let v = *made.get(v).unwrap_or(v);
                let op = Inst::Store(v, self.me, *at as i32, Mem::natural(f.ty(v)));
                self.append(f, from, op);
            }
            let zero = self.append(f, from, Inst::Iconst(Type::I32, 0));
            self.append(f, from, Inst::Store(zero, self.me, self.state, Mem::natural(Type::I32)));
            merged.push(k as i64 + 1);
            tracked[1 + 2 * k] = Block::NONE;
            tracked[2 + 2 * k] = Block::NONE;
        }
        let Term::Switch { val, cases, default } = f.blocks[Function::ENTRY].term else { unreachable!() };
        let to = Target { block: resume, args: List::EMPTY };
        let left: Vec<(i64, Target)> = std::iter::once((0, to)).chain(f.cases[cases].iter().copied().filter(|c| !merged.contains(&c.0))).collect();
        let cases = f.cases.extend(left);
        f.blocks[Function::ENTRY].term = Term::Switch { val, cases, default };
        cells.into_iter().zip(inits).collect()
    }
    fn append(&self, f: &mut Function, b: Block, op: Inst) -> Value {
        let tys = f.result_types(&op).unwrap();
        let i = f.make_inst(op, tys.as_slice(), dream_base::Span::NONE);
        f.blocks[b].insts.push(i);
        f.insts[i].first
    }
    fn hoist(&self, f: &mut Function, blocks: &[Block]) -> bool {
        let stays = |i: dream_ir::InstId| matches!(f.insts[i].op, Inst::Iconst(..) | Inst::Fconst(..) | Inst::Vconst(..) | Inst::GlobalAddr(..)) || self.homes.iter().any(|h| h.0 == f.insts[i].first);
        let inside = |v: Value| match f.values[v].def {
            Def::Param(b, _) => blocks.contains(&b),
            Def::Inst(i, _) => blocks.iter().any(|b| f.blocks[*b].insts.contains(&i)) && !stays(i),
        };
        let mut escapes = false;
        for (b, d) in f.blocks.iter_enumerated().filter(|(b, _)| !blocks.contains(b)) {
            let mut check = |v: Value| escapes |= v.is_some() && inside(v);
            d.insts.iter().for_each(|i| f.operands(&f.insts[*i].op, &mut check));
            f.term_operands(&f.blocks[b].term, &mut check);
        }
        if escapes {
            return false;
        }
        let moved: Vec<_> = blocks.iter().flat_map(|b| &f.blocks[*b].insts).copied().filter(|i| stays(*i)).collect();
        f.blocks[Function::ENTRY].insts.extend(moved);
        blocks.iter().for_each(|b| f.blocks[*b].insts.clear());
        true
    }
}

fn pure_copy(f: &Function, v: Value, me: Value, homes: &FxHashMap<Value, u32>, depth: u32) -> bool {
    if v == me || homes.contains_key(&v) {
        return true;
    }
    let Def::Inst(i, _) = f.values[v].def else { return false };
    match f.insts[i].op {
        Inst::Iconst(..) | Inst::Fconst(..) | Inst::Vconst(..) | Inst::GlobalAddr(..) | Inst::FuncAddr(_) | Inst::SlotAddr(..) | Inst::ThreadPtr => true,
        Inst::Addr { base, index, .. } if depth < 4 => pure_copy(f, base, me, homes, depth + 1) && (index.is_none() || pure_copy(f, index, me, homes, depth + 1)),
        _ => false,
    }
}

struct Split<'s> {
    f: Function,
    me: Value,
    homes: &'s FxHashMap<Value, u32>,
    saved: FxHashMap<Value, u32>,
}
impl Split<'_> {
    fn insert(&mut self, out: &mut Vec<dream_ir::InstId>, op: Inst) -> Value {
        let tys = self.f.result_types(&op).unwrap();
        let i = self.f.make_inst(op, tys.as_slice(), dream_base::Span::NONE);
        out.push(i);
        self.f.insts[i].first
    }
    fn reload(&mut self, out: &mut Vec<dream_ir::InstId>, v: Value, made: &mut FxHashMap<Value, Value>) -> Value {
        if v == self.me || v.is_none() {
            return v;
        }
        if let Some(r) = made.get(&v) {
            return *r;
        }
        let r = if let Some(off) = self.saved.get(&v).or(self.homes.get(&v)) {
            let ty = self.f.ty(v);
            let op = Inst::Load(ty, self.me, *off as i32, Mem::natural(ty).with(Mem::DEREF));
            self.insert(out, op)
        } else {
            let Def::Inst(i, _) = self.f.values[v].def else { unreachable!() };
            let mut op = self.f.insts[i].op;
            let mut inner = vec![];
            visit_direct(&mut op, |o| inner.push(*o));
            let fresh: Vec<Value> = inner.iter().map(|o| self.reload(out, *o, made)).collect();
            let mut k = 0;
            visit_direct(&mut op, |o| {
                *o = fresh[k];
                k += 1;
            });
            self.insert(out, op)
        };
        made.insert(v, r);
        r
    }
}

fn split(f: Function, pairs: &[(Block, Block)], homes: &[(Value, u32)], me: Value, size: u64, align: u32) -> (Function, u64, u32) {
    let homes: FxHashMap<Value, u32> = homes.iter().copied().collect();
    let n = f.blocks.len();
    let mut succ: Vec<Vec<Block>> = vec![vec![]; n];
    for (b, d) in f.blocks.iter_enumerated() {
        if b != Function::ENTRY {
            successors(&f, &d.term, |t| succ[b.0 as usize].push(t.block));
        }
    }
    pairs.iter().for_each(|(from, to)| succ[from.0 as usize].push(*to));
    let nv = f.values.len();
    let is_entry_param = |v: Value| matches!(f.values[v].def, Def::Param(b, _) if b == Function::ENTRY);
    let mut gen_: Vec<BitSet> = (0..n).map(|_| BitSet::new(nv)).collect();
    let mut kill: Vec<BitSet> = (0..n).map(|_| BitSet::new(nv)).collect();
    for (b, d) in f.blocks.iter_enumerated() {
        let (g, k) = (&mut gen_[b.0 as usize], &mut kill[b.0 as usize]);
        d.params.iter().for_each(|p| {
            k.insert(p.0 as usize);
        });
        let mut used = |v: Value, k: &BitSet| {
            if v.is_some() && !k.contains(v.0 as usize) && !is_entry_param(v) {
                g.insert(v.0 as usize);
            }
        };
        for i in &d.insts {
            f.operands(&f.insts[*i].op, |v| used(v, k));
            f.insts[*i].results().for_each(|r| {
                k.insert(r.0 as usize);
            });
        }
        f.term_operands(&d.term, |v| used(v, k));
    }
    let mut live = gen_;
    let mut changed = true;
    while changed {
        changed = false;
        for b in (0..n).rev() {
            for s in succ[b].clone() {
                if s.0 as usize == b {
                    continue;
                }
                let mut add = live[s.0 as usize].clone();
                add.subtract(&kill[b]);
                changed |= live[b].union_with(&add);
            }
        }
    }

    let mut crossing = BitSet::new(nv);
    for (_, r) in pairs {
        crossing.union_with(&live[r.0 as usize]);
    }
    let cross: Vec<Value> = crossing.iter().map(|v| Value(v as u32)).collect();
    let mut store: Vec<Value> = vec![];
    for v in &cross {
        if !pure_copy(&f, *v, me, &homes, 0) {
            store.push(*v);
        }
    }

    let framed = framed_slots(&f, pairs, &succ);
    let (mut size, mut align) = (size, align);
    let mut slot_at: FxHashMap<Slot, u32> = FxHashMap::default();
    for s in framed {
        let d = f.slots[s];
        let a = 1u64 << d.align_log2;
        size = size.div_ceil(a) * a;
        slot_at.insert(s, size as u32);
        size += d.size as u64;
        align = align.max(a as u32);
    }

    let def_block = |v: Value| match f.values[v].def {
        Def::Param(b, _) => b,
        Def::Inst(i, _) => f.blocks.iter_enumerated().find(|(_, d)| d.insts.contains(&i)).map(|(b, _)| b).unwrap(),
    };
    let home_block: Vec<Block> = store.iter().map(|v| def_block(*v)).collect();
    let present = |k: usize, b: usize| home_block[k].0 as usize == b || live[b].contains(store[k].0 as usize);
    let mut order: Vec<usize> = (0..store.len()).collect();
    order.sort_by_key(|k| std::cmp::Reverse(f.ty(store[*k]).bytes()));
    let mut cells: Vec<(u32, u32, Vec<usize>)> = vec![];
    let mut saved: FxHashMap<Value, u32> = FxHashMap::default();
    for k in order {
        let w = f.ty(store[k]).bytes();
        let clash = |o: usize| (0..n).any(|b| present(k, b) && present(o, b));
        let cell = match cells.iter().position(|c| c.1 == w && !c.2.iter().any(|o| clash(*o))) {
            Some(c) => c,
            None => {
                size = size.div_ceil(w as u64) * w as u64;
                align = align.max(w);
                cells.push((size as u32, w, vec![]));
                size += w as u64;
                cells.len() - 1
            }
        };
        cells[cell].2.push(k);
        saved.insert(store[k], cells[cell].0);
    }

    let mut s = Split { f, me, homes: &homes, saved };
    let mut reloads: FxHashMap<(Block, Value), Value> = FxHashMap::default();
    for (_, r) in pairs {
        let mut insts = vec![];
        let mut made = FxHashMap::default();
        let wanted: Vec<Value> = cross.iter().copied().filter(|v| live[r.0 as usize].contains(v.0 as usize)).collect();
        for v in wanted {
            let x = s.reload(&mut insts, v, &mut made);
            reloads.insert((*r, v), x);
        }
        let old = std::mem::take(&mut s.f.blocks[*r].insts);
        insts.extend(old);
        s.f.blocks[*r].insts = insts;
    }
    for (k, v) in store.iter().enumerate() {
        let off = s.saved[v] as i32;
        let ty = s.f.ty(*v);
        let i = s.f.make_inst(Inst::Store(*v, me, off, Mem::natural(ty)), &[], dream_base::Span::NONE);
        let at = match s.f.values[*v].def {
            Def::Param(..) => 0,
            Def::Inst(d, _) => s.f.blocks[home_block[k]].insts.iter().position(|x| *x == d).unwrap() + 1,
        };
        s.f.blocks[home_block[k]].insts.insert(at, i);
    }
    let mut f = s.f;
    let defs: Vec<Block> = cross.iter().map(|v| match f.values[*v].def {
        Def::Param(b, _) => b,
        Def::Inst(i, _) => f.blocks.iter_enumerated().find(|(_, d)| d.insts.contains(&i)).map(|(b, _)| b).unwrap(),
    }).collect();
    rename(&mut f, &cross, &defs, &live, &reloads);
    for i in 0..f.insts.len() as u32 {
        let i = dream_ir::InstId(i);
        if let Inst::SlotAddr(s, off) = f.insts[i].op
            && let Some(at) = slot_at.get(&s)
        {
            f.insts[i].op = Inst::Addr { base: me, index: Value::NONE, scale: 1, disp: *at as i32 + off };
        }
    }
    crate::finish::drop_slots(&mut f);
    let size = size.div_ceil(align as u64) * align as u64;
    (f, size, align)
}

fn framed_slots(f: &Function, pairs: &[(Block, Block)], succ: &[Vec<Block>]) -> Vec<Slot> {
    let n = f.blocks.len();
    let mut owner: FxHashMap<Value, Slot> = FxHashMap::default();
    let mut touch: Vec<BitSet> = vec![BitSet::new(n); f.slots.len()];
    let mut escaped = BitSet::new(f.slots.len());
    for (b, d) in f.blocks.iter_enumerated() {
        for i in &d.insts {
            let node = f.insts[*i];
            if let Inst::SlotAddr(s, _) = node.op {
                owner.insert(node.first, s);
                touch[s.0 as usize].insert(b.0 as usize);
                continue;
            }
            let based = match node.op {
                Inst::Addr { base, index, .. } if index.is_none() || !owner.contains_key(&index) => owner.get(&base).copied(),
                _ => None,
            };
            if let Some(s) = based {
                owner.insert(node.first, s);
            }
            let stored = matches!(node.op, Inst::Store(v, ..) if owner.contains_key(&v));
            let direct = based.is_some() || !stored && matches!(node.op, Inst::Load(..) | Inst::Store(..) | Inst::MemCopy(..) | Inst::MemMove(..) | Inst::MemSet(..) | Inst::MemEq(..) | Inst::MemCmp(..));
            f.operands(&node.op, |v| {
                if let Some(s) = owner.get(&v) {
                    touch[s.0 as usize].insert(b.0 as usize);
                    if !direct {
                        escaped.insert(s.0 as usize);
                    }
                }
            });
        }
        f.term_operands(&d.term, |v| {
            if let Some(s) = owner.get(&v) {
                touch[s.0 as usize].insert(b.0 as usize);
                escaped.insert(s.0 as usize);
            }
        });
    }
    let mut preds: Vec<Vec<Block>> = vec![vec![]; n];
    for (b, s) in succ.iter().enumerate() {
        s.iter().for_each(|t| preds[t.0 as usize].push(Block(b as u32)));
    }
    let flood = |from: Block, edges: &[Vec<Block>]| {
        let mut seen = BitSet::new(n);
        let mut work = vec![from];
        seen.insert(from.0 as usize);
        while let Some(b) = work.pop() {
            for t in &edges[b.0 as usize] {
                if seen.insert(t.0 as usize) {
                    work.push(*t);
                }
            }
        }
        seen
    };
    let mut out = BitSet::new(f.slots.len());
    for (from, to) in pairs {
        let (before, after) = (flood(*from, &preds), flood(*to, succ));
        for s in 0..f.slots.len() {
            let hits = |r: &BitSet| touch[s].iter().any(|b| r.contains(b));
            if hits(&before) && (escaped.contains(s) || hits(&after)) {
                out.insert(s);
            }
        }
    }
    out.iter().map(|s| Slot(s as u32)).collect()
}

fn rename(f: &mut Function, cross: &[Value], defs: &[Block], live: &[BitSet], reloads: &FxHashMap<(Block, Value), Value>) {
    let n = live.len();
    let mut preds: Vec<Vec<Block>> = vec![vec![]; n];
    for b in 1..n {
        successors(f, &f.blocks[Block(b as u32)].term.clone(), |t| preds[t.block.0 as usize].push(Block(b as u32)));
    }
    let mut incoming: Vec<FxHashMap<Value, Value>> = vec![FxHashMap::default(); n];
    let mut added: Vec<Vec<(Value, Value)>> = vec![vec![]; n];
    for v in cross {
        for b in 1..n {
            if !live[b].contains(v.0 as usize) {
                continue;
            }
            let block = Block(b as u32);
            if let Some(r) = reloads.get(&(block, *v)) {
                incoming[b].insert(*v, *r);
            } else if preds[b].len() != 1 {
                let p = f.add_param(block, f.ty(*v));
                incoming[b].insert(*v, p);
                added[b].push((*v, p));
            }
        }
    }
    let at_end = |incoming: &[FxHashMap<Value, Value>], v: Value, d: Block, mut b: Block| loop {
        if b == d {
            return v;
        }
        if let Some(x) = incoming[b.0 as usize].get(&v) {
            return *x;
        }
        b = preds[b.0 as usize][0];
    };
    let def_of: FxHashMap<Value, Block> = cross.iter().copied().zip(defs.iter().copied()).collect();
    let mut forward: FxHashMap<Value, Value> = FxHashMap::default();
    let look = |forward: &FxHashMap<Value, Value>, mut v: Value| {
        while let Some(x) = forward.get(&v) {
            v = *x;
        }
        v
    };
    let mut again = true;
    while again {
        again = false;
        for b in 1..n {
            for (v, p) in &added[b] {
                if forward.contains_key(p) {
                    continue;
                }
                let mut one = Value::NONE;
                let mut many = false;
                for q in &preds[b] {
                    let x = look(&forward, at_end(&incoming, *v, def_of[v], *q));
                    if x != *p && x != one {
                        many |= one.is_some();
                        one = x;
                    }
                }
                if !many && one.is_some() {
                    forward.insert(*p, one);
                    again = true;
                }
            }
        }
    }
    for b in 0..n {
        let block = Block(b as u32);
        let here = |v: Value| match def_of.get(&v) {
            Some(d) if *d != block && b != 0 => look(&forward, at_end(&incoming, v, *d, block)),
            _ => v,
        };
        let insts = f.blocks[block].insts.clone();
        for i in insts {
            f.map_operands(i, here);
        }
        f.map_term_operands(block, here);
        extend_targets(f, block, |t| added[t.0 as usize].iter().filter(|(_, p)| !forward.contains_key(p)).map(|(v, _)| if b == 0 { *v } else { look(&forward, at_end(&incoming, *v, def_of[v], block)) }).collect());
    }
    for b in 1..n {
        let block = Block(b as u32);
        if added[b].iter().any(|(_, p)| forward.contains_key(p)) {
            let kept: Vec<Value> = f.blocks[block].params.iter().copied().filter(|p| !forward.contains_key(p)).collect();
            for (k, p) in kept.iter().enumerate() {
                f.values[*p].def = Def::Param(block, k as u32);
            }
            f.blocks[block].params = kept;
        }
    }
}
fn extend_targets(f: &mut Function, b: Block, extra: impl Fn(Block) -> Vec<Value>) {
    let grow = |f: &mut Function, t: Target| {
        let more = extra(t.block);
        if more.is_empty() {
            return t;
        }
        let mut v = f.vals[t.args].to_vec();
        v.extend(more);
        Target { block: t.block, args: f.vals.extend(v) }
    };
    let new = match f.blocks[b].term {
        Term::Jump(t) => Term::Jump(grow(f, t)),
        Term::Br { cond, then, els, hint } => Term::Br { cond, then: grow(f, then), els: grow(f, els), hint },
        Term::Switch { val, cases, default } => {
            let list: Vec<(i64, Target)> = f.cases[cases].to_vec().into_iter().map(|(k, t)| (k, grow(f, t))).collect();
            Term::Switch { val, cases: f.cases.extend(list), default: grow(f, default) }
        }
        Term::Invoke { callee, args, ok, err } => Term::Invoke { callee, args, ok: grow(f, ok), err: grow(f, err) },
        t => t,
    };
    f.blocks[b].term = new;
}
