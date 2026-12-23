use crate::call::Operand;
use crate::cx::{InstKey, Part, Returning};
use crate::fx::*;
use crate::layout::{Kind, Lay};
use crate::scan::Until;
use crate::ssa::*;
use crate::turns::Owns;
use dream_borrow::Homes;
use dream_ir::{Callee as Target, Cc, Hint, Inst, Mem, Type, Value};
use dream_thir::*;
use std::sync::Arc;

const LEAST_ADDRESS: i64 = 4096;

impl<'a, 'c: 'a> Fx<'a, 'c> {
    pub fn frees_all(&self) -> bool {
        self.cx.opts.returning != Returning::Never && self.current_alloc().is_some_and(|record| self.cx.is_heap(record))
    }
    fn frees_here(&self) -> bool {
        let f = &self.frames[self.fr];
        self.frees_all() && f.info.plain && !self.cx.p.is_trusted(f.def) && !self.cx.manages.contains(&f.def)
    }
    pub fn dies(&mut self, l: LocalId) -> bool {
        let f = &self.frames[self.fr];
        let local = &self.body().locals[l];
        if !matches!(local.kind, LocalKind::Var | LocalKind::Param(Mode::Move)) || f.info.lasting.contains(l.0 as usize) || !self.frees_here() {
            return false;
        }
        let ty = self.mono(local.ty);
        let is_captured = || self.body().closures.iter().any(|c| c.captures.iter().any(|x| x.local == l));
        self.cx.owns(ty) != Owns::Nothing && self.homes_here().as_ref().as_ref().is_some_and(|h| h.dies(l) && !(h.may_be_away(l) && is_captured()))
    }
    pub fn homes_here(&self) -> Arc<Option<Homes>> {
        self.cx.homes(self.frames[self.fr].def)
    }
    pub fn defer_drop(&mut self, l: LocalId, is_set: bool) {
        self.frames[self.fr].alive.remove(&l);
        if self.frees_here() && self.homes_here().as_ref().as_ref().is_some_and(|h| h.may_be_away(l)) {
            let is_set = self.b.iconst(Type::B1, is_set as i64);
            let alive = self.b.new_var(Type::B1, is_set);
            self.frames[self.fr].alive.insert(l, alive);
        }
        self.defer(Action::Drop(l));
    }
    pub fn note_alive(&mut self, l: LocalId, is_alive: bool) {
        if let Some(alive) = self.frames[self.fr].alive.get(&l).copied() {
            let now = self.b.iconst(Type::B1, is_alive as i64);
            self.b.set(alive, now);
        }
    }
    pub fn note_taken(&mut self, l: LocalId, e: ExprId) {
        if !self.frames[self.fr].alive.is_empty() && self.homes_here().as_ref().as_ref().is_some_and(|h| h.takes_away(e)) {
            self.note_alive(l, false);
        }
    }
    pub fn if_alive(&mut self, l: LocalId, run: impl FnOnce(&mut Self)) {
        let Some(alive) = self.frames[self.fr].alive.get(&l).copied() else { return run(self) };
        let (yes, after) = (self.b.join(0), self.b.join(0));
        let is_alive = self.b.get(alive);
        self.b.branch(is_alive, yes, after, Hint::None);
        self.b.seal(yes);
        if !self.b.dead() {
            run(self);
        }
        self.b.goto(after, &[]);
        self.b.seal(after);
    }
    pub fn dying(&mut self, pat: PatId) -> Vec<LocalId> {
        if !self.frees_here() {
            return vec![];
        }
        let mut found = vec![];
        self.pattern_locals(pat, &mut found);
        found.retain(|l| self.dies(*l));
        found
    }
    pub fn loose_whole(&self, e: ExprId) -> Option<Until> {
        let info = &self.frames[self.fr].info;
        info.loose_whole.get(&e).or_else(|| info.loose.get(&e)).copied().or_else(|| (self.held == (self.fr, e)).then_some(Until::EndOfBlock))
    }
    pub fn is_ours(&mut self, e: ExprId, lay: Lay) -> bool {
        self.frees_here() && self.cx.owns(lay.ty) != Owns::Nothing && self.cx.homes(self.frames[self.fr].def).as_ref().as_ref().is_some_and(|h| h.is_ours(e))
    }
    pub fn eval_owning(&mut self, params: &[LocalId], e: ExprId, dst: Option<Addr>) -> Place {
        let owned = if self.frees_here() { params.iter().copied().filter(|l| self.dies(*l)).collect() } else { vec![] };
        let l = self.lay_of(e);
        self.while_owned(owned, l, dst, |s, d| s.eval_turn(e, d))
    }
    pub fn eval_closure(&mut self, c: &Closure, dst: Option<Addr>) -> Place {
        let params: Vec<LocalId> = c.params.iter().map(|p| p.local).collect();
        self.eval_owning(&params, c.body, dst)
    }
    pub fn held_by_condition(&mut self, cond: ExprId) -> Vec<LocalId> {
        match self.kind(cond) {
            ExprKind::Is(_, pat) => self.dying(pat),
            ExprKind::Logic(LogicOp::And, x, y) => {
                let mut held = self.held_by_condition(x);
                held.extend(self.held_by_condition(y));
                held
            }
            _ => vec![],
        }
    }
    pub fn freeing(&mut self, def: DefId, targs: Tys, args: &[Arg]) -> DefId {
        let Some(freeing) = self.cx.freeing.get(&def).copied() else { return def };
        let owns = targs.iter().any(|t| self.cx.owns(*t) != Owns::Nothing);
        let frees = owns && self.frees_here() && self.cx.homes(self.frames[self.fr].def).as_ref().as_ref().is_some_and(|h| h.is_ours(args[0].value));
        if frees { freeing } else { def }
    }
    pub fn while_owned(&mut self, owned: Vec<LocalId>, l: Lay, dst: Option<Addr>, run: impl FnOnce(&mut Self, Option<Addr>) -> Place) -> Place {
        if owned.is_empty() || self.b.dead() {
            return run(self, dst);
        }
        let depth = self.scopes.len();
        let d = self.error_dst(l, dst);
        owned.into_iter().for_each(|l| self.defer_drop(l, true));
        let mut r = run(self, d);
        if !self.b.dead() {
            r = self.settle(r, l);
            if l.ssa && !matches!(r, Place::Mem(_)) {
                r = Place::Val(self.read(r, l));
            }
        }
        self.close_scopes(depth);
        if self.b.dead() { self.dead_place(l) } else { r }
    }
    pub fn dispose_of(&mut self, place: Place, lay: Lay) {
        if self.cx.owns(lay.ty) == Owns::Nested {
            return self.hand_to(self.cx.lang.dispose_apart, intern_tys(&[lay.ty]), place, lay);
        }
        self.dispose(place, lay);
    }
    fn hand_to(&mut self, def: DefId, args: Tys, place: Place, lay: Lay) {
        let (unit, out, mode) = (self.lay(Ty::UNIT), self.frames[self.fr].out, self.cx.p.sig(def).params[0].mode);
        self.call_def(def, args, vec![Operand { place, lay, mode }], unit, None, out);
    }
    pub fn dispose_in_place(&mut self, place: Place, lay: Lay) {
        let TyKind::Closure(d, ..) = lay.ty.kind() else { return self.dispose(place, lay) };
        if d.is_none() || !self.frees_all() || !self.cx.owns_in_place(lay.ty) {
            return;
        }
        for k in 0..lay.fields().len() as u32 {
            let (place, lay) = self.field(place, lay, k);
            self.dispose_in_place(place, lay);
        }
    }
    pub fn dispose(&mut self, place: Place, lay: Lay) {
        if self.b.dead() || !self.frees_all() || self.cx.owns(lay.ty) == Owns::Nothing {
            return;
        }
        let lang = &self.cx.lang;
        match lay.ty.kind() {
            TyKind::Tuple(_) => self.dispose_fields(place, lay),
            TyKind::Array(x, n) => {
                let slice = self.lay(Ty::slice(x));
                let Place::Mem(at) = self.settle(place, lay) else { return };
                let (at, n) = (self.pointer(at), self.b.size(n.as_const().unwrap_or(0) as i64));
                self.hand_to(lang.slice_dispose, intern_tys(&[x]), Place::Val(Vals::of(&[at, n])), slice);
            }
            TyKind::Fn(f) if f.kind == FnKind::Owned => self.dispose_callback(place, lay),
            TyKind::Adt(d, args) => {
                let is_flat = args.iter().all(|t| self.cx.owns(*t) == Owns::Nothing);
                let whole = [(lang.vec, lang.vec_drop, lang.vec_dispose), (lang.map, lang.map_drop, lang.map_dispose), (lang.deque, lang.deque_drop, lang.deque_dispose)];
                if let Some((_, drop, dispose)) = whole.into_iter().find(|w| w.0 == d) {
                    return self.hand_to(if is_flat { drop } else { dispose }, args, place, lay);
                }
                let Some(adt) = self.cx.p.adts.get(&d) else { return };
                if d != lang.string && self.cx.p.is_trusted(d) || adt.linear {
                    return;
                }
                if adt.is_enum { self.dispose_variants(place, lay) } else { self.dispose_fields(place, lay) }
            }
            _ => {}
        }
    }
    pub fn allocate_owned(&mut self, disposal: InstKey, l: Lay) -> Value {
        let l = self.solid(l);
        let (before, align) = self.before_captures(l);
        let whole = self.allocate_bytes(before + l.size, align);
        if self.b.dead() {
            return whole;
        }
        let (f, _) = self.cx.inst(disposal);
        let code = self.b.ins(Inst::FuncAddr(f));
        let word = self.b.pointer();
        self.b.store(code, whole, before as i32 - word.bytes() as i32, Mem::natural(word));
        self.pointer(Addr::ptr(whole).add(before as u32))
    }
    fn before_captures(&self, l: Lay) -> (u64, u32) {
        let align = l.align.max(self.b.pointer().bytes());
        (align as u64, align)
    }
    fn dispose_callback(&mut self, place: Place, lay: Lay) {
        let captures = self.read(place, lay)[1];
        let at = self.b.number_of(captures);
        let least = self.b.iconst(self.b.word(), LEAST_ADDRESS);
        let (yes, after) = (self.b.join(0), self.b.join(0));
        let is_kept = self.b.cmp(Cc::Ult, at, least);
        self.b.branch(is_kept, after, yes, Hint::None);
        self.b.seal(yes);
        let word = self.b.pointer();
        let code = self.b.load(word, captures, -(word.bytes() as i32), Mem::natural(word));
        let key = InstKey { def: DefId::NONE, part: Part::Disposal(0), args: &[] };
        let abi = crate::abi::of(self.cx, key);
        let sig = self.local_sig(&abi.sig);
        let heap = self.env_find(self.cx.heap_record().0).addr;
        let mut given = vec![captures];
        given.extend(heap.map(|a| self.pointer(a)));
        if abi.handlers[0].at == Some(0) {
            given.reverse();
        }
        self.b.call(Target::Indirect(code, sig), &given, &[]);
        self.b.goto(after, &[]);
        self.b.seal(after);
    }
    pub fn disposal(&mut self, key: InstKey, id: u32) {
        let env = self.handler_params();
        let frame = self.part_frame(key.def, key.args);
        self.go(frame);
        self.frames[self.fr].env = env;
        let held = self.cx.held_in_closure(key.def, id, key.args);
        self.frames[self.fr].held.borrow_mut().extend(held);
        let l = self.lay(Ty::new(TyKind::Closure(key.def, id, key.args)));
        let captures = self.b.param(self.abi.params[0].at as usize);
        for i in 0..self.body().closures[ClosureId(id)].captures.len() as u32 {
            let (place, lay) = self.field(Place::Mem(Addr::ptr(captures)), l, i);
            self.dispose(place, lay);
        }
        let l = self.solid(l);
        let (before, align) = self.before_captures(l);
        let whole = self.pointer(Addr { off: -(before as i32), ..Addr::ptr(captures) });
        self.free_bytes(whole, before + l.size, align);
        self.b.ret(&[]);
    }
    fn dispose_fields(&mut self, place: Place, lay: Lay) {
        for k in 0..lay.fields().len() as u32 {
            let (place, lay) = self.field(place, lay, k);
            self.dispose(place, lay);
        }
    }
    fn dispose_variants(&mut self, place: Place, lay: Lay) {
        let Kind::Enum { variants, .. } = &lay.kind else { return };
        let owning: Vec<(u32, JoinId)> = variants.iter().enumerate().filter(|(_, v)| !v.absent && v.fields.iter().any(|f| self.cx.owns(f.lay.ty) != Owns::Nothing)).map(|(v, _)| (v as u32, self.b.join(0))).collect();
        if owning.is_empty() {
            return;
        }
        let after = self.b.join(0);
        self.switch_variant(place, lay, &owning, Some(after));
        for (v, at) in owning {
            self.b.seal(at);
            for i in 0..lay.variant(v).fields.len() as u32 {
                let (place, lay) = self.variant_field(place, lay, v, i);
                self.dispose(place, lay);
            }
            self.b.goto(after, &[]);
        }
        self.b.seal(after);
    }
}
