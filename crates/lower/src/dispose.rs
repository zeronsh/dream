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
        self.frees_all() && f.info.plain && !self.cx.p.frees_by_hand(f.def) && !self.cx.manages.contains(&f.def)
    }
    pub fn holds_parts(&mut self, l: Lay) -> bool {
        self.frees_here() && self.cx.owns(l.ty) != Owns::Nothing
    }
    pub fn dies(&mut self, l: LocalId) -> bool {
        !self.stays_until_the_end(l) && self.may_die(l)
    }
    fn stays_until_the_end(&self, l: LocalId) -> bool {
        !self.cx.opts.leaks && self.frames[self.fr].info.lasting.contains(l.0 as usize)
    }
    pub fn may_die(&mut self, l: LocalId) -> bool {
        let local = &self.body().locals[l];
        if !matches!(local.kind, LocalKind::Var | LocalKind::Param(Mode::Move)) || !self.frees_here() {
            return false;
        }
        let ty = self.mono(local.ty);
        self.cx.owns(ty) != Owns::Nothing && self.homes_here().as_ref().as_ref().is_some_and(|h| h.dies(l))
    }
    pub fn homes_here(&self) -> Arc<Option<Homes>> {
        self.cx.homes(self.frames[self.fr].def)
    }
    pub fn defer_drop(&mut self, l: LocalId, is_set: bool) {
        match self.frames[self.fr].awaited.iter().position(|x| *x == l) {
            Some(k) => _ = self.frames[self.fr].awaited.swap_remove(k),
            None => self.follow(l, is_set),
        }
        self.defer(Action::Drop(l));
    }
    pub fn await_held(&mut self, cond: ExprId) {
        if cond.is_none() {
            return;
        }
        for l in self.held_by_condition(cond) {
            self.follow(l, false);
            self.frames[self.fr].awaited.push(l);
        }
    }
    pub fn awaited_in(&mut self, cond: ExprId) -> Vec<LocalId> {
        if cond.is_none() || self.frames[self.fr].awaited.is_empty() {
            return vec![];
        }
        let mut held = self.held_by_condition(cond);
        held.retain(|l| self.frames[self.fr].awaited.contains(l));
        held
    }
    pub fn cond_beside(&mut self, held: Vec<LocalId>, e: ExprId, t: JoinId, f: JoinId) {
        let (depth, no) = (self.scopes.len(), self.b.join(0));
        held.iter().for_each(|l| self.defer(Action::Drop(*l)));
        self.cond(e, t, no);
        self.close_scopes(depth);
        self.b.seal(no);
        self.end_held(held);
        self.b.goto(f, &[]);
    }
    pub fn closed_cond(&mut self, e: ExprId, t: JoinId, f: JoinId) {
        let held = self.held_by_condition(e);
        if held.is_empty() || self.b.dead() {
            return self.cond(e, t, f);
        }
        self.await_held(e);
        let yes = self.b.join(0);
        self.cond(e, yes, f);
        self.b.seal(yes);
        self.forget_awaited(&held);
        self.end_held(held);
        self.b.goto(t, &[]);
    }
    pub fn forget_awaited(&mut self, held: &[LocalId]) {
        self.frames[self.fr].awaited.retain(|l| !held.contains(l));
    }
    fn end_held(&mut self, held: Vec<LocalId>) {
        let env = self.frames[self.fr].env;
        held.into_iter().rev().for_each(|l| self.run_action(self.fr, env, Action::Drop(l)));
    }
    pub fn note_bound(&mut self, l: LocalId) {
        if self.frames[self.fr].awaited.contains(&l) {
            self.note_alive(l, true);
        }
    }
    fn follow(&mut self, l: LocalId, is_set: bool) {
        self.frames[self.fr].alive.remove(&l);
        self.frames[self.fr].parts.retain(|p| p.local != l);
        if self.frees_here()
            && let Some(homes) = self.homes_here().as_ref()
        {
            if homes.may_be_away(l) {
                let alive = self.flag(is_set);
                self.frames[self.fr].alive.insert(l, alive);
            }
            for e in homes.parts_of(l) {
                let path = self.fields_to(e);
                if !self.frames[self.fr].parts.iter().any(|p| p.local == l && p.path == path) {
                    let alive = self.flag(true);
                    self.frames[self.fr].parts.push(Kept { local: l, path, alive });
                }
            }
        }
    }
    fn flag(&mut self, is_set: bool) -> Var {
        let is_set = self.b.iconst(Type::B1, is_set as i64);
        self.b.new_var(Type::B1, is_set)
    }
    fn fields_to(&self, mut e: ExprId) -> Vec<u32> {
        let mut path = vec![];
        while let ExprKind::Field(x, i) = self.kind(e) {
            path.insert(0, i);
            e = x;
        }
        path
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
    pub fn note_part_taken(&mut self, e: ExprId) {
        if !self.frames[self.fr].parts.is_empty() && self.homes_here().as_ref().as_ref().is_some_and(|h| h.takes_a_part(e)) {
            self.note_parts(e, false);
        }
    }
    pub fn note_written(&mut self, place: ExprId) {
        if let ExprKind::Local(l) = self.kind(place) {
            self.note_alive(l, true);
        }
        self.note_parts(place, true);
    }
    fn note_parts(&mut self, e: ExprId, is_alive: bool) {
        if self.frames[self.fr].parts.is_empty() {
            return;
        }
        let Some(root) = crate::scan::root_local(self.body(), e) else { return };
        let path = self.fields_to(e);
        let flags: Vec<Var> = self.frames[self.fr].parts.iter().filter(|p| p.local == root && if is_alive { p.path.starts_with(&path) } else { p.path == path }).map(|p| p.alive).collect();
        for alive in flags {
            let now = self.b.iconst(Type::B1, is_alive as i64);
            self.b.set(alive, now);
        }
    }
    pub fn drop_local(&mut self, l: LocalId) {
        let parts: Vec<(Vec<u32>, Var)> = self.frames[self.fr].parts.iter().filter(|p| p.local == l).map(|p| (p.path.clone(), p.alive)).collect();
        let b = self.bind_of(l);
        self.dispose_kept(b.place, b.lay, &[], &parts);
    }
    fn dispose_kept(&mut self, place: Place, lay: Lay, at: &[u32], parts: &[(Vec<u32>, Var)]) {
        if self.b.dead() || self.cx.owns(lay.ty) == Owns::Nothing {
            return;
        }
        if let Some(k) = parts.iter().position(|p| p.0 == at) {
            let rest: Vec<(Vec<u32>, Var)> = parts.iter().filter(|p| p.0 != at).cloned().collect();
            return self.if_set(parts[k].1, |s| s.dispose_kept(place, lay, at, &rest));
        }
        if !parts.iter().any(|p| p.0.starts_with(at)) {
            return self.dispose_of(place, lay);
        }
        for i in 0..lay.fields().len() as u32 {
            let (place, lay) = self.field(place, lay, i);
            let at = [at, &[i]].concat();
            self.dispose_kept(place, lay, &at, parts);
        }
    }
    pub fn if_alive(&mut self, l: LocalId, run: impl FnOnce(&mut Self)) {
        let Some(alive) = self.frames[self.fr].alive.get(&l).copied() else { return run(self) };
        self.if_set(alive, run);
    }
    fn if_set(&mut self, flag: Var, run: impl FnOnce(&mut Self)) {
        let (yes, after) = (self.b.join(0), self.b.join(0));
        let is_set = self.b.get(flag);
        self.b.branch(is_set, yes, after, Hint::None);
        self.b.seal(yes);
        if !self.b.dead() {
            run(self);
        }
        self.b.goto(after, &[]);
        self.b.seal(after);
    }
    pub fn dying(&mut self, pat: PatId) -> Vec<LocalId> {
        if !self.frees_here() && !self.cx.opts.tells_leaks {
            return vec![];
        }
        let mut found = vec![];
        self.pattern_locals(pat, &mut found);
        self.tell_kept_locals(&found);
        found.retain(|l| self.dies(*l));
        found
    }
    pub fn loose_whole(&self, e: ExprId) -> Option<Until> {
        let info = &self.frames[self.fr].info;
        info.loose_whole.get(&e).or_else(|| info.loose.get(&e)).copied()
    }
    pub fn is_ours(&mut self, e: ExprId, lay: Lay) -> bool {
        self.frees_here() && self.cx.owns(lay.ty) != Owns::Nothing && self.cx.homes(self.frames[self.fr].def).as_ref().as_ref().is_some_and(|h| h.is_ours(e))
    }
    pub fn hold_in_hand(&mut self, e: ExprId, place: Place, lay: Lay) {
        if self.b.dead() || self.cx.owns(lay.ty) == Owns::Nothing || matches!(place, Place::Known(_)) || !self.frees_here() {
            return;
        }
        let is_held = match self.kind(e) {
            ExprKind::Local(l) => !self.stays_until_the_end(l) && self.homes_here().as_ref().as_ref().is_some_and(|h| h.takes_away(e) && h.is_ours(e)),
            _ => !self.is_place(e) && self.loose_whole(e).is_none() && self.is_ours(e, lay),
        };
        if is_held {
            self.loosen(Until::Used, Action::Dispose(Bind { place, lay }));
        }
    }
    pub fn let_go(&mut self, from: usize) {
        let mut at = 0;
        self.loose.retain(|x| {
            at += 1;
            at <= from || x.until != Until::Used
        });
    }
    pub fn is_left_to_us(&mut self, e: ExprId, lay: Lay, loose: usize) -> bool {
        !self.b.dead() && self.loose.len() == loose && self.loose_whole(e).is_none() && self.is_ours(e, lay)
    }
    pub fn dispose_of_whole(&mut self, place: Place, lay: Lay) {
        if !self.b.dead() {
            self.dispose_of(place, lay);
        }
    }
    pub fn splits(&self, pat: PatId) -> bool {
        let b = self.body();
        let all = |l: dream_base::List<PatId>| b.pat_lists[l].iter().all(|p| self.splits(*p));
        match b.pats[pat].kind {
            PatKind::Bind { local, sub } => b.locals[local].kind == LocalKind::Var && sub.is_none(),
            PatKind::Error | PatKind::Seq { .. } | PatKind::IterSeq { .. } => false,
            PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } => true,
            PatKind::Variant { fields, .. } | PatKind::Struct { fields } => b.field_pats[fields].iter().all(|f| self.splits(f.1)),
            PatKind::Tuple(l) | PatKind::Or(l) => all(l),
            PatKind::ErrorCase { pat, .. } => self.splits(pat),
        }
    }
    pub fn drop_unbound(&mut self, ours: bool, pat: PatId, place: Place, lay: Lay, choices: &[PatId]) {
        if !ours || self.b.dead() || !self.splits(pat) {
            return;
        }
        let mut found = vec![];
        let is_known = self.unbound(pat, place, lay, choices, &mut found);
        if is_known {
            found.into_iter().for_each(|(p, l)| self.dispose_of_whole(p, l));
        }
    }
    fn unbound(&mut self, pat: PatId, p: Place, l: Lay, choices: &[PatId], found: &mut Vec<(Place, Lay)>) -> bool {
        if self.cx.owns(l.ty) == Owns::Nothing || matches!(l.ty.kind(), TyKind::View(_) | TyKind::MutRef(_)) {
            return true;
        }
        let b = self.body();
        let named = |fields, i: u32| b.field_pats[fields].iter().find(|f: &&(u32, PatId)| f.0 == i).map(|f| f.1);
        let mut inner = vec![];
        match b.pats[pat].kind {
            PatKind::Bind { local, .. } => {
                let bound = self.mono(b.locals[local].ty);
                return self.cx.owns(bound) != Owns::Nothing;
            }
            PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } => {
                found.push((p, l));
                return true;
            }
            PatKind::Struct { fields } => {
                for i in 0..l.fields().len() as u32 {
                    inner.push((named(fields, i), self.field(p, l, i)));
                }
            }
            PatKind::Tuple(items) => {
                for (i, s) in b.pat_lists[items].iter().enumerate() {
                    inner.push((Some(*s), self.field(p, l, i as u32)));
                }
            }
            PatKind::Variant { variant, fields } => {
                for i in 0..l.variant(variant).fields.len() as u32 {
                    inner.push((named(fields, i), self.variant_field(p, l, variant, i)));
                }
            }
            PatKind::Or(alts) => {
                let alts = &b.pat_lists[alts];
                return match choices.iter().find(|c| alts.contains(c)) {
                    Some(c) => self.unbound(*c, p, l, choices, found),
                    None if self.names_nothing(pat) => {
                        found.push((p, l));
                        true
                    }
                    None => false,
                };
            }
            _ => return false,
        }
        inner.into_iter().all(|(s, (p, l))| match s {
            Some(s) => self.unbound(s, p, l, choices, found),
            None => {
                if self.cx.owns(l.ty) != Owns::Nothing {
                    found.push((p, l));
                }
                true
            }
        })
    }
    pub fn dispose_rest(&mut self, list: Bind, from: Var) {
        let TyKind::Adt(_, args) = list.lay.ty.kind() else { return };
        if self.b.dead() {
            return;
        }
        if self.cx.owns(args[0]) != Owns::Nothing {
            let (ptr, n, el) = self.elements(list.place, list.lay);
            let from = self.b.get(from);
            let at = self.elem_addr(ptr, from, el);
            let (at, left) = (self.pointer(at), self.b.bin(dream_ir::BinOp::Sub, n, from));
            let slice = self.lay(Ty::slice(args[0]));
            self.hand_to(self.cx.lang.slice_dispose, args, Place::Val(Vals::of(&[at, left])), slice);
        }
        self.hand_to(self.cx.lang.vec_drop, args, list.place, list.lay);
    }
    pub fn eval_owning(&mut self, params: &[LocalId], e: ExprId, dst: Option<Addr>) -> Place {
        self.tell_kept_locals(params);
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
        if !frees && owns {
            let (span, ty) = (self.b.span, self.type_of(args[0].value));
            self.tell_kept(span, &format!("what `{}` takes out", self.cx.p.defs[def].name), ty);
        }
        if frees { freeing } else { def }
    }
    pub fn note_whose_items(&mut self, def: DefId, args: &[Arg], r: Place) {
        let Place::Known(k) = r else { return };
        if !self.cx.empties_by_and_by.contains(&def) {
            return;
        }
        let l = self.lay_of(args[0].value);
        if !self.is_ours(args[0].value, l) {
            return;
        }
        let here = (self.fr, self.frames[self.fr].env);
        if let Known::Iter { ours, .. } = &mut self.known[k as usize] {
            *ours = Some(here);
        }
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
        if place.is_constant() {
            return;
        }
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
        if self.b.dead() || place.is_constant() || !self.frees_all() || self.cx.owns(lay.ty) == Owns::Nothing {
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
                if adt.linear {
                    return;
                }
                if let Some(def) = self.cx.p.gives_back.get(&d) {
                    return self.hand_to(*def, args, place, lay);
                }
                if self.cx.is_a_handle_of_its_own(d, lay.ty) {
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
