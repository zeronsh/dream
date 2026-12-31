use crate::homes::Mark;
use crate::abi::{self, FnAbi, Pass};
use crate::crossing;
use crate::cx::{InstKey, Part, Returning, Told};
use crate::fx::*;
use crate::layout::*;
use crate::lent::{Lends, MADE_WITH_THIS_ALLOC};
use crate::scan::{self, ParamFace, Size};
use crate::ssa::*;
use dream_base::{Diag, FxHashMap};
use dream_borrow::TurnsAlike;
use dream_ir::{Sig, Callee as Target, Inst, Mem, SigId, TrapCode, Value};
use dream_sema::resolve;
use dream_thir::*;

#[derive(Clone, Copy, Debug)]
pub struct Operand {
    pub place: Place,
    pub lay: Lay,
    pub mode: Mode,
}

const MAX_DEPTH: usize = 24;
const MAX_SPLICES: u32 = 3000;
const NESTED_SPLICES: u32 = 12;
const NESTED_SPLICES_IN_SMALL: u32 = 1;

impl<'a, 'c: 'a> Fx<'a, 'c> {
    pub fn call(&mut self, e: ExprId, l: Lay, dst: Option<Addr>, on_fail: usize) -> Place {
        let ExprKind::Call { args, .. } = self.kind(e) else { panic!("not a call") };
        let body = self.body();
        if body.closures.is_empty() || !body.args[args].iter().any(|a| self.begun_by(a.value).is_some()) {
            return self.call_as_it_is(e, l, dst, on_fail);
        }
        let depth = self.scopes.len();
        let d = self.error_dst(l, dst);
        let r = self.call_as_it_is(e, l, d, on_fail);
        self.close_with(depth, r, l)
    }
    pub fn turns_alike(&self, e: ExprId) -> Option<TurnsAlike> {
        if self.cx.p.in_turns.is_empty() || self.in_turns.iter().any(|t| t.0 == self.fr && t.1 == e) {
            return None;
        }
        dream_borrow::turns_alike(self.cx.p, self.body(), e, &|s| self.cx.sources.is_made_by_std(s))
    }
    pub fn in_turns_alike(&mut self, e: ExprId, alike: TurnsAlike, turns: impl FnOnce(&mut Self)) {
        let known = self.in_turns.len();
        let [before, turn, after] = alike.forms;
        self.in_turns.push((self.fr, e, before, 0));
        self.in_turns.extend(alike.runs.iter().enumerate().map(|(k, run)| (self.fr, *run, turn, k as u32)));
        let count = intern_tys(&[Ty::new(TyKind::ConstInt(alike.runs.len() as i128))]);
        self.told_of_turns(before, count, alike.on);
        turns(self);
        self.told_of_turns(after, count, alike.on);
        self.in_turns.truncate(known);
    }
    fn told_of_turns(&mut self, def: DefId, args: Tys, on: Arg) {
        let (o, l) = (self.argument(on.value, on.mode), self.lay(Ty::UNIT));
        let out = self.frames[self.fr].out;
        self.call_def(def, args, vec![o], l, None, out);
    }
    fn form_in_turns(&self, e: ExprId, def: DefId, args: Tys) -> (DefId, Tys) {
        match self.in_turns.iter().rfind(|t| t.0 == self.fr && t.1 == e) {
            Some(t) => (t.2, intern_tys(&[args, &[Ty::new(TyKind::ConstInt(t.3 as i128))]].concat())),
            None => (def, args),
        }
    }
    fn begun_by(&self, x: ExprId) -> Option<LocalId> {
        let ExprKind::Closure(c) = self.kind(x) else { return None };
        crate::begun::begun_of(self.body(), c)
    }
    fn is_taken_after(&self, x: ExprId, later: &[Arg]) -> Option<ClosureId> {
        let ExprKind::Closure(id) = self.kind(x) else { return None };
        let b = self.body();
        let is_named_again = |c: &Capture| c.mode == Mode::Move && !c.ghost && b.locals[c.local].mutable && later.iter().any(|a| scan::mentions(b, a.value, c.local));
        b.closures[id].captures.iter().any(is_named_again).then_some(id)
    }
    fn watch_whether_it_begins(&mut self, x: ExprId, o: &Operand) -> bool {
        let Some(begun) = self.begun_by(x).filter(|_| !self.b.dead()) else { return false };
        let mark = self.bind_of(begun);
        let not_yet = self.b.iconst(dream_ir::Type::B1, 0);
        self.write(mark.place, mark.lay, &[not_yet]);
        self.defer(Action::DisposeUnlessBegun { mark, closure: Bind { place: o.place, lay: o.lay } });
        true
    }
    fn call_as_it_is(&mut self, e: ExprId, l: Lay, dst: Option<Addr>, on_fail: usize) -> Place {
        let ExprKind::Call { callee, args, jumps, .. } = self.kind(e) else { panic!("not a call") };
        let args = &self.body().args[args];
        let loose = self.loose.len();
        let (lending, lent) = (self.is_lent(e), self.lent.len());
        self.lend_to_a_call(e);
        let r = match callee {
            Callee::Fn { def, args: targs } => {
                let targs = self.type_arguments(def, targs);
                let (def, targs) = self.form_in_turns(e, def, targs);
                if let Some(r) = self.changed_in_place(e, def, targs, args, l) {
                    return self.give_back_loose(e, loose, r, l, dst);
                }
                let unmet = self.unmet(e, def, targs);
                if let Some(r) = self.filled_with_zeros(callee, def, targs, args) {
                    self.lent.truncate(lent);
                    return self.give_back_loose(e, loose, r, l, dst);
                }
                let def = self.resized_with_zeros(def, targs, args).unwrap_or(def);
                let (def, of) = match self.gives_back_what_stays(def, targs, args) {
                    Some(to) => (to, None),
                    None => self.freeing(def, targs, args),
                };
                let lends = if jumps { Lends::Nothing } else { self.lends_its_alloc(e, def, targs) };
                if lends == Lends::Nothing {
                    self.tell_what_stays_outside(def, targs, args);
                }
                self.handed_by = Some(e);
                self.tell_items_left(e, def, targs, args);
                let r = self.beside(of, |s| s.call_fn(callee, def, targs, args, (jumps, lends, lending), unmet, l, dst, on_fail));
                self.note_whose_items(def, args, r);
                self.tell_made_without_an_owner(e, def);
                r
            }
            Callee::Trait { method, args: targs, .. } => {
                let targs = self.type_arguments(method, targs);
                let unmet = self.unmet(e, method, targs);
                match self.resolve_trait(method, targs) {
                    Some((d, a)) => {
                        let lends = if jumps { Lends::Nothing } else { self.lends_its_alloc(e, d, a) };
                        self.handed_by = Some(e);
                        let r = self.call_fn(callee, d, a, args, (jumps, lends, lending), unmet, l, dst, on_fail);
                        self.tell_made_without_an_owner(e, d);
                        r
                    }
                    None => self.builtin_method(method, targs, args, l, dst, on_fail),
                }
            }
            Callee::Service { service, method, args: targs } => {
                let service = self.mono(service);
                let targs = self.type_arguments(method, targs);
                let node = self.env_find(service);
                let mut ops = self.arguments(callee, args);
                let kept = if method == self.cx.lang.io_spawn { self.leave_with_the_task(args) } else { None };
                if let Some((def, args)) = self.unmet(e, method, targs) {
                    self.check_requirements(def, args, &mut ops);
                }
                let r = match self.watched_allocation(service, method, ops, l, dst) {
                    Err(ops) if let Some(def) = self.drops_what_loses(e, method, targs, l) => {
                        let lends = if self.cx.lets_go(def, targs) { Lends::Here } else { Lends::Nothing };
                        self.call_def_with(def, targs, ops, lends, l, dst, on_fail)
                    }
                    Ok(r) => r,
                    Err(ops) => self.call_handler(Some(e), node, method, targs, ops, l, dst, on_fail),
                };
                if let Some(list) = kept { self.with_what_it_keeps(r, l, list) } else { r }
            }
            Callee::Value(v) => {
                let vl = self.lay_of(v);
                let p = self.place_or_value(v);
                if let ExprKind::Local(l) = self.kind(v) {
                    self.note_taken(l, v);
                }
                self.hold_what_is_used_up(e, v, p.clone(), vl);
                let ops = self.arguments(callee, args);
                self.leave_what_is_used_up(e, loose);
                self.leave_rest_of_a_name(e, v, p, vl);
                self.jumping = jumps;
                let r = self.call_value(Some(e), p, vl, ops, l, dst, on_fail);
                if l.ty == Ty::UNIT && matches!(r, Place::Val(_)) && !self.b.dead() { Self::unit() } else { r }
            }
        };
        self.lent.truncate(lent);
        self.handed_by = None;
        self.give_back_loose(e, loose, r, l, dst)
    }
    fn changed_in_place(&mut self, e: ExprId, def: DefId, targs: Tys, args: &[Arg], l: Lay) -> Option<Place> {
        let change = *self.cx.roles.in_place.get(&def)?;
        let ExprKind::Coerce(Coercion::StringToStr | Coercion::VecToSlice, x) = self.kind(args[0].value) else { return None };
        let is_made = |x: ExprId| matches!(self.kind(x), ExprKind::Call { .. });
        let is_new = is_made(x) || matches!(self.kind(x), ExprKind::Propagate { call, .. } if is_made(call));
        if !is_new || self.lay_of(x).ty != l.ty || self.cx.opts.leaks || self.is_seen_by_a_pointer(x) || self.is_part_of_what_is_held(x) || !self.homes_here().as_ref().as_ref().is_some_and(|h| h.is_ours(x) && h.is_ours(e)) {
            return None;
        }
        let at = self.temp(l);
        let outer = self.takes_apart.replace((self.fr, x));
        self.eval_into(x, at);
        self.takes_apart = outer;
        if self.b.dead() {
            return Some(self.dead_place(l));
        }
        let unit = self.lay(Ty::UNIT);
        let whole = Operand { place: Place::Mem(at), lay: l, mode: Mode::Mut };
        self.call_def(change, targs, vec![whole], unit, None, 0);
        Some(if self.b.dead() { self.dead_place(l) } else { Place::Mem(at) })
    }
    fn drops_what_loses(&mut self, e: ExprId, method: DefId, targs: Tys, l: Lay) -> Option<DefId> {
        let lang = self.cx.lang;
        let forms = [
            (lang.io_race, lang.race_and_drop, 1..3),
            (lang.io_both, lang.both_or_drop, 2..4),
            (lang.io_race_each, lang.race_each_and_drop, 2..3),
            (lang.io_map, lang.map_or_drop, 2..3),
            (lang.io_scope, lang.scope_or_drop, 1..3),
            (lang.io_within, lang.within_or_drop, 1..2),
            (lang.io_each, lang.each_or_drop, 1..2),
        ];
        let (_, to, errors) = forms.into_iter().find(|x| x.0 == method && x.1.is_some())?;
        let has_values = method != lang.io_within && self.cx.owns_in_place(l.ty);
        let has_errors = targs[errors].iter().any(|t| self.cx.owns_in_place(*t));
        if !has_values && !has_errors || !self.frees_here() || self.is_seen_by_a_pointer(e) || method == lang.io_each && !self.may_give_back_in_a_task(None) {
            return None;
        }
        let homes = self.homes_here();
        let homes = homes.as_ref().as_ref()?;
        ((!has_values || homes.hands_ours_out(e)) && (!has_errors || homes.loses_our_errors(e))).then_some(to)
    }
    fn may_give_back_in_a_task(&self, task: Option<Ty>) -> bool {
        let alloc = self.cx.alloc_service();
        let stays_here = self.io_here().is_some_and(|io| crossing::keeps_tasks_here(self.cx, io));
        let is_known = |task: Ty| !self.cx.opts.target.moves_tasks || crossing::waits_elsewhere(self.cx, task);
        stays_here && task.is_none_or(is_known) || self.env_type(alloc).is_some_and(|by| crossing::may_be_used_by_all(self.cx, alloc, by))
    }
    fn resized_with_zeros(&self, def: DefId, targs: Tys, args: &[Arg]) -> Option<DefId> {
        let to = self.cx.lang.vec_resize_with_zeros;
        let is_number = targs.first().is_some_and(|t| matches!(t.kind(), TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char));
        (def == self.cx.lang.vec_resize && to.is_some() && !is_number && self.gives_zeros(targs, args)).then_some(to)
    }
    fn filled_with_zeros(&mut self, callee: Callee, def: DefId, targs: Tys, args: &[Arg]) -> Option<Place> {
        if def != self.cx.lang.slice_fill || self.cx.opts.card || self.cx.opts.watched || !self.gives_zeros(targs, args) {
            return None;
        }
        let list = self.arguments(callee, &args[..1]).pop()?;
        if !self.b.dead() {
            let (ptr, len, elem) = self.elements(list.place, list.lay);
            let (zero, bytes) = (self.b.iconst(dream_ir::Type::I8, 0), self.b.times(len, elem.size));
            self.b.emit(Inst::MemSet(ptr, zero, bytes, elem.align.trailing_zeros() as u8));
        }
        Some(Self::unit())
    }
    fn gives_zeros(&self, targs: Tys, args: &[Arg]) -> bool {
        let elem = self.cx.layout(targs[0]);
        !elem.zero() && !self.b.dead() && args.last().is_some_and(|value| self.is_all_zeros(value.value, elem))
    }
    fn gives_back_what_stays(&mut self, def: DefId, targs: Tys, args: &[Arg]) -> Option<DefId> {
        let lang = self.cx.lang;
        let to = [(lang.channel_send, lang.channel_send_or_drop), (lang.tasks_spawn, lang.tasks_spawn_or_drop)].into_iter().find(|x| x.0 == def && x.1.is_some())?.1;
        let (what, given) = (*targs.first()?, args.get(1)?.value);
        let task = (def == lang.tasks_spawn).then(|| self.type_of(given));
        if !self.cx.owns_in_place(what) || !self.frees_here() || self.is_seen_by_a_pointer(given) || task.is_some() && !self.may_give_back_in_a_task(task) {
            return None;
        }
        let homes = self.homes_here();
        let homes = homes.as_ref().as_ref()?;
        let is_ours = match self.kind(given) {
            _ if def == lang.channel_send => homes.is_ours(given),
            ExprKind::Closure(c) => homes.fails_with_our_errors(c),
            _ => homes.is_a_job_with_our_errors(given),
        };
        is_ours.then_some(to)
    }
    pub fn type_arguments(&mut self, def: DefId, args: Tys) -> Tys {
        let args = self.mono_list(args);
        abi::with_passing_errors(self.cx, def, args)
    }
    fn takes_this_place(&mut self, callee: Callee, i: usize, given: Ty) -> bool {
        let wanted = match callee {
            Callee::Fn { def, args } | Callee::Trait { method: def, args, .. } | Callee::Service { method: def, args, .. } => self.cx.p.sig(def).params.get(i).map(|q| q.ty.subst(args)),
            Callee::Value(v) => {
                let mut t = self.body().exprs[v].ty;
                while let TyKind::View(x) | TyKind::MutRef(x) = t.kind() {
                    t = x;
                }
                if let TyKind::Param(k, _) = t.kind()
                    && let Some(GenericKind::Implicit(f)) = self.cx.p.sig(self.frames[self.fr].def).generics.params.get(k as usize).map(|q| q.kind)
                {
                    t = f;
                }
                match t.kind() {
                    TyKind::Fn(f) => f.params.get(i).map(|q| q.1),
                    TyKind::Closure(_, id, _) => self.body().closures.raw.get(id as usize).and_then(|c| c.params.get(i)).map(|q| self.body().locals[q.local].ty),
                    _ => None,
                }
            }
        };
        wanted.is_some_and(|t| self.mono(t) == given)
    }
    pub fn arguments(&mut self, callee: Callee, args: &[Arg]) -> Vec<Operand> {
        let mut ops = Vec::with_capacity(args.len());
        let loose = self.loose.len();
        let call = self.handed_by.take();
        let mut late = vec![];
        order::arguments(args, &mut |i, _, x| {
            let taken_late = self.is_taken_after(x, &args[i + 1..]);
            if let Some(id) = taken_late {
                self.taken_late.push((self.fr, id));
            }
            let as_it_is = args[i].mode == Mode::Mut && matches!(self.body().exprs[x].ty.kind(), TyKind::MutRef(_)) && {
                let given = self.type_of(x);
                self.takes_this_place(callee, i, given)
            };
            let mut o = if as_it_is { self.changed_argument(x, true) } else { self.argument(x, args[i].mode) };
            if o.mode == Mode::Move
                && let Place::Mem(a) = o.place
                && a.refilled
                && args[i + 1..].iter().any(|later| self.assigns(later.value, &mut 64))
            {
                let t = self.temp(o.lay);
                self.copy(t, a, o.lay, false);
                o.place = Place::Mem(t);
            }
            if o.mode == Mode::Read
                && !o.lay.ssa
                && let Place::Mem(a) = o.place
                && resolve::is_copy(self.cx.p, o.lay.ty)
                && args.iter().any(|x| x.mode == Mode::Mut && self.body().is_inside(x.value, args[i].value))
            {
                let t = self.temp(o.lay);
                self.copy(t, a, o.lay, false);
                o.place = Place::Mem(t);
            }
            self.tell_given_up(x, Some((callee, i)));
            if let Some(id) = taken_late {
                self.taken_late.pop();
                late.push((x, id, ops.len()));
                ops.push(o);
                return;
            }
            let is_watched = self.watch_whether_it_begins(x, &o);
            if o.mode == Mode::Move && i + 1 < args.len() {
                self.hold_in_hand(x, o.place, o.lay);
                self.hold_moved_closure(x, o.place, o.lay);
            }
            if i + 1 < args.len() && !is_watched && (o.mode != Mode::Move || self.takes_by_its_body(x)) {
                self.hold_closure_in_hand(x, o.place);
            }
            if i + 1 < args.len() && !is_watched {
                self.hold_what_it_calls(x);
            }
            if let Some(call) = call.filter(|_| o.mode == Mode::Read && self.uses_itself_up(o.lay).is_some() && !crate::scan::never_calls(self.cx.p, callee, i)) {
                self.hold_what_is_used_up(call, x, o.place.clone(), o.lay);
            }
            ops.push(o)
        });
        self.let_go(loose);
        if let Some(call) = call {
            self.leave_what_is_used_up(call, loose);
        }
        for (x, id, i) in late {
            if self.b.dead() {
                break;
            }
            self.note_what_a_closure_takes(x, id, false);
            self.watch_whether_it_begins(x, &ops[i]);
        }
        if let Some(list) = self.list_until_over(callee, args, &ops) {
            self.leave_until_over(list, args);
        }
        ops
    }
    pub fn kept_from_changes(&mut self, e: ExprId, p: Place, l: Lay, beside: ExprId) -> Place {
        if let Place::Mem(a) = p
            && !l.ssa
            && !a.temp
            && !self.b.dead()
            && self.may_be_changed(e, beside)
            && self.cx.noticed(self.frames[self.fr].def).copied_before.contains(e.0 as usize)
        {
            let t = self.temp(l);
            self.copy(t, a, l, false);
            return Place::Mem(t);
        }
        p
    }
    fn may_be_changed(&self, e: ExprId, beside: ExprId) -> bool {
        let (p, b) = (self.cx.p, self.body());
        let ty = b.exprs[e].ty;
        let may = b.closures.iter().any(|c| c.captures.iter().any(|x| x.mode == Mode::Mut)) || scan::may_be_nobodys(b, e) || beside.is_some() && scan::may_change(b, beside);
        may && !matches!(ty.kind(), TyKind::Slice(_) | TyKind::Str) && resolve::is_copy_in(p, p.bounds_of(self.frames[self.fr].def), ty)
    }
    fn assigns(&self, e: ExprId, budget: &mut u32) -> bool {
        if *budget == 0 || matches!(self.kind(e), ExprKind::Assign { .. }) {
            return true;
        }
        *budget -= 1;
        let mut found = false;
        crate::scan::children(self.body(), e, &mut |c| found = found || self.assigns(c, budget));
        found
    }
    fn place_or_value(&mut self, v: ExprId) -> Place {
        if self.is_place(v) { self.place(v) } else { self.eval(v, None) }
    }

    pub fn resolve_trait(&self, method: DefId, args: Tys) -> Option<(DefId, Tys)> {
        let p = self.cx.p;
        if dream_sema::any::dispatches(p, method, args) {
            return Some((method, args));
        }
        if let Some(r) = resolve::resolve_method(p, method, args) {
            return Some(r);
        }
        if let TyKind::View(t) = args[0].kind() {
            let mut v = args.to_vec();
            v[0] = t;
            return self.resolve_trait(method, intern_tys(&v));
        }
        p.body(method).map(|_| (method, args))
    }

    pub fn argument(&mut self, e: ExprId, mode: Mode) -> Operand {
        let l = self.lay_of(e);
        match mode {
            Mode::Read if matches!(l.ty.kind(), TyKind::MutRef(t) if !t.lies_apart()) => {
                let p = if self.is_place(e) { self.place(e) } else { self.eval(e, None) };
                Operand { place: Place::Val(self.read(p, l)), lay: l, mode }
            }
            Mode::Read => {
                let (p, l) = self.operand(e);
                let p = match p {
                    Place::Known(_) => p,
                    _ if l.ssa => Place::Val(self.read(p, l)),
                    _ => self.kept_from_changes(e, p, l, ExprId::NONE),
                };
                Operand { place: p, lay: l, mode }
            }
            Mode::Mut => self.changed_argument(e, false),
            Mode::Move => {
                let p = self.eval(e, None);
                let p = match p {
                    Place::Mem(a) if !l.ssa && !a.temp && (matches!(a.base, Base::Global(_)) || resolve::is_copy(self.cx.p, l.ty)) => {
                        let t = self.temp(l);
                        self.copy(t, a, l, false);
                        Place::Mem(t)
                    }
                    Place::Known(_) => p,
                    _ if l.ssa => Place::Val(self.read(p, l)),
                    _ => p,
                };
                Operand { place: p, lay: l, mode }
            }
        }
    }

    fn changed_argument(&mut self, e: ExprId, as_it_is: bool) -> Operand {
        let l = self.lay_of(e);
        let p = if self.is_place(e) { self.place(e) } else { self.changeable(e) };
        let (p, l) = match l.ty.kind() {
            TyKind::MutRef(t) if !as_it_is && matches!(self.body().exprs[e].ty.kind(), TyKind::MutRef(_)) => self.through_to(p, l, Some(t)),
            _ => (p, l),
        };
        let p = match p {
            Place::Val(v) if !l.zero() && !matches!(l.ty.kind(), TyKind::Slice(_)) => self.new_vars(l, &v),
            _ => p,
        };
        Operand { place: p, lay: l, mode: Mode::Mut }
    }
    pub fn changeable(&mut self, e: ExprId) -> Place {
        let l = self.lay_of(e);
        match self.kind(e) {
            ExprKind::Coerce(Coercion::ArrayToSlice, a) if !self.is_place(a) => {
                let p = self.changeable(a);
                if self.b.dead() {
                    return self.dead_place(l);
                }
                let al = self.lay_of(a);
                let (ptr, n, _) = self.elements(p, al);
                Place::Val(self.pair(ptr, n))
            }
            ExprKind::Field(..) if self.is_part_of_what_is_held(e) => {
                let p = self.place(e);
                if self.b.dead() { self.dead_place(l) } else { self.own(p, l) }
            }
            _ => {
                let p = self.eval(e, None);
                self.own(p, l)
            }
        }
    }

    pub fn call_fn(&mut self, callee: Callee, def: DefId, targs: Tys, args: &[Arg], (jumps, lends, lending): (bool, Lends, bool), unmet: Option<(DefId, Tys)>, l: Lay, dst: Option<Addr>, on_fail: usize) -> Place {
        let sig = self.cx.p.sig(def);
        if sig.flavor == FnFlavor::Ghost {
            if l.zero() {
                return Self::unit();
            }
            if !self.cx.bodies.is_there(def) {
                self.unsupported(&format!("checking `{}` at run time", self.cx.p.path(def)));
                return self.dead_place(l);
            }
        }
        if let Some(op) = sig.intrinsic {
            let ids: Vec<ExprId> = args.iter().map(|a| a.value).collect();
            return self.intrinsic(op, targs, &ids, l, dst);
        }
        if self.cx.opts.card && def == self.cx.lang.rt_panic {
            let text = self.cx.sources.text(self.body().exprs[args[0].value].span).trim_matches('"').to_string();
            self.cx.say_on_card(self.b.span, text);
            self.b.trap(TrapCode::Panic);
            return self.dead_place(l);
        }
        if !jumps
            && def == self.cx.lang.fmt_write
            && let ExprKind::Interp { parts, .. } = self.kind(args[1].value)
        {
            self.effect(args[0].value);
            let (loose, unit) = (self.loose.len(), self.lay(Ty::UNIT));
            self.append_parts(parts);
            return self.give_back_loose(args[1].value, loose, Self::unit(), unit, None);
        }
        if !jumps
            && def == self.cx.lang.string_push_str
            && let ExprKind::Interp { parts, scratch: true } = self.kind(args[1].value)
            && let Some(room) = self.room_for(parts)
            && self.is_place(args[0].value)
        {
            let text = self.argument(args[0].value, Mode::Mut);
            let (loose, unit) = (self.loose.len(), self.lay(Ty::UNIT));
            self.append_to(text, parts, room);
            return self.give_back_loose(args[1].value, loose, Self::unit(), unit, None);
        }
        let mut ops = self.arguments(callee, args);
        if self.reads_a_package(def) {
            let is_written = matches!(self.kind(args[0].value), ExprKind::Str(_));
            let at = if is_written { self.body().exprs[args[0].value].span } else { self.b.span };
            let ends = [at.lo, at.hi].map(|end| self.b.iconst(dream_ir::Type::I32, end as i64));
            ops[1].place = Place::Val(Vals::of(&ends));
        }
        let aside = self.frames[self.fr].states;
        if aside {
            self.runs_code(true);
        }
        if let Some((def, args)) = unmet {
            self.check_requirements(def, args, &mut ops);
        }
        if aside && sig.flavor == FnFlavor::Ghost {
            self.runs_code(false);
        }
        self.jumping = jumps;
        self.lending = lending;
        let r = self.call_def_with(def, targs, ops, lends, l, dst, on_fail);
        if aside {
            self.runs_code(false);
        }
        r
    }
    fn reads_a_package(&self, def: DefId) -> bool {
        self.cx.p.is_std(def) && self.cx.p.sig(def).flavor == FnFlavor::Comptime && self.cx.p.path(def).starts_with("std.package.Package.")
    }
    pub fn hook(&mut self, def: DefId, ops: Vec<Operand>) {
        let unit = self.lay(Ty::UNIT);
        self.call_def(def, &[], ops, unit, None, 0);
    }
    fn runs_code(&mut self, yes: bool) {
        let place = Place::Val(Vals::of(&[self.b.iconst(dream_ir::Type::B1, yes as i64)]));
        let lay = self.lay(Ty::BOOL);
        self.hook(self.cx.lang.runs_code, vec![Operand { place, lay, mode: Mode::Read }]);
    }
    fn law_holds(&mut self) -> Place {
        self.runs_code(false);
        let ExprKind::Block { stmts, .. } = self.kind(self.body().value.0) else { unreachable!() };
        let nothing = self.b.iconst(dream_ir::Type::B1, 0);
        let said = self.b.new_var(dream_ir::Type::B1, nothing);
        let out = self.b.join(1);
        let (holds, fails) = (self.b.join(0), self.b.join(0));
        for s in &self.body().stmts[stmts] {
            let StmtKind::Expr(mut e) = s.kind else {
                self.stmt(s);
                continue;
            };
            let next = self.b.join(0);
            loop {
                e = match self.kind(e) {
                    ExprKind::Block { stmts, tail } if stmts.is_empty() && tail.is_some() => tail,
                    ExprKind::Logic(LogicOp::Implies, given, then) => {
                        let on = self.b.join(0);
                        self.cond(given, on, next);
                        self.b.seal(on);
                        then
                    }
                    _ => break,
                };
            }
            if !self.b.dead() {
                let yes = self.b.iconst(dream_ir::Type::B1, 1);
                self.b.set(said, yes);
            }
            self.cond(e, next, fails);
            self.b.seal(next);
        }
        if !self.b.dead() {
            let said = self.b.get(said);
            let quiet = self.b.join(0);
            self.b.branch(said, holds, quiet, dream_ir::Hint::None);
            self.b.seal(quiet);
            self.hook(self.cx.lang.says_nothing, vec![]);
            self.b.goto(holds, &[]);
        }
        for (at, holds) in [(fails, 0), (holds, 1)] {
            self.b.seal(at);
            if !self.b.dead() {
                let v = self.b.iconst(dream_ir::Type::B1, holds);
                self.b.goto(out, &[v]);
            }
        }
        Place::Val(self.b.seal(out))
    }

    fn unmet(&mut self, e: ExprId, def: DefId, args: Tys) -> Option<(DefId, Tys)> {
        let unmet = self.requirements_left(e, def, args);
        if unmet.is_some() {
            self.reach(e.0, crate::Event::Met);
        }
        unmet
    }
    fn requirements_left(&self, e: ExprId, def: DefId, args: Tys) -> Option<(DefId, Tys)> {
        if self.cx.p.sig(def).checked {
            return (!self.fact(e, fact::REQUIREMENTS_MET)).then_some((def, args));
        }
        if self.frames[self.fr].proven {
            return None;
        }
        let asks = |of: &(DefId, Tys)| self.cx.bodies.contract(of.0).is_some_and(|b| !b.requires.is_empty());
        let runs = if self.cx.p.traits.contains_key(&self.cx.p.defs[def].parent) { self.resolve_trait(def, args)? } else { (def, args) };
        Some(runs).filter(asks).or_else(|| self.cx.p.promised(runs.0, runs.1).filter(asks))
    }

    fn fit_operands(&mut self, def: DefId, args: Tys, ops: &mut [Operand]) {
        for (o, p) in ops.iter_mut().zip(&self.cx.p.sig(def).params) {
            if !matches!(o.place, Place::Known(_)) {
                let want = self.lay(self.cx.mono(p.ty, args));
                o.place = self.fit(o.place, o.lay, want);
                o.lay = want;
            }
        }
    }

    fn check_requirements(&mut self, def: DefId, args: Tys, ops: &mut [Operand]) {
        if self.b.dead() {
            return;
        }
        self.fit_operands(def, args, ops);
        let (caller, span) = (self.fr, self.b.span);
        let (env, ret, fail) = (self.frames[caller].env, self.frames[caller].ret, self.frames[caller].fail);
        let frame = self.new_frame(def, args, env, ret, fail);
        self.sees_contracts(frame);
        self.go(frame);
        self.frames[self.fr].site = span;
        let body = self.body();
        for (p, o) in body.params.iter().zip(ops.iter()) {
            self.set_bind(*p, o.place, o.lay);
        }
        for clause in &body.requires {
            if crate::scan::reads_ghosts(body, *clause) {
                self.b.trap(TrapCode::Assert);
                break;
            }
            let wanted = self.cx.sources.written(body.exprs[*clause].span);
            self.require(*clause, TrapCode::Assert, Some(&format!("`{}` requires `{wanted}`", self.cx.p.defs[def].name)));
        }
        self.go(caller);
        self.b.span = span;
    }

    pub fn call_def(&mut self, def: DefId, targs: Tys, ops: Vec<Operand>, l: Lay, dst: Option<Addr>, on_fail: usize) -> Place {
        self.call_def_with(def, targs, ops, Lends::Nothing, l, dst, on_fail)
    }
    pub fn call_def_with(&mut self, def: DefId, targs: Tys, ops: Vec<Operand>, lends: Lends, l: Lay, dst: Option<Addr>, on_fail: usize) -> Place {
        if self.b.dead() || self.lacks_a_header(def) {
            self.lending = false;
            return self.dead_place(l);
        }
        let needs = self.cx.needs(def, targs);
        let mut env: Vec<EnvNode> = needs.iter().map(|n| self.env_find(*n)).collect();
        let node = match lends {
            Lends::Nothing | Lends::Near | Lends::Made => None,
            Lends::Here if needs.iter().any(|n| self.cx.is_alloc(*n)) => Some(EnvNode { service: MADE_WITH_THIS_ALLOC, ty: MADE_WITH_THIS_ALLOC, addr: None, parent: NO_ENV, by: Provider::Caller }),
            Lends::Here => Some(self.env_find(self.cx.alloc_service())),
            Lends::Of(env_of) => Some(self.envs[env_of as usize]),
            Lends::Behind(env_of) => {
                let lent = env_of.map(|e| self.envs[e as usize]);
                Some(self.lent_node(lent))
            }
        };
        if self.cx.is_generator(def) {
            self.lent_to_a_generator = node;
            self.near_a_generator = (lends == Lends::Near).then(|| self.env_find(self.cx.alloc_service()));
            self.arena_of_a_generator = (lends == Lends::Made).then(|| self.env_find(self.cx.alloc_service()));
        } else {
            env.extend(node);
        }
        self.call_with(def, targs, ops, env, l, dst, on_fail)
    }

    fn lacks_a_header(&mut self, def: DefId) -> bool {
        let lacks = self.cx.lacks_a_header(def);
        if lacks {
            self.b.trap(TrapCode::Unreachable);
        }
        lacks
    }

    pub fn call_handler(&mut self, call: Option<ExprId>, node: EnvNode, method: DefId, targs: Tys, mut ops: Vec<Operand>, l: Lay, dst: Option<Addr>, on_fail: usize) -> Place {
        let TyKind::Closure(_, _, record) = node.ty.kind() else { panic!("not a handler record") };
        let h = record[0];
        let Some((def, a)) = resolve::resolve_service_method(self.cx.p, node.service, method, targs, h) else { panic!("{} does not handle this method", self.cx.p.ty_str(h)) };
        if self.b.dead() || self.lacks_a_header(method) || self.lacks_a_header(def) {
            return self.dead_place(l);
        }
        let of = self.cx.p.sig(method);
        if self.keeps_a_homeless(of.keeps, &of.from, &ops) {
            self.start_over_in_memory();
            return self.dead_place(l);
        }
        let apart = std::mem::take(&mut self.apart);
        let own_alloc = self.before_own_alloc(node.service, h, method, &ops);
        let (place, hl) = self.handler_value(node);
        if self.cx.p.sig(def).has_self {
            let mode = self.cx.p.sig(def).params[0].mode;
            ops.insert(0, Operand { place, lay: hl, mode });
        }
        let mut env = self.handler_env(node, def, a);
        if let Some(e) = call {
            env.extend(match self.lends_its_alloc(e, def, a) {
                Lends::Here => Some(self.env_find(self.cx.alloc_service())),
                Lends::Of(env_of) => Some(self.envs[env_of as usize]),
                _ => None,
            });
        }
        let result = self.call_with(def, a, ops, env, l, dst, on_fail);
        self.apart = apart;
        self.after_own_alloc(own_alloc, result, l)
    }
    pub fn handler_value(&mut self, node: EnvNode) -> (Place, Lay) {
        let rl = self.lay(node.ty);
        match node.addr {
            Some(a) => self.field(Place::Mem(a), rl, 0),
            None => (Self::unit(), rl.fields()[0].lay),
        }
    }
    fn handler_env(&mut self, node: EnvNode, def: DefId, a: Tys) -> Vec<EnvNode> {
        let TyKind::Closure(_, _, record) = node.ty.kind() else { unreachable!() };
        let wants = self.cx.needs(def, a);
        if wants.is_empty() {
            return vec![];
        }
        let has = self.cx.handler_needs(node.service, record[0]);
        let own_default = !self.cx.p.sig(def).has_self;
        let by_caller = self.cx.needs_of_caller(node.service, def);
        wants
            .iter()
            .map(|w| {
                if own_default && *w == node.service {
                    return node;
                }
                if by_caller.contains(w) {
                    return self.env_find(*w);
                }
                let k = has.iter().position(|h| h == w).expect("a handler method needs a service its record lacks");
                let rl = self.lay(node.ty);
                let ty = record[k + 1];
                let hl = self.lay(ty);
                let addr = if hl.zero() {
                    None
                } else {
                    let (p, fl) = self.field(Place::Mem(node.addr.unwrap()), rl, k as u32 + 1);
                    let v = self.read(p, fl);
                    Some(Addr::ptr(v.first().copied().unwrap_or(Value::NONE)))
                };
                EnvNode { service: *w, ty, addr, parent: NO_ENV, by: Provider::Caller }
            })
            .collect()
    }

    pub fn full_args(&self, targs: Tys, env: &[EnvNode]) -> Tys {
        if env.is_empty() {
            return targs;
        }
        let mut v = targs.to_vec();
        v.extend(env.iter().map(|n| n.ty));
        intern_tys(&v)
    }

    pub fn call_with(&mut self, def: DefId, targs: Tys, mut ops: Vec<Operand>, env: Vec<EnvNode>, l: Lay, dst: Option<Addr>, on_fail: usize) -> Place {
        let is_loose = |o: &Operand| matches!(o.place, Place::Mem(Addr { loose: true, .. }));
        let lends = std::mem::take(&mut self.lending) && !ops.iter().any(is_loose);
        let lang = &self.cx.lang;
        let spoiled = if def == lang.heap_free { lang.heap_free_spoiled } else if def == lang.heap_elsewhere_free { lang.heap_elsewhere_free_spoiled } else if def == lang.shared_heap_free { lang.shared_heap_free_spoiled } else { DefId::NONE };
        let spoils = spoiled.is_some() && self.cx.opts.returning == Returning::Everywhere && self.frames.get(self.fr).is_none_or(|f| f.def != spoiled);
        let def = if spoils { spoiled } else { def };
        let args = self.full_args(targs, &env);
        let sig = self.cx.p.sig(def);
        if !env.is_empty() && !self.cx.is_generator(def) && matches!(sig.ret.kind(), TyKind::Opaque(..)) {
            let made = self.cx.mono_inside(def, sig.ret, args);
            self.same_iterator(made, l, self.b.span);
        }
        self.fit_operands(def, args, &mut ops);
        if self.b.dead() {
            return self.dead_place(l);
        }
        if self.keeps_a_homeless(sig.keeps, &sig.from, &ops) {
            self.start_over_in_memory();
            return self.dead_place(l);
        }
        if self.cx.is_generator(def) {
            let (lent, near, arena) = (self.lent_to_a_generator.take(), self.near_a_generator.take(), self.arena_of_a_generator.take());
            let mut e = NO_ENV;
            for n in &env {
                e = self.env_push(e, n.service, n.ty, n.addr);
            }
            for (o, p) in ops.iter_mut().zip(&sig.params) {
                if let Place::Mem(a) = o.place
                    && (self.cx.keeps_copy(def, p) || o.mode == Mode::Move && a.refilled)
                {
                    let t = self.temp(o.lay);
                    self.copy(t, a, o.lay, false);
                    o.place = Place::Mem(t);
                }
            }
            let params = ops.iter().map(|o| (Bind { place: o.place, lay: o.lay }, o.mode)).collect();
            self.known.push(Known::Iter { def, args, params, env: e, ours: None, lent, near, arena, made_at: self.b.span });
            return Place::Known(self.known.len() as u32 - 1);
        }
        let maker = self.note_maker(def, &env);
        let kept = self.before_heap(def, &ops, &env);
        let depth = self.scopes.len();
        for o in &ops {
            if let Place::Mem(a) = o.place
                && a.temp
                && (o.mode == Mode::Mut || o.mode == Mode::Read && matches!(o.lay.ty.kind(), TyKind::Opaque(..)))
            {
                self.close_later(o.place, o.lay);
            }
        }
        let r = if lends {
            self.call_for_a_part(def, args, &ops, &env, l, on_fail)
        } else if !self.jumping && !ops.iter().any(is_loose) && self.should_splice(def, args, &ops) {
            self.splice(def, args, &ops, &env, l, dst, on_fail, false)
        } else {
            if self.jumping && dream_sema::any::dispatches(self.cx.p, def, args) {
                self.lands_behind();
                return self.dead_place(l);
            }
            let face = self.cx.face(def);
            if face.machine.is_some() && self.is_of_another_processor(def, "calls") {
                self.dead_place(l)
            } else {
                let part = if self.jumping || face.jumps { Part::Chained } else { Part::Fn };
                let r = self.call_inst(InstKey { def, part, args }, &ops, &env, l, dst, on_fail);
                self.claim_results(def, args, &ops, r, l);
                r
            }
        };
        self.ask_results(def, args, &ops, r, l);
        let r = self.after_heap(kept, r, l);
        self.forget_maker(maker);
        if self.scopes.len() == depth {
            return r;
        }
        let r = if self.b.dead() { r } else { self.settle(r, l) };
        self.close_scopes(depth);
        if self.b.dead() { self.dead_place(l) } else { r }
    }

    fn call_for_a_part(&mut self, def: DefId, args: Tys, ops: &[Operand], env: &[EnvNode], l: Lay, on_fail: usize) -> Place {
        let at = self.lay(Ty::new(TyKind::View(l.ty)));
        let r = if self.should_splice(def, args, ops) {
            self.splice(def, args, ops, env, at, None, on_fail, true)
        } else {
            self.call_inst(InstKey { def, part: Part::Lent, args }, ops, env, at, None, on_fail)
        };
        if self.b.dead() { self.dead_place(l) } else { Place::Mem(Addr::ptr(self.read(r, at)[0])) }
    }
    fn should_splice(&self, def: DefId, args: Tys, ops: &[Operand]) -> bool {
        let sig = self.cx.p.sig(def);
        let known = ops.iter().any(|o| matches!(o.place, Place::Known(_)));
        if !known && !self.cx.opts.splices_small {
            return false;
        }
        if !self.cx.opts.inline || !self.cx.bodies.is_there(def) || sig.inline == InlineHint::Never && !self.cx.is_open_on_a_page(sig) || sig.cold || sig.newer && !self.abi.attrs.newer || sig.scalar || !self.may_splice_more() {
            return false;
        }
        if !sig.only_with.is_empty() || self.cx.is_companion(def) {
            return false;
        }
        if self.cx.shared.laws.lawful(def) || self.cx.opts.ordered && self.is_of_the_system(def) || self.cx.dispatches(&InstKey { def, part: Part::Fn, args }) {
            return false;
        }
        let turns = self.active.iter().filter(|d| **d == def).count();
        if self.active.len() >= MAX_DEPTH || turns > 1 || turns > 0 && self.splices + self.splices_in_small > MAX_SPLICES {
            return false;
        }
        let face = self.cx.face(def);
        if face.jumps || face.machine.is_some_and(|m| !self.cx.runs(m)) {
            return false;
        }
        if !sig.fails.is_empty() {
            let homeless = |(p, o): (&ParamFace, &Operand)| o.mode == Mode::Mut && matches!(o.place, Place::Vars(_) | Place::Packed(..)) && p.pinned;
            if face.params.iter().zip(ops).any(homeless) {
                return false;
            }
        }
        if known && face.params.iter().zip(ops).any(|(p, o)| p.kept && self.changes_homeless(o.place)) {
            return false;
        }
        if known && face.size <= Size::WithClosure {
            if face.size <= Size::NotWorthSharing || sig.inline == InlineHint::Always || self.cx.may_stop_in_std(def, args) {
                return true;
            }
            if !ops.iter().all(|o| !matches!(o.place, Place::Known(_)) || self.brings_nothing(o.place)) {
                return !self.spliced.contains(&(def, args));
            }
        }
        if !self.cx.opts.splices_small || turns > 0 {
            return false;
        }
        let in_registers = |o: &Operand| o.mode == Mode::Mut && matches!(o.place, Place::Vars(_) | Place::Packed(..));
        let small = self.abi.attrs.small;
        let forced = sig.inline == InlineHint::Always && face.size <= if ops.iter().any(in_registers) && !small { Size::Forced } else { Size::ForcedFromMemory };
        let nested = if small { NESTED_SPLICES_IN_SMALL } else { NESTED_SPLICES };
        forced || self.splices_in_small <= MAX_SPLICES && self.is_small(face.size) && !face.loops && (self.small_depth == 0 || self.small_splices < nested)
    }

    fn may_splice_more(&self) -> bool {
        if self.depth_in_small > 0 { self.splices_in_small <= 2 * MAX_SPLICES } else { self.splices <= MAX_SPLICES }
    }
    pub fn count_splice(&mut self) {
        if self.depth_in_small > 0 { self.splices_in_small += 1 } else { self.splices += 1 }
    }

    fn is_small(&self, size: Size) -> bool {
        size == Size::Tiny || size <= Size::WorthPlacingInLoops && self.placed_depth == 0 && !self.cx.opts.laws && self.is_in_a_loop()
    }
    pub fn is_in_a_loop(&self) -> bool {
        self.scopes.iter().any(|s| matches!(s, Scope::Loop { .. }))
    }

    fn is_of_the_system(&self, def: DefId) -> bool {
        let path = self.cx.p.path(def);
        ["std.sys.", "std.rt.", "std.task.", "std.alloc."].iter().any(|m| path.starts_with(m))
    }

    fn brings_nothing(&self, p: Place) -> bool {
        let Place::Known(k) = p else { return false };
        let Known::Closure { frame, id, .. } = &self.known[k as usize] else { return false };
        let f = &self.frames[*frame];
        f.body.closures[*id].captures.iter().all(|c| f.binds.get(c.local).is_some_and(|b| b.lay.size == 0 || self.brings_nothing(b.place)))
    }

    fn keeps_a_homeless(&self, keeps: bool, from: &[dream_thir::Origin], ops: &[Operand]) -> bool {
        !self.in_memory && (keeps || from.iter().any(|o| (o.into as usize) < ops.len())) && ops.iter().any(|o| self.changes_homeless(o.place))
    }
    fn changes_homeless(&self, p: Place) -> bool {
        let Place::Known(k) = p else { return false };
        match &self.known[k as usize] {
            Known::Closure { frame, id, .. } => {
                let f = &self.frames[*frame];
                f.body.closures[*id].captures.iter().filter_map(|c| Some((c.mode, f.binds.get(c.local)?.place))).any(|(mode, place)| mode == Mode::Mut && matches!(place, Place::Vars(_) | Place::Packed(..)) || self.changes_homeless(place))
            }
            Known::Iter { params, .. } => params.iter().any(|(b, mode)| *mode == Mode::Mut && matches!(b.place, Place::Vars(_) | Place::Packed(..)) || self.changes_homeless(b.place)),
        }
    }

    pub fn new_frame(&mut self, def: DefId, args: Tys, env: u32, ret: usize, fail: usize) -> usize {
        self.open_frame(def, args, env, ret, fail, Binds::of_whole)
    }
    pub fn part_frame(&mut self, def: DefId, args: Tys) -> usize {
        self.open_frame(def, args, NO_ENV, 0, 0, Binds::of_part)
    }
    fn open_frame(&mut self, def: DefId, args: Tys, env: u32, ret: usize, fail: usize, binds: fn(usize) -> Binds) -> usize {
        let body: &'a Body = self.cx.bodies.body(def).unwrap_or_else(|| panic!("the function {} has no body", self.cx.p.path(def)));
        let info = self.cx.info(def);
        let site = match self.frames.get(self.fr) {
            Some(caller) if self.cx.p.is_std(def) => if caller.site.is_none() && !self.cx.p.is_std(caller.def) { self.b.span } else { caller.site },
            _ => dream_base::Span::NONE,
        };
        let homes = (self.keeps_homes && !self.cx.p.is_std(def)).then(crate::homes::Kept::default);
        let visit = self.visit(self.frames.len(), false, ret);
        let states = self.cx.opts.tests && self.cx.p.fns.get(&def).is_some_and(|s| s.flavor == FnFlavor::Ghost);
        let holds = self.facts_hold(def, args);
        if !holds && body.value.0.is_some() && dream_thir::holds(self.cx.bodies.facts(def), body.value.0, fact::NEEDS_LAWS) {
            let name = self.cx.p.defs[def].name;
            let of = self.cx.lawless(args).map_or(String::new(), |t| format!(", and `{}` breaks them", self.cx.p.ty_str(t)));
            let d = Diag::error("E0710", self.cx.p.defs[def].span, format!("the `invariant` of what `{name}` makes is only proven for types whose order keeps its laws{of}"));
            self.cx.error_once(d.note("comparing must agree with itself: `a < b` and `b < a` never hold both, `a == b` holds where neither is less, and what is less than something small is less than something large; give the type such an order, or test with `if` what the `invariant` asks for"));
        }
        let is_lent = self.cx.is_lent_an_alloc(def, args);
        let holds_iterators = info.names_iterators || args.iter().any(|t| t.has(flags::OPAQUE));
        self.frames.push(Frame { is_lent, out_of_reach: None, holds_iterators, alive: FxHashMap::default(), parts: vec![], names: vec![], awaited: vec![], rests: vec![], closures_bound: FxHashMap::default(), closures_made: FxHashMap::default(), ends: vec![], visit, kept: self.frames.len() as u32, homes, site, def, body, info, args, binds: binds(body.locals.len()), mono: FxHashMap::default(), mono_below: FxHashMap::default(), held: Default::default(), nameless: Default::default(), env, ret, fail, out: fail, proven: !states && holds, facts: Default::default(), frees_by_itself: Default::default(), states, beyond: None, yields: None, given: None });
        self.frames.len() - 1
    }

    pub fn splice(&mut self, def: DefId, args: Tys, ops: &[Operand], env: &[EnvNode], l: Lay, dst: Option<Addr>, on_fail: usize, lends: bool) -> Place {
        let is_in_small = self.depth_in_small > 0 || self.cx.face(def).size > Size::WithClosure || !ops.iter().any(|o| matches!(o.place, Place::Known(_)));
        self.depth_in_small += is_in_small as u32;
        self.count_splice();
        if self.cx.face(def).size > Size::NotWorthSharing {
            self.spliced.insert((def, args));
        }
        let d = self.error_dst(l, dst);
        let join = self.b.join(Self::merge_args(l));
        let mut e = NO_ENV;
        for n in env {
            e = self.env_push(e, n.service, n.ty, n.addr);
        }
        self.push_scope(Scope::Body { join: Some(join), dst: d, lay: l });
        let ret = self.scopes.len() - 1;
        let caller = self.fr;
        let span = self.b.span;
        let frame = self.new_frame(def, args, e, ret, on_fail);
        self.go(frame);
        if lends {
            self.frames[frame].ends = crate::parts::ends(self.body());
        }
        self.active.push(def);
        let small = self.cx.p.sig(def).inline != InlineHint::Always && self.is_small(self.cx.face(def).size);
        let is_placed = small && self.cx.face(def).size != Size::Tiny;
        self.placed_depth += is_placed as u32;
        if small {
            self.small_splices = if self.small_depth == 0 { 0 } else { self.small_splices + 1 };
            self.small_depth += 1;
        }
        let body = self.body();
        let mut backs = vec![];
        let before = self.b.f.insts.len();
        self.marked(Mark::Enters, |s| {
            for (p, o) in body.params.iter().zip(ops) {
                let mut o = *o;
                if s.needs_home(s.fr, *p, &o) {
                    backs.push(s.give_home(&mut o));
                }
                s.declare(*p, o.place, o.lay, o.mode == Mode::Move);
            }
        });
        self.keep_entry(before);
        let r = self.eval_body(d);
        self.keep_result(r, l, Mark::Returns);
        self.small_depth -= small as u32;
        self.depth_in_small -= is_in_small as u32;
        self.placed_depth -= is_placed as u32;
        self.active.pop();
        self.go(caller);
        self.b.span = span;
        self.scopes.pop();
        let r = self.finish_splice(join, r, l, d);
        if !self.b.dead() {
            self.write_back(&backs);
        }
        r
    }
    fn needs_home(&self, frame: usize, p: LocalId, o: &Operand) -> bool {
        o.mode == Mode::Mut && matches!(o.place, Place::Vars(_) | Place::Packed(..)) && self.frames[frame].info.pinned.contains(p.0 as usize)
    }
    fn give_home(&mut self, o: &mut Operand) -> Writeback {
        let (home, to) = (self.home_of(o.place, o.lay).unwrap_or_else(|| self.temp(o.lay)).kept(), o.place);
        self.put(home, to, o.lay);
        o.place = Place::Mem(home);
        Writeback { from: home, to, lay: o.lay }
    }
    pub fn eval_body(&mut self, d: Option<Addr>) -> Place {
        let v = self.body().value.0;
        if self.cx.p.laws.contains_key(&self.frames[self.fr].def) {
            return self.law_holds();
        }
        let keeps = std::mem::replace(&mut self.b.keeps_ways, false);
        let r = if v.is_none() { Self::unit() } else { self.with_scratch(v, |s| s.eval_owning(&s.body().params, v, d)) };
        self.b.keeps_ways = keeps;
        r
    }
    fn finish_splice(&mut self, join: JoinId, r: Place, l: Lay, d: Option<Addr>) -> Place {
        if matches!(r, Place::Known(_)) && !self.b.reached(join) && !self.b.dead() {
            self.b.goto(join, &Vals::dead(Self::merge_args(l)));
            self.b.seal(join);
            return r;
        }
        self.deliver(join, r, l, d);
        self.collect(join, d)
    }

    pub fn call_value(&mut self, call: Option<ExprId>, p: Place, vl: Lay, ops: Vec<Operand>, l: Lay, dst: Option<Addr>, on_fail: usize) -> Place {
        if self.b.dead() {
            return self.dead_place(l);
        }
        let known = matches!(p, Place::Known(_));
        if let Place::Known(k) = p
            && self.may_splice_more()
        {
            let Known::Closure { frame, id, env, .. } = self.known[k as usize].clone() else { panic!("calling an iterator") };
            return self.splice_closure(frame, id, env, ops, l, dst, on_fail);
        }
        if known && !self.in_memory {
            self.start_over_in_memory();
            return self.dead_place(l);
        }
        let (p, vl) = if known { (p, vl) } else { self.through(p, vl) };
        if let TyKind::Fn(f) = vl.ty.kind()
            && self.keeps_a_homeless(false, f.from, &ops)
        {
            self.start_over_in_memory();
            return self.dead_place(l);
        }
        match vl.ty.kind() {
            TyKind::Closure(d, 1, _) if d.is_none() => {
                let key = InstKey { def: DefId::NONE, part: Part::TestTable, args: &[] };
                self.call_inst(key, &ops, &[], l, dst, on_fail)
            }
            TyKind::Closure(d, id, args) => {
                let mut all = vec![Operand { place: p, lay: vl, mode: Mode::Read }];
                all.extend(ops);
                self.call_inst(InstKey { def: d, part: Part::Closure(id), args }, &all, &[], l, dst, on_fail)
            }
            TyKind::Fn(f) if f.kind == FnKind::Address => {
                if let Some(e) = call.filter(|_| self.cx.takes_memory_over(f.params, f.needs)) {
                    self.tell_dropped(e, "a `static fn`", "it does not get the `Alloc` that this was made with", false);
                }
                let at = self.read(p, vl)[0];
                let abi = abi::link(self.cx, f);
                if !self.has_room(&abi.sig) {
                    return self.dead_place(l);
                }
                let sig = self.local_sig(&abi.sig);
                self.call_abi(Target::Indirect(at, sig), &abi, &ops, &[], l, dst, on_fail)
            }
            TyKind::Fn(f) => {
                let v = self.read(p, vl);
                if self.b.dead() {
                    return self.dead_place(l);
                }
                let mut env: Vec<EnvNode> = f.needs.iter().map(|n| self.env_find(*n)).collect();
                if self.cx.takes_memory_over(f.params, f.needs) {
                    let lent = call.and_then(|e| self.lends_to_a_kept_closure(e));
                    env.push(self.lent_node(lent));
                }
                let handlers: Vec<Ty> = env.iter().map(|n| n.ty).collect();
                let mut all = vec![Operand { place: Place::Val(v), lay: vl, mode: Mode::Read }];
                all.extend(ops);
                let key = InstKey { def: DefId::NONE, part: Part::Handed, args: intern_tys(&[&[vl.ty], &handlers[..]].concat()) };
                self.call_inst(key, &all, &env, l, dst, on_fail)
            }
            _ => panic!("calling a value of type {}", self.cx.p.ty_str(vl.ty)),
        }
    }
    pub fn local_sig(&mut self, sig: &Sig) -> SigId {
        if let Some(i) = self.sigs.iter().position(|s| s == sig) {
            return SigId(i as u32);
        }
        self.sigs.push(sig.clone());
        SigId(self.sigs.len() as u32 - 1)
    }

    fn splice_closure(&mut self, frame: usize, id: ClosureId, env: u32, mut ops: Vec<Operand>, l: Lay, dst: Option<Addr>, on_fail: usize) -> Place {
        self.count_splice();
        let c = &self.frames[frame].body.closures[id];
        let mut backs = vec![];
        for (p, o) in c.params.iter().zip(&mut ops) {
            if !self.needs_home(frame, p.local, o) {
                continue;
            }
            if !c.fails.is_empty() && !self.in_memory {
                self.start_over_in_memory();
                return self.dead_place(l);
            }
            backs.push(self.give_home(o));
        }
        let d = self.error_dst(l, dst);
        let join = self.b.join(Self::merge_args(l));
        self.push_scope(Scope::Body { join: Some(join), dst: d, lay: l });
        let ret = self.scopes.len() - 1;
        let (caller, span) = (self.fr, self.b.span);
        let frame = if l.ty.has(flags::CLOSURE | flags::OPAQUE) { self.copy_frame(frame) } else { frame };
        let visit = self.visit(frame, true, ret);
        let f = &mut self.frames[frame];
        let saved = (f.ret, f.fail, f.out, f.env, f.yields, f.visit);
        (f.ret, f.fail, f.out, f.env, f.yields, f.visit) = (ret, on_fail, on_fail, env, None, visit);
        self.go(frame);
        let c = &self.body().closures[id];
        self.closure_params(c, &ops);
        let r = self.with_scratch(c.body, |s| s.eval_closure(id, d));
        let f = &mut self.frames[frame];
        (f.ret, f.fail, f.out, f.env, f.yields, f.visit) = saved;
        self.go(caller);
        self.b.span = span;
        self.scopes.pop();
        let r = self.finish_splice(join, r, l, d);
        if !self.b.dead() {
            self.write_back(&backs);
        }
        r
    }
    fn copy_frame(&mut self, frame: usize) -> usize {
        let copy = self.frames[frame].clone();
        self.frames.push(copy);
        self.frames.len() - 1
    }
    pub fn closure_params(&mut self, c: &Closure, ops: &[Operand]) {
        for (p, o) in c.params.iter().zip(ops) {
            let t = self.body().locals[p.local].ty;
            let t = self.mono(t);
            let want = self.lay(t);
            let q = if matches!(o.place, Place::Known(_)) { o.place } else { self.fit(o.place, o.lay, want) };
            self.declare(p.local, q, want, o.mode == Mode::Move);
            if p.pat.is_some() {
                let b = self.bind_of(p.local);
                self.bind(p.pat, b.place, b.lay, o.mode == Mode::Move, &[]);
            }
        }
    }

    pub fn call_inst(&mut self, key: InstKey, ops: &[Operand], env: &[EnvNode], l: Lay, dst: Option<Addr>, on_fail: usize) -> Place {
        if self.b.dead() {
            return self.dead_place(l);
        }
        let (id, abi) = self.cx.inst(key);
        self.call_abi(Target::Func(id), abi, ops, env, l, dst, on_fail)
    }

    pub fn call_abi(&mut self, target: Target, abi: &FnAbi, ops: &[Operand], env: &[EnvNode], l: Lay, dst: Option<Addr>, on_fail: usize) -> Place {
        if std::mem::take(&mut self.jumping) {
            self.jump_to(target, abi, ops, env, dst, on_fail);
            return self.dead_place(l);
        }
        if self.lends_a_whole_and_its_part(ops) {
            self.start_over_in_memory();
            return self.dead_place(l);
        }
        let first_back = self.writebacks.len();
        let mut args = vec![];
        let ret_at = abi.ret_ptr.map(|_| dst.unwrap_or_else(|| self.temp(abi.ret)));
        if let Some(a) = ret_at {
            args.push(self.pointer(a));
        }
        let err_at = abi.err_ptr.map(|_| {
            let el = abi.errs.unwrap();
            match self.error_target(on_fail) {
                (t, _, Some(d)) if t == el.ty => d,
                _ => self.temp(el),
            }
        });
        if let Some(a) = err_at {
            args.push(self.pointer(a));
        }
        for (h, n) in abi.handlers.iter().zip(env) {
            debug_assert_eq!(h.ty, n.ty);
            if h.at.is_some() {
                args.push(self.pointer(n.addr.unwrap()));
            }
        }
        let mut outs: Vec<(Option<Place>, Lay)> = vec![];
        for (p, o) in abi.params.iter().zip(ops) {
            let place = match o.place {
                Place::Known(_) => self.lend(o.place, p.lay),
                _ if o.mode == Mode::Mut => o.place,
                _ => self.fit(o.place, o.lay, p.lay),
            };
            match p.pass {
                Pass::Value => args.extend(self.read(place, p.lay).iter()),
                Pass::InOut => {
                    args.extend(self.read(place, p.lay).iter());
                    let is_made_for_the_call = matches!(o.place, Place::Known(k) if matches!(self.known[k as usize], Known::Closure { .. }));
                    outs.push(((!is_made_for_the_call).then_some(place), p.lay));
                }
                Pass::Pointer => {
                    let a = match place {
                        Place::Mem(a) if !a.loose => a,
                        _ => {
                            let is_changed = p.mode == Mode::Mut && matches!(place, Place::Vars(_) | Place::Packed(..));
                            if is_changed { self.lies_in_memory_for_the_call(place, p.lay) } else { self.in_temp(place, p.lay) }
                        }
                    };
                    args.push(self.pointer(a));
                }
            }
        }
        if self.b.dead() {
            self.writebacks.truncate(first_back);
            return self.dead_place(l);
        }
        let backs = self.writebacks.split_off(first_back);
        if !backs.is_empty() && !self.in_memory && (l.ty.has(flags::CLOSURE | flags::OPAQUE) || self.puts_away(ops)) {
            self.start_over_in_memory();
            return self.dead_place(l);
        }
        let whole = (!abi.ret_words.is_empty()).then(|| dst.unwrap_or_else(|| self.temp(abi.ret)));
        let n = abi::ret_types(abi.ret).len() + abi.ret_words.len();
        let results = match (&abi.sig.errs, abi.errs) {
            (Some(errs), Some(el)) => {
                let (ok, err, payload) = self.b.invoke(target, &args, &abi.sig.rets, errs).unwrap();
                let next = self.b.cur;
                let mark = self.b.mark();
                self.b.cur = err;
                self.b.f.blocks[err].cold = true;
                let k = if el.ssa { el.n() } else { 0 };
                self.write_outs(&outs, &payload[k..]);
                self.write_back(&backs);
                let p = match err_at {
                    Some(a) => Place::Mem(a),
                    None => Place::Val(Vals::of(&payload[..k])),
                };
                self.raise(p, el, on_fail);
                self.b.rollback(mark);
                self.b.cur = next;
                ok
            }
            _ => self.b.call(target, &args, &abi.sig.rets),
        };
        if let Some(a) = whole {
            self.store_words(a, &abi.ret_words, &results[..n]);
        }
        self.write_outs(&outs, &results[n..]);
        self.write_back(&backs);
        if abi.ret.dead {
            self.b.unreachable();
            return self.dead_place(l);
        }
        match ret_at.or(whole) {
            Some(a) => Place::Mem(a),
            None => Place::Val(Vals::of(&results[..n])),
        }
    }
    fn puts_away(&self, ops: &[Operand]) -> bool {
        let given: Vec<Ty> = ops.iter().filter_map(|o| if let Place::Known(k) = o.place { Some(self.type_of_known(k)) } else { None }).collect();
        ops.iter().any(|o| o.mode == Mode::Mut && !matches!(o.place, Place::Known(_)) && o.lay.ty.has(flags::CLOSURE | flags::OPAQUE) && o.lay.ty.any(&mut |t| given.contains(&t)))
    }
    fn type_of_known(&self, k: u32) -> Ty {
        match &self.known[k as usize] {
            Known::Closure { ty, .. } => *ty,
            Known::Iter { def, args, .. } => Ty::new(TyKind::Opaque(*def, self.cx.args_when_kept(*def, args))),
        }
    }
    fn write_outs(&mut self, outs: &[(Option<Place>, Lay)], mut v: &[Value]) {
        for (p, l) in outs {
            if let Some(p) = p {
                self.write(*p, l, &v[..l.n()]);
            }
            v = &v[l.n()..];
        }
    }
    fn lends_a_whole_and_its_part(&self, ops: &[Operand]) -> bool {
        if self.in_memory || self.b.dead() || !ops.iter().any(|o| matches!(o.place, Place::Known(_))) {
            return false;
        }
        let mut lent: Vec<(Place, Lay)> = vec![];
        ops.iter().for_each(|o| self.lent_with(o.place, o.lay, o.mode, &mut lent));
        let is_same = |a: Place, b: Place| match (a, b) {
            (Place::Vars(a), Place::Vars(b)) => a == b,
            (Place::Packed(a, n), Place::Packed(b, m)) => (a, n) == (b, m),
            _ => false,
        };
        lent.iter().enumerate().any(|(i, a)| {
            let of = self.lies_in(a.0, a.1);
            lent[..i].iter().any(|b| !(is_same(a.0, b.0) && a.1.ty == b.1.ty) && self.lies_in(b.0, b.1).iter().any(|x| of.iter().any(|y| x.0 == y.0 && x.1 < y.2 && y.1 < x.2)))
        })
    }
    fn lent_with(&self, p: Place, lay: Lay, mode: Mode, out: &mut Vec<(Place, Lay)>) {
        match p {
            Place::Vars(_) | Place::Packed(..) if mode == Mode::Mut => out.push((p, lay)),
            Place::Known(k) => match &self.known[k as usize] {
                Known::Closure { frame, id, .. } => {
                    let f = &self.frames[*frame];
                    for c in f.body.closures[*id].captures.iter().filter(|c| !c.ghost) {
                        if let Some(b) = f.binds.get(c.local) {
                            self.lent_with(b.place, b.lay, c.mode, out);
                        }
                    }
                }
                Known::Iter { params, .. } => params.iter().for_each(|(b, mode)| self.lent_with(b.place, b.lay, *mode, out)),
            },
            _ => {}
        }
    }
    fn lies_in(&self, p: Place, lay: Lay) -> Vec<(Var, u32, u32)> {
        match p {
            Place::Vars(v) => (v..v + lay.n() as u32).map(|v| (v, 0, u32::MAX)).collect(),
            Place::Packed(s, n) => self.pieces[s as usize..(s + n) as usize].iter().map(|p| (p.var, p.shift as u32, p.shift as u32 + 8 * p.ty.bytes())).collect(),
            _ => vec![],
        }
    }
    pub fn in_temp(&mut self, p: Place, lay: Lay) -> Addr {
        let at = self.temp(lay);
        self.put(at, p, lay);
        at
    }
    pub fn lies_in_memory_for_the_call(&mut self, p: Place, lay: Lay) -> Addr {
        let is_there = |w: &&Writeback| w.lay.ty == lay.ty && match (w.to, p) {
            (Place::Vars(a), Place::Vars(b)) => a == b,
            (Place::Packed(a, n), Place::Packed(b, m)) => (a, n) == (b, m),
            _ => false,
        };
        let at = match self.writebacks.iter().find(is_there) {
            Some(w) => w.from,
            None => {
                let at = self.home_of(p, lay).unwrap_or_else(|| self.temp(lay));
                self.put(at, p, lay);
                at
            }
        };
        if !lay.zero() {
            self.writebacks.push(Writeback { from: at, to: p, lay });
        }
        at
    }
    fn write_back(&mut self, backs: &[Writeback]) {
        for w in backs {
            if let Place::Mem(to) = w.to
                && !w.lay.ssa
            {
                self.copy(to, w.from, w.lay, false);
                continue;
            }
            let v = self.load_all(w.from, w.lay);
            self.write(w.to, w.lay, &v);
        }
    }

    pub fn settle(&mut self, p: Place, l: Lay) -> Place {
        let start = self.writebacks.len();
        let p = self.lend(p, l);
        if self.writebacks.len() > start {
            self.writebacks.truncate(start);
            self.start_over_in_memory();
        }
        p
    }
    pub fn lend(&mut self, p: Place, l: Lay) -> Place {
        let Place::Known(k) = p else { return p };
        if self.b.dead() {
            return self.dead_place(l);
        }
        match self.known[k as usize].clone() {
            Known::Closure { frame, id, env, ty } => {
                self.same_iterator(ty, l, self.b.span);
                let cl = self.lay(ty);
                self.build_closure(frame, id, env, cl, None)
            }
            Known::Iter { def, args, params, env, lent, made_at, .. } => {
                let args = self.cx.args_when_kept(def, args);
                let ty = Ty::new(TyKind::Opaque(def, args));
                self.same_iterator(ty, l, made_at);
                let il = self.lay(ty);
                self.build_iterator(def, args, &params, env, lent, il)
            }
        }
    }

    fn build_closure(&mut self, frame: usize, id: ClosureId, env: u32, cl: Lay, dst: Option<Addr>) -> Place {
        let (fr, old) = (self.fr, self.frames[frame].env);
        self.go(frame);
        self.frames[frame].env = env;
        self.note_run_elsewhere(id);
        let body = self.body();
        let c = &body.closures[id];
        let lent_before = self.lent_as_nothing.is_some();
        self.lent_as_nothing.get_or_insert_default();
        let mut fields: Vec<(Place, Lay)> = vec![];
        for (i, cap) in c.captures.iter().enumerate() {
            let fl = cl.fields()[i].lay;
            if cap.ghost {
                fields.push((Self::unit(), fl));
                continue;
            }
            let b = self.bind_of(cap.local);
            let by_ref = matches!(fl.ty.kind(), TyKind::MutRef(_)) && fl.ty != b.lay.ty;
            if !by_ref {
                let is_lent = matches!(b.place, Place::Known(k) if b.lay.zero() && !self.lent_as_nothing.as_mut().unwrap().insert(k));
                let p = if is_lent { Self::unit() } else { self.lend(b.place, b.lay) };
                fields.push((p, fl));
                continue;
            }
            let p = self.settle(b.place, b.lay);
            if fl.n() == 2 {
                fields.push((p, b.lay));
                continue;
            }
            let a = match p {
                Place::Mem(a) => a,
                _ => {
                    let is_changed = cap.mode == Mode::Mut && matches!(p, Place::Vars(_) | Place::Packed(..));
                    if is_changed { self.lies_in_memory_for_the_call(p, b.lay) } else { self.in_temp(p, b.lay) }
                }
            };
            let v = self.pointer(a);
            fields.push((Place::Val(Vals::of(&[v])), fl));
        }
        if !lent_before {
            self.lent_as_nothing = None;
        }
        let TyKind::Closure(d, k, args) = cl.ty.kind() else { unreachable!() };
        let outer = self.cx.outer_allocs_of_closure(d, k, args).into_iter().map(|(_, by)| self.envs[self.env_by(by).expect("a closure is made where its outer `Alloc` is not known") as usize]).collect::<Vec<_>>();
        let services: Vec<EnvNode> = self.cx.closure_services(d, k, args).into_iter().map(|(need, _)| self.env_find(need)).collect();
        for (i, n) in outer.into_iter().chain(services).enumerate() {
            let fl = cl.fields()[c.captures.len() + i].lay;
            let v = match n.addr {
                Some(a) => Vals::of(&[self.pointer(a)]),
                None => Vals::EMPTY,
            };
            fields.push((Place::Val(v), fl));
        }
        self.frames[frame].env = old;
        self.go(fr);
        if cl.ssa && dst.is_none() {
            return Place::Val(fields.iter().flat_map(|(p, l)| self.read(*p, l).to_vec()).collect());
        }
        let d = dst.unwrap_or_else(|| self.temp(cl));
        for ((p, l), f) in fields.iter().zip(cl.fields()) {
            self.put(d.add(f.off), *p, l);
        }
        Place::Mem(d)
    }

    pub fn open_closure(&mut self, d: DefId, id: u32, args: Tys, env: Place, el: Lay) {
        self.frames[self.fr].held.borrow_mut().extend(self.cx.held_in_closure(d, id, args).into_iter().map(|(of, full)| (of, vec![(NO_ENV, full)])));
        let c = &self.cx.bodies.body(d).unwrap().closures[ClosureId(id)];
        for (i, cap) in c.captures.iter().enumerate() {
            if cap.ghost {
                continue;
            }
            let (p, fl) = self.field(env, el, i as u32);
            let t = self.cx.mono_in_closure(d, id, cap.ty, args);
            let cl = self.lay(t);
            let place = if matches!(fl.ty.kind(), TyKind::MutRef(_)) && fl.ty != t {
                self.through_to(p, fl, Some(t)).0
            } else if self.body().locals[cap.local].mutable && cl.ssa && !matches!(p, Place::Mem(_)) {
                let v = self.read(p, cl);
                self.new_vars(cl, &v)
            } else {
                p
            };
            self.set_bind(cap.local, place, cl);
        }
        let mut e = self.frames[self.fr].env;
        let of_the_alloc = self.cx.info(d).provides_for[id as usize];
        let alloc = self.cx.alloc_service();
        let outer = self.cx.outer_allocs_of_closure(d, id, args).into_iter().map(|(ty, by)| (alloc, ty, by));
        let services = self.cx.closure_services(d, id, args).into_iter().map(|(service, ty)| (service, ty, if self.cx.is_alloc(service) { of_the_alloc } else { Provider::Caller }));
        let (outer, services): (Vec<_>, Vec<_>) = (outer.collect(), services.collect());
        let (has_outer, has_its_own) = (!outer.is_empty(), services.iter().any(|s| s.0 == alloc));
        for (i, (service, ty, by)) in outer.into_iter().chain(services).enumerate() {
            let hl = self.lay(ty);
            let addr = if hl.zero() {
                None
            } else {
                let (p, fl) = self.field(env, el, (c.captures.len() + i) as u32);
                let v = self.read(p, fl);
                Some(Addr::ptr(v[0]))
            };
            e = self.env_push_by(by, e, service, ty, addr);
        }
        self.frames[self.fr].env = e;
        if has_outer && !has_its_own {
            self.frames[self.fr].env = self.env_push_by(of_the_alloc, e, alloc, Ty::UNIT, None);
        }
        if self.cx.opts.tells_leaks != Told::Nothing {
            self.frames[self.fr].out_of_reach = self.cx.alloc_out_of_reach(d, id, args);
        }
    }

    pub fn owned_closure(&mut self, id: ClosureId, to: Ty) -> Place {
        let (def, args) = (self.frames[self.fr].def, self.frames[self.fr].args);
        let n = self.cx.generic_count(def);
        let ty = self.mono(Ty::new(TyKind::Closure(def, id.0, intern_tys(&args[..n]))));
        let cl = self.lay(ty);
        let env = self.frames[self.fr].env;
        self.own_closure_of(self.fr, id, env, cl, to)
    }
    pub fn own_held_closure(&mut self, p: Place, cl: Lay, to: Ty) -> Place {
        if self.b.dead() {
            return Place::Val(Vals::dead(2));
        }
        if let Place::Known(k) = p
            && let Known::Closure { frame, id, env, .. } = self.known[k as usize].clone()
        {
            return self.own_closure_of(frame, id, env, cl, to);
        }
        let ptr = if self.cx.lies_in_place(cl.ty) {
            let word = self.b.pointer();
            let at = self.word_in_place();
            let whole = self.pointer(at);
            let none = self.b.iconst(word, 0);
            self.b.store(none, whole, 0, Mem::natural(word));
            self.put(at, p, cl);
            self.b.load(word, whole, 0, Mem::natural(word))
        } else if cl.zero() {
            self.dangling(cl)
        } else {
            let ptr = self.allocate(cl);
            if !self.b.dead() {
                self.put(Addr::ptr(ptr), p, cl);
            }
            ptr
        };
        self.with_table(ptr, crate::behind::Content::Value(cl.ty), Some(to))
    }
    fn own_closure_of(&mut self, frame: usize, id: ClosureId, env: u32, cl: Lay, to: Ty) -> Place {
        if self.cx.lies_in_place(cl.ty) {
            return self.closure_in_place(frame, id, env, cl, to);
        }
        let ptr = if cl.zero() {
            self.dangling(cl)
        } else {
            self.allocate(cl)
        };
        let start = self.writebacks.len();
        self.build_closure(frame, id, env, cl, Some(Addr::ptr(ptr)));
        if self.writebacks.len() > start {
            self.writebacks.truncate(start);
            self.start_over_in_memory();
        }
        self.with_table(ptr, crate::behind::Content::Value(cl.ty), Some(to))
    }
    fn closure_in_place(&mut self, frame: usize, id: ClosureId, env: u32, cl: Lay, to: Ty) -> Place {
        let word = self.b.pointer();
        let at = self.word_in_place();
        let whole = self.pointer(at);
        let none = self.b.iconst(word, 0);
        self.b.store(none, whole, 0, Mem::natural(word));
        let start = self.writebacks.len();
        self.build_closure(frame, id, env, cl, Some(at));
        if self.writebacks.len() > start {
            self.writebacks.truncate(start);
            self.start_over_in_memory();
        }
        if self.b.dead() {
            return Place::Val(Vals::dead(2));
        }
        let whole = self.pointer(at);
        let held = self.b.load(word, whole, 0, Mem::natural(word));
        self.with_table(held, crate::behind::Content::Value(cl.ty), Some(to))
    }
    fn word_in_place(&mut self) -> Addr {
        let size = self.b.pointer().bytes();
        Addr::slot(self.b.slot(size as u64, size))
    }
    pub fn opened_in_place(&mut self, held: Value) -> Place {
        let at = Addr { temp: false, ..self.word_in_place() };
        let to = self.pointer(at);
        let word = self.b.pointer();
        self.b.store(held, to, 0, Mem::natural(word));
        Place::Mem(at)
    }
    pub fn allocate(&mut self, l: Lay) -> Value {
        let l = self.solid(l);
        self.allocate_bytes(l.size, l.align)
    }
    pub fn allocate_bytes(&mut self, size: u64, align: u32) -> Value {
        let pl = self.lay(Ty::ptr(Ty::U8));
        match self.ask_alloc("alloc", None, size, align, pl) {
            Some(p) => self.read(p, pl)[0],
            None => Value::NONE,
        }
    }
    pub fn free_bytes(&mut self, p: Value, size: u64, align: u32) {
        let unit = self.lay(Ty::UNIT);
        self.ask_alloc("free", Some(p), size, align, unit);
    }
    fn ask_alloc(&mut self, method: &str, p: Option<Value>, size: u64, align: u32, ret: Lay) -> Option<Place> {
        if self.b.dead() {
            return None;
        }
        let node = self.env_find(Ty::new(TyKind::Service(self.cx.lang.alloc, &[])));
        let method = self.cx.p.services[&self.cx.lang.alloc].methods.iter().find(|m| m.0.as_str() == method).unwrap().1;
        let (ul, pl) = (self.lay(Ty::USIZE), self.lay(Ty::ptr(Ty::U8)));
        let (n, a) = (self.b.size(size as i64), self.b.size(align as i64));
        let read = |v, lay| Operand { place: Place::Val(Vals::of(&[v])), lay, mode: Mode::Read };
        let ops = p.map(|p| read(p, pl)).into_iter().chain([read(n, ul), read(a, ul)]).collect();
        let out = self.frames[self.fr].out;
        Some(self.call_handler(None, node, method, &[], ops, ret, None, out))
    }

    pub fn failing(&mut self, e: ExprId, dst: Option<Addr>, target: usize) -> Place {
        let l = self.lay_of(e);
        if self.b.dead() {
            return self.dead_place(l);
        }
        if let ExprKind::Call { .. } = self.kind(e) {
            let here = self.body().exprs[e].span;
            let span = self.enter(here);
            let r = self.call(e, l, dst, target);
            self.b.span = span;
            if self.b.dead() {
                return self.dead_place(l);
            }
            return match dst {
                Some(d) if !l.ssa => {
                    let r = self.settle(r, l);
                    if !matches!(r, Place::Mem(a) if (a.base, a.off) == (d.base, d.off)) {
                        self.put(d, r, l);
                    }
                    Place::Mem(d)
                }
                _ => r,
            };
        }
        let fr = self.fr;
        let saved = (self.frames[fr].fail, self.frames[fr].out);
        (self.frames[fr].fail, self.frames[fr].out) = (target, target);
        let r = self.eval(e, dst);
        (self.frames[fr].fail, self.frames[fr].out) = saved;
        r
    }
    pub fn push_catch(&mut self, call: ExprId) -> (JoinId, usize) {
        let set = match self.kind(call) {
            ExprKind::Call { fails, .. } => self.mono(fails),
            _ => Ty::error_set(&[]),
        };
        let lay = self.lay(set);
        let dst = self.error_dst(lay, None);
        let join = self.b.join(Self::merge_args(lay));
        self.b.set_cold(join);
        let next = self.frames[self.fr].out;
        self.push_scope(Scope::Catch { join, set, lay, dst, next });
        (join, self.scopes.len() - 1)
    }
    pub fn caught(&mut self, scope: usize) -> (Lay, Option<Addr>) {
        let Scope::Catch { lay, dst, .. } = self.scopes[scope] else { unreachable!() };
        (lay, dst)
    }

    pub fn propagate(&mut self, call: ExprId, map: ErrorMap, dst: Option<Addr>) -> Place {
        let target = self.frames[self.fr].fail;
        let ErrorMap::From { def, args } = map else { return self.failing(call, dst, target) };
        let args = self.mono_list(args);
        let after = self.b.join(0);
        let (join, scope) = self.push_catch(call);
        let (sl, sd) = self.caught(scope);
        let r = self.failing(call, dst, scope);
        self.scopes.pop();
        self.b.goto(after, &[]);
        let v = self.b.seal(join);
        if !self.b.dead() {
            let p = match sd {
                Some(d) => Place::Mem(d),
                None => Place::Val(v),
            };
            self.convert_error(p, sl, def, args, target);
        }
        self.b.seal(after);
        r
    }
    fn convert_error(&mut self, p: Place, sl: Lay, def: DefId, args: Tys, target: usize) {
        let TyKind::ErrorSet(ts) = sl.ty.kind() else { unreachable!() };
        let from = self.cx.mono(self.cx.p.sig(def).params[0].ty, args);
        let joins: Vec<(u32, JoinId)> = (0..ts.len() as u32).map(|i| (i, self.b.join(0))).collect();
        self.switch_variant(p, sl, &joins, None);
        for (i, j) in joins {
            self.b.seal(j);
            let (inner, il) = self.variant_field(p, sl, i, 0);
            if ts[i as usize] == from {
                let rl = self.lay(self.cx.mono(self.cx.p.sig(def).ret, args));
                let out = self.frames[self.fr].out;
                let r = self.call_def(def, args, vec![Operand { place: inner, lay: il, mode: Mode::Move }], rl, None, out);
                let r = self.settle(r, rl);
                let set = self.lay(Ty::error_set(&[rl.ty]));
                self.raise(r, set, target);
            } else {
                let set = self.lay(Ty::error_set(&[ts[i as usize]]));
                self.raise(inner, set, target);
            }
        }
    }
    pub fn propagate_result_error(&mut self, p: Place, el: Lay, map: ErrorMap) {
        if self.b.dead() {
            return;
        }
        let s = self.frames[self.fr].ret;
        let Scope::Body { lay: rl, dst, .. } = self.scopes[s] else { unreachable!() };
        let returns_result = matches!(rl.ty.kind(), TyKind::Adt(d, _) if d == self.cx.lang.result);
        let (p, el) = match map {
            ErrorMap::From { def, args } => {
                let args = self.mono_list(args);
                let ol = self.lay(self.cx.mono(self.cx.p.sig(def).ret, args));
                let out = self.frames[self.fr].out;
                (self.call_def(def, args, vec![Operand { place: p, lay: el, mode: Mode::Move }], ol, None, out), ol)
            }
            _ => (p, el),
        };
        if returns_result && self.cx.p.fns.get(&self.frames[self.fr].def).is_none_or(|s| s.fails.is_empty()) {
            let want = rl.variant(1).fields[0].lay;
            let p = if matches!(want.ty.kind(), TyKind::ErrorSet(_)) && want.ty != el.ty {
                let from = if matches!(el.ty.kind(), TyKind::ErrorSet(_)) { el } else { self.lay(Ty::error_set(&[el.ty])) };
                self.widen(p, from, want, None)
            } else {
                p
            };
            let r = self.make_variant(rl, 1, &[(p, want)], dst);
            return self.return_place(r);
        }
        let set = if matches!(el.ty.kind(), TyKind::ErrorSet(_)) { el } else { self.lay(Ty::error_set(&[el.ty])) };
        let target = self.frames[self.fr].fail;
        self.raise(p, set, target);
    }

    pub fn to_result(&mut self, call: ExprId, l: Lay, dst: Option<Addr>) -> Place {
        let d = self.error_dst(l, dst);
        let end = self.b.join(Self::merge_args(l));
        let (join, scope) = self.push_catch(call);
        let (sl, sd) = self.caught(scope);
        let vl = self.lay_of(call);
        let v = self.failing(call, None, scope);
        self.scopes.pop();
        if !self.b.dead() {
            let r = self.make_variant(l, 0, &[(v, vl)], d);
            self.deliver(end, r, l, d);
        }
        let x = self.b.seal(join);
        if !self.b.dead() {
            let p = sd.map_or(Place::Val(x), Place::Mem);
            let want = l.variant(1).fields[0].lay;
            let p = if want.ty == sl.ty { p } else { self.variant_field(p, sl, 0, 0).0 };
            let r = self.make_variant(l, 1, &[(p, want)], d);
            self.deliver(end, r, l, d);
        }
        self.collect(end, d)
    }

    pub fn catch(&mut self, value: ExprId, arms: dream_base::List<Arm>, l: Lay, dst: Option<Addr>) -> Place {
        let d = self.error_dst(l, dst);
        let end = self.b.join(Self::merge_args(l));
        let (join, scope) = self.push_catch(value);
        let (sl, sd) = self.caught(scope);
        let (vl, loose) = (self.lay_of(value), self.loose.len());
        let p = self.failing(value, if l.ty == Ty::UNIT { None } else { d }, scope);
        self.scopes.pop();
        let ours = !p.is_refilled() && self.is_left_to_us(value, vl, loose);
        self.let_fall(value, p, vl, l, ours);
        self.deliver_success(end, p, l, l, d);
        let v = self.b.seal(join);
        if !self.b.dead() {
            let p = sd.map_or(Place::Val(v), Place::Mem);
            let ours = !p.is_refilled() && self.fails_with_ours(value, sl);
            self.ignores_errors = !ours && self.tells_all();
            let r = self.match_arms(p, sl, arms, l, d, Mode::Move, !p.is_refilled(), self.here_if(ours));
            self.deliver(end, r, l, d);
        }
        self.collect(end, d)
    }

    pub fn provide(&mut self, service: Ty, handler: LocalId, value: ExprId) {
        let service = self.mono(service);
        let t = self.body().locals[handler].ty;
        let h = self.mono(t);
        let env = self.frames[self.fr].env;
        let record = {
            let this = &*self;
            this.cx.handler_type(service, h, &|n| this.env_type(n))
        };
        let is_alloc = self.cx.is_alloc(service);
        let addr = self.make_record(service, record, |s, a| {
            let hl = s.lay(record).fields()[0].lay;
            let p = match a {
                Some(d) => {
                    s.eval_into(value, d);
                    Place::Mem(d)
                }
                None => {
                    s.effect(value);
                    Self::unit()
                }
            };
            s.set_bind(handler, p, hl);
            if !s.b.dead() && !is_alloc && s.dies(handler) {
                s.defer_drop(handler, true);
            }
        });
        if let Some(at) = addr.filter(|_| self.cx.is_heap(record)) {
            self.note_that_a_heap_begins(at);
            self.say_that_a_heap_stays(record, at);
            if matches!(self.kind(value), ExprKind::Adt { .. }) {
                self.give_a_first_piece(record, at);
            }
        }
        self.frames[self.fr].env = self.env_push_by(Provider::Handler(handler), env, service, record, addr);
    }
    fn say_that_a_heap_stays(&mut self, record: Ty, at: Addr) {
        if self.b.dead() || self.frame_moves || self.cx.opts.small || self.cx.opts.target.is_wasm() {
            return;
        }
        let heap = &self.lay(record).fields()[0];
        let place = self.pointer(at.add(heap.off));
        let place = Operand { place: Place::Val(Vals::of(&[place])), lay: self.lay(Ty::ptr(heap.lay.ty)), mode: Mode::Read };
        let (unit, out) = (self.lay(Ty::UNIT), self.frames[self.fr].out);
        self.call_def(self.cx.lang.heap_stays, &[], vec![place], unit, None, out);
    }
    pub fn give_a_first_piece(&mut self, record: Ty, at: Addr) {
        const BYTES: i64 = 384;
        const ALIGN: u32 = 16;
        if self.b.dead() || self.frame_moves || self.cx.opts.small || self.cx.opts.target.is_wasm() {
            return;
        }
        let heap = &self.lay(record).fields()[0];
        let piece = Addr::slot(self.b.slot(BYTES as u64, ALIGN));
        let (from, bytes) = (self.pointer(piece), self.b.size(BYTES));
        let heap = Operand { place: Place::Mem(at.add(heap.off)), lay: heap.lay, mode: Mode::Mut };
        let from = Operand { place: Place::Val(Vals::of(&[from])), lay: self.lay(Ty::ptr(Ty::U8)), mode: Mode::Read };
        let bytes = Operand { place: Place::Val(Vals::of(&[bytes])), lay: self.lay(Ty::USIZE), mode: Mode::Read };
        let (unit, out) = (self.lay(Ty::UNIT), self.frames[self.fr].out);
        self.call_def(self.cx.lang.heap_starts_in, &[], vec![heap, from, bytes], unit, None, out);
    }
    pub fn env_type(&self, service: Ty) -> Option<Ty> {
        let mut e = self.frames[self.fr].env;
        while e != NO_ENV {
            let n = self.envs[e as usize];
            if n.service == service {
                return Some(n.ty);
            }
            e = n.parent;
        }
        None
    }
    pub fn make_record(&mut self, service: Ty, record: Ty, init: impl FnOnce(&mut Self, Option<Addr>)) -> Option<Addr> {
        let rl = self.lay(record);
        let TyKind::Closure(_, _, parts) = record.kind() else { unreachable!() };
        let addr = if rl.zero() {
            init(self, None);
            None
        } else {
            let a = self.temp(rl).kept();
            init(self, Some(a.add(rl.fields()[0].off)));
            for (k, need) in self.cx.handler_needs(service, parts[0]).into_iter().enumerate() {
                let n = self.env_find(need);
                if let Some(x) = n.addr {
                    let v = self.pointer(x);
                    self.store(a.add(rl.fields()[k + 1].off), v);
                }
            }
            Some(a)
        };
        if self.cx.release_method(parts[0], false).is_some() {
            let at = addr.unwrap_or(Addr::ptr(Value::NONE));
            self.defer(Action::Release { ty: Ty::tuple(&[service, record]), addr: at });
        }
        addr
    }
    pub fn release_handler(&mut self, ty: Ty, addr: Addr) {
        let TyKind::Tuple([service, record]) = ty.kind() else { unreachable!() };
        let TyKind::Closure(_, _, parts) = record.kind() else { unreachable!() };
        let (def, args) = self.cx.release_method(parts[0], self.ends_program).unwrap();
        let rl = self.lay(*record);
        let node = EnvNode { service: *service, ty: *record, addr: (!rl.zero()).then_some(addr), parent: NO_ENV, by: Provider::Caller };
        let (p, hl) = self.handler_value(node);
        let env = self.handler_env(node, def, args);
        let ul = self.lay(Ty::UNIT);
        let out = self.frames[self.fr].out;
        self.ending = true;
        self.call_with(def, args, vec![Operand { place: p, lay: hl, mode: Mode::Mut }], env, ul, None, out);
        self.ending = false;
    }
}
