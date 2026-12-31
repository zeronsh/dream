use crate::call::Operand;
use crate::cx::{Cx, Returning};
use crate::fx::*;
use crate::layout::{Kind, Lay};
use crate::lent::Lends;
use crate::pat::Step;
use crate::scan::Until;
use crate::ssa::*;
use crate::turns::Owns;
use dream_borrow::{GivenBack, Homes, VARIANT, Whose, runs_in_a_box};
use dream_ir::{Hint, Type, Value};
use dream_thir::*;
use std::sync::Arc;

const MOST_ONE_BY_ONE: u64 = 16;

enum Unbound {
    Whole(Place, Lay),
    Rest { list: Bind, named: (usize, usize) },
    Middle { array: Bind, before: usize, count: u64 },
    Shown { by: LocalId, list: Bind, named: (usize, usize) },
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    #[inline]
    pub fn frees_all(&self) -> bool {
        self.cx.opts.returning != Returning::Never && (self.alloc_takes_back() || self.ending_what_a_closure_took.is_some() && self.is_ending_what_a_closure_took())
    }
    #[inline(never)]
    fn is_ending_what_a_closure_took(&self) -> bool {
        self.ending_what_a_closure_took == Some(self.fr) && self.has_closures_in_a_shared_arena()
    }
    fn has_closures_in_a_shared_arena(&self) -> bool {
        !self.body().closures.is_empty() && self.current_alloc().is_some_and(|record| self.cx.is_arena(record) && !self.cx.is_own_arena(record))
    }
    fn is_what_a_closure_took(&mut self, l: LocalId) -> bool {
        let (b, def) = (self.body(), self.frames[self.fr].def);
        let ty = self.type_of_local(l);
        if let TyKind::Closure(d, id, _) = ty.kind() {
            return d == def && b.closures[ClosureId(id)].moves;
        }
        let takes = |id: &ClosureId| b.closures[*id].captures.iter().any(|q| q.local == l && q.mode == Mode::Move && !q.ghost);
        let taking: Vec<ClosureId> = b.closures.ids().filter(takes).collect();
        !taking.is_empty() && self.cx.owns_in_place(ty) && self.homes_here().as_ref().as_ref().is_some_and(|h| taking.iter().all(|id| h.only_looks_at(*id, l)))
    }
    pub fn while_it_ends<R>(&mut self, l: LocalId, f: impl FnOnce(&mut Self) -> R) -> R {
        let was = self.ending_what_a_closure_took;
        if self.has_closures_in_a_shared_arena() && self.is_what_a_closure_took(l) {
            self.ending_what_a_closure_took = Some(self.fr);
        }
        let r = f(self);
        self.ending_what_a_closure_took = was;
        r
    }
    pub fn frees_here(&self) -> bool {
        self.frees_all() && self.frees_by_itself()
    }
    pub fn dies_in_parts(&self, l: LocalId) -> bool {
        self.is_below_another_alloc() && self.homes_here().as_ref().as_ref().is_some_and(|h| h.whose(l) == Some(Whose::Each))
    }
    #[inline]
    pub fn frees_by_itself(&self) -> bool {
        let f = &self.frames[self.fr];
        *f.frees_by_itself.get_or_init(|| f.info.plain && self.cx.opts.returning != Returning::Never && !self.cx.p.frees_by_hand(f.def) && !self.cx.roles.manages.contains(&f.def))
    }
    pub fn frees(&self, ty: Ty) -> bool {
        self.frees_here() || self.frames[self.fr].holds_iterators && self.cx.may_have_to_end(ty) && self.frees_by_itself()
    }
    fn ends_iterators(&self) -> bool {
        self.frames[self.fr].holds_iterators && self.frees_by_itself()
    }
    fn frees_local(&mut self, l: LocalId) -> bool {
        self.frees_here() || self.ends_iterators() && {
            let ty = self.type_of_local(l);
            self.cx.may_have_to_end(ty)
        }
    }
    pub fn holds_parts(&mut self, l: Lay) -> bool {
        self.frees_here() && self.cx.owns(l.ty) != Owns::Nothing
    }
    pub fn dies(&mut self, l: LocalId) -> bool {
        !self.stays_until_the_end(l) && self.may_die(l)
    }
    pub fn frees_each(&self) -> bool {
        let alloc = self.alloc_of_env();
        self.cx.opts.leaks || alloc.takes_back && !alloc.is_of_std || self.tells_all() && self.cx.p.defs[self.frames[self.fr].def].kind == DefKind::Test
    }
    fn stays_until_the_end(&self, l: LocalId) -> bool {
        self.frames[self.fr].info.lasting.contains(l.0 as usize) && !self.frees_each() && !(self.is_below_another_alloc() && self.homes_here().as_ref().as_ref().is_some_and(|h| h.whose(l).is_some()))
    }
    pub fn env_of(&self, l: LocalId) -> Option<u32> {
        if self.alloc_of_env().is_the_callers {
            return Some(self.frames[self.fr].env);
        }
        let homes = self.homes_here();
        match homes.as_ref().as_ref().and_then(|h| h.whose(l)) {
            None => Some(self.frames[self.fr].env),
            Some(Whose::Each) => self.is_below_another_alloc().then_some(self.frames[self.fr].env),
            Some(whose) => self.env_with(whose),
        }
    }
    pub fn env_with(&self, whose: Whose) -> Option<u32> {
        match whose {
            Whose::Caller => self.env_by(Provider::Caller),
            Whose::Handler(h) => self.env_by(Provider::Handler(h)),
            Whose::Each => None,
        }
    }
    fn env_given_back_to(&self, given: GivenBack) -> Option<u32> {
        match given {
            GivenBack::ToOurs => Some(self.frames[self.fr].env),
            GivenBack::To(whose) => self.env_with(whose),
        }
    }
    pub fn env_by(&self, by: Provider) -> Option<u32> {
        let mut env = self.frames[self.fr].env;
        while env != NO_ENV {
            let node = self.envs[env as usize];
            if node.by == by && self.cx.is_alloc(node.service) {
                return Some(env);
            }
            env = node.parent;
        }
        None
    }
    pub fn env_of_the_replaced(&mut self, e: ExprId, lay: Lay) -> Option<u32> {
        self.env_of_what_goes(e, lay, |h| h.whose_replaced(e)?)
    }
    pub fn env_of_the_unnamed(&mut self, e: ExprId, lay: Lay) -> Option<u32> {
        self.env_of_what_goes(e, lay, |h| h.whose_made(e))
    }
    pub fn env_of_what_a_loop_gets(&mut self, iter: ExprId) -> Option<u32> {
        if !self.an_outer_alloc_takes_back() || !self.frees_by_itself() || self.is_a_view(iter) || self.is_seen_by_a_pointer(iter) {
            return None;
        }
        let whose = self.homes_here().as_ref().as_ref()?.whose_made(iter)?;
        let of = self.env_with(whose)?;
        self.beside(Some(of), |s| s.frees_here()).then_some(of)
    }
    fn env_of_what_goes(&mut self, e: ExprId, lay: Lay, whose: impl FnOnce(&Homes) -> Option<Whose>) -> Option<u32> {
        if !self.an_outer_alloc_takes_back() || self.cx.owns(lay.ty) == Owns::Nothing || self.is_a_view(e) {
            return None;
        }
        self.env_of_what_is_lent(e, whose)
    }
    fn env_of_what_is_lent(&mut self, e: ExprId, whose: impl FnOnce(&Homes) -> Option<Whose>) -> Option<u32> {
        if !self.frees_by_itself() || self.is_seen_by_a_pointer(e) {
            return None;
        }
        let whose = whose(self.homes_here().as_ref().as_ref()?)?;
        let of = self.env_with(whose)?;
        self.beside(Some(of), |s| s.frees_here()).then_some(of)
    }
    pub fn beside<R>(&mut self, of: Option<u32>, run: impl FnOnce(&mut Self) -> R) -> R {
        let env = self.frames[self.fr].env;
        self.frames[self.fr].env = of.unwrap_or(env);
        let r = run(self);
        self.frames[self.fr].env = env;
        r
    }
    pub fn beside_its_alloc<R>(&mut self, l: LocalId, run: impl FnOnce(&mut Self) -> R) -> Option<R> {
        let of = self.env_of(l)?;
        let env = std::mem::replace(&mut self.frames[self.fr].env, of);
        let r = run(self);
        self.frames[self.fr].env = env;
        Some(r)
    }
    pub fn beside_an_alloc_that_takes_back(&mut self, run: impl FnOnce(&mut Self)) {
        let here = self.frames[self.fr].env;
        let mut env = here;
        while env != NO_ENV {
            let node = self.envs[env as usize];
            if self.cx.is_alloc(node.service) && (self.cx.takes_single_values_back(node.ty) || matches!(node.by, Provider::Caller | Provider::Other)) {
                break;
            }
            env = node.parent;
        }
        self.frames[self.fr].env = if env == NO_ENV { here } else { env };
        run(self);
        self.frames[self.fr].env = here;
    }
    pub fn is_below_another_alloc(&self) -> bool {
        let mut env = self.frames[self.fr].env;
        let mut is_inside = false;
        while env != NO_ENV {
            let node = self.envs[env as usize];
            if self.cx.is_alloc(node.service) {
                if is_inside {
                    return true;
                }
                is_inside = true;
            }
            env = node.parent;
        }
        false
    }
    pub fn an_outer_alloc_takes_back(&self) -> bool {
        self.alloc_of_env().an_outer_one_takes_back
    }
    pub fn finds_an_outer_alloc_that_takes_back(&self, mut env: u32) -> bool {
        let mut is_inside = false;
        while env != NO_ENV {
            let node = self.envs[env as usize];
            if self.cx.is_alloc(node.service) {
                if is_inside && self.cx.takes_single_values_back(node.ty) {
                    return true;
                }
                if matches!(node.by, Provider::Caller | Provider::Other) {
                    return false;
                }
                is_inside = true;
            }
            env = node.parent;
        }
        false
    }
    fn may_own(&mut self, l: LocalId) -> bool {
        let ty = self.type_of_local(l);
        ty.has(flags::OPAQUE) || self.cx.owns_in_place(ty)
    }
    pub fn may_die(&mut self, l: LocalId) -> bool {
        matches!(self.body().locals[l].kind, LocalKind::Var | LocalKind::Param(Mode::Move)) && self.may_own(l) && (self.frees_local(l) || self.an_outer_alloc_takes_back()) && self.beside_its_alloc(l, |s| s.may_die_here(l)) == Some(true)
    }
    fn may_die_here(&mut self, l: LocalId) -> bool {
        let is_free = self.frees_local(l) || self.dies_in_parts(l) && self.frees_by_itself();
        if !is_free {
            return false;
        }
        if !self.is_ours_to_end(l) {
            return false;
        }
        let ty = self.type_of_local(l);
        self.cx.owns_in_place(ty) && self.homes_here().as_ref().as_ref().is_some_and(|h| h.dies(l))
    }
    fn is_ours_to_end(&self, l: LocalId) -> bool {
        let local = &self.body().locals[l];
        let ends_with_the_call = local.kind == LocalKind::Param(Mode::Move) && self.cx.p.fns.get(&self.frames[self.fr].def).is_some_and(|s| self.cx.p.owner_of_the_call(s) == Some(local.ty));
        !ends_with_the_call && !self.frames[self.fr].info.raw.as_ref().is_some_and(|r| r.has_local(l))
    }
    pub fn homes_here(&self) -> Arc<Option<Homes>> {
        let f = &self.frames[self.fr];
        if f.is_lent || f.holds_iterators && self.current_alloc().is_none() { self.cx.homes_with_a_lent_alloc(f.def) } else { self.cx.homes(f.def) }
    }
    pub fn is_over(&self, l: LocalId) -> bool {
        self.frames[self.fr].over.contains(&l)
    }
    pub fn defer_drop(&mut self, l: LocalId, is_set: bool) {
        self.frames[self.fr].over.retain(|x| *x != l);
        match self.frames[self.fr].awaited.iter().position(|x| *x == l) {
            Some(k) => _ = self.frames[self.fr].awaited.swap_remove(k),
            None if self.shows_a_rest(l) => {}
            None => self.while_it_ends(l, |s| s.follow(l, is_set)),
        }
        self.defer(Action::Drop(l));
    }
    pub fn ends_what_a_closure_took(&mut self, l: LocalId) -> bool {
        self.has_closures_in_a_shared_arena() && self.is_what_a_closure_took(l) && self.while_it_ends(l, |s| s.dies(l))
    }
    pub fn await_held(&mut self, cond: ExprId) {
        if cond.is_none() {
            return;
        }
        for l in self.held_by_condition(cond) {
            if self.shows_a_rest(l) {
                self.open_rest(l);
            } else {
                self.follow(l, false);
            }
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
        if self.body().locals[l].ty.has(flags::CLOSURE) {
            let env = self.frames[self.fr].env;
            self.frames[self.fr].closures_bound.insert(l, env);
        }
    }
    fn follow(&mut self, l: LocalId, is_set: bool) {
        self.beside_its_alloc(l, |s| s.follow_here(l, is_set));
    }
    fn follow_here(&mut self, l: LocalId, is_set: bool) {
        self.frames[self.fr].alive.remove(&l);
        self.frames[self.fr].parts.retain(|p| p.local != l);
        if (self.frees_local(l) || self.dies_in_parts(l) && self.frees_by_itself())
            && let Some(homes) = self.homes_here().as_ref()
        {
            if homes.may_be_away(l) {
                let alive = self.flag(is_set);
                self.frames[self.fr].alive.insert(l, alive);
            }
            for path in homes.parts_of(l) {
                if !self.frames[self.fr].parts.iter().any(|p| p.local == l && p.path == *path) {
                    let alive = self.flag(true);
                    self.frames[self.fr].parts.push(Kept { local: l, path: path.clone(), alive });
                }
            }
        }
    }
    pub fn flag(&mut self, is_set: bool) -> Var {
        let is_set = self.b.iconst(Type::B1, is_set as i64);
        self.b.new_var(Type::B1, is_set)
    }
    pub fn fields_to(&self, mut e: ExprId) -> Vec<u32> {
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
    fn changes(&self, c: ClosureId, l: LocalId) -> bool {
        self.body().closures[c].captures.iter().any(|q| q.local == l && q.mode == Mode::Mut && !q.ghost)
    }
    pub fn follow_what_it_changes(&mut self, c: ClosureId) {
        if !self.frees_here() && !self.an_outer_alloc_takes_back() || !self.holds_what_owns(c, Mode::Mut) {
            return;
        }
        let homes = self.homes_here();
        let Some(homes) = homes.as_ref() else { return };
        for q in self.body().closures[c].captures.iter().filter(|q| q.mode == Mode::Mut && !q.ghost && homes.is_here_when_it_begins(c, q.local)) {
            self.follow(q.local, true);
        }
    }
    pub fn note_run_elsewhere(&mut self, c: ClosureId) {
        let f = &self.frames[self.fr];
        let has_flags = !f.alive.is_empty() || !f.parts.is_empty();
        if !has_flags && !self.tells_all() || !self.holds_what_owns(c, Mode::Mut) {
            return;
        }
        let homes = self.homes_here();
        if crate::begun::begun_of(self.body(), c).is_some() {
            self.run_elsewhere.push((self.frames[self.fr].def, c));
            return;
        }
        let may_not_run = homes.as_ref().iter().filter(|h| !h.surely_runs(c));
        let left: Vec<LocalId> = may_not_run.flat_map(|h| h.may_leave_without(c)).map(|u| u.0).filter(|l| self.changes(c, *l)).collect();
        for l in left {
            let (span, what, ty) = (self.body().locals[l].span, format!("`{}`", self.body().locals[l].name), self.type_of_local(l));
            self.beside_an_alloc_that_takes_back(|s| s.tell_kept(span, &what, ty));
        }
        self.note_ways_used_up(c, true);
    }
    pub fn note_used_up(&mut self, c: ClosureId) {
        self.note_ways_used_up(c, false);
    }
    fn note_ways_used_up(&mut self, c: ClosureId, is_changed: bool) {
        if self.frames[self.fr].alive.is_empty() && self.frames[self.fr].parts.is_empty() {
            return;
        }
        let homes = self.homes_here();
        for (l, way) in homes.as_ref().iter().flat_map(|h| h.may_leave_without(c)) {
            if self.changes(c, l) != is_changed {
                continue;
            }
            if way.is_empty() {
                self.note_alive(l, false);
            }
            let of_it = || self.frames[self.fr].parts.iter().filter(|p| p.local == l);
            let is_followed = of_it().any(|p| p.path == *way);
            let parts: Vec<Var> = of_it().filter(|p| p.path.starts_with(way) || !is_followed && way.starts_with(&p.path)).map(|p| p.alive).collect();
            for alive in parts {
                let now = self.b.iconst(Type::B1, 0);
                self.b.set(alive, now);
            }
        }
    }
    #[inline]
    pub fn note_taken(&mut self, l: LocalId, e: ExprId) {
        if !self.frames[self.fr].alive.is_empty() {
            self.note_what_was_taken(l, e);
        }
    }
    fn note_what_was_taken(&mut self, l: LocalId, e: ExprId) {
        if self.homes_here().as_ref().as_ref().is_some_and(|h| h.takes_away(e)) {
            self.note_alive(l, false);
            self.note_cleared(e);
        }
    }
    pub fn note_cleared(&mut self, taker: ExprId) {
        if cfg!(debug_assertions) {
            self.cleared.insert((self.fr, taker));
        }
    }
    pub fn check_takers(&self, e: ExprId) {
        if !cfg!(debug_assertions) || self.frames[self.fr].alive.is_empty() {
            return;
        }
        use ExprKind::*;
        let kind = self.kind(e);
        if matches!(kind, Logic(..) | Loop { .. } | While { .. } | For { .. } | Closure(_) | Quant { .. } | Old(_) | Comptime(_)) {
            return;
        }
        let runs_one = matches!(kind, If { .. } | Match { .. } | Catch { .. } | CatchResult { .. } | ElseFail { .. } | ElseOption { .. } | ElseResult { .. });
        let mut takers = vec![];
        crate::scan::children(self.body(), e, &mut |x| takers.push(x));
        takers.truncate(if runs_one { 1 } else { takers.len() });
        for x in takers {
            let x = if let Coerce(Coercion::Closure | Coercion::Reveal, a) = self.kind(x) { a } else { x };
            if let Some(l) = self.taken_by(x) {
                let name = self.body().locals[l].name;
                assert!(self.cleared.contains(&(self.fr, x)), "`{name}` is taken at {:?}, and what notes that it is still here was not told", self.body().exprs[x].span);
            }
        }
    }
    fn taken_by(&self, taker: ExprId) -> Option<LocalId> {
        let homes = self.homes_here();
        let homes = homes.as_ref().as_ref()?;
        let is_followed = |l: LocalId| self.frames[self.fr].alive.contains_key(&l);
        match self.kind(taker) {
            ExprKind::Local(l) => (is_followed(l) && homes.takes_away(taker)).then_some(l),
            ExprKind::Closure(id) => {
                let captures = self.body().closures[id].captures.iter();
                captures.filter(|q| q.mode == Mode::Move && is_followed(q.local) && !homes.only_looks_at(id, q.local)).map(|q| q.local).find(|l| self.parts_it_took(id, *l).iter().any(|w| w.is_empty()))
            }
            _ => None,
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
        self.keep_written(place);
    }
    fn note_parts(&mut self, e: ExprId, is_alive: bool) {
        if self.frames[self.fr].parts.is_empty() {
            return;
        }
        let Some(root) = crate::scan::root_local(self.body(), e) else { return };
        let path = self.fields_to(e);
        self.note_path(root, &path, is_alive);
    }
    pub fn note_emptied(&mut self, pat: PatId) {
        let f = &self.frames[self.fr];
        if f.alive.is_empty() && f.parts.is_empty() && f.homes.as_ref().is_none_or(|h| h.follows_nothing()) {
            return;
        }
        let homes = self.homes_here();
        let Some(homes) = homes.as_ref() else { return };
        for (root, path) in homes.emptied_by(pat) {
            if path.is_empty() {
                self.note_alive(root, false);
            }
            self.note_path(root, path, false);
            self.keep_alive(root, crate::homes::Presence::Moved);
        }
    }
    fn note_path(&mut self, root: LocalId, path: &[u32], is_alive: bool) {
        let flags: Vec<Var> = self.frames[self.fr].parts.iter().filter(|p| p.local == root && if is_alive { p.path.starts_with(path) } else { p.path == path }).map(|p| p.alive).collect();
        for alive in flags {
            let now = self.b.iconst(Type::B1, is_alive as i64);
            self.b.set(alive, now);
        }
    }
    pub fn note_rest_taken(&mut self, base: ExprId, given: &[FieldInit]) {
        let ExprKind::Local(root) = self.kind(self.owner_of_part(base)) else { return };
        if self.b.dead() || self.frames[self.fr].parts.is_empty() {
            return;
        }
        let (path, l) = (self.fields_to(base), self.lay_of(base));
        for k in (0..l.fields().len() as u32).filter(|k| !given.iter().any(|i| i.field == *k)) {
            let ty = l.fields()[k as usize].lay.ty;
            if !dream_sema::resolve::is_copy(self.cx.p, ty) {
                self.note_path(root, &[&path[..], &[k]].concat(), false);
            }
        }
    }
    fn parts_left(&self, l: LocalId) -> Vec<(Vec<u32>, Var)> {
        self.frames[self.fr].parts.iter().filter(|p| p.local == l).map(|p| (p.path.clone(), p.alive)).collect()
    }
    pub fn dispose_left(&mut self, l: LocalId, e: ExprId, place: Place, lay: Lay) -> bool {
        let (parts, at) = (self.parts_left(l), self.fields_to(e));
        let is_followed = !parts.is_empty() || self.frames[self.fr].alive.contains_key(&l);
        if is_followed {
            self.if_alive(l, |s| s.dispose_kept(place, lay, &at, &parts));
        }
        is_followed
    }
    pub fn drop_local(&mut self, l: LocalId) {
        let b = self.bind_of(l);
        if self.is_over(l) {
            return self.dispose_after_its_run(b);
        }
        let parts = self.parts_left(l);
        if let TyKind::Closure(d, ..) = b.lay.ty.kind()
            && d.is_some()
        {
            return if self.dies_in_parts(l) || self.is_below_another_alloc() && self.is_borrowing(b.place) { self.dispose_captured(b.place, b.lay, false, None) } else { self.dispose_closure(b.place, b.lay) };
        }
        if matches!(b.lay.ty.kind(), TyKind::Opaque(..)) {
            return self.let_go_of(b);
        }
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
        if matches!(lay.kind, Kind::Enum { .. }) {
            return self.each_variant(place, lay, |s, v, i, place, lay| s.dispose_kept(place, lay, &[at, &[VARIANT | v, i]].concat(), parts));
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
    pub fn if_set(&mut self, flag: Var, run: impl FnOnce(&mut Self)) {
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
        let may_be_an_iterator = || self.ends_iterators() && self.body().pats[pat].ty.has(flags::PARAM | flags::ASSOC | flags::OPAQUE);
        if !self.frees_here() && !may_be_an_iterator() && !self.tells_leaks() && !self.an_outer_alloc_takes_back() {
            return vec![];
        }
        let mut found = vec![];
        self.pattern_locals(pat, &mut found);
        self.tell_kept_locals(&found);
        found.retain(|l| self.shows_a_rest(*l) || self.dies(*l));
        found
    }
    #[inline]
    pub fn loose_whole(&self, e: ExprId) -> Option<Until> {
        let info = &self.frames[self.fr].info;
        info.loose_whole.get(&e).or_else(|| info.loose.get(&e)).copied()
    }
    pub fn is_seen_by_a_pointer(&self, e: ExprId) -> bool {
        self.frames[self.fr].info.raw.as_ref().is_some_and(|r| r.has(e))
    }
    pub fn is_ours(&mut self, e: ExprId, lay: Lay) -> bool {
        self.frees(lay.ty) && !self.is_a_view(e) && !self.is_seen_by_a_pointer(e) && self.cx.owns(lay.ty) != Owns::Nothing && self.homes_here().as_ref().as_ref().is_some_and(|h| h.is_ours(e))
    }
    fn is_a_view(&mut self, mut e: ExprId) -> bool {
        while let ExprKind::Coerce(Coercion::ArrayToSlice | Coercion::VecToSlice, x) = self.kind(e) {
            e = x;
        }
        matches!(self.type_of(e).kind(), TyKind::View(_) | TyKind::MutRef(_))
    }
    pub fn fails_with_ours(&mut self, call: ExprId, lay: Lay) -> bool {
        self.frees_here() && !self.is_seen_by_a_pointer(call) && self.cx.owns(lay.ty) != Owns::Nothing && self.homes_here().as_ref().as_ref().is_some_and(|h| h.fails_with_ours(call))
    }
    pub fn open_branches(&mut self, e: ExprId) -> Option<(Until, usize)> {
        let info = self.frames[self.fr].info;
        let (until, made) = info.loose_in_branches.get(&e).filter(|x| self.frees_here() && self.lasts_less(x.0))?;
        let from = self.made_in_branches.len();
        for x in made {
            let lay = self.lay_of(*x);
            if lay.ty != Ty::STR && !self.is_ours(*x, lay) {
                continue;
            }
            let (made, at) = (self.flag(false), self.temp(lay));
            self.made_in_branches.push(MadeInBranch { frame: self.fr, e: *x, made, value: Bind { place: Place::Mem(at), lay }, changes: false });
        }
        Some((*until, from))
    }
    pub fn holds_something(&self, root: ExprId) -> bool {
        let info = self.frames[self.fr].info;
        self.frees_here() && info.held.contains_key(&root) || info.copied_for_closures.contains_key(&root)
    }
    #[inline]
    pub fn hold_until_the_end(&mut self, root: ExprId) {
        let info = self.frames[self.fr].info;
        if !(info.held.is_empty() && info.copied_for_closures.is_empty()) {
            self.hold_what_is_made(root);
        }
    }
    fn hold_what_is_made(&mut self, root: ExprId) {
        for action in self.prepare_to_hold(root) {
            self.defer(action);
        }
        let info = self.frames[self.fr].info;
        for &(init, local) in info.copied_for_closures.get(&root).into_iter().flatten() {
            if self.b.dead() || !self.homes_here().as_ref().as_ref().is_some_and(|h| h.stays_beside_a_closure(local)) || !self.dies(local) {
                continue;
            }
            self.beside_its_alloc(local, |s| {
                let lay = s.lay_of(init);
                let (made, at) = (s.flag(false), s.temp(lay).kept());
                let value = Bind { place: Place::Mem(at), lay };
                s.made_in_branches.push(MadeInBranch { frame: s.fr, e: init, made, value, changes: true });
                s.defer(Action::EndIfMade { made, value });
            });
        }
    }
    fn closure_boxed_by(&mut self, e: ExprId) -> Ty {
        let (def, args) = (self.frames[self.fr].def, self.frames[self.fr].args);
        let id = crate::until::asked_closure(self.body(), e).or_else(|| crate::until::box_of_a_name(self.body(), e)).expect("only what a closure is made of is asked about");
        let n = self.cx.generic_count(def);
        self.mono(Ty::new(TyKind::Closure(def, id.0, intern_tys(&args[..n]))))
    }
    fn is_an_asked_box(&self, e: ExprId) -> bool {
        self.frames[self.fr].info.held.values().flatten().any(|h| h.is_an_asked_box && h.value == e)
    }
    fn ends_with_all_its_boxes(&mut self, root: ExprId, asked: ExprId) -> bool {
        let b = self.body();
        let Some(id) = crate::until::closure_of_a_name(b, asked) else { return true };
        let info = self.frames[self.fr].info;
        info.held.get(&root).into_iter().flatten().filter(|h| h.is_an_asked_box && crate::until::closure_of_a_name(b, h.value) == Some(id)).all(|h| {
            let lay = self.lay_of(h.value);
            matches!(lay.ty.kind(), TyKind::Closure(..)) || !lay.ty.has(flags::OPAQUE | flags::CLOSURE) && self.is_ours(h.value, lay)
        })
    }
    pub fn keep_only_boxes_of_names(&mut self, from: usize) {
        if self.made_in_branches.len() > from {
            let made = self.made_in_branches.split_off(from);
            let b = self.body();
            self.made_in_branches.extend(made.into_iter().filter(|x| x.frame == self.fr && crate::until::box_of_a_name(b, x.e).is_some()));
        }
    }
    pub fn is_held_in_a_box(&self, id: ClosureId) -> bool {
        let b = self.body();
        self.made_in_branches.iter().any(|x| x.frame == self.fr && crate::until::asked_closure(b, x.e) == Some(id) && self.is_an_asked_box(x.e))
    }
    pub fn prepare_to_hold(&mut self, root: ExprId) -> Vec<Action> {
        if self.b.dead() || !self.holds_something(root) {
            return vec![];
        }
        let info = self.frames[self.fr].info;
        let mut actions = vec![];
        for held in info.held.get(&root).into_iter().flatten() {
            let lay = self.lay_of(held.value);
            let has_a_name = held.is_an_asked_box && matches!(lay.ty.kind(), TyKind::Closure(..));
            if !has_a_name && (held.is_last && !self.cx.opts.leaks || lay.ty.has(flags::OPAQUE | flags::CLOSURE) || if held.is_an_asked_text { !self.gives_back_what(true) } else { !self.is_ours(held.value, lay) }) {
                continue;
            }
            if held.is_an_asked_box && !self.ends_with_all_its_boxes(root, held.value) {
                continue;
            }
            let (made, at) = (self.flag(false), self.temp(lay));
            let value = Bind { place: Place::Mem(at), lay };
            self.made_in_branches.push(MadeInBranch { frame: self.fr, e: held.value, made, value, changes: held.changes });
            if held.is_an_asked_box {
                let of = self.closure_boxed_by(held.value);
                let is_empty = crate::until::box_of_a_name(self.body(), held.value).is_some();
                actions.push(Action::EndBoxIfMade { made, value, of, is_empty });
                continue;
            }
            actions.push(Action::EndIfMade { made, value });
        }
        actions
    }
    #[inline]
    pub fn close_branches(&mut self, opened: Option<(Until, usize)>, goes_on: bool) {
        if let Some((until, from)) = opened {
            self.close_what_branches_made(until, from, goes_on);
        }
    }
    fn close_what_branches_made(&mut self, until: Until, from: usize, goes_on: bool) {
        for x in self.made_in_branches.split_off(from) {
            if goes_on {
                self.loosen(until, Action::EndIfMade { made: x.made, value: x.value });
            }
        }
    }
    pub fn is_part_of_what_is_held(&self, mut e: ExprId) -> bool {
        while let ExprKind::Field(x, _) = self.kind(e) {
            e = x;
        }
        self.made_in_branches.iter().any(|x| x.frame == self.fr && x.e == e && x.changes)
    }
    #[inline]
    pub fn keep_for_the_branch(&mut self, e: ExprId, r: &Place, l: Lay, goes_elsewhere: bool) -> Option<Place> {
        if self.made_in_branches.is_empty() { None } else { self.keep_in_its_place(e, r, l, goes_elsewhere) }
    }
    fn keep_in_its_place(&mut self, e: ExprId, r: &Place, l: Lay, goes_elsewhere: bool) -> Option<Place> {
        let x = self.made_in_branches.iter().rev().find(|x| x.frame == self.fr && x.e == e && !(x.changes && goes_elsewhere)).copied()?;
        self.note_owned_text(e);
        let Place::Mem(at) = x.value.place else { return None };
        let whole = if let Place::Known(_) = r { self.settle(r.clone(), l) } else { r.clone() };
        self.put(at, whole, l);
        let yes = self.b.iconst(Type::B1, 1);
        self.b.set(x.made, yes);
        x.changes.then_some(x.value.place)
    }
    pub fn hold_in_hand(&mut self, e: ExprId, place: Place, lay: Lay) {
        let owns = self.cx.owns(lay.ty) != Owns::Nothing;
        let is_taken_back = owns && self.frees_here() || self.an_outer_alloc_takes_back() && (owns || matches!(lay.ty.kind(), TyKind::Closure(..)));
        if self.b.dead() || !is_taken_back || matches!(place, Place::Known(_)) || self.is_seen_by_a_pointer(e) {
            return;
        }
        let is_in_hand = match self.kind(e) {
            ExprKind::Local(l) => !self.stays_until_the_end(l) && self.homes_here().as_ref().as_ref().is_some_and(|h| h.takes_away(e)),
            _ => !self.is_place(e) && self.loose_whole(e).is_none(),
        };
        if !is_in_hand {
            return;
        }
        let value = Bind { place, lay };
        let is_ours = match self.kind(e) {
            ExprKind::Local(_) => self.homes_here().as_ref().as_ref().is_some_and(|h| h.is_ours(e)),
            _ => self.is_ours(e, lay),
        };
        if is_ours && owns && self.frees_here() {
            return self.loosen(Until::Used, Action::Dispose(value));
        }
        if !self.an_outer_alloc_takes_back() || !self.homes_here().as_ref().as_ref().is_some_and(|h| h.is_made_elsewhere(e)) {
            return;
        }
        if matches!(lay.ty.kind(), TyKind::Closure(d, i, _) if d == self.frames[self.fr].def && self.body().closures[ClosureId(i)].moves) {
            return self.loosen(Until::Used, Action::DisposeCaptured(value));
        }
        match self.env_of_the_unnamed(e, lay) {
            Some(of) => self.beside(Some(of), |s| s.loosen(Until::Used, Action::Dispose(value))),
            None => self.loosen(Until::Used, Action::TellKept { e, ty: lay.ty }),
        }
    }
    pub fn uses_itself_up(&self, lay: Lay) -> Option<ClosureId> {
        let TyKind::Closure(d, id, _) = lay.ty.kind() else { return None };
        Some(ClosureId(id)).filter(|_| d == self.frames[self.fr].def && self.frames[self.fr].info.emptied_closures.contains(id as usize))
    }
    pub fn hold_what_the_call_uses_up(&mut self, e: ExprId, place: Place, lay: Lay) {
        let Some(id) = self.uses_itself_up(lay) else { return };
        match self.kind(e) {
            ExprKind::Local(_) if self.body().closures[id].moves => self.hold_moved_closure(e, place, lay),
            ExprKind::Local(l) if !self.stays_until_the_end(l) => self.hold_closure_taken(id, place),
            ExprKind::Field(..) if self.is_place(e) && !self.b.dead() && self.cx.owns_in_place(lay.ty) => self.loosen(Until::Used, Action::DisposeHeld(Bind { place, lay })),
            _ => {}
        }
    }
    pub fn hold_what_is_used_up(&mut self, call: ExprId, e: ExprId, place: Place, lay: Lay) {
        if self.uses_itself_up(lay).is_none() || self.b.dead() || matches!(self.kind(e), ExprKind::Closure(_)) || self.is_place(e) || !self.cx.owns_in_place(lay.ty) || !self.is_ours(e, lay) {
            return;
        }
        self.loosen(Until::After(call), Action::DisposeHeld(Bind { place, lay }));
    }
    pub fn leave_what_is_used_up(&mut self, call: ExprId, from: usize) {
        for k in (from..self.loose.len()).rev() {
            let Action::DisposeHeld(b) = self.loose[k].action else { continue };
            if self.loose[k].until != Until::After(call) || self.loose[k].frame != self.fr {
                continue;
            }
            let Some(id) = self.uses_itself_up(b.lay) else { continue };
            if self.shows_nobody_what_it_took(id) {
                self.loose[k].action = Action::DisposeSeen(b);
            } else {
                self.loose.remove(k);
            }
        }
    }
    fn made_for_a_name(&self, l: LocalId) -> Option<ExprId> {
        let b = self.body();
        b.closures.iter().flat_map(|c| &c.copies).find(|(pat, _)| matches!(b.pats[*pat].kind, PatKind::Bind { local, .. } if local == l)).map(|x| x.1)
    }
    pub fn leave_rest_of_a_name(&mut self, call: ExprId, name: ExprId, place: Place, lay: Lay) {
        let ExprKind::Local(l) = self.kind(name) else { return };
        let Some(id) = self.uses_itself_up(lay) else { return };
        if self.b.dead() {
            return;
        }
        if !self.shows_nobody_what_it_took(id) {
            return;
        }
        if matches!(place, Place::Known(_)) || !self.cx.owns_in_place(lay.ty) {
            return;
        }
        let seen = Action::DisposeSeen(Bind { place, lay });
        if let Some(made) = self.made_for_a_name(l) {
            if self.is_ours(made, lay) {
                self.loosen(Until::After(call), seen);
            }
        } else if !self.stays_until_the_end(l) && !self.frames[self.fr].info.raw.as_ref().is_some_and(|r| r.has_local(l)) && self.homes_here().as_ref().as_ref().is_some_and(|h| h.takes_away(name)) {
            let Some(of) = self.env_of_the_rest(id) else { return };
            self.beside(Some(of), |s| {
                if s.frees_here() {
                    s.loosen(Until::After(call), seen);
                }
            });
        }
    }
    pub fn runs_once_and_is_ours(&self, f: ExprId) -> bool {
        let is_single = |t: Ty| matches!(t.kind(), TyKind::Fn(f) if f.kind == FnKind::Single);
        let t = self.body().exprs[f].ty;
        match t.kind() {
            TyKind::Param(i, _) => self.cx.p.fns.get(&self.frames[self.fr].def).and_then(|s| s.generics.params.get(i as usize)).is_some_and(|q| matches!(q.kind, GenericKind::Implicit(b) if is_single(b))),
            _ => is_single(t),
        }
    }
    pub fn note_its_run(&mut self, f: ExprId) {
        if let ExprKind::Local(l) = self.kind(f) {
            self.frames[self.fr].over.push(l);
        }
    }
    pub fn dispose_after_its_run(&mut self, b: Bind) {
        match (b.place, b.lay.ty.kind()) {
            (Place::Known(k), _) => {
                let Known::Closure { frame, id, .. } = self.known[k as usize] else { return };
                let d = self.frames[frame].def;
                for l in self.left_by_its_run(d, id).into_iter().map(|k| self.frames[frame].body.closures[id].captures[k as usize].local).collect::<Vec<_>>() {
                    self.let_go_of_a_captured(k, l);
                }
            }
            (_, TyKind::Closure(..)) => self.dispose_what_its_run_left(b.place, b.lay),
            _ if self.cx.owns(b.lay.ty) != Owns::Nothing => self.hand_to(self.cx.lang.over_apart, intern_tys(&[b.lay.ty]), b.place, b.lay),
            _ => {}
        }
    }
    pub fn dispose_what_its_run_left(&mut self, place: Place, lay: Lay) {
        let TyKind::Closure(d, id, _) = lay.ty.kind() else { return };
        for k in self.left_by_its_run(d, ClosureId(id)) {
            self.dispose_capture(place, lay, k);
        }
    }
    fn left_by_its_run(&self, d: DefId, id: ClosureId) -> Vec<u32> {
        let shape = self.cx.shape(d, id.0);
        let taken_along = shape.captures.iter().zip(0..).filter(|(c, _)| c.mode == Mode::Move && !c.ghost).map(|(_, k)| k);
        if !shape.is_emptied {
            return taken_along.collect();
        }
        let (Some(b), homes) = (self.cx.bodies.body(d), self.cx.homes(d)) else { return vec![] };
        let taken = crate::refill::taken_by(self.cx.p, b, &crate::refill::emptied_closures(self.cx.p, b), id);
        let homes = homes.as_ref().as_ref();
        let is_left = |k: &u32| {
            let l = b.closures[id].captures[*k as usize].local;
            let is_as_it_came = !b.locals[l].mutable || homes.is_some_and(|h| h.stays_as_it_came(id, l));
            is_as_it_came && !taken.contains(l.0 as usize) && homes.is_some_and(|h| !h.over_with(id).any(|x| x.0 == l))
        };
        taken_along.filter(is_left).collect()
    }
    fn env_of_the_rest(&mut self, id: ClosureId) -> Option<u32> {
        let homes = self.homes_here();
        let homes = homes.as_ref().as_ref()?;
        let b = self.body();
        let made_in = self.frames[self.fr].closures_made.get(&id).copied()?;
        let taken = crate::refill::taken_by(self.cx.p, b, &self.frames[self.fr].info.emptied_closures, id);
        let mut env = None;
        for q in b.closures[id].captures.iter().filter(|q| q.mode == Mode::Move && !q.ghost && !taken.contains(q.local.0 as usize)) {
            if self.cx.owns(self.mono(b.locals[q.local].ty)) == Owns::Nothing {
                continue;
            }
            let of = self.beside(Some(made_in), |s| s.env_of_captured(homes, id, q.local, false))?;
            if env.is_some_and(|x| x != of) {
                return None;
            }
            env = Some(of);
        }
        env
    }
    pub fn hold_what_it_calls(&mut self, e: ExprId) {
        let ExprKind::Closure(id) = self.kind(e) else { return };
        let b = self.body();
        for (pat, made) in &b.closures[id].copies {
            let PatKind::Bind { local, .. } = b.pats[*pat].kind else { continue };
            let held = self.bind_of(local);
            if !self.b.dead() && self.uses_itself_up(held.lay).is_some() && self.cx.owns_in_place(held.lay.ty) && self.is_ours(*made, held.lay) {
                self.loosen(Until::Used, Action::DisposeHeld(held));
            }
        }
    }
    pub fn dispose_what_it_only_sees(&mut self, place: Place, lay: Lay) {
        let Some(id) = self.uses_itself_up(lay) else { return };
        let homes = [self.homes_here(), self.cx.homes(self.frames[self.fr].def)];
        let b = self.body();
        let taken = crate::refill::taken_by(self.cx.p, b, &self.frames[self.fr].info.emptied_closures, id);
        for (c, k) in b.closures[id].captures.iter().zip(0..) {
            let is_given_back = || homes.iter().any(|h| h.as_ref().as_ref().is_none_or(|h| h.over_with(id).any(|x| x.0 == c.local)));
            let is_as_it_came = |l: LocalId| !b.locals[l].mutable || homes.iter().any(|h| h.as_ref().as_ref().is_some_and(|h| h.stays_as_it_came(id, l)));
            if c.mode == Mode::Move && !c.ghost && is_as_it_came(c.local) && !taken.contains(c.local.0 as usize) && !is_given_back() {
                match place {
                    Place::Known(of) => self.let_go_of_a_captured(of, c.local),
                    _ => self.dispose_capture(place.clone(), lay, k),
                }
            }
        }
    }
    fn let_go_of_a_captured(&mut self, of: u32, l: LocalId) {
        let Known::Closure { frame, .. } = self.known[of as usize] else { return };
        let here = self.fr;
        self.go(frame);
        let b = self.bind_of(l);
        self.go(here);
        self.let_go_of(b);
    }
    pub fn hold_moved_closure(&mut self, e: ExprId, place: Place, lay: Lay) {
        let Place::Known(k) = place else { return };
        let Known::Closure { frame, id, .. } = self.known[k as usize] else { return };
        if frame != self.fr || self.b.dead() || !self.body().closures[id].moves || !self.cx.owns_in_place(lay.ty) {
            return;
        }
        let is_held = match self.kind(e) {
            ExprKind::Closure(_) => true,
            ExprKind::Local(l) => !self.stays_until_the_end(l) && self.homes_here().as_ref().as_ref().is_some_and(|h| h.takes_away(e)),
            _ => false,
        };
        if is_held {
            self.loosen(Until::Used, Action::DisposeCaptured(Bind { place, lay }));
        }
    }
    pub fn hold_closure_in_hand(&mut self, e: ExprId, place: Place) {
        let ExprKind::Closure(id) = self.kind(e) else { return };
        self.hold_closure_taken(id, place);
    }
    fn hold_closure_taken(&mut self, id: ClosureId, place: Place) {
        let (Place::Known(_), false) = (place, self.b.dead()) else { return };
        if self.holds_what_owns(id, Mode::Move) && (self.frees_here() || self.an_outer_alloc_takes_back()) && !self.taken_into(id).is_empty() {
            self.loosen(Until::Used, Action::DisposeTaken { by: id });
        }
    }
    pub fn takes_by_its_body(&self, e: ExprId) -> bool {
        matches!(self.kind(e), ExprKind::Closure(id) if !self.body().closures[id].moves)
    }
    fn holds_what_owns(&mut self, id: ClosureId, mode: Mode) -> bool {
        let b = self.body();
        b.closures[id].captures.iter().any(|c| c.mode == mode && !c.ghost && self.cx.owns(self.mono(b.locals[c.local].ty)) != Owns::Nothing)
    }
    fn taken_into(&mut self, id: ClosureId) -> Vec<(LocalId, Bind)> {
        let homes = self.homes_here();
        let Some(homes) = homes.as_ref() else { return vec![] };
        let taken: Vec<LocalId> = self.body().closures[id].captures.iter().filter(|c| c.mode == Mode::Move && !c.ghost && !homes.only_looks_at(id, c.local)).map(|c| c.local).collect();
        let mut taken: Vec<(LocalId, Bind)> = taken.into_iter().map(|l| (l, self.bind_of(l))).collect();
        taken.retain(|(_, b)| if matches!(b.lay.ty.kind(), TyKind::Closure(..)) { self.uses_itself_up(b.lay).is_some() && self.cx.owns_in_place(b.lay.ty) } else { self.cx.owns(b.lay.ty) != Owns::Nothing });
        taken
    }
    pub fn dispose_taken(&mut self, by: ClosureId) {
        for (l, b) in self.taken_into(by) {
            let Some(of) = self.homes_here().as_ref().as_ref().and_then(|h| self.env_of_captured(h, by, l, true)) else {
                let (span, what) = (self.body().locals[l].span, format!("`{}`", self.body().locals[l].name));
                self.beside_an_alloc_that_takes_back(|s| s.tell_kept(span, &what, b.lay.ty));
                continue;
            };
            if matches!(b.lay.ty.kind(), TyKind::Closure(..)) {
                self.dispose_captured(b.place, b.lay, false, Some(of));
                continue;
            }
            self.beside(Some(of), |s| {
                if s.frees_here() {
                    s.dispose_what_it_took(by, l, b);
                }
            });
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
        self.is_left(e, loose) && self.is_ours(e, lay)
    }
    pub fn is_left(&self, e: ExprId, loose: usize) -> bool {
        !self.b.dead() && self.loose.len() == loose && self.loose_whole(e).is_none() && !self.is_part_of_what_goes_later(e)
    }
    fn is_part_of_what_goes_later(&self, e: ExprId) -> bool {
        let whole = self.owner_of_part(e);
        whole != e && self.goes_later(whole)
    }
    fn goes_later(&self, whole: ExprId) -> bool {
        let info = self.frames[self.fr].info;
        self.loose_whole(whole).is_some() || info.held.values().any(|h| h.iter().any(|h| h.value == whole)) || info.loose_in_branches.values().any(|l| l.1.contains(&whole))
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
            PatKind::Seq { before, rest, after, .. } => all(before) && all(after) && (rest.is_none() || self.names_nothing(rest) || self.rest_shown(rest).is_some()),
            PatKind::Error | PatKind::IterSeq { .. } => false,
            PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } => true,
            PatKind::Variant { fields, .. } | PatKind::Struct { fields } => b.field_pats[fields].iter().all(|f| self.splits(f.1)),
            PatKind::Tuple(l) | PatKind::Or(l) => all(l),
            PatKind::ErrorCase { pat, .. } => self.splits(pat),
        }
    }
    pub fn here_if(&self, ours: bool) -> Option<u32> {
        ours.then_some(self.frames[self.fr].env)
    }
    pub fn goes_to(&mut self, goes: bool, e: ExprId, lay: Lay, loose: usize, takes_a_part: impl Fn(&Self) -> bool) -> Option<u32> {
        if !goes || !self.is_left(e, loose) {
            return None;
        }
        let ours = if self.is_ours(e, lay) { self.here_if(true) } else { self.env_of_the_unnamed(e, lay) };
        if ours.is_none() && self.tells_all() && !takes_a_part(self) {
            self.tell_left_to_nobody(e, lay);
        }
        ours
    }
    pub fn drop_unbound(&mut self, ours: Option<u32>, pat: PatId, place: Place, lay: Lay, choices: &[PatId]) {
        if ours.is_some() && !self.b.dead() && self.splits(pat) {
            self.beside(ours, |s| s.drop_the_unbound(pat, place, lay, choices));
        }
    }
    fn drop_the_unbound(&mut self, pat: PatId, place: Place, lay: Lay, choices: &[PatId]) {
        let mut found = vec![];
        let is_known = self.unbound(pat, place, lay, choices, &mut found);
        if is_known {
            for x in found {
                match x {
                    Unbound::Whole(p, l) => self.dispose_of_whole(p, l),
                    _ if self.b.dead() => {}
                    Unbound::Shown { by, list, named } => self.leave_the_rest(by, list, named),
                    Unbound::Rest { list, named: (before, after) } => {
                        let (before, named) = (self.b.size(before as i64), self.b.size((before + after) as i64));
                        self.dispose_between(list, before, named);
                    }
                    Unbound::Middle { array, before, count } => self.dispose_middle(array, before, count),
                }
            }
        }
    }
    fn shows_a_rest(&self, l: LocalId) -> bool {
        self.frames[self.fr].info.rests.contains(l.0 as usize)
    }
    fn rest_shown(&self, rest: PatId) -> Option<LocalId> {
        match self.body().pats[rest.is_some().then_some(rest)?].kind {
            PatKind::Bind { local, sub: PatId::NONE } if self.shows_a_rest(local) => Some(local),
            _ => None,
        }
    }
    pub fn open_rests(&mut self, pat: PatId, ours: Option<u32>) {
        if self.frames[self.fr].info.rests.words.is_empty() {
            return;
        }
        let mut found = vec![];
        self.pattern_locals(pat, &mut found);
        found.retain(|l| self.shows_a_rest(*l));
        self.frames[self.fr].rests.retain(|r| !found.contains(&r.local));
        if ours.is_some() {
            found.into_iter().for_each(|l| self.open_rest(l));
        }
    }
    fn open_rest(&mut self, l: LocalId) {
        let lay = self.list_of_a_rest(l);
        let (is_left, at, none) = (self.flag(false), self.temp(lay).kept(), self.b.size(0));
        let (before, named) = (self.b.new_var(self.b.word(), none), self.b.new_var(self.b.word(), none));
        let env = self.frames[self.fr].env;
        let rests = &mut self.frames[self.fr].rests;
        rests.retain(|r| r.local != l);
        rests.push(Rest { local: l, is_left, at, lay, before, named, env });
    }
    fn list_of_a_rest(&mut self, l: LocalId) -> Lay {
        let of = match self.type_of_local(l).erase_views().kind() {
            TyKind::Slice(t) | TyKind::Array(t, _) => t,
            _ => Ty::UNIT,
        };
        self.lay(Ty::adt(self.cx.lang.vec, &[of]))
    }
    fn leave_the_rest(&mut self, by: LocalId, list: Bind, (before, after): (usize, usize)) {
        let env = self.frames[self.fr].env;
        let Some(r) = self.frames[self.fr].rests.iter_mut().find(|r| r.local == by) else { return };
        r.env = env;
        let r = *r;
        self.put(r.at, list.place, list.lay);
        let (yes, before, named) = (self.b.iconst(Type::B1, 1), self.b.size(before as i64), self.b.size((before + after) as i64));
        [(r.is_left, yes), (r.before, before), (r.named, named)].into_iter().for_each(|(var, now)| self.b.set(var, now));
    }
    pub fn drop_rest(&mut self, l: LocalId) {
        let Some(r) = self.frames[self.fr].rests.iter().find(|r| r.local == l).copied() else { return };
        self.beside(Some(r.env), |s| s.if_set(r.is_left, |s| {
            let (before, named) = (s.b.get(r.before), s.b.get(r.named));
            s.dispose_between(Bind { place: Place::Mem(r.at), lay: r.lay }, before, named);
        }));
    }
    fn dispose_between(&mut self, list: Bind, before: Value, named: Value) {
        let TyKind::Adt(_, args) = list.lay.ty.kind() else { return };
        if self.cx.owns(args[0]) != Owns::Nothing {
            let (ptr, n, el) = self.elements(list.place, list.lay);
            let at = self.elem_addr(ptr, before, el);
            let (at, left) = (self.pointer(at), self.b.bin(dream_ir::BinOp::Sub, n, named));
            let slice = self.lay(Ty::slice(args[0]));
            self.hand_to(self.cx.lang.slice_dispose, intern_tys(&[args[0]]), Place::Val(Vals::of(&[at, left])), slice);
        }
        self.hand_to(self.cx.lang.vec_drop, args, list.place, list.lay);
    }
    fn dispose_middle(&mut self, array: Bind, before: usize, count: u64) {
        let TyKind::Array(of, _) = array.lay.ty.kind() else { return };
        if count == 0 {
            return;
        }
        let (ptr, _, el) = self.elements(array.place, array.lay);
        let (first, n) = (self.b.size(before as i64), self.b.size(count as i64));
        let at = self.elem_addr(ptr, first, el);
        let at = self.pointer(at);
        let slice = self.lay(Ty::slice(of));
        self.hand_to(self.cx.lang.slice_dispose, intern_tys(&[of]), Place::Val(Vals::of(&[at, n])), slice);
    }
    pub fn tell_ignored_error(&mut self, pat: PatId, place: Place, lay: Lay, choices: &[PatId]) {
        let mut found = vec![];
        if self.b.dead() {
            return;
        }
        if !self.unbound(pat, place, lay, choices, &mut found) && self.names_nothing(pat) {
            found = vec![Unbound::Whole(place, lay)];
        }
        for l in found.into_iter().map(|x| match x { Unbound::Whole(_, l) | Unbound::Middle { array: Bind { lay: l, .. }, .. } | Unbound::Rest { list: Bind { lay: l, .. }, .. } | Unbound::Shown { list: Bind { lay: l, .. }, .. } => l }) {
            self.tell_kept(self.body().pats[pat].span, "an error that is ignored here", l.ty);
        }
    }
    fn unbound(&mut self, pat: PatId, p: Place, l: Lay, choices: &[PatId], found: &mut Vec<Unbound>) -> bool {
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
                found.push(Unbound::Whole(p, l));
                return true;
            }
            PatKind::Seq { .. } if self.names_nothing(pat) => {
                found.push(Unbound::Whole(p, l));
                return true;
            }
            PatKind::Seq { before, rest, after, .. } if rest.is_none() || self.names_nothing(rest) || self.rest_shown(rest).is_some() => {
                if matches!(l.ty.kind(), TyKind::Adt(d, _) if d == self.cx.lang.vec) {
                    let (before, after) = (&b.pat_lists[before], &b.pat_lists[after]);
                    let steps = (0..before.len()).map(|i| Step::Elem(i as u32)).chain((0..after.len()).rev().map(|i| Step::Back(i as u32)));
                    for (s, step) in before.iter().chain(after).zip(steps) {
                        let (q, ql) = self.apply(p, l, step);
                        if !self.unbound(*s, q, ql, choices, found) {
                            return false;
                        }
                    }
                    let (list, named) = (Bind { place: p, lay: l }, (before.len(), after.len()));
                    found.push(self.rest_shown(rest).map_or(Unbound::Rest { list, named }, |by| Unbound::Shown { by, list, named }));
                    return true;
                }
                let Kind::Array { count, .. } = l.kind else { return false };
                let (before, after) = (&b.pat_lists[before], &b.pat_lists[after]);
                if count > MOST_ONE_BY_ONE && !matches!(p, Place::Mem(_)) {
                    return false;
                }
                if count > MOST_ONE_BY_ONE {
                    let last = count - after.len() as u64;
                    let places = (0..before.len() as u64).chain(last..count);
                    for (s, i) in before.iter().chain(after).zip(places) {
                        let (q, ql) = self.apply(p, l, Step::Elem(i as u32));
                        if !self.unbound(*s, q, ql, choices, found) {
                            return false;
                        }
                    }
                    found.push(Unbound::Middle { array: Bind { place: p, lay: l }, before: before.len(), count: last - before.len() as u64 });
                    return true;
                }
                for i in 0..count as usize {
                    let named = before.get(i).or_else(|| after.get((i + after.len()).checked_sub(count as usize)?)).copied();
                    inner.push((named, self.apply(p, l, Step::Elem(i as u32))));
                }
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
            PatKind::ErrorCase { ty, pat: s } => {
                let (p, l) = if self.mono(ty) == l.ty { (p, l) } else { self.error_of_case(pat, ty, p, l) };
                inner.push((Some(s), (p, l)));
            }
            PatKind::Or(alts) => {
                let alts = &b.pat_lists[alts];
                return match choices.iter().find(|c| alts.contains(c)) {
                    Some(c) => self.unbound(*c, p, l, choices, found),
                    None if self.names_nothing(pat) => {
                        found.push(Unbound::Whole(p, l));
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
                    found.push(Unbound::Whole(p, l));
                }
                true
            }
        })
    }
    pub fn dispose_rest(&mut self, list: Bind, from: Var) {
        if self.b.dead() {
            return;
        }
        if let TyKind::Adt(d, args) = list.lay.ty.kind()
            && let Some(rest) = self.cx.roles.lets_go_of_the_rest.get(&d).copied()
        {
            let (unit, out, size) = (self.lay(Ty::UNIT), self.frames[self.fr].out, self.lay(Ty::USIZE));
            let from = self.b.get(from);
            let ops = vec![Operand { place: list.place, lay: list.lay, mode: Mode::Move }, Operand { place: Place::Val(Vals::of(&[from])), lay: size, mode: Mode::Read }];
            self.call_def(rest, args, ops, unit, None, out);
            return;
        }
        let of = match list.lay.ty.kind() {
            TyKind::Adt(_, args) => args[0],
            TyKind::Array(t, _) => t,
            _ => return,
        };
        if self.cx.owns(of) != Owns::Nothing {
            let (ptr, n, el) = self.elements(list.place, list.lay);
            let from = self.b.get(from);
            let at = self.elem_addr(ptr, from, el);
            let (at, left) = (self.pointer(at), self.b.bin(dream_ir::BinOp::Sub, n, from));
            let slice = self.lay(Ty::slice(of));
            self.hand_to(self.cx.lang.slice_dispose, intern_tys(&[of]), Place::Val(Vals::of(&[at, left])), slice);
        }
        if let TyKind::Adt(_, args) = list.lay.ty.kind() {
            self.hand_to(self.cx.lang.vec_drop, args, list.place, list.lay);
        }
    }
    pub fn eval_owning(&mut self, params: &[LocalId], e: ExprId, dst: Option<Addr>) -> Place {
        self.tell_kept_locals(params);
        let owned = if self.frees_here() || self.ends_iterators() { params.iter().copied().filter(|l| self.dies(*l)).collect() } else { vec![] };
        self.eval_with(owned, e, dst)
    }
    fn eval_with(&mut self, owned: Vec<LocalId>, e: ExprId, dst: Option<Addr>) -> Place {
        let l = self.lay_of(e);
        if !self.holds_something(e) {
            return self.while_owned(owned, l, dst, |s, d| s.eval_turn(e, d));
        }
        let (depth, from) = (self.scopes.len(), self.made_in_branches.len());
        let d = self.error_dst(l, dst);
        let r = self.while_owned(owned, l, d, |s, d| {
            s.hold_until_the_end(e);
            s.eval_turn(e, d)
        });
        self.made_in_branches.truncate(from);
        self.close_with(depth, r, l)
    }
    pub fn eval_closure_apart(&mut self, id: ClosureId, dst: Option<Addr>) -> Place {
        let depth = self.scopes.len();
        self.end_what_it_may_take_of_others(id);
        if self.scopes.len() == depth {
            return self.eval_closure(id, dst);
        }
        let l = self.lay_of(self.body().closures[id].body);
        let d = self.error_dst(l, dst);
        let r = self.eval_closure(id, d);
        self.close_with(depth, r, l)
    }
    fn end_what_it_may_take_of_others(&mut self, id: ClosureId) {
        if !self.frees_here() && !self.an_outer_alloc_takes_back() && !self.tells_leaks() || !self.holds_what_owns(id, Mode::Mut) {
            return;
        }
        let homes = self.homes_here();
        let Some(homes) = homes.as_ref() else { return };
        let mut ways = self.over_with(homes, id);
        ways.retain(|x| self.changes(id, x.0));
        let mut ends = vec![];
        for (l, way, given) in &ways {
            let (l, given) = (*l, *given);
            let b = self.bind_of(l);
            let (mut place, mut lay) = (b.place, b.lay);
            if matches!(place, Place::Known(_)) || lay.ty.has(flags::CLOSURE | flags::OPAQUE) {
                continue;
            }
            for i in way {
                (place, lay) = self.field(place, lay, *i);
            }
            if self.cx.owns(lay.ty) == Owns::Nothing {
                continue;
            }
            let made = self.flag(true);
            let f = &mut self.frames[self.fr];
            if way.is_empty() {
                f.alive.insert(l, made);
            } else {
                f.parts.retain(|p| p.local != l || p.path != *way);
                f.parts.push(Kept { local: l, path: way.clone(), alive: made });
            }
            let others = || ways.iter().filter(|x| x.0 == l && x.1 != *way);
            let (is_inside, has_parts) = (others().any(|x| way.starts_with(&x.1)), others().any(|x| x.1.starts_with(way)));
            let is_split = others().any(|x| (x.1.starts_with(way) || way.starts_with(&x.1)) && x.2 != given);
            let is_seen = self.frames[self.fr].info.raw.as_ref().is_some_and(|r| r.has_local(l));
            let of = given.and_then(|g| self.env_given_back_to(g)).filter(|of| self.beside(Some(*of), |s| s.frees_here()));
            match of.filter(|_| !is_split && !is_seen && homes.is_here_when_it_begins(id, l)) {
                Some(_) if is_inside => {}
                Some(of) if has_parts => ends.push((Some(of), Action::EndLeftOf { of: l, made })),
                Some(of) => ends.push((Some(of), Action::EndIfMade { made, value: Bind { place, lay } })),
                None => ends.push((None, Action::TellIfMade { made, of: l, ty: lay.ty })),
            }
        }
        for (of, end) in ends {
            match of {
                Some(_) => self.beside(of, |s| s.defer(end)),
                None => self.defer(end),
            }
        }
    }
    pub fn eval_closure(&mut self, id: ClosureId, dst: Option<Addr>) -> Place {
        let c = &self.body().closures[id];
        let may_end = self.frees_here() || self.an_outer_alloc_takes_back() && self.frees_by_itself();
        let in_parts = if may_end && self.is_run_once(id) { self.left_in_parts(id) } else { vec![] };
        let left = if !may_end && !self.tells_leaks() { vec![] } else { self.left_to_a_closure(id, &in_parts) };
        if left.is_empty() && in_parts.is_empty() {
            return self.eval_closure_body(c, dst);
        }
        let (l, depth) = (self.lay_of(c.body), self.scopes.len());
        let d = self.error_dst(l, dst);
        let f = &mut self.frames[self.fr];
        let was = (f.alive.clone(), f.parts.clone());
        for (l, whole, of) in in_parts {
            let homes = self.homes_here();
            let ways = || homes.as_ref().iter().flat_map(|h| h.over_with(id)).filter(|x| x.0 == l && !x.1.is_empty()).map(|x| x.1);
            let alive = self.flag(true);
            self.frames[self.fr].alive.insert(l, alive);
            self.frames[self.fr].parts.retain(|p| p.local != l);
            let mut ends = if whole { vec![alive] } else { vec![] };
            for path in ways().chain(homes.as_ref().iter().flat_map(|h| h.parts_of(l))) {
                if self.frames[self.fr].parts.iter().any(|p| p.local == l && p.path == *path) {
                    continue;
                }
                let made = self.flag(true);
                self.frames[self.fr].parts.push(Kept { local: l, path: path.clone(), alive: made });
                if !whole && ways().any(|w| w == path) && !ways().any(|w| w != path && path.starts_with(w)) {
                    ends.push(made);
                }
            }
            for made in ends {
                self.beside(Some(of), |s| s.defer(Action::EndLeftOf { of: l, made }));
            }
        }
        for (local, path, value, of) in left {
            let made = self.flag(true);
            let f = &mut self.frames[self.fr];
            if path.is_empty() {
                f.alive.insert(local, made);
            } else {
                f.parts.retain(|p| p.local != local || p.path != path);
                f.parts.push(Kept { local, path, alive: made });
            }
            match of {
                Some(_) => self.beside(of, |s| s.defer(Action::EndIfMade { made, value })),
                None => self.defer(Action::TellIfMade { made, of: local, ty: value.lay.ty }),
            }
        }
        let r = self.eval_closure_body(c, d);
        let r = self.close_with(depth, r, l);
        let f = &mut self.frames[self.fr];
        (f.alive, f.parts) = was;
        r
    }
    fn over_with(&mut self, homes: &Homes, id: ClosureId) -> Vec<(LocalId, Vec<u32>, Option<GivenBack>)> {
        let if_plain = |x: &(LocalId, &Vec<u32>, Option<GivenBack>)| if x.2.is_none() { homes.over_if_plain(id, x.0, x.1) } else { None };
        let is_plain = homes.over_with(id).any(|x| if_plain(&x).is_some()) && self.shows_nobody_what_it_took(id);
        homes.over_with(id).map(|x| (x.0, x.1.clone(), x.2.or(if_plain(&x).filter(|_| is_plain)))).collect()
    }
    fn shows_nobody_what_it_took(&mut self, id: ClosureId) -> bool {
        let c = &self.body().closures[id];
        [c.ret].iter().chain(&c.fails).all(|t| {
            let t = self.mono(*t);
            !self.cx.turns.may_show(t)
        }) && self.keeps_nothing_it_took(id, &mut vec![])
    }
    fn keeps_nothing_it_took(&mut self, id: ClosureId, open: &mut Vec<ClosureId>) -> bool {
        if open.contains(&id) {
            return false;
        }
        open.push(id);
        let (b, def) = (self.body(), self.frames[self.fr].def);
        b.closures[id].captures.iter().filter(|q| !q.ghost).all(|q| {
            let declared = b.locals[q.local].ty;
            if let TyKind::Closure(d, id, _) = declared.erase_views().kind()
                && d == def
            {
                return self.keeps_nothing_it_took(ClosureId(id), open);
            }
            let t = self.mono(declared);
            match t.erase_views().kind() {
                TyKind::Fn(f) if f.kind.is_owned() && q.mode == Mode::Move && !b.locals[q.local].mutable => f.params.iter().all(|x| x.0 != Mode::Mut && !self.cx.turns.may_show(x.1) && !self.cx.turns.may_hold_cells(x.1)),
                TyKind::Fn(_) | TyKind::Any(_) | TyKind::Closure(..) => false,
                _ => !self.cx.turns.may_hold_cells(t) && (q.mode != Mode::Mut || !self.cx.turns.may_show(t)),
            }
        })
    }
    fn is_run_once(&self, id: ClosureId) -> bool {
        self.body().closures[id].kind == FnKind::Once || self.frames[self.fr].info.emptied_closures.contains(id.0 as usize)
    }
    pub fn tell_captured_from_elsewhere(&mut self, id: ClosureId) {
        let c = &self.body().closures[id];
        let ret = self.mono(c.ret);
        if !self.tells_all() || c.moves && !self.is_run_once(id) || self.cx.owns_in_place(ret) {
            return;
        }
        let homes = self.homes_here();
        let Some(homes) = homes.as_ref() else { return };
        for q in c.captures.iter().filter(|q| q.mode == Mode::Move && !q.ghost && homes.is_captured_from_elsewhere(id, q.local) && !homes.only_looks_at(id, q.local)) {
            let local = &self.body().locals[q.local];
            let ty = self.mono(local.ty);
            let gets_its_alloc = homes.whose_captured(id, q.local).is_some_and(|w| self.gets_the_alloc_of(id, w));
            if !gets_its_alloc && self.cx.owns(ty) != Owns::Nothing {
                self.beside_an_alloc_that_takes_back(|s| s.tell_kept(local.span, &format!("`{}`", local.name), ty));
            }
        }
    }
    pub fn end_left_of(&mut self, l: LocalId, made: Var) {
        let (b, parts) = (self.bind_of(l), self.parts_left(l));
        let Some((at, _)) = parts.iter().find(|p| p.1 == made) else {
            return self.if_set(made, |s| s.dispose_kept(b.place, b.lay, &[], &parts));
        };
        let (mut place, mut lay) = (b.place, b.lay);
        for i in at {
            (place, lay) = self.field(place, lay, *i);
        }
        self.dispose_kept(place, lay, at, &parts);
    }
    fn left_in_parts(&mut self, id: ClosureId) -> Vec<(LocalId, bool, u32)> {
        if !self.takes_something_owned(id) {
            return vec![];
        }
        let homes = self.homes_here();
        let Some(homes) = homes.as_ref() else { return vec![] };
        let mut found = vec![];
        let over = self.over_with(homes, id);
        for q in self.body().closures[id].captures.iter().filter(|q| q.mode == Mode::Move && !q.ghost) {
            let (l, b) = (q.local, self.bind_of(q.local));
            let ways = || over.iter().filter(|x| x.0 == l);
            let is_seen = self.frames[self.fr].info.raw.as_ref().is_some_and(|r| r.has_local(l));
            let is_plain = !matches!(b.place, Place::Known(_)) && b.lay.ty != Ty::STR && !b.lay.ty.has(flags::OPAQUE) && !matches!(b.lay.ty.kind(), TyKind::Closure(..)) && self.cx.owns(b.lay.ty) != Owns::Nothing;
            let is_whole = self.body().closures[id].moves || ways().any(|x| x.1.is_empty());
            let is_nested = || ways().any(|x| ways().any(|y| x.1 != y.1 && x.1.starts_with(&y.1)));
            if is_plain && (is_whole || is_nested()) && !is_seen && (ways().any(|x| !x.1.is_empty()) || ways().next().is_some() && homes.parts_of(l).next().is_some()) && !self.stays_until_the_end(l) && !homes.stays_until_over(id).any(|x| x == l) {
                let given = ways().next().and_then(|x| x.2).filter(|g| ways().all(|x| x.2 == Some(*g)));
                let of = given.and_then(|g| self.env_given_back_to(g)).filter(|of| self.beside(Some(*of), |s| s.frees_here()));
                found.extend(of.map(|of| (l, is_whole, of)));
            }
        }
        found
    }
    fn left_to_a_closure(&mut self, id: ClosureId, in_parts: &[(LocalId, bool, u32)]) -> Vec<(LocalId, Vec<u32>, Bind, Option<u32>)> {
        if !self.takes_something_owned(id) {
            return vec![];
        }
        let homes = self.homes_here();
        let Some(homes) = homes.as_ref() else { return vec![] };
        let ways_out = || homes.may_leave_without(id).chain(homes.over_with(id).map(|x| (x.0, x.1)));
        let overlaps = |l: LocalId, way: &[u32]| ways_out().any(|x| x.0 == l && x.1 != way && (x.1.starts_with(way) || way.starts_with(x.1)));
        let mut out = vec![];
        for (l, way, given) in &self.over_with(homes, id) {
            let (l, given) = (*l, *given);
            let of = given.and_then(|g| self.env_given_back_to(g)).filter(|of| self.beside(Some(*of), |s| s.frees_here()));
            let is_captured = self.body().closures[id].captures.iter().any(|q| q.local == l && q.mode != Mode::Mut && !q.ghost);
            let is_seen = self.frames[self.fr].info.raw.as_ref().is_some_and(|r| r.has_local(l));
            if !is_captured || in_parts.iter().any(|x| x.0 == l) || self.stays_until_the_end(l) || homes.stays_until_over(id).any(|x| x == l) {
                continue;
            }
            let b = self.bind_of(l);
            let (mut place, mut lay) = (b.place, b.lay);
            if way.is_empty() && matches!(lay.ty.kind(), TyKind::Closure(d, ..) if d.is_some()) {
                if !self.cx.owns_in_place(lay.ty) {
                    continue;
                }
                if of.is_some() && !is_seen {
                    out.push((l, vec![], b, of));
                } else if self.body().locals[l].kind != LocalKind::Param(Mode::Read) {
                    self.beside_an_alloc_that_takes_back(|s| s.tell_closure(l, "it goes into another closure that is used up when it runs"));
                }
                continue;
            }
            if matches!(place, Place::Known(_)) {
                continue;
            }
            for i in way {
                (place, lay) = self.field(place, lay, *i);
            }
            let is_a_closure = matches!(lay.ty.kind(), TyKind::Closure(d, ..) if d.is_some());
            if !is_a_closure && !matches!(lay.ty.kind(), TyKind::Fn(_)) && lay.ty.has(flags::CLOSURE | flags::OPAQUE) || !self.cx.owns_in_place(lay.ty) {
                continue;
            }
            if !is_seen && !overlaps(l, way) && (of.is_some() || self.tells_leaks()) {
                out.push((l, way.clone(), Bind { place, lay }, of));
            } else {
                let (span, what) = (self.body().locals[l].span, format!("`{}`", self.body().locals[l].name));
                self.beside_an_alloc_that_takes_back(|s| s.tell_kept(span, &what, lay.ty));
            }
        }
        out
    }
    fn eval_closure_body(&mut self, c: &Closure, dst: Option<Addr>) -> Place {
        let params: Vec<LocalId> = c.params.iter().map(|p| p.local).collect();
        self.tell_kept_locals(&params);
        let mut owned = vec![];
        for p in &c.params {
            if !self.dies(p.local) {
                continue;
            }
            if p.pat.is_none() || !self.takes_out(p.pat) {
                owned.push(p.local);
                continue;
            }
            let whole = self.bind_of(p.local);
            self.drop_unbound(self.here_if(true), p.pat, whole.place, whole.lay, &[]);
            owned.extend(self.dying(p.pat));
        }
        self.eval_with(owned, c.body, dst)
    }
    fn takes_out(&mut self, pat: PatId) -> bool {
        let body = self.body();
        crate::pat::binds(body, pat, &mut |l| {
            let ty = self.mono(body.locals[l].ty);
            body.locals[l].kind == LocalKind::Var && self.cx.owns(ty) != Owns::Nothing
        })
    }
    pub fn held_by_condition(&mut self, cond: ExprId) -> Vec<LocalId> {
        match self.kind(cond) {
            ExprKind::Is(_, _, pat) => self.dying(pat),
            ExprKind::Logic(LogicOp::And, x, y) => {
                let mut held = self.held_by_condition(x);
                held.extend(self.held_by_condition(y));
                held
            }
            _ => vec![],
        }
    }
    pub fn freeing(&mut self, def: DefId, targs: Tys, args: &[Arg]) -> (DefId, Option<u32>) {
        let Some(freeing) = self.cx.roles.freeing.get(&def).copied() else { return (def, None) };
        let owns = targs.iter().any(|t| self.cx.owns(*t) != Owns::Nothing);
        let given = args[0].value;
        let is_outside = owns && self.an_outer_alloc_takes_back();
        if is_outside && args.iter().all(|a| self.asks_for_nothing(a.value)) {
            let of = self.env_of_what_is_lent(given, |h| h.whose_made(given));
            if of.is_some() {
                return (freeing, of);
            }
        }
        let frees = owns && self.frees_here() && !self.is_seen_by_a_pointer(given) && self.homes_here().as_ref().as_ref().is_some_and(|h| h.is_ours(given));
        if !frees && owns && !is_outside {
            self.tell_what_is_taken_out(def, given, false);
        }
        (if frees { freeing } else { def }, None)
    }
    pub fn tell_what_is_taken_out(&mut self, def: DefId, given: ExprId, is_from_outside: bool) {
        if !self.tells_leaks() || def == self.cx.lang.vec_free {
            return;
        }
        let (span, ty) = (self.b.span, self.type_of(given));
        let ty = if let TyKind::MutRef(of) = ty.kind() { of } else { ty };
        let what = format!("what `{}` takes out", self.cx.p.defs[def].name);
        if !is_from_outside {
            self.tell_kept(span, &what, ty);
        } else if self.homes_here().as_ref().as_ref().is_some_and(|h| h.is_made_elsewhere(given)) {
            self.tell_from_outside(span, &what, ty);
        }
    }
    pub fn tell_what_stays_outside(&mut self, def: DefId, targs: Tys, args: &[Arg]) {
        if self.tells_all() && self.cx.roles.freeing.contains_key(&def) && self.an_outer_alloc_takes_back() && targs.iter().any(|t| self.cx.owns(*t) != Owns::Nothing) {
            self.tell_what_is_taken_out(def, args[0].value, true);
        }
    }
    fn asks_for_nothing(&mut self, e: ExprId) -> bool {
        use ExprKind::*;
        let is_so = match self.kind(e) {
            Call { callee: Callee::Fn { def, args: targs }, .. } => {
                let targs = self.type_arguments(def, targs);
                self.cx.p.fns.get(&def).is_some_and(|s| s.needs.is_empty()) && !self.cx.lets_go(def, targs)
            }
            Int(_) | Local(_) | Const(..) | ConstParam(_) | Unary(..) | Binary(..) | Cast(_) | Coerce(..) | Field(..) | Index(..) | Len(_) => true,
            _ => false,
        };
        let mut parts = vec![];
        crate::scan::children(self.body(), e, &mut |c| parts.push(c));
        is_so && parts.into_iter().all(|c| self.asks_for_nothing(c))
    }
    pub fn note_whose_items(&mut self, def: DefId, args: &[Arg], r: Place) {
        let Place::Known(k) = r else { return };
        if !self.cx.roles.empties_by_and_by.contains(&def) {
            return;
        }
        let l = self.lay_of(args[0].value);
        let of = self.env_of_the_unnamed(args[0].value, l);
        if of.is_none() && !self.is_ours(args[0].value, l) {
            return;
        }
        let here = (self.fr, of.unwrap_or(self.frames[self.fr].env));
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
        let r = run(self, d);
        self.close_with(depth, r, l)
    }
    pub fn close_with(&mut self, depth: usize, mut r: Place, l: Lay) -> Place {
        if self.scopes.len() > depth {
            if !self.b.dead() {
                r = self.settle(r, l);
                if l.ssa && !matches!(r, Place::Mem(_)) {
                    r = Place::Val(self.read(r, l));
                }
            }
            self.close_scopes(depth);
        }
        if self.b.dead() { self.dead_place(l) } else { r }
    }
    pub fn dispose_of(&mut self, place: Place, lay: Lay) {
        if place.is_constant() {
            return;
        }
        if matches!(lay.ty.kind(), TyKind::Opaque(..)) {
            return self.end_iterator(place, lay);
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
    fn is_borrowing(&self, place: Place) -> bool {
        matches!(place, Place::Known(k) if matches!(self.known[k as usize], Known::Closure { frame, id, .. } if frame == self.fr && !self.body().closures[id].moves))
    }
    fn closure_in(&self, of: Bind) -> Option<ClosureId> {
        match (of.place, of.lay.ty.kind()) {
            (Place::Known(k), _) => match self.known[k as usize] {
                Known::Closure { frame, id, .. } if frame == self.fr => Some(id),
                _ => None,
            },
            (_, TyKind::Closure(d, id, _)) if d == self.frames[self.fr].def => Some(ClosureId(id)),
            _ => None,
        }
    }
    pub fn dispose_unless_begun(&mut self, mark: Bind, closure: Bind) {
        let (begun, left, after) = (self.b.join(0), self.b.join(0), self.b.join(0));
        let has_begun = self.read(mark.place, mark.lay)[0];
        self.b.branch(has_begun, begun, left, Hint::None);
        self.b.seal(begun);
        if let Some(id) = self.closure_in(closure).filter(|c| self.run_elsewhere.contains(&(self.frames[self.fr].def, *c))) {
            self.note_ways_used_up(id, true);
        }
        self.b.goto(after, &[]);
        self.b.seal(left);
        if !self.b.dead() {
            self.dispose_captured(closure.place, closure.lay, true, None);
        }
        self.b.goto(after, &[]);
        self.b.seal(after);
    }
    pub fn env_of_captured(&self, homes: &Homes, id: ClosureId, l: LocalId, is_left: bool) -> Option<u32> {
        let whose = homes.whose_captured(id, l);
        let is_from_here = homes.is_captured_from_here(id, l) || (is_left || whose.is_some()) && !homes.is_captured_from_elsewhere(id, l);
        is_from_here.then_some(self.frames[self.fr].env).or_else(|| whose.and_then(|w| self.env_with(w)))
    }
    pub fn dispose_captured(&mut self, place: Place, lay: Lay, is_left: bool, of_a_closure: Option<u32>) {
        let here = &self.frames[self.fr];
        let (frame, id, made_in) = match (place, lay.ty.kind()) {
            (Place::Known(k), _) => {
                let Known::Closure { frame, id, env, .. } = self.known[k as usize].clone() else { return };
                (frame, id, env)
            }
            (_, TyKind::Closure(d, id, _)) if d == here.def => {
                let Some(env) = here.closures_made.get(&ClosureId(id)).copied().or(of_a_closure) else { return };
                (self.fr, ClosureId(id), env)
            }
            _ => return,
        };
        let is_a_copy = is_left && self.frames[frame].kept == self.frames[self.fr].kept;
        if frame != self.fr && !is_a_copy || !self.takes_something_owned(id) {
            return;
        }
        let homes = self.homes_here();
        let Some(homes) = homes.as_ref() else { return };
        let dropped_in = std::mem::replace(&mut self.frames[self.fr].env, made_in);
        for (c, k) in self.body().closures[id].captures.iter().zip(0..).filter(|(c, _)| c.mode == Mode::Move && !c.ghost && !(is_left && homes.only_looks_at(id, c.local))) {
            let b = if let Place::Known(_) = place {
                let here = std::mem::replace(&mut self.fr, frame);
                let b = self.bind_of(c.local);
                self.fr = here;
                b
            } else {
                let (place, lay) = self.field(place, lay, k);
                Bind { place, lay }
            };
            let of = self.env_of_captured(homes, id, c.local, is_left);
            if matches!(b.lay.ty.kind(), TyKind::Closure(d, ..) if d.is_some()) {
                self.dispose_captured(b.place, b.lay, is_left, of);
                continue;
            }
            let Some(of) = of else {
                let (span, what) = (self.body().locals[c.local].span, format!("`{}`", self.body().locals[c.local].name));
                if is_left || !self.is_run_once(id) || !self.body().closures[id].moves {
                    self.beside_an_alloc_that_takes_back(|s| s.tell_kept(span, &what, b.lay.ty));
                }
                continue;
            };
            let env = std::mem::replace(&mut self.frames[self.fr].env, of);
            if self.frees_here() {
                self.dispose_what_it_took(id, c.local, b);
            }
            self.frames[self.fr].env = env;
        }
        self.frames[self.fr].env = dropped_in;
    }
    fn takes_something_owned(&mut self, id: ClosureId) -> bool {
        let b = self.body();
        b.closures[id].captures.iter().any(|q| {
            let t = b.locals[q.local].ty;
            q.mode == Mode::Move && !q.ghost && (matches!(t.kind(), TyKind::Closure(..)) || {
                let t = self.mono(t);
                self.cx.owns(t) != Owns::Nothing || t.has(flags::CLOSURE | flags::OPAQUE)
            })
        })
    }
    fn dispose_closure(&mut self, place: Place, lay: Lay) {
        let Place::Known(k) = place else { return self.dispose_in_place(place, lay) };
        let Known::Closure { frame, id, .. } = self.known[k as usize].clone() else { return };
        let here = self.fr;
        for c in self.frames[frame].body.closures[id].captures.iter().filter(|c| c.mode == Mode::Move && !c.ghost) {
            self.go(frame);
            let (b, ways) = (self.bind_of(c.local), self.parts_it_took(id, c.local));
            self.go(here);
            if matches!(b.lay.ty.kind(), TyKind::Closure(d, ..) if d.is_some()) { self.dispose_closure(b.place, b.lay) } else { self.dispose_only(b.place, b.lay, &[], &ways) }
        }
    }
    pub fn list_until_over(&mut self, callee: Callee, args: &[Arg], ops: &[Operand]) -> Option<Addr> {
        let lang = self.cx.lang;
        let scope = ops.iter().find(|o| self.is_scope(o)).filter(|_| !self.b.dead())?;
        if !self.hands_what_ends_later(args) {
            return None;
        }
        let field = if matches!(callee, Callee::Fn { def, .. } if def == lang.tasks_spawn) { "own" } else { "kept" };
        self.part_named(scope.place, scope.lay, field)
    }
    fn part_named(&mut self, place: Place, lay: Lay, field: &str) -> Option<Addr> {
        let TyKind::Adt(d, _) = lay.ty.kind() else { return None };
        let k = self.cx.p.adts[&d].variants[0].fields.iter().position(|f| f.name.as_str() == field)?;
        if let (Place::Mem(at), _) = self.field(place, lay, k as u32) { Some(at) } else { None }
    }
    fn hands_what_ends_later(&mut self, args: &[Arg]) -> bool {
        let b = self.body();
        args.iter().any(|a| match b.exprs[a.value].kind {
            ExprKind::Closure(c) => self.may_leave_something(c),
            _ => (matches!(b.exprs[a.value].ty.kind(), TyKind::Closure(..)) || runs_in_a_box(b.exprs[a.value].ty)) && self.homes_here().iter().any(|h| h.goes_with_a_task(a.value)),
        })
    }
    pub fn leave_with_the_task(&mut self, args: &[Arg]) -> Option<Addr> {
        if !self.hands_what_ends_later(args) {
            return None;
        }
        let homes = self.homes_here();
        let homes = homes.as_ref().as_ref().filter(|_| !self.b.dead())?;
        let waits = |a: &Arg| homes.goes_with_a_task(a.value) || matches!(self.kind(a.value), ExprKind::Closure(id) if homes.stays_until_over(id).next().is_some());
        if !args.iter().any(waits) {
            return None;
        }
        let word = self.lay(Ty::USIZE);
        let list = self.temp(word);
        let zero = self.b.size(0);
        self.write(Place::Mem(list), word, &[zero]);
        self.leave_until_over(list, args);
        Some(list)
    }
    pub fn with_what_it_keeps(&mut self, r: Place, l: Lay, list: Addr) -> Place {
        if self.b.dead() {
            return r;
        }
        let task = match r {
            Place::Mem(a) => a,
            _ => {
                let t = self.temp(l);
                self.put(t, r, l);
                t
            }
        };
        if let Some(at) = self.part_named(Place::Mem(task), l, "kept") {
            let word = self.lay(Ty::USIZE);
            self.copy(at, list, word, false);
        }
        Place::Mem(task)
    }
    pub fn leave_until_over(&mut self, list: Addr, args: &[Arg]) {
        let homes = self.homes_here();
        let Some(homes) = homes.as_ref().as_ref().filter(|_| !self.b.dead()) else { return };
        for a in args {
            if homes.goes_with_a_task(a.value) {
                self.leave_the_whole(list, a.value);
                continue;
            }
            let ExprKind::Closure(id) = self.kind(a.value) else { continue };
            for l in homes.stays_until_over(id) {
                let b = self.bind_of(l);
                if matches!(b.lay.ty.kind(), TyKind::Closure(d, ..) if d.is_some()) {
                    if !self.cx.owns_in_place(b.lay.ty) {
                        continue;
                    }
                    let of = self.env_of_the_named(l);
                    if !self.leave_a_closure(list, b, of) {
                        self.tell_closure(l, "it goes into a thread or a task");
                    }
                    continue;
                }
                if self.cx.owns(b.lay.ty) == Owns::Nothing {
                    continue;
                }
                let here = self.frames[self.fr].env;
                let env = (!homes.is_captured_from_elsewhere(id, l)).then_some(here).or_else(|| homes.whose_captured(id, l).and_then(|w| self.env_with(w)));
                let is_left = env.is_some_and(|env| {
                    self.frames[self.fr].env = env;
                    let is_left = self.frees_here() && self.leave_in(list, b);
                    self.frames[self.fr].env = here;
                    is_left
                });
                if !is_left {
                    let (span, what) = (self.body().exprs[a.value].span, format!("`{}`", self.body().locals[l].name));
                    self.tell_kept(span, &what, b.lay.ty);
                }
            }
        }
    }
    fn leave_the_whole(&mut self, list: Addr, e: ExprId) {
        let (place, lay) = (self.place(e), self.lay_of(e));
        if let ExprKind::Local(l) = self.kind(e)
            && runs_in_a_box(lay.ty)
        {
            let whose = self.homes_here().as_ref().as_ref().and_then(|h| h.whose_goes_with_a_task(e));
            let made_in = whose.and_then(|w| self.env_given_back_to(w));
            let of = made_in.filter(|_| self.shows_nothing(lay.ty));
            let is_left = of.is_some() && self.beside(of, |s| s.frees_here() && s.is_ours_to_end(l) && s.leave_in(list, Bind { place, lay }));
            if of.is_none() || !is_left && self.beside(of, |s| s.frees_here()) || self.may_never_go(e) {
                self.tell_this_closure(e, lay.ty, made_in);
            }
            return self.note_taken(l, e);
        }
        let TyKind::Closure(_, id, _) = lay.ty.kind() else { return };
        if !self.is_run_once(ClosureId(id)) && self.cx.owns_in_place(lay.ty) {
            let of = crate::scan::root_local(self.body(), e).and_then(|l| self.env_of_the_named(l));
            if !self.leave_a_closure(list, Bind { place, lay }, of) || self.may_never_go(e) {
                self.tell_this_closure(e, lay.ty, of);
            }
        }
        if let ExprKind::Local(l) = self.kind(e) {
            self.note_taken(l, e);
        }
        self.note_part_taken(e);
    }
    fn shows_nothing(&self, runs: Ty) -> bool {
        matches!(runs.kind(), TyKind::Fn(f) if [f.ret].iter().chain(f.fails).all(|t| !self.cx.turns.may_show(*t)))
    }
    fn tell_this_closure(&mut self, e: ExprId, ty: Ty, made_in: Option<u32>) {
        let span = self.body().exprs[e].span;
        let tell = |s: &mut Self| s.tell_kept(span, "this closure", ty);
        if made_in.is_some() { self.beside(made_in, tell) } else { self.beside_an_alloc_that_takes_back(tell) }
    }
    fn may_never_go(&self, e: ExprId) -> bool {
        self.homes_here().as_ref().as_ref().is_some_and(|h| h.may_never_go(e))
    }
    fn env_of_the_named(&mut self, l: LocalId) -> Option<u32> {
        let homes = self.homes_here();
        let homes = homes.as_ref().as_ref()?;
        if homes.may_be_from_elsewhere(l) || homes.whose(l) == Some(Whose::Each) {
            return None;
        }
        match homes.whose(l) {
            Some(w) => self.env_with(w),
            None => self.frames[self.fr].closures_bound.get(&l).copied(),
        }
    }
    fn leave_a_closure(&mut self, list: Addr, b: Bind, of: Option<u32>) -> bool {
        if !matches!(b.place, Place::Known(_)) {
            return of.is_some() && self.beside(of, |s| !s.frees_here() || s.leave_in(list, b));
        }
        let mut held = vec![];
        self.what_a_closure_holds(b.place, &mut held) && held.into_iter().all(|(b, of)| self.beside(Some(of), |s| !s.frees_here() || s.leave_in(list, b)))
    }
    fn what_a_closure_holds(&mut self, place: Place, held: &mut Vec<(Bind, u32)>) -> bool {
        let Place::Known(k) = place else { return false };
        let Known::Closure { frame, id, env, .. } = self.known[k as usize].clone() else { return false };
        let homes = self.homes_here();
        let (true, Some(homes)) = (frame == self.fr && self.body().closures[id].moves && !self.is_run_once(id), homes.as_ref()) else { return false };
        self.body().closures[id].captures.iter().filter(|c| c.mode == Mode::Move && !c.ghost).all(|c| {
            let b = self.bind_of(c.local);
            if matches!(b.lay.ty.kind(), TyKind::Closure(d, ..) if d.is_some()) {
                return !self.cx.owns_in_place(b.lay.ty) || self.what_a_closure_holds(b.place, held);
            }
            if self.cx.owns(b.lay.ty) == Owns::Nothing {
                return true;
            }
            let is_from_there = !homes.is_captured_from_elsewhere(id, c.local);
            let Some(of) = is_from_there.then_some(env).or_else(|| homes.whose_captured(id, c.local).and_then(|w| self.beside(Some(env), |s| s.env_with(w)))) else { return false };
            held.push((b, of));
            !b.lay.ty.has(flags::CLOSURE)
        })
    }
    fn may_leave_something(&mut self, c: ClosureId) -> bool {
        let b = self.body();
        b.closures[c].moves
            && b.closures[c].captures.iter().any(|q| {
                let l = &b.locals[q.local];
                !l.mutable && self.cx.owns_in_place(self.mono(l.ty))
            })
    }
    fn is_scope(&self, o: &Operand) -> bool {
        let lang = self.cx.lang;
        matches!(o.lay.ty.erase_views().kind(), TyKind::Adt(d, _) if d == lang.threads || d == lang.tasks)
    }
    fn leave_in(&mut self, list: Addr, b: Bind) -> bool {
        let lang = self.cx.lang;
        let is_elsewhere = self.current_alloc().and_then(|a| self.cx.allocator(a)).is_some_and(|d| d == lang.heap_elsewhere);
        let def = lang.kept_until_over;
        if def.is_none() || b.lay.ty.has(flags::OPAQUE) {
            return false;
        }
        let list = self.pointer(list);
        let list = Operand { place: Place::Val(Vals::of(&[list])), lay: self.lay(Ty::ptr(Ty::USIZE)), mode: Mode::Read };
        let value = self.own_copy(b.place, b.lay);
        let unit = self.lay(Ty::UNIT);
        let elsewhere = self.b.iconst(Type::B1, is_elsewhere as i64);
        let beside = Operand { place: Place::Val(Vals::of(&[elsewhere])), lay: self.lay(Ty::BOOL), mode: Mode::Read };
        self.call_def_with(def, intern_tys(&[b.lay.ty]), vec![list, Operand { place: value, lay: b.lay, mode: Mode::Move }, beside], Lends::Nothing, unit, None, 0);
        true
    }
    pub fn end_closures_over(&mut self, e: ExprId) {
        let ExprKind::Assign { place, .. } = self.kind(e) else { return };
        let (Some(root), path) = (crate::scan::root_local(self.body(), place), self.fields_to(place)) else { return };
        let over: Vec<(u32, LocalId)> = self.scopes.iter().rev().filter_map(|s| match s {
            Scope::Defer { frame, env, action: Action::Drop(l), .. } if *frame == self.fr && self.is_closure_over(*l, root, &path) => Some((*env, *l)),
            _ => None,
        }).collect();
        for (env, l) in over {
            self.run_action(self.fr, env, Action::Drop(l));
            self.note_alive(l, false);
        }
    }
    fn is_closure_over(&self, l: LocalId, root: LocalId, path: &[u32]) -> bool {
        let f = &self.frames[self.fr];
        if !f.alive.contains_key(&l) {
            return false;
        }
        let Some(Bind { place: Place::Known(k), .. }) = f.binds.get(l) else { return false };
        let Known::Closure { frame, id, .. } = self.known[*k as usize] else { return false };
        let takes = |c: &Capture| c.local == root && c.mode == Mode::Move && !c.ghost;
        frame == self.fr && !self.body().closures[id].moves && self.body().closures[id].captures.iter().any(takes) && self.parts_it_took(id, root).iter().any(|w| w.starts_with(path) || path.starts_with(w))
    }
    pub fn parts_it_took(&self, c: ClosureId, l: LocalId) -> Vec<Vec<u32>> {
        let homes = self.homes_here();
        let ways: Vec<Vec<u32>> = if self.body().closures[c].moves { vec![] } else { homes.as_ref().iter().flat_map(|h| h.may_leave_without(c)).filter(|w| w.0 == l).map(|w| w.1.clone()).collect() };
        if ways.is_empty() { vec![vec![]] } else { ways }
    }
    fn dispose_what_it_took(&mut self, c: ClosureId, l: LocalId, b: Bind) {
        let ways = self.parts_it_took(c, l);
        self.dispose_only(b.place, b.lay, &[], &ways);
    }
    fn dispose_only(&mut self, place: Place, lay: Lay, at: &[u32], ways: &[Vec<u32>]) {
        if ways.iter().any(|w| w == at) {
            return self.dispose(place, lay);
        }
        if self.b.dead() || !ways.iter().any(|w| w.starts_with(at)) {
            return;
        }
        if matches!(lay.kind, Kind::Enum { .. }) {
            return self.each_variant(place, lay, |s, v, i, place, lay| s.dispose_only(place, lay, &[at, &[VARIANT | v, i]].concat(), ways));
        }
        for i in 0..lay.fields().len() as u32 {
            let (place, lay) = self.field(place, lay, i);
            self.dispose_only(place, lay, &[at, &[i]].concat(), ways);
        }
    }
    pub fn let_go_of(&mut self, b: Bind) {
        if matches!(b.lay.ty.kind(), TyKind::Closure(d, ..) if d.is_some()) { self.dispose_closure(b.place, b.lay) } else { self.dispose_of(b.place, b.lay) }
    }
    fn owner_of_part(&self, mut e: ExprId) -> ExprId {
        while let ExprKind::Field(x, _) = self.kind(e) {
            e = x;
        }
        e
    }
    pub fn takes_from_what_nobody_named(&mut self, e: ExprId) -> bool {
        let ty = self.body().exprs[e].ty;
        if self.is_place(e) || dream_sema::resolve::is_copy(self.cx.p, ty) {
            return false;
        }
        let whole = self.owner_of_part(e);
        if self.goes_later(whole) {
            return false;
        }
        let mut at = e;
        while let ExprKind::Field(x, _) = self.kind(at) {
            let l = self.lay_of(x);
            if l.is_enum() || !matches!(l.ty.kind(), TyKind::Tuple(_) | TyKind::Adt(..)) || matches!(l.ty.kind(), TyKind::Adt(d, _) if self.cx.p.gives_back.contains_key(&d)) {
                return false;
            }
            at = x;
        }
        true
    }
    pub fn take_part(&mut self, e: ExprId, want: Lay) -> Place {
        let whole = self.owner_of_part(e);
        let (mut l, loose) = (self.lay_of(whole), self.loose.len());
        let outer = self.takes_apart.replace((self.fr, whole));
        let p = self.eval(whole, None);
        self.takes_apart = outer;
        if self.b.dead() {
            self.loose.truncate(loose);
            return self.dead_place(want);
        }
        let is_refilled = p.is_refilled();
        let ours = !is_refilled && self.is_left_to_us(whole, l, loose);
        let (mut p, mut left) = (self.settle(p, l), vec![]);
        for i in self.fields_to(e) {
            for k in (0..l.fields().len() as u32).filter(|k| *k != i) {
                left.push(self.field(p, l, k));
            }
            (p, l) = self.field(p, l, i);
        }
        let r = self.fit(p, l, want);
        for (p, l) in left {
            if ours {
                self.dispose_of(p, l);
            } else if !is_refilled {
                self.tell_kept(self.body().exprs[whole].span, "what is left of this value", l.ty);
            }
        }
        r
    }
    pub fn dispose_in_place(&mut self, place: Place, lay: Lay) {
        let TyKind::Closure(d, id, args) = lay.ty.kind() else { return self.dispose(place, lay) };
        if d.is_none() || !self.frees_all() || !self.cx.owns_in_place(lay.ty) {
            return;
        }
        for (k, _) in self.cx.owned_captures(d, id, args) {
            self.dispose_capture(place, lay, k);
        }
    }
    fn dispose_capture(&mut self, closure: Place, of: Lay, k: u32) {
        let (place, lay) = self.field(closure, of, k);
        let ways = if let TyKind::Closure(d, id, _) = of.ty.kind() { self.parts_in_a_closure(d, ClosureId(id), k) } else { vec![] };
        if ways.is_empty() || ways.iter().any(|w| w.is_empty()) { self.dispose_in_place(place, lay) } else { self.dispose_only(place, lay, &[], &ways) }
    }
    fn parts_in_a_closure(&self, d: DefId, c: ClosureId, k: u32) -> Vec<Vec<u32>> {
        let taken = |b: &Body| Some(b.closures[c].captures[k as usize].local).filter(|_| !b.closures[c].moves);
        if d == self.frames[self.fr].def {
            return taken(self.body()).map_or(vec![], |l| self.parts_it_took(c, l));
        }
        let homes = self.cx.homes(d);
        let ways = |l: LocalId| homes.as_ref().iter().flat_map(|h| h.may_leave_without(c)).filter(|w| w.0 == l).map(|w| w.1.clone()).collect();
        self.cx.bodies.body(d).and_then(taken).map_or(vec![], ways)
    }
    pub fn dispose(&mut self, place: Place, lay: Lay) {
        if self.b.dead() || place.is_constant() || !self.frees_all() || self.cx.owns(lay.ty) == Owns::Nothing {
            return;
        }
        let lang = &self.cx.lang;
        match lay.ty.kind() {
            TyKind::Opaque(..) => self.end_iterator(place, lay),
            TyKind::Any(_) | TyKind::Fn(_) => self.hand_to(lang.dispose_apart, intern_tys(&[lay.ty]), place, lay),
            TyKind::Closure(..) => self.dispose_in_place(place, lay),
            TyKind::Tuple(_) => self.dispose_fields(place, lay),
            TyKind::ErrorSet(_) => self.dispose_variants(place, lay),
            TyKind::Array(x, n) => {
                let slice = self.lay(Ty::slice(x));
                let Place::Mem(at) = self.settle(place, lay) else { return };
                let (at, n) = (self.pointer(at), self.b.size(n.as_const().unwrap_or(0) as i64));
                self.hand_to(lang.slice_dispose, intern_tys(&[x]), Place::Val(Vals::of(&[at, n])), slice);
            }
            TyKind::Adt(d, args) => {
                let is_flat = args.iter().all(|t| self.cx.owns(*t) == Owns::Nothing);
                let whole = [(lang.vec, lang.vec_drop, lang.vec_dispose), (lang.map, lang.map_drop, lang.map_dispose), (lang.deque, lang.deque_drop, lang.deque_dispose), (lang.boxed, lang.box_drop, lang.box_dispose)];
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
    pub fn dispose_captures(&mut self, place: Place, lay: Lay) {
        let TyKind::Closure(d, id, _) = lay.ty.kind() else { return };
        let shape = self.cx.shape(d, id);
        for (k, _) in shape.captures.iter().enumerate().filter(|(_, c)| c.mode == Mode::Move && !c.ghost) {
            self.dispose_capture(place, lay, k as u32);
        }
    }
    fn dispose_fields(&mut self, place: Place, lay: Lay) {
        for k in 0..lay.fields().len() as u32 {
            let (place, lay) = self.field(place, lay, k);
            self.dispose(place, lay);
        }
    }
    fn dispose_variants(&mut self, place: Place, lay: Lay) {
        self.each_variant(place, lay, |s, _, _, place, lay| s.dispose(place, lay));
    }
    fn each_variant(&mut self, place: Place, lay: Lay, mut run: impl FnMut(&mut Self, u32, u32, Place, Lay)) {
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
                run(self, v, i, place, lay);
            }
            self.b.goto(after, &[]);
        }
        self.b.seal(after);
    }
}

impl Cx<'_> {
    pub fn lies_in_place(&self, t: Ty) -> bool {
        let TyKind::Closure(d, id, args) = t.kind() else { return false };
        let l = self.layout(t);
        let word = self.word() as u64;
        if l.zero() || l.size > word || l.align as u64 > word || self.shape(d, id).shows {
            return false;
        }
        let captures = &self.shape(d, id).captures;
        captures.iter().all(|c| c.mode != Mode::Mut) && self.closure_fields(d, id, args).iter().all(|t| self.owns(*t) == Owns::Nothing)
    }
}
