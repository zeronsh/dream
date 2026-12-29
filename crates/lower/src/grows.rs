use crate::cx::{Cx, OwnHeap, Returning, endless};
use crate::fx::Fx;
use crate::notes::Question;
use crate::turns::{Owns, bound_in, caught, never_ends, within};
use dream_base::par::par_map;
use dream_base::{BitSet, Diag, FxHashSet, Span};
use dream_borrow::Leaving;
use dream_thir::reads::{Instead, unrecorded};
use dream_thir::*;

const GROWS: &str = "GROWS";
const FEW: i128 = 8;
const ASKED_AT_ONCE: usize = 64;
const MOST_ASKED: usize = 10_000;
const STAYS: &str = "what the turns of this loop drop stays until the program ends";

pub(crate) type Way = FxHashSet<DefId>;

struct Reached {
    def: DefId,
    args: Tys,
    from: usize,
    effort: usize,
}

#[derive(Default, PartialEq)]
pub(crate) struct Drops {
    values: Vec<(Ty, Ends)>,
    calls: Vec<(DefId, Tys)>,
}
#[derive(Clone, Copy, PartialEq)]
enum Ends {
    Local(LocalId),
    Value(ExprId),
    Error(ExprId),
}

pub fn is_growth(d: &Diag) -> bool {
    d.code == GROWS
}

pub fn told(all: Vec<Diag>) -> Vec<Diag> {
    let more = all.iter().filter(|d| d.msg == STAYS).count().saturating_sub(1);
    let mut is_first = true;
    let shown = all.into_iter().filter(|d| !is_growth(d) && (d.msg != STAYS || std::mem::take(&mut is_first)));
    let counted = |d: Diag| match more {
        1.. if d.msg == STAYS => d.note(format!("{more} more loop{} of this program {} the same", if more == 1 { "" } else { "s" }, if more == 1 { "does" } else { "do" })),
        _ => d,
    };
    shown.map(counted).collect()
}

impl Cx<'_> {
    fn may_own(&self, t: Ty) -> bool {
        t.has(flags::PARAM | flags::ASSOC | flags::OPAQUE) || self.owns(t) != Owns::Nothing || self.takes_with_it(t).next().is_some()
    }
    fn takes_with_it(&self, t: Ty) -> impl Iterator<Item = Ty> {
        let made = if let TyKind::Closure(d, c, args) = t.kind() { self.bodies.body(d).map(|b| (b, c, args)) } else { None };
        made.into_iter().flat_map(move |(b, c, args)| b.closures[ClosureId(c)].captures.iter().filter(|q| q.mode == Mode::Move && !q.ghost).map(move |q| self.mono(b.locals[q.local].ty, args)))
    }
    pub(crate) fn goes_back_alone(&self, t: Ty, open: &mut Vec<Ty>) -> bool {
        if let TyKind::Closure(..) = t.kind() {
            return self.takes_with_it(t).any(|t| self.goes_back_alone(t, open));
        }
        if self.owns(t) == Owns::Nothing || open.contains(&t) {
            return false;
        }
        match t.kind() {
            TyKind::Any(_) | TyKind::Fn(_) => true,
            TyKind::Array(x, _) => self.goes_back_alone(x, open),
            TyKind::Tuple(ts) => ts.iter().any(|t| self.goes_back_alone(*t, open)),
            TyKind::Adt(d, args) => {
                let lang = &self.lang;
                if [lang.string, lang.vec, lang.map, lang.deque, lang.boxed].contains(&d) || self.p.gives_back.contains_key(&d) {
                    return true;
                }
                let Some(a) = self.p.adts.get(&d).filter(|a| !a.linear && !self.is_a_handle_of_its_own(d, t)) else { return false };
                open.push(t);
                a.variants.iter().flat_map(|v| &v.fields).any(|f| self.goes_back_alone(self.mono(f.ty, args), open))
            }
            _ => false,
        }
    }
    fn drops_in(&self, d: DefId, b: &Body, part: Option<ExprId>) -> Drops {
        let mut found = Drops::default();
        let mut nodes = vec![];
        match part {
            Some(e) => within(b, e, &mut |x| nodes.push(x)),
            None => nodes.extend(b.exprs.ids()),
        }
        let bound = part.map(|e| bound_in(b, e));
        let is_let_go = |l: &LocalId| matches!(b.locals[*l].kind, LocalKind::Var | LocalKind::Param(Mode::Move)) && self.may_own(b.locals[*l].ty);
        let let_go = |l: LocalId| is_let_go(&l).then(|| (b.locals[l].ty, Ends::Local(l)));
        match &bound {
            Some(bound) => found.values.extend(bound.iter().filter_map(|l| let_go(LocalId(l as u32)))),
            None => found.values.extend(b.locals.ids().filter_map(let_go)),
        }
        let runs = |e: &ExprId| matches!(b.exprs[*e].kind, ExprKind::Call { callee: Callee::Fn { .. } | Callee::Trait { .. }, .. } | ExprKind::Assign { .. });
        if found.values.is_empty() && !nodes.iter().any(runs) {
            return found;
        }
        found.values.extend(nodes.iter().filter_map(|e| caught(b, *e)).filter(|(_, t)| self.may_own(*t)).map(|(x, t)| (t, Ends::Error(x))));
        let info = self.info(d);
        let mut ends = |t: Ty, x: ExprId| {
            if self.may_own(t) {
                found.values.push((t, Ends::Value(x)));
            }
        };
        for e in nodes {
            let mut ended = vec![];
            match b.exprs[e].kind {
                ExprKind::Assign { place, .. } => ends(b.exprs[place].ty, e),
                ExprKind::Match { scrut, .. } | ExprKind::Is(scrut, ..) => ended.push(scrut),
                ExprKind::For { iter, .. } => ended.push(iter),
                ExprKind::Call { callee: Callee::Fn { def, args, .. } | Callee::Trait { method: def, args, .. }, args: given, .. } => {
                    if self.roles.freeing.contains_key(&def) {
                        let value = b.args[given][0].value;
                        if value.is_some() && self.may_own(b.exprs[value].ty) {
                            args.iter().for_each(|t| ends(*t, value));
                        }
                    } else if !found.calls.contains(&(def, args)) {
                        found.calls.push((def, args));
                    }
                }
                ExprKind::Block { stmts, .. } => {
                    for s in &b.stmts[stmts] {
                        match s.kind {
                            StmtKind::Expr(x) => ended.push(x),
                            StmtKind::Let { init, pat, .. } if !matches!(b.pats[pat].kind, PatKind::Bind { .. }) => ended.push(init),
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
            if info.loose.contains_key(&e) || info.loose_whole.contains_key(&e) {
                ended.push(e);
            }
            ended.extend(info.held.get(&e).into_iter().flatten().map(|h| h.value));
            ended.into_iter().filter(|x| x.is_some()).for_each(|x| ends(b.exprs[x].ty, x));
        }
        found
    }
    fn lets_go_of(&self, d: DefId, values: &[(Ty, Ends)], mut mono: impl FnMut(Ty) -> Ty) -> bool {
        let mut known: Vec<(Ty, bool)> = vec![];
        let mut goes = |t: Ty| match known.iter().find(|k| k.0 == t) {
            Some(k) => k.1,
            None => {
                known.push((t, self.goes_back_alone(mono(t), &mut vec![])));
                known[known.len() - 1].1
            }
        };
        let mut left = values.iter().filter(|v| goes(v.0)).peekable();
        if left.peek().is_none() {
            return false;
        }
        let homes = self.homes(d);
        homes.as_ref().as_ref().is_some_and(|homes| left.any(|v| match v.1 {
            Ends::Local(l) => homes.dies(l),
            Ends::Value(x) => homes.is_ours(x),
            Ends::Error(x) => homes.fails_with_ours(x),
        }))
    }
    pub(crate) fn find_what_it_drops(&self, d: DefId) -> Drops {
        self.p.changeable.note(d);
        let allocates = |s: &FnSig| s.needs.iter().any(|n| self.is_alloc(*n));
        match self.bodies.body(d).filter(|b| b.value.0.is_some() && self.p.fns.get(&d).is_some_and(allocates) && !crate::scan::is_by_hand(b)) {
            Some(b) if !self.p.frees_by_hand(d) && !self.roles.manages.contains(&d) => self.drops_in(d, b, None),
            _ => Drops::default(),
        }
    }
    pub(crate) fn finds_it_drops(&self, d: DefId, args: Tys, has_turns: bool) -> bool {
        self.finds_in_what_it_calls(d, args, |d, args, found| {
            if found.values.is_empty() && found.calls.is_empty() || has_turns && self.is_so(Question::CleansUp(d)) {
                return Some(false);
            }
            self.lets_go_of(d, &found.values, |t| self.mono(t, args)).then_some(true)
        })
    }
    pub(crate) fn finds_it_comes_back(&self, d: DefId, args: Tys) -> bool {
        self.finds_in_what_it_calls(d, args, |_, args, found| {
            let is_it = |(callee, given): &(DefId, Tys)| {
                let given = intern_tys(&given.iter().map(|t| self.mono(*t, args)).collect::<Vec<_>>());
                self.runs_in_place_of(*callee, given).is_some_and(|n| n.0 == d)
            };
            found.calls.iter().any(is_it).then_some(true)
        })
    }
    fn finds_in_what_it_calls(&self, d: DefId, args: Tys, see: impl Fn(DefId, Tys, &Drops) -> Option<bool>) -> bool {
        let mut seen = vec![(d, args)];
        let mut at = 0;
        while let Some((d, args)) = seen.get(at).copied() {
            at += 1;
            let found = self.what_it_drops(d);
            match see(d, args, &found) {
                Some(true) => return true,
                Some(false) => continue,
                None => {}
            }
            for (callee, given) in &found.calls {
                let given = intern_tys(&given.iter().map(|t| self.mono(*t, args)).collect::<Vec<_>>());
                let Some(next) = self.runs_in_place_of(*callee, given) else { continue };
                if !seen.contains(&next) {
                    seen.push(next);
                }
            }
        }
        false
    }
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    fn runs_again_and_again(&self, e: ExprId) -> bool {
        self.is_turn_of_a_loop(e) || is_called_again(self.body(), e)
    }
    pub fn note_growth(&mut self, e: ExprId, record: Ty, has_a_turn: bool) {
        let (cx, def, b) = (self.cx, self.frames[self.fr].def, self.body());
        if cx.opts.returning == Returning::Never || cx.is_child || cx.opts.tests || cx.lang.heap.is_none() || cx.p.is_std(def) || cx.p.defs[def].span.is_made() || !self.runs_again_and_again(e) {
            return;
        }
        if has_a_turn && cx.ends_with(def, e, Leaving::Anyhow) {
            return;
        }
        let has_turns = !cx.is_shared(record);
        if !cx.grows_by_itself(record) || self.frames[self.fr].info.by_hand || cx.p.frees_by_hand(def) {
            return;
        }
        let by = cx.who_keeps();
        let wants_a_heap = by.is_none() && cx.opts.heap != OwnHeap::Never && !crate::told::was_told(GROWS);
        let may_warn = cx.is_arena(record) && self.is_turn_of_a_loop(e) && (by.is_some() || never_ends(b, &cx.rounds(def, b), e));
        if !wants_a_heap && !may_warn || !cx.leaves_something(def, b, self.frames[self.fr].args, e, has_turns) {
            return;
        }
        let goes_back = (has_turns || !self.leaves_garbage(e, false)) && cx.ends_with(def, e, Leaving::Anyhow) && (!has_turns || self.turn_in(e, true).is_some() || !self.leaves_garbage(e, true));
        if goes_back {
            return;
        }
        if wants_a_heap {
            crate::told::tell(Diag::warning(GROWS, Span::NONE, ""));
        }
        if may_warn && (by.is_none() || cx.is_kept_in_a_program_with(def)) {
            self.warn_of_growth(def, e, by, has_turns);
        }
    }
    fn warn_of_growth(&mut self, def: DefId, e: ExprId, by: Option<DefId>, has_turns: bool) {
        let (cx, b) = (self.cx, self.body());
        let rounds = cx.rounds(def, b);
        let (at, is_endless) = (b.exprs[rounds.get(&e).map_or(e, |r| r.at)].span, never_ends(b, &rounds, e));
        let head = Span::new(at.lo, b.exprs[e].span.lo.max(at.lo + 1));
        let (arena, heap) = if has_turns { ("Arena", "Heap") } else { ("SharedArena", "SharedHeap") };
        let what = if is_endless { format!("this loop never ends and what its turns allocate stays: `provide Alloc = {heap} {{}}` before it gives back what is dropped or replaced") } else { STAYS.into() };
        let why = cx.keeps_a_part(def, e, b).map_or("something from outside may keep a part of it".to_string(), |n| format!("`{n}` keeps a part of it"));
        let why = if has_turns { format!("an `Arena` gives the memory of a turn back when nothing outlives it, but {why}") } else { "a `SharedArena` gives nothing back before it ends".into() };
        let mut d = Diag::warning("W0524", head, what).note(why);
        if let Some(by) = by {
            d = d.note(format!("`main` has {} `{arena}` and not a `{heap}` because `{}` hands on an address that may be kept: if nobody keeps it, `provide Alloc = {heap} {{}}` gives back what is dropped", if has_turns { "an" } else { "a" }, cx.p.path(by)));
        }
        crate::told::tell(d.note("`provide Alloc = Arena {}` around a part of the turn that keeps nothing is the cheaper remedy"));
    }
}

impl Cx<'_> {
    fn leaves_something(&self, def: DefId, b: &Body, args: Tys, e: ExprId, has_turns: bool) -> bool {
        self.drops_something(def, b, args, e, has_turns) && !(self.has_few_turns(def, b, args, e) && !self.is_so(Question::ComesBack(def, args)))
    }
    fn has_few_turns(&self, def: DefId, b: &Body, args: Tys, e: ExprId) -> bool {
        let rounds = self.rounds(def, b);
        let Some(round) = rounds.get(&e) else { return false };
        let mut all = None;
        for at in &round.around {
            let ExprKind::For { iter, body, .. } = b.exprs[*at].kind else { continue };
            match self.turns_known(b, args, iter).filter(|n| *n <= FEW) {
                Some(n) => all = Some(all.unwrap_or(1) * n.max(1)),
                None if body == e => return false,
                None => {}
            }
        }
        all.is_some_and(|n| n <= FEW) && matches!(b.exprs[round.at].kind, ExprKind::For { .. })
    }
    fn turns_known(&self, b: &Body, args: Tys, iter: ExprId) -> Option<i128> {
        let x = b.exprs[iter];
        let known = |e: ExprId| if b.exprs[e].ty.is_float() { None } else { self.fold(b, e, args, 0) };
        match (x.kind, self.mono(x.ty, args).kind()) {
            (ExprKind::Range { hi, .. }, _) if hi.is_none() => None,
            (ExprKind::Range { lo, hi, inclusive }, _) => known(hi)?.checked_sub(known(lo)?)?.checked_add(inclusive as i128),
            (_, TyKind::Array(_, n)) => match n.kind() {
                TyKind::ConstInt(n) => Some(n),
                _ => None,
            },
            _ => None,
        }
    }
    fn drops_something(&self, def: DefId, b: &Body, args: Tys, e: ExprId, has_turns: bool) -> bool {
        let found = self.drops_in(def, b, Some(e));
        let calls = found.calls.into_iter().any(|(d, given)| {
            let given = self.mono_list(given, args);
            self.runs_in_place_of(d, given).is_some_and(|(d, given)| self.is_so(Question::Drops(d, given, has_turns)))
        });
        calls || self.lets_go_of(def, &found.values, |t| self.mono(t, args))
    }

    pub(crate) fn way_to_what_grows(&self) -> Option<Way> {
        let p = self.p;
        if self.opts.heap != OwnHeap::WhenItGrows || self.opts.returning == Returning::Never || self.lang.heap.is_none() {
            return None;
        }
        let begin = |d: &DefId| Reached { def: *d, args: &[], from: usize::MAX, effort: 0 };
        let mut all: Vec<Reached> = p.main.iter().chain(&p.mains).map(begin).collect();
        let mut seen: FxHashSet<(DefId, Tys)> = all.iter().map(|r| (r.def, r.args)).collect();
        let (mut looked_at, mut asked) = (0, 0);
        loop {
            while looked_at < all.len() && all.len() < asked + ASKED_AT_ONCE {
                let Reached { def, args, effort, .. } = all[looked_at];
                looked_at += 1;
                let Some(b) = self.bodies.body(def).filter(|b| !self.has_a_heap_of_its_own(b)) else { continue };
                let effort = effort + b.exprs.len();
                let called = unrecorded(Instead::OnlyInAFirstBuild, || {
                    let away = self.run_in_a_heap_of_another(b);
                    b.exprs.iter_enumerated().filter(|x| !away.contains(x.0.0 as usize)).filter_map(|x| self.called_by(x.1, args)).collect::<Vec<_>>()
                });
                let new = called.into_iter().filter(|(d, args)| !endless(args) && seen.insert((*d, args)));
                all.extend(new.map(|(def, args)| Reached { def, args, from: looked_at - 1, effort }));
            }
            let some = &all[asked..];
            if some.is_empty() || all.len() > MOST_ASKED {
                return None;
            }
            let grows = par_map(some.len(), 4, |i| unrecorded(Instead::OnlyInAFirstBuild, || self.grows_whoever_calls(some[i].def, some[i].args)));
            if let Some((_, found)) = grows.iter().zip(some).filter(|x| *x.0).min_by_key(|x| x.1.effort) {
                let way = std::iter::successors(Some(found), |r| all.get(r.from)).map(|r| r.def).collect();
                return unrecorded(Instead::OnlyInAFirstBuild, || self.who_keeps()).is_none().then_some(way);
            }
            asked = all.len();
        }
    }
    fn run_in_a_heap_of_another(&self, b: &Body) -> BitSet {
        let mut away = BitSet::default();
        if b.closures.is_empty() || !self.provides_heaps() {
            return away;
        }
        for x in b.exprs.iter() {
            let ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } = x.kind else { continue };
            let closures = || b.args[args].iter().filter(|a| a.value.is_some()).filter_map(|a| if let ExprKind::Closure(c) = b.exprs[a.value].kind { Some(b.closures[c].body) } else { None });
            if closures().next().is_some() && self.bodies.body(def).is_some_and(|of| self.has_a_heap_of_its_own(of)) {
                closures().for_each(|c| within(b, c, &mut |x| _ = away.insert(x.0 as usize)));
            }
        }
        away
    }
    fn takes_an_alloc(&self, d: DefId) -> bool {
        !self.p.is_std(d) && self.p.fns.get(&d).is_some_and(|s| s.needs.iter().any(|n| self.is_alloc(*n)))
    }
    fn called_by(&self, x: &Expr, args: Tys) -> Option<(DefId, Tys)> {
        let (def, given) = match x.kind {
            ExprKind::Call { callee: Callee::Fn { def, args, .. }, .. } | ExprKind::FnItem(def, args) if self.takes_an_alloc(def) => (def, args),
            ExprKind::Call { callee: Callee::Trait { method, args, .. }, .. } => (method, args),
            _ => return None,
        };
        self.runs_in_place_of(def, self.mono_list(given, args)).filter(|n| self.takes_an_alloc(n.0))
    }
    fn grows_whoever_calls(&self, d: DefId, args: Tys) -> bool {
        let p = self.p;
        let Some(b) = self.bodies.body(d).filter(|b| b.value.0.is_some() && !p.defs[d].span.is_made() && !self.has_a_heap_of_its_own(b)) else { return false };
        if self.p.frees_by_hand(d) {
            return false;
        }
        let turns = self.rounds(d, b);
        let mut again = turns.keys().copied().chain(b.closures.iter().filter(|c| c.kind != FnKind::Once).map(|c| c.body));
        again.any(|e| self.leaves_something(d, b, args, e, true) && !self.ends_with(d, e, Leaving::Anyhow)) && !self.info(d).by_hand
    }
}
fn is_called_again(b: &Body, e: ExprId) -> bool {
    b.closures.iter().any(|c| c.body == e && c.kind != FnKind::Once)
}
