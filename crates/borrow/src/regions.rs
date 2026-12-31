use crate::Undisturbed;
use crate::check::{Checker, Place};
use crate::flow;
use crate::path::{Path, Step};
use crate::props;
use crate::sets::Set;
use crate::state::{Delta, Val};
use crate::token::{NOWHERE, Token};
use crate::{Asks, Borrow, Outcome};
use dream_base::{BitSet, Diag, FxHashMap, List, Span, Symbol};
use dream_thir::*;
use dream_thir::order;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Leaving {
    Anyhow,
    ByFailing,
}

pub enum Outlives {
    Local(LocalId),
    Other(Diag),
}

#[derive(Default)]
pub struct Noticed {
    pub undisturbed: Undisturbed,
    pub copied_before: BitSet,
    pub closures_that_show: Vec<(ClosureId, LocalId)>,
    pub closures_that_stay: Vec<(ClosureId, LocalId)>,
    pub parts_that_stay: BitSet,
    pub only_lent: BitSet,
}

impl Noticed {
    pub(crate) fn of(out: &mut Outcome) -> Noticed {
        let copied_before = std::mem::take(&mut out.copied_before);
        let (closures_that_show, closures_that_stay) = (std::mem::take(&mut out.closures_that_show), std::mem::take(&mut out.closures_that_stay));
        match out.diags.iter().any(|d| d.is_error() && d.code != "E0519") {
            true => Noticed { copied_before, closures_that_show, closures_that_stay, ..Noticed::default() },
            false => Noticed { undisturbed: std::mem::take(&mut out.undisturbed), copied_before, closures_that_show, closures_that_stay, parts_that_stay: std::mem::take(&mut out.parts), only_lent: std::mem::take(&mut out.only_lent) },
        }
    }
}

impl Borrow<'_> {
    pub fn ends_with(&self, def: DefId, block: ExprId, when: Leaving) -> Result<(), Outlives> {
        let lang = &self.program.lang;
        let (Some(body), Some(alloc), Some(arena)) = (self.flows.bodies.body(def), lang.get("Alloc"), lang.get("Arena")) else { return Err(Outlives::Local(LocalId::NONE)) };
        let (inside, handler) = within_an_arena(body, block, alloc, arena);
        let out = self.asked(|shared| crate::check_with(self.program, &self.flows, shared, def, &inside, Asks { region: Some((handler, when)), ..Asks::default() }));
        if let Some(l) = out.outlived {
            return Err(Outlives::Local(if (l as usize) < body.locals.len() { LocalId(l) } else { LocalId::NONE }));
        }
        out.diags.into_iter().find(Diag::is_error).map_or(Ok(()), |d| Err(Outlives::Other(d)))
    }
    pub fn homes(&self, def: DefId) -> Option<Homes> {
        self.homes_in(def, self.flows.bodies.body(def)?, false)
    }
    pub fn may_leave_unrun(&self, callee: Callee, param: usize) -> bool {
        crate::runs::only_runs(self.program, &self.flows, callee, param) && !crate::runs::always_runs(self.program, &self.flows, callee, param)
    }
    pub fn may_go_to_no_task(&self, callee: Callee, param: usize) -> bool {
        self.flows.apart(|_| crate::runs::may_go_to_no_task(self.program, &self.flows, callee, param))
    }
    pub fn hands_out_memory(&self, def: DefId) -> bool {
        let flow = self.flows.apart(|shared| self.flows.of(self.program, &mut shared.props, def));
        (flow.result[flow::TOP] | flow.result[flow::DEEP]) & flow::ALLOC != 0
    }
    pub fn may_show(&self, t: Ty) -> bool {
        self.flows.apart(|shared| shared.props.of(self.program, t) & SHOWS != 0) || t.has(HIDES)
    }
    pub fn may_hold_cells(&self, t: Ty) -> bool {
        self.flows.apart(|shared| shared.props.of(self.program, t) & CELLS != 0)
    }
    pub fn shares_grown(&self, t: Ty) -> bool {
        const BOTH: u32 = props::SHARED | props::GROWS;
        self.flows.apart(|shared| {
            let props = &mut shared.props;
            props.of(self.program, t) & BOTH == BOTH && {
                let stored = crate::shared::storable(self.program, props, t);
                props.of(self.program, stored) & props::GROWS != 0
            }
        })
    }
    pub fn homes_with_a_lent_alloc(&self, def: DefId) -> Option<Homes> {
        self.homes_in(def, self.flows.bodies.body(def)?, true)
    }
    pub fn noticed(&self, def: DefId) -> Noticed {
        let Some(body) = self.flows.bodies.body(def) else { return Noticed::default() };
        Noticed::of(&mut self.asked(|shared| crate::check_body(self.program, &self.flows, shared, def, body)))
    }
    pub fn texts_that_end_with(&self, def: DefId, asked: &[(EndsWith, Vec<ExprId>)]) -> Vec<EndsWith> {
        let Some(body) = self.flows.bodies.body(def) else { return vec![] };
        let is_fine = |texts: &[(EndsWith, Vec<ExprId>)]| {
            let out = self.with_shared(|shared| crate::check_with(self.program, &self.flows, shared, def, body, Asks { texts, ..Asks::default() }));
            let is_a_box = |e: &&ExprId| matches!(body.exprs[**e].ty.kind(), TyKind::Fn(_) | TyKind::Closure(..));
            let mut boxes = texts.iter().flat_map(|x| &x.1).filter(is_a_box).peekable();
            let is_strict = boxes.peek().is_some();
            boxes.all(|e| out.boxes_that_end.contains(e)) && !out.diags.iter().any(|d| d.is_error() && (is_strict || d.code != "E0519"))
        };
        if is_fine(asked) {
            return asked.iter().map(|x| x.0).collect();
        }
        if asked.len() < 2 {
            return vec![];
        }
        let alone: Vec<(EndsWith, Vec<ExprId>)> = asked.iter().take(MOST_TRIED).filter(|x| is_fine(std::slice::from_ref(*x))).cloned().collect();
        if alone.len() < 2 || is_fine(&alone) { alone.into_iter().map(|x| x.0).collect() } else { vec![] }
    }
    fn homes_in(&self, def: DefId, body: &Body, lent_alloc: bool) -> Option<Homes> {
        let outlive = crate::outlive::Outlive { p: self.program, flows: &self.flows, def, b: body };
        let given = outlive.given_to_a_scope();
        let over = outlive.over_where_they_begin();
        let homes_where_goes = |given: &[ExprId]| {
            let mut given = given.to_vec();
            loop {
                let homes = self.homes_where_goes(def, body, lent_alloc, &given, &over)?;
                let is_quiet = |e: &ExprId| !matches!(body.exprs[*e].ty.kind(), TyKind::Closure(d, c, _) if d == def && homes.shows_what_it_took(ClosureId(c)));
                if given.iter().all(is_quiet) {
                    return Some(homes);
                }
                given.retain(is_quiet);
                given = outlive.without_what_another_gets(given);
            }
        };
        let mut homes = homes_where_goes(&given).or_else(|| {
            let mut sure = vec![];
            if given.len() > 1 {
                for e in given.iter().take(MOST_TRIED) {
                    let more = outlive.without_what_another_gets([&sure[..], &[*e]].concat());
                    if homes_where_goes(&more).is_some() {
                        sure = more;
                    }
                }
            }
            if given.is_empty() { None } else { homes_where_goes(&sure) }
        })?;
        outlive.keep_in(&mut homes);
        Some(homes)
    }
    fn homes_where_goes(&self, def: DefId, body: &Body, lent_alloc: bool, given: &[ExprId], over: &BitSet) -> Option<Homes> {
        let mut handed = BitSet::default();
        given.iter().for_each(|e| _ = handed.insert(e.0 as usize));
        let out = self.asked(|shared| crate::check_with(self.program, &self.flows, shared, def, body, Asks { homes: true, lent_alloc, handed: Some(&handed), over: Some(over), ..Asks::default() }));
        out.homes.filter(|_| !out.diags.iter().any(|d| d.is_error() && d.code != "E0519"))
    }
    pub fn stays(&self, t: Ty) -> bool {
        !crate::pin::Pins { p: self.program, flows: &self.flows, generics: None }.can_move_running(t)
    }
    pub fn homes_within(&self, def: DefId, block: ExprId) -> Option<Homes> {
        let lang = &self.program.lang;
        let (inside, _) = within_an_arena(self.flows.bodies.body(def)?, block, lang.get("Alloc")?, lang.get("Arena")?);
        self.homes_in(def, &inside, false)
    }
}

const MOST_TRIED: usize = 16;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EndsWith {
    Name(LocalId),
    BlockOf { root: ExprId, text: ExprId },
}

pub(crate) struct Look {
    pub l: LocalId,
    pub may_stay: bool,
    pub waits: bool,
    is_assigned: bool,
    was: [bool; 3],
    was_looked_at: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Whose {
    Caller,
    Handler(LocalId),
    Each,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GivenBack {
    ToOurs,
    To(Whose),
}

#[derive(Default, Debug)]
struct ToTasks {
    from: FxHashMap<u32, Option<GivenBack>>,
    within: FxHashMap<(u32, u32), Option<bool>>,
}

#[derive(Default, Debug)]
pub struct Homes {
    pub(crate) lasting: BitSet,
    made: BitSet,
    foreign: BitSet,
    alive: BitSet,
    moved: BitSet,
    left: BitSet,
    in_closures: BitSet,
    away: BitSet,
    parted: BitSet,
    parts: Vec<(LocalId, Path, Vec<u32>)>,
    emptied: Vec<(PatId, LocalId, Vec<u32>)>,
    opened: Option<PatId>,
    way: Vec<u32>,
    unsure: BitSet,
    lending: BitSet,
    keeping: BitSet,
    looked_at: BitSet,
    looks: Vec<(ClosureId, LocalId)>,
    takes: Vec<(ClosureId, LocalId)>,
    until_over: Vec<(ClosureId, LocalId, bool)>,
    shown: Vec<(ClosureId, LocalId)>,
    elsewhere: BitSet,
    under: FxHashMap<usize, (Set, u32)>,
    ends: FxHashMap<usize, Option<Whose>>,
    captured: FxHashMap<(u32, u32), Option<Whose>>,
    lent_from: FxHashMap<u32, Option<Whose>>,
    replaced: FxHashMap<u32, Option<Whose>>,
    unnamed: FxHashMap<u32, Option<Whose>>,
    blank: BitSet,
    caught: FxHashMap<u32, (Ty, bool)>,
    tried: FxHashMap<u32, bool>,
    failing: FxHashMap<u32, bool>,
    failing_closures: FxHashMap<u32, bool>,
    failing_jobs: FxHashMap<u32, bool>,
    given_up: Vec<(ExprId, LocalId)>,
    run_or_not: FxHashMap<u32, bool>,
    absent: Vec<(ClosureId, LocalId)>,
    over_inside: Vec<(ClosureId, LocalId)>,
    as_it_came: FxHashMap<(u32, u32), bool>,
    later: BitSet,
    refilled: BitSet,
    used_up: Vec<(ClosureId, LocalId, Vec<u32>)>,
    from_here: FxHashMap<(u32, u32), bool>,
    over_with: Vec<(ClosureId, LocalId, Vec<u32>, Option<GivenBack>)>,
    if_plain: Vec<(ClosureId, LocalId, Vec<u32>, Option<GivenBack>)>,
    brought: FxHashMap<u32, Set>,
    pub(crate) handed: BitSet,
    to_tasks: Option<Box<ToTasks>>,
    over_where_they_begin: BitSet,
    pub(crate) moving: bool,
}
pub const VARIANT: u32 = 1 << 31;
const CELLS: u32 = props::MAY_HOLD_CELLS | props::SHARED;
const SHOWS: u32 = props::SLOTS & !props::O | props::GENERIC | props::RAW;
const HIDES: u16 = flags::CLOSURE | flags::OPAQUE | flags::PARAM | flags::ASSOC;

impl Homes {
    pub(crate) fn where_goes(handed: BitSet, over: BitSet) -> Homes {
        Homes { handed, over_where_they_begin: over, ..Homes::default() }
    }
    pub(crate) fn brought(&self, c: ClosureId) -> Option<Set> {
        self.brought.get(&c.0).copied()
    }
    pub fn dies(&self, l: LocalId) -> bool {
        self.alive.contains(l.0 as usize) && !self.lasting.contains(l.0 as usize)
    }
    pub fn may_be_from_elsewhere(&self, l: LocalId) -> bool {
        self.elsewhere.contains(l.0 as usize)
    }
    pub fn whose(&self, l: LocalId) -> Option<Whose> {
        self.ends.get(&(l.0 as usize)).copied().flatten()
    }
    pub fn dies_as_in(&self, l: LocalId, other: &Homes) -> bool {
        self.dies(l) && self.whose(l) == other.whose(l) && (self.whose(l) != Some(Whose::Each) || self.captured == other.captured)
    }
    pub fn lends_the_alloc_of(&self, call: ExprId) -> Option<Whose> {
        self.lent_from.get(&call.0).copied().flatten()
    }
    pub fn whose_replaced(&self, e: ExprId) -> Option<Option<Whose>> {
        self.replaced.get(&e.0).copied()
    }
    pub fn whose_made(&self, e: ExprId) -> Option<Whose> {
        self.unnamed.get(&e.0).copied().flatten()
    }
    pub fn is_made_elsewhere(&self, e: ExprId) -> bool {
        self.made.contains(e.0 as usize) && self.foreign.contains(e.0 as usize)
    }
    pub fn fails_with_ours(&self, call: ExprId) -> bool {
        self.caught.get(&call.0).is_some_and(|x| x.1)
    }
    pub fn caught(&self) -> impl Iterator<Item = (ExprId, Ty)> + '_ {
        self.caught.iter().filter(|x| x.1.1).map(|(e, x)| (ExprId(*e), x.0))
    }
    pub fn whose_captured(&self, c: ClosureId, l: LocalId) -> Option<Whose> {
        self.captured.get(&(c.0, l.0)).copied().flatten()
    }
    pub fn is_captured_from_here(&self, c: ClosureId, l: LocalId) -> bool {
        self.from_here.get(&(c.0, l.0)).copied().unwrap_or(false)
    }
    pub fn takes_as_in(&self, c: ClosureId, l: LocalId, other: &Homes) -> bool {
        let is_from_here = self.is_captured_from_here(c, l);
        is_from_here == other.is_captured_from_here(c, l) && (is_from_here || self.whose_captured(c, l) == other.whose_captured(c, l))
    }
    pub fn is_captured_from_elsewhere(&self, c: ClosureId, l: LocalId) -> bool {
        self.from_here.get(&(c.0, l.0)) == Some(&false)
    }
    pub fn is_left(&self, l: LocalId) -> bool {
        self.alive.contains(l.0 as usize)
    }
    pub fn may_be_away(&self, l: LocalId) -> bool {
        self.away.contains(l.0 as usize)
    }
    pub fn leaves(&self, l: LocalId) -> bool {
        self.left.contains(l.0 as usize)
    }
    pub fn takes_away(&self, e: ExprId) -> bool {
        self.moved.contains(e.0 as usize)
    }
    pub fn takes_a_part(&self, e: ExprId) -> bool {
        self.parted.contains(e.0 as usize)
    }
    pub fn parts_of(&self, l: LocalId) -> impl Iterator<Item = &Vec<u32>> {
        self.parts.iter().filter(move |p| p.0 == l).map(|p| &p.2)
    }
    pub fn emptied_by(&self, pat: PatId) -> impl Iterator<Item = (LocalId, &Vec<u32>)> {
        self.emptied.iter().filter(move |p| p.0 == pat).map(|p| (p.1, &p.2))
    }
    pub fn stays_beside_a_closure(&self, l: LocalId) -> bool {
        self.looked_at.contains(l.0 as usize)
    }
    pub fn only_looks_at(&self, c: ClosureId, l: LocalId) -> bool {
        self.looks.contains(&(c, l)) && !self.takes.contains(&(c, l))
    }
    pub(crate) fn is_over_where_it_begins(&self, c: ClosureId) -> bool {
        self.over_where_they_begin.contains(c.0 as usize)
    }
    pub fn goes_with_a_task(&self, e: ExprId) -> bool {
        self.handed.contains(e.0 as usize)
    }
    pub fn whose_goes_with_a_task(&self, e: ExprId) -> Option<GivenBack> {
        self.to_tasks.as_ref()?.from.get(&e.0).copied().flatten()
    }
    pub fn may_never_go(&self, e: ExprId) -> bool {
        self.to_tasks.as_ref().is_some_and(|t| t.within.iter().any(|(at, surely)| at.0 == e.0 && (*surely != Some(true) || !self.surely_runs(ClosureId(at.1)))))
    }
    pub fn stays_until_over(&self, c: ClosureId) -> impl Iterator<Item = LocalId> + '_ {
        self.until_over.iter().filter(move |u| u.0 == c && !u.2 && !self.shows(c, u.1)).map(|u| u.1)
    }
    pub(crate) fn shows(&self, c: ClosureId, l: LocalId) -> bool {
        self.shown.contains(&(c, l))
    }
    pub fn shows_what_it_took(&self, c: ClosureId) -> bool {
        self.shown.iter().any(|x| x.0 == c)
    }
    pub fn is_used_up_by_a_task(&self, c: ClosureId, l: LocalId) -> bool {
        self.until_over.contains(&(c, l, true))
    }
    pub fn surely_runs(&self, c: ClosureId) -> bool {
        self.run_or_not.get(&c.0) == Some(&true)
    }
    pub(crate) fn note_whether_it_runs(&mut self, c: ClosureId, runs: bool) {
        *self.run_or_not.entry(c.0).or_insert(true) &= runs;
    }
    pub fn given_up(&self) -> impl Iterator<Item = &(ExprId, LocalId)> {
        self.given_up.iter()
    }
    pub fn fills_what_was_taken_outside(&self, e: ExprId) -> bool {
        self.refilled.contains(e.0 as usize)
    }
    pub fn may_leave_without(&self, c: ClosureId) -> impl Iterator<Item = (LocalId, &Vec<u32>)> {
        self.used_up.iter().filter(move |u| u.0 == c && !self.only_looks_at(c, u.1)).map(|u| (u.1, &u.2))
    }
    pub fn over_with(&self, c: ClosureId) -> impl Iterator<Item = (LocalId, &Vec<u32>, Option<GivenBack>)> {
        self.over_with.iter().filter(move |u| u.0 == c && !self.only_looks_at(c, u.1)).map(|u| (u.1, &u.2, u.3))
    }
    pub fn stays_as_it_came(&self, c: ClosureId, l: LocalId) -> bool {
        self.as_it_came.get(&(c.0, l.0)) == Some(&true)
    }
    pub fn over_if_plain(&self, c: ClosureId, l: LocalId, way: &[u32]) -> Option<GivenBack> {
        self.if_plain.iter().find(|x| (x.0, x.1, &x.2[..]) == (c, l, way)).and_then(|x| x.3)
    }
    pub fn is_here_when_it_begins(&self, c: ClosureId, l: LocalId) -> bool {
        !self.absent.contains(&(c, l))
    }
    pub(crate) fn begins_without(&mut self, c: ClosureId, l: LocalId) {
        if !self.absent.contains(&(c, l)) {
            self.absent.push((c, l));
        }
    }
    pub(crate) fn show(&mut self, c: ClosureId, l: LocalId) {
        if !self.shown.contains(&(c, l)) {
            self.shown.push((c, l));
        }
    }
    pub(crate) fn give_up(&mut self, e: ExprId, l: LocalId) {
        if !self.given_up.contains(&(e, l)) {
            self.given_up.push((e, l));
        }
    }
    pub(crate) fn begin_to_look(&mut self, l: LocalId, may_stay: bool, waits: bool, is_assigned: bool) -> Look {
        let i = l.0 as usize;
        let was = [&self.left, &self.lasting, &self.in_closures].map(|set| set.contains(i));
        let was_looked_at = self.looked_at.contains(i);
        self.left.remove(i);
        self.in_closures.remove(i);
        self.looked_at.remove(i);
        self.moving = may_stay || !is_assigned;
        if may_stay || waits {
            self.lasting.remove(i);
        }
        Look { l, may_stay, waits, is_assigned, was, was_looked_at }
    }
    pub(crate) fn end_look(&mut self, c: ClosureId, Look { l, may_stay, waits, is_assigned, was, was_looked_at }: Look, runs: bool, gives_back_itself: bool) -> bool {
        let i = l.0 as usize;
        let is_taken = self.left.contains(i) || self.in_closures.contains(i) || (may_stay || waits) && self.lasting.contains(i);
        let is_given_back_there = {
            let mut ways = self.over_with.iter().filter(|x| (x.0, x.1) == (c, l)).peekable();
            (ways.peek().is_some() || self.over_inside.contains(&(c, l)) || gives_back_itself) && ways.all(|x| x.3.is_some())
        };
        if may_stay && !is_taken {
            self.looked_at.insert(i);
        } else if may_stay && !runs || is_assigned && !is_given_back_there {
            self.lasting.insert(i);
        } else if may_stay || is_assigned && !self.later.contains(i) {
            self.lasting.remove(i);
        }
        if waits {
            match self.until_over.iter_mut().find(|u| (u.0, u.1) == (c, l)) {
                Some(known) => known.2 |= is_taken,
                None => self.until_over.push((c, l, is_taken)),
            }
        }
        let is_kept = !may_stay || is_taken;
        if is_kept {
            self.in_closures.insert(i);
            self.looked_at.remove(i);
        }
        if was_looked_at {
            self.looked_at.insert(i);
        }
        let known = if is_kept { &mut self.takes } else { &mut self.looks };
        if !known.contains(&(c, l)) {
            known.push((c, l));
        }
        for (set, was) in [&mut self.left, &mut self.lasting, &mut self.in_closures].into_iter().zip(was) {
            if was {
                set.insert(i);
            }
        }
        is_taken
    }
    pub fn may_run_later(&self, l: LocalId) -> bool {
        self.later.contains(l.0 as usize)
    }
    pub(crate) fn stays(&mut self, l: LocalId) {
        self.lasting.insert(l.0 as usize);
        self.later.insert(l.0 as usize);
    }
    pub(crate) fn stays_unnamed(&mut self, e: ExprId) {
        self.foreign.insert(e.0 as usize);
        self.unnamed.insert(e.0, None);
        self.replaced.insert(e.0, None);
    }
    pub fn is_ours_if_alive(&self, e: ExprId) -> bool {
        self.unsure.contains(e.0 as usize) && self.is_ours(e)
    }
    pub fn may_lend_the_alloc(&self, call: ExprId) -> bool {
        self.lending.contains(call.0 as usize) && !self.keeping.contains(call.0 as usize)
    }
    pub fn hands_ours_out(&self, call: ExprId) -> bool {
        self.is_ours(call) || self.tried.get(&call.0) == Some(&true)
    }
    pub fn loses_our_errors(&self, call: ExprId) -> bool {
        self.fails_with_ours(call) || self.failing.get(&call.0) == Some(&true)
    }
    pub fn fails_with_our_errors(&self, c: ClosureId) -> bool {
        self.failing_closures.get(&c.0) == Some(&true)
    }
    pub fn is_a_job_with_our_errors(&self, job: ExprId) -> bool {
        self.failing_jobs.get(&job.0) == Some(&true)
    }
    pub fn is_ours(&self, e: ExprId) -> bool {
        self.made.contains(e.0 as usize) && !self.foreign.contains(e.0 as usize)
    }
}

fn note_given(known: &mut Vec<(ClosureId, LocalId, Vec<u32>, Option<GivenBack>)>, (c, l): (ClosureId, LocalId), way: &[u32], given: Option<GivenBack>) {
    match known.iter_mut().find(|x| (x.0, x.1, &x.2[..]) == (c, l, way)) {
        Some(x) if x.3 != given => x.3 = None,
        Some(_) => {}
        None => known.push((c, l, way.to_vec(), given)),
    }
}

fn fields_in(path: Path) -> Vec<u32> {
    path.steps().map_while(|s| if let Step::Field(i) = s { Some(i) } else { None }).collect()
}

impl Checker<'_> {
    pub fn note_made(&mut self, e: ExprId, home: Set) {
        self.note(e, true, home);
    }
    fn note(&mut self, e: ExprId, whole: bool, home: Set) {
        let ours = whole && self.is_home(home);
        let of = if let (&[of], true, false) = (self.s.sets.get(home), whole, ours) { self.whose_region(of, self.provides.len()) } else { None };
        let homes = self.homes.as_mut().unwrap();
        let is_first = !homes.made.contains(e.0 as usize);
        if !ours || homes.unnamed.contains_key(&e.0) {
            let known = homes.unnamed.entry(e.0).or_insert(if is_first { of } else { None });
            if *known != of {
                *known = None;
            }
        }
        homes.made.insert(e.0 as usize);
        if !ours {
            homes.foreign.insert(e.0 as usize);
        }
    }
    pub fn note_tried(&mut self, call: ExprId, home: Set) {
        let ours = self.is_home(home);
        *self.homes.as_mut().unwrap().tried.entry(call.0).or_insert(ours) &= ours;
    }
    pub fn note_failing(&mut self, call: ExprId, home: Set) {
        let ours = self.is_home(home);
        *self.homes.as_mut().unwrap().failing.entry(call.0).or_insert(ours) &= ours;
    }
    pub fn note_failing_job(&mut self, job: ExprId, home: Set) {
        let ours = self.is_home(home);
        *self.homes.as_mut().unwrap().failing_jobs.entry(job.0).or_insert(ours) &= ours;
    }
    pub fn note_failing_closure(&mut self, c: ClosureId, home: Set) {
        let ours = self.is_home(home);
        *self.homes.as_mut().unwrap().failing_closures.entry(c.0).or_insert(ours) &= ours;
    }
    pub fn note_caught(&mut self, call: ExprId, what: Ty, home: Set) {
        let ours = self.is_home(home);
        self.homes.as_mut().unwrap().caught.entry(call.0).or_insert((what, ours)).1 &= ours;
    }
    pub fn note_lending(&mut self, e: ExprId, is_lent: bool) {
        let homes = self.homes.as_mut().unwrap();
        if is_lent { homes.lending.insert(e.0 as usize) } else { homes.keeping.insert(e.0 as usize) };
    }
    fn is_made_for_this(&self, e: ExprId, pl: &Place) -> bool {
        self.temps.get(&e) == Some(&pl.root) && pl.path.is_root() && !pl.behind && pl.lent.is_empty()
    }
    pub fn note_filled(&mut self, root: u32, homes: Set) {
        if self.homes.is_none() || !self.reach {
            return;
        }
        if let Some(e) = self.temps.iter().find(|t| *t.1 == root).map(|t| *t.0) {
            self.note(e, true, homes);
        }
    }
    pub fn note_changed(&mut self, e: ExprId, pl: &Place) {
        if self.is_made_for_this(e, pl) {
            return self.note(e, true, pl.val.home);
        }
        if pl.root == NOWHERE && !pl.val.home.is_empty() && self.lies_in_what_a_call_gives(e) {
            return self.note(e, true, pl.val.home);
        }
        let is_local = self.is_body_local(pl.root);
        let home = if is_local { self.s.state.cells[pl.root as usize].val.home } else { pl.val.home };
        if !is_local || !home.is_empty() {
            self.note(e, is_local, home);
        }
    }
    pub fn note_written(&mut self, e: ExprId, pl: &Place, shared: bool) {
        if !shared && pl.lent.is_empty() && !pl.val.home.is_empty() && self.temps.values().any(|r| *r == pl.root) {
            return self.note(e, true, pl.val.home);
        }
        if !shared && pl.root == NOWHERE && self.is_in_what_a_call_gives(e) {
            self.note_replaced(e, true, pl.val.home);
            return self.note(e, true, pl.val.home);
        }
        if shared || !self.is_body_local(pl.root) {
            return self.note(e, false, Set::EMPTY);
        }
        let c = self.s.state.cells[pl.root as usize];
        let gone: Vec<Path> = self.s.sets.get(c.gone).iter().map(|g| self.s.tokens.gone[*g as usize].path).filter(|p| p.overlaps(pl.path)).collect();
        if !gone.is_empty() {
            self.note_closures_over(LocalId(pl.root));
        }
        let is_named = matches!(self.b.exprs[e].kind, ExprKind::Assign { place, .. } if pl.path.is_exact() && self.is_field_of(place, pl.root));
        let is_lasting = self.homes.as_ref().unwrap().lasting.contains(pl.root as usize);
        if !gone.is_empty()
            && let Some(run) = self.runs.last()
            && run.away.contains(&LocalId(pl.root))
        {
            self.homes.as_mut().unwrap().refilled.insert(e.0 as usize);
        }
        if !gone.is_empty() && is_named && !is_lasting && gone.iter().all(|p| self.is_followed(pl.root as usize, *p)) {
            let homes = self.homes.as_mut().unwrap();
            homes.unsure.insert(e.0 as usize);
            homes.alive.insert(pl.root as usize);
            if gone.iter().any(|p| p.is_root()) {
                homes.away.insert(pl.root as usize);
            }
            self.note_replaced(e, false, c.val.home);
            return self.note(e, true, c.val.home);
        }
        self.note_replaced(e, gone.is_empty(), c.val.home);
        self.note(e, gone.is_empty(), c.val.home);
    }
    fn is_in_what_a_call_gives(&self, e: ExprId) -> bool {
        matches!(self.b.exprs[e].kind, ExprKind::Assign { place, .. } if self.lies_in_what_a_call_gives(place))
    }
    fn lies_in_what_a_call_gives(&self, mut at: ExprId) -> bool {
        while let ExprKind::Field(x, _) | ExprKind::Index(x, _) | ExprKind::Coerce(_, x) = self.b.exprs[at].kind {
            at = x;
        }
        self.gives_a_place(at) && !matches!(self.b.exprs[at].kind, ExprKind::Intrinsic { .. })
    }
    fn note_closures_over(&mut self, root: LocalId) {
        let b = self.b;
        let homes = self.homes.as_mut().unwrap();
        for (l, _) in b.locals.iter_enumerated().filter(|(_, x)| matches!(x.ty.kind(), TyKind::Closure(d, id, _) if d.is_some() && homes.used_up.iter().any(|u| u.0.0 == id && u.1 == root))) {
            homes.away.insert(l.0 as usize);
        }
    }
    fn note_replaced(&mut self, e: ExprId, is_whole: bool, home: Set) {
        let is_ours = self.is_home(home);
        let of = if let (&[of], true, false) = (self.s.sets.get(home), is_whole, is_ours) { self.whose_region(of, self.provides.len()) } else { None };
        let homes = self.homes.as_mut().unwrap();
        if home.is_empty() && is_whole {
            if !homes.made.contains(e.0 as usize) {
                homes.blank.insert(e.0 as usize);
            }
            return;
        }
        let was_ours = homes.made.contains(e.0 as usize) && !homes.replaced.contains_key(&e.0) && !homes.blank.contains(e.0 as usize);
        if is_ours && !homes.replaced.contains_key(&e.0) {
            homes.blank.remove(e.0 as usize);
            return;
        }
        let known = homes.replaced.entry(e.0).or_insert(if was_ours { None } else { of });
        if *known != of {
            *known = None;
        }
    }
    pub fn note_moving(&mut self, pl: &Place, e: ExprId) {
        if !self.is_body_local(pl.root) {
            return;
        }
        let is_whole = pl.path.is_root() && matches!(self.b.exprs[e].kind, ExprKind::Local(l) if l.0 == pl.root);
        let is_part = !pl.path.is_root() && pl.path.is_exact() && self.is_field_of(e, pl.root);
        let path = self.path_of(e);
        let Some(homes) = self.homes.as_mut().filter(|_| is_whole || is_part) else { return };
        homes.moving = true;
        homes.left.insert(pl.root as usize);
        if is_whole {
            homes.moved.insert(e.0 as usize);
        } else if homes.parted.insert(e.0 as usize) {
            homes.parts.push((LocalId(pl.root), path, fields_in(path)));
        }
    }
    pub fn note_part_moving(&mut self, part: &Place) {
        if !self.is_body_local(part.root) || part.path.is_root() || !part.path.is_exact() {
            return;
        }
        let Some(homes) = self.homes.as_mut() else { return };
        let (root, way) = (LocalId(part.root), fields_in(part.path));
        homes.moving = true;
        homes.left.insert(part.root as usize);
        if !homes.parts.iter().any(|p| p.0 == root && p.2 == way) {
            homes.parts.push((root, part.path, way));
        }
    }
    pub fn note_emptying(&mut self, pl: &Place) {
        let is_ours = self.is_body_local(pl.root) && (pl.path.is_root() || pl.path.is_exact());
        let Some(homes) = self.homes.as_mut().filter(|_| is_ours) else { return };
        let Some(pat) = homes.opened else { return };
        if !fields_in(pl.path).iter().eq(homes.way.iter().filter(|s| **s & VARIANT == 0)) {
            return;
        }
        let (root, part) = (LocalId(pl.root), (pat, LocalId(pl.root), homes.way.clone()));
        homes.moving = true;
        homes.left.insert(pl.root as usize);
        if !homes.emptied.contains(&part) {
            if !pl.path.is_root() && !homes.parts.iter().any(|p| p.0 == root && p.2 == part.2) {
                homes.parts.push((root, pl.path, part.2.clone()));
            }
            homes.emptied.push(part);
        }
    }
    pub fn bind_opened(&mut self, pat: PatId, pl: Place, owned: bool) {
        let is_followed = !owned && self.homes.is_some() && self.is_opened_by_fields(pat);
        if let Some(homes) = self.homes.as_mut().filter(|_| is_followed) {
            homes.opened = Some(pat);
            homes.way = fields_in(pl.path);
        }
        self.bind(pat, pl, owned);
        if let Some(homes) = self.homes.as_mut() {
            homes.opened = None;
        }
    }
    pub fn a_step_in<R>(&mut self, step: u32, run: impl FnOnce(&mut Self) -> R) -> R {
        if let Some(homes) = self.homes.as_mut() {
            homes.way.push(step);
        }
        let r = run(self);
        if let Some(homes) = self.homes.as_mut() {
            homes.way.pop();
        }
        r
    }
    fn is_opened_by_fields(&self, pat: PatId) -> bool {
        let b = self.b;
        match b.pats[pat].kind {
            PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } => true,
            PatKind::Bind { sub, .. } => sub.is_none(),
            PatKind::Variant { fields, .. } | PatKind::Struct { fields } => b.field_pats[fields].iter().all(|f| self.is_opened_by_fields(f.1)),
            PatKind::Tuple(l) | PatKind::Or(l) => b.pat_lists[l].iter().all(|p| self.is_opened_by_fields(*p)),
            _ => false,
        }
    }
    fn is_field_of(&self, mut e: ExprId, root: u32) -> bool {
        while let ExprKind::Field(x, _) = self.b.exprs[e].kind {
            e = x;
        }
        matches!(self.b.exprs[e].kind, ExprKind::Local(l) if l.0 == root)
    }
    pub fn is_assigned(&self, l: LocalId) -> bool {
        self.b.exprs.iter().any(|x| matches!(x.kind, ExprKind::Assign { place, .. } if self.is_field_of(place, l.0)))
    }
    fn is_followed(&self, l: usize, path: Path) -> bool {
        path.is_root() || path.is_exact() && self.homes.as_ref().is_some_and(|h| h.parts.iter().any(|p| p.0.0 as usize == l && p.1 == path))
    }
    fn path_of(&self, e: ExprId) -> Path {
        match self.b.exprs[e].kind {
            ExprKind::Field(x, i) => self.path_of(x).push(Step::Field(i)),
            _ => Path::ROOT,
        }
    }
    fn note_end(&mut self, l: usize) {
        let c = self.s.state.cells[l];
        let gone: Vec<Path> = self.s.sets.get(c.gone).iter().map(|g| self.s.tokens.gone[*g as usize].path).collect();
        let is_over = self.s.sets.get(c.done).iter().any(|d| self.s.tokens.paths[*d as usize].is_root());
        let is_followed = gone.iter().all(|p| self.is_followed(l, *p));
        let homes = self.homes.as_mut().unwrap();
        if !is_followed {
            homes.lasting.insert(l);
        }
        if !is_over || homes.looked_at.contains(l) {
            homes.alive.insert(l);
        }
        if gone.iter().any(|p| p.is_root()) {
            homes.away.insert(l);
        }
    }
    pub fn note_declared(&mut self, l: usize) {
        let under = (self.alloc_region(), self.provides.len() as u32);
        self.homes.as_mut().unwrap().under.insert(l, under);
    }
    fn whose_memory(&mut self, l: usize, home: Set) -> Option<Option<Whose>> {
        let (region, provided) = *self.homes.as_ref().unwrap().under.get(&l)?;
        let home = self.with_what_closures_brought(home, self.b.locals[LocalId(l as u32)].ty);
        if self.union(home, region) == region {
            return Some(None);
        }
        let is_closure = matches!(self.b.locals[LocalId(l as u32)].ty.kind(), TyKind::Closure(d, ..) if d.is_some());
        let found: Vec<Option<Whose>> = self.s.sets.get(home).iter().map(|t| self.whose_region(*t, provided as usize)).collect();
        match found[..] {
            [of] => of.map(Some),
            _ if is_closure && found.iter().all(Option::is_some) => Some(Some(Whose::Each)),
            _ => None,
        }
    }
    fn whose_region(&self, token: u32, provided: usize) -> Option<Whose> {
        match self.s.tokens.all[token as usize] {
            Token::Caller { alloc: true } => Some(Whose::Caller),
            Token::Region { handler } if self.provides[..provided].iter().any(|p| p.1 == handler) => Some(Whose::Handler(handler)),
            _ => None,
        }
    }
    fn given_back_to(&mut self, home: Set) -> Option<GivenBack> {
        if self.is_home(home) {
            return Some(GivenBack::ToOurs);
        }
        let &[of] = self.s.sets.get(home) else { return None };
        self.whose_region(of, self.provides.len()).map(GivenBack::To)
    }
    pub fn note_handed_from(&mut self, e: ExprId, home: Set) {
        let of = if home.is_empty() { None } else { self.given_back_to(home) };
        let known = &mut self.homes.as_mut().unwrap().to_tasks.get_or_insert_default().from;
        if *known.entry(e.0).or_insert(of) != of {
            known.insert(e.0, None);
        }
        let Some(root) = root_of(self.b, e) else { return };
        let born = self.s.state.born[root.0 as usize];
        for r in self.runs.iter().filter(|r| born <= r.born) {
            self.homes.as_mut().unwrap().to_tasks.get_or_insert_default().within.entry((e.0, r.closure.0)).or_insert(None);
        }
    }
    pub fn note_surely_handed(&mut self, c: ClosureId, returns: Option<&Delta>) {
        let Some(to_tasks) = &self.homes.as_ref().unwrap().to_tasks else { return };
        let within: Vec<u32> = to_tasks.within.keys().filter(|k| k.1 == c.0).map(|k| k.0).collect();
        for e in within {
            let (way, root) = (fields_in(self.path_of(ExprId(e))), root_of(self.b, ExprId(e)));
            let is_gone = |p: u32| {
                let p = self.s.tokens.paths[p as usize];
                p.is_exact() && way.starts_with(&fields_in(p))
            };
            let surely = returns.is_none_or(|d| root.is_some_and(|l| self.s.state.done_in(d, l.0, &self.s.sets).any(is_gone)));
            let known = self.homes.as_mut().unwrap().to_tasks.as_mut().unwrap().within.get_mut(&(e, c.0)).unwrap();
            *known = Some(known.unwrap_or(true) && surely);
        }
    }
    pub fn note_lent_from(&mut self, call: ExprId, homes: Option<Set>) {
        let of = if let Some(&[of]) = homes.map(|h| self.s.sets.get(h)) { self.whose_region(of, self.provides.len()) } else { None };
        let known = &mut self.homes.as_mut().unwrap().lent_from;
        if *known.entry(call.0).or_insert(of) != of {
            known.insert(call.0, None);
        }
    }
    fn kept_with(&self, l: LocalId) -> Vec<LocalId> {
        let mut within = vec![l];
        let mut next = 0;
        while let Some(l) = within.get(next).copied() {
            next += 1;
            self.b.locals[l].ty.any(&mut |t| {
                if let TyKind::Closure(d, id, _) = t.kind()
                    && d == self.def
                {
                    let more: Vec<LocalId> = self.b.closures[ClosureId(id)].captures.iter().map(|q| q.local).filter(|l| !within.contains(l)).collect();
                    within.extend(more);
                }
                false
            });
        }
        within
    }
    pub fn place_it_shows(&mut self, c: ClosureId, given: [(Val, Ty); 2]) -> Option<(LocalId, Path, Span, bool)> {
        let b = self.b;
        let closure = &b.closures[c];
        let kept: Vec<LocalId> = closure.captures.iter().filter(|q| !q.ghost && (closure.moves || q.mode == Mode::Move)).flat_map(|q| self.kept_with(q.local)).collect();
        for (k, (v, t)) in given.into_iter().enumerate() {
            let views = v.views(&mut self.s.sets);
            for i in 0..self.s.sets.get(views).len() {
                let Token::Loan { root, path, site, .. } = self.s.tokens.all[self.s.sets.get(views)[i] as usize] else { continue };
                if kept.iter().any(|l| l.0 == root) && self.may_hand_out_the_place(t, LocalId(root), path) {
                    return Some((LocalId(root), path, site, k == 1));
                }
            }
        }
        None
    }
    pub fn note_what_it_shows(&mut self, c: ClosureId, given: [(Val, Ty); 2]) {
        let b = self.b;
        let closure = &b.closures[c];
        for q in closure.captures.iter().filter(|q| !q.ghost && (closure.moves || q.mode == Mode::Move)) {
            let kept = self.kept_with(q.local);
            for (v, t) in given {
                let views = v.views(&mut self.s.sets);
                for i in 0..self.s.sets.get(views).len() {
                    let Token::Loan { root, path, .. } = self.s.tokens.all[self.s.sets.get(views)[i] as usize] else { continue };
                    let l = LocalId(root);
                    if kept.contains(&l) && !self.shows_what_it_took[c.0 as usize].contains(&q.local) && if self.is_copy(b.locals[l].ty) { self.may_hand_out_the_place(t, l, path) } else { !self.gives_away(t, l) } {
                        self.shows_what_it_took[c.0 as usize].push(q.local);
                    }
                }
            }
        }
    }
    fn gives_away(&mut self, handed_out: Ty, l: LocalId) -> bool {
        let views = self.viewed(handed_out);
        let mut open = views.open.iter().flatten().peekable();
        let takes = |c: &Closure| c.captures.iter().any(|q| !q.ghost && q.local == l && (c.moves || q.mode == Mode::Move));
        let is_taken = |t: &Ty| matches!(t.kind(), TyKind::Closure(d, c, _) if d == self.def && takes(&self.b.closures[ClosureId(c)]));
        open.peek().is_some() && open.all(is_taken) && views.top.iter().chain(&views.deep).all(|t| *t == Ty::ERROR)
    }
    fn may_hand_out_the_place(&mut self, handed_out: Ty, l: LocalId, path: Path) -> bool {
        let b = self.b;
        let owner = self.type_at(b.locals[l].ty, path);
        let mut work = vec![handed_out];
        let mut next = 0;
        while let Some(t) = work.get(next).copied() {
            next += 1;
            let views = self.viewed(t);
            if views.may_look_at_the_place_of(self.p, owner) {
                return true;
            }
            for t in views.open.iter().flatten() {
                let TyKind::Closure(d, c, _) = t.kind() else { return true };
                if d != self.def {
                    return true;
                }
                let inner = &b.closures[ClosureId(c)];
                let taken = |q: &Capture| inner.moves || q.mode == Mode::Move || q.mode == Mode::Read && is_kept_as_it_is(b.locals[q.local].ty);
                let changes = inner.captures.iter().any(|q| !q.ghost && crate::may_change_what_others_name(self.p, b.locals[q.local].ty));
                if inner.captures.iter().any(|q| !q.ghost && q.local == l && (changes || !taken(q))) {
                    return true;
                }
                for q in inner.captures.iter().filter(|q| !q.ghost) {
                    let t = b.locals[q.local].ty;
                    if !work.contains(&t) {
                        work.push(t);
                    }
                }
            }
        }
        false
    }
    pub fn note_shown_captures(&mut self, c: ClosureId, given: [Val; 2]) {
        let b = self.b;
        let shown: Vec<u32> = given.iter().flat_map(|v| [v.owned, v.top, v.deep]).flat_map(|s| self.s.sets.get(s)).filter_map(|t| if let Token::Loan { root, .. } = self.s.tokens.all[*t as usize] { Some(root) } else { None }).collect();
        for q in b.closures[c].captures.iter().filter(|q| q.mode == Mode::Move && !q.ghost && !shown.is_empty()) {
            let within = self.kept_with(q.local);
            if within.iter().any(|l| shown.contains(&l.0)) {
                self.homes.as_mut().unwrap().show(c, q.local);
            }
        }
    }
    fn may_write(&self, c: ClosureId, l: LocalId) -> bool {
        self.b.locals[l].mutable && !only_reads(self.b, self.b.closures[c].body, l, false)
    }
    fn shows_nobody(&mut self, c: ClosureId, if_plain: bool) -> bool {
        self.shows_nobody_beside(c, None, if_plain)
    }
    fn shows_nobody_its_job(&mut self, c: ClosureId, l: LocalId) -> bool {
        matches!(self.b.locals[l].ty.kind(), TyKind::Fn(f) if f.kind.is_owned()) && self.shows_nobody_beside(c, Some(l), false)
    }
    fn shows_nobody_beside(&mut self, c: ClosureId, job: Option<LocalId>, if_plain: bool) -> bool {
        let closure = &self.b.closures[c];
        let may_not = |s: &mut Self, t: Ty| if_plain && t.has(flags::PARAM) || !s.may_show(t, 0);
        may_not(self, closure.ret) && closure.fails.iter().all(|t| may_not(self, *t)) && self.captures_keep_nothing(c, job, if_plain, &mut vec![])
    }
    pub fn may_show_what_it_took(&mut self, f: &FnTy) -> bool {
        self.may_show(f.ret, 0) || f.fails.iter().any(|t| self.may_show(*t, 0))
    }
    fn may_show(&mut self, t: Ty, more: u32) -> bool {
        self.props(t) & (SHOWS | more) != 0 || t.has(HIDES)
    }
    fn captures_keep_nothing(&mut self, c: ClosureId, job: Option<LocalId>, if_plain: bool, open: &mut Vec<ClosureId>) -> bool {
        if open.contains(&c) {
            return false;
        }
        open.push(c);
        let b = self.b;
        b.closures[c].captures.iter().filter(|q| !q.ghost && Some(q.local) != job).all(|q| {
            let t = b.locals[q.local].ty;
            match t.erase_views().kind() {
                TyKind::Closure(d, id, _) if d == self.def => self.captures_keep_nothing(ClosureId(id), None, if_plain, open),
                _ if if_plain && t.has(flags::PARAM) => true,
                TyKind::Fn(f) if f.kind.is_owned() && q.mode == Mode::Move && !b.locals[q.local].mutable => f.params.iter().all(|x| x.0 != Mode::Mut && !self.may_show(x.1, CELLS)),
                TyKind::Fn(_) | TyKind::Any(_) | TyKind::Closure(..) => false,
                _ if q.mode == Mode::Mut => !self.may_show(t, CELLS),
                _ => self.props(t) & CELLS == 0,
            }
        })
    }
    pub fn note_used_up(&mut self, c: ClosureId, missing: &[(u32, u32)], over: &[u32], written: &[u32]) {
        let shows_nobody = !missing.is_empty() && self.shows_nobody(c, false);
        let if_plain = !missing.is_empty() && !shows_nobody && self.shows_nobody(c, true);
        for (cell, gone) in missing {
            let path = self.s.tokens.gone[*gone as usize].path;
            let is_over = path.is_root() && over.contains(cell) && !self.homes.as_ref().unwrap().looked_at.contains(*cell as usize);
            if *cell < self.b.locals.raw.len() as u32 && is_over {
                let homes = self.homes.as_mut().unwrap();
                if !homes.over_inside.contains(&(c, LocalId(*cell))) {
                    homes.over_inside.push((c, LocalId(*cell)));
                }
            }
            if *cell < self.b.locals.raw.len() as u32 && !is_over {
                let (l, way) = (LocalId(*cell), fields_in(path));
                let home = self.s.state.cells[*cell as usize].val.home;
                let home = self.with_what_closures_brought(home, self.b.locals[l].ty);
                let is_known = (path.is_root() || path.is_exact() && way.len() == path.steps().count()) && !written.contains(cell);
                let is_over = shows_nobody || !if_plain && is_known && self.shows_nobody_its_job(c, l);
                let to = if is_known && (is_over || if_plain) { self.given_back_to(home) } else { None };
                let given = to.filter(|_| is_over);
                let homes = self.homes.as_mut().unwrap();
                if if_plain {
                    note_given(&mut homes.if_plain, (c, l), &way, to);
                }
                match homes.over_with.iter_mut().find(|x| (x.0, x.1, &x.2) == (c, l, &way)) {
                    Some(x) if x.3 != given => x.3 = None,
                    Some(_) => {}
                    None => homes.over_with.push((c, l, way, given)),
                }
                if to.is_some() && !self.b.closures[c].moves {
                    homes.left.insert(*cell as usize);
                    if path.is_root() {
                        homes.looked_at.remove(*cell as usize);
                    }
                }
            }
            if self.b.closures[c].moves {
                continue;
            }
            let used = (c, LocalId(*cell), fields_in(self.s.tokens.gone[*gone as usize].path));
            let homes = self.homes.as_mut().unwrap();
            if self.b.locals.raw.len() > *cell as usize && !homes.used_up.contains(&used) {
                homes.used_up.push(used);
            }
        }
    }
    pub fn note_what_it_changes(&mut self, c: ClosureId, written: &[u32]) {
        let b = self.b;
        let homes = self.homes.as_mut().unwrap();
        for q in b.closures[c].captures.iter().filter(|q| q.mode == Mode::Move && !q.ghost && b.locals[q.local].mutable) {
            *homes.as_it_came.entry((c.0, q.local.0)).or_insert(true) &= !written.contains(&q.local.0);
        }
    }
    pub fn note_never_taken(&mut self, c: ClosureId, missing: &[(u32, u32)], written: &[u32]) {
        let b = self.b;
        let shows_nobody = self.shows_nobody(c, false);
        let if_plain = !shows_nobody && self.shows_nobody(c, true);
        for q in b.closures[c].captures.iter().filter(|q| q.mode == Mode::Move && !q.ghost) {
            let mut taken = missing.iter().filter(|m| m.0 == q.local.0).peekable();
            let is_taken = taken.peek().is_some();
            if self.is_copy(b.locals[q.local].ty) || taken.any(|m| self.s.tokens.gone[m.1 as usize].path.is_root()) {
                continue;
            }
            if is_taken && b.closures[c].moves && self.homes.as_ref().unwrap().over_with.iter().filter(|x| (x.0, x.1) == (c, q.local)).all(|x| x.3.or(self.homes.as_ref().unwrap().over_if_plain(c, x.1, &x.2)).is_some()) {
                continue;
            }
            let home = self.s.state.cells[q.local.0 as usize].val.home;
            let is_over = shows_nobody || !if_plain && self.shows_nobody_its_job(c, q.local);
            let to = if (is_over || if_plain) && !is_taken && !written.contains(&q.local.0) { self.given_back_to(home) } else { None };
            let given = to.filter(|_| is_over);
            let homes = self.homes.as_mut().unwrap();
            if if_plain {
                note_given(&mut homes.if_plain, (c, q.local), &[], to);
            }
            match homes.over_with.iter_mut().find(|x| (x.0, x.1, &x.2[..]) == (c, q.local, &[])) {
                Some(x) if x.3 != given => x.3 = None,
                Some(_) => {}
                None => homes.over_with.push((c, q.local, vec![], given)),
            }
        }
    }
    pub fn note_what_it_may_take(&mut self, c: ClosureId, owned: bool) {
        let b = self.b;
        for q in b.closures[c].captures.iter().filter(|q| q.mode == Mode::Move && !q.ghost) {
            if self.is_copy(b.locals[q.local].ty) {
                continue;
            }
            let home = self.s.state.cells[q.local.0 as usize].val.home;
            let home = self.with_what_closures_brought(home, b.locals[q.local].ty);
            self.note_brought(c, home);
            let is_from_here = self.is_home(home);
            if !owned || !is_from_here {
                *self.homes.as_mut().unwrap().from_here.entry((c.0, q.local.0)).or_insert(true) &= is_from_here;
            }
            if !owned {
                self.note_captured(c, q.local, home);
            }
        }
    }
    fn note_brought(&mut self, c: ClosureId, home: Set) {
        let known = self.homes.as_ref().unwrap().brought.get(&c.0).copied().unwrap_or(Set::EMPTY);
        let all = self.union(known, home);
        self.homes.as_mut().unwrap().brought.insert(c.0, all);
    }
    pub fn with_what_closures_hold(&mut self, home: Set, t: Ty) -> Set {
        if self.homes.is_some() || !t.has(flags::CLOSURE) {
            return home;
        }
        let mut held = vec![];
        t.any(&mut |x| {
            if let TyKind::Closure(d, c, _) = x.kind()
                && d == self.def
            {
                held.extend(self.held_by.get(c as usize));
            }
            false
        });
        held.into_iter().fold(home, |all, more| self.union(all, more))
    }
    pub fn with_what_closures_brought(&mut self, home: Set, t: Ty) -> Set {
        let Some(homes) = self.homes.as_ref().filter(|h| t.has(flags::CLOSURE) && !h.brought.is_empty()) else { return home };
        let mut brought = vec![];
        t.any(&mut |x| {
            if let TyKind::Closure(d, c, _) = x.kind()
                && d == self.def
            {
                brought.extend(homes.brought.get(&c));
            }
            false
        });
        brought.into_iter().fold(home, |all, more| self.union(all, more))
    }
    pub fn note_captured(&mut self, c: ClosureId, l: LocalId, home: Set) {
        let home = self.with_what_closures_brought(home, self.b.locals[l].ty);
        let home = if home.is_empty() { self.alloc_region() } else { home };
        let of = if let (&[of], false) = (self.s.sets.get(home), self.may_write(c, l)) { self.whose_region(of, self.provides.len()) } else { None };
        let homes = self.homes.as_mut().unwrap();
        if *homes.captured.entry((c.0, l.0)).or_insert(of) != of {
            homes.captured.insert((c.0, l.0), None);
        }
    }
    pub fn note_ending(&mut self, ending: std::ops::Range<usize>) -> Vec<Set> {
        for k in ending.clone() {
            let l = self.locals[k] as usize;
            if l >= self.b.locals.len() {
                continue;
            }
            let c = self.s.state.cells[l];
            if !c.val.home.is_empty() {
                let whose = self.whose_memory(l, c.val.home);
                let homes = self.homes.as_mut().unwrap();
                if whose.is_none_or(|w| *homes.ends.entry(l).or_insert(w) != w) {
                    homes.lasting.insert(l);
                    homes.elsewhere.insert(l);
                }
            }
            self.note_end(l);
        }
        ending.map(|k| if self.is_body_local(self.locals[k]) { self.s.state.cells[self.locals[k] as usize].val.home } else { Set::EMPTY }).collect()
    }
    pub fn note_deferred(&mut self, ending: std::ops::Range<usize>, homes_before: &[Set]) {
        for (k, before) in ending.zip(homes_before) {
            let l = self.locals[k] as usize;
            if l >= self.b.locals.len() {
                continue;
            }
            let c = self.s.state.cells[l];
            if c.val.home != *before {
                self.homes.as_mut().unwrap().lasting.insert(l);
            }
            self.note_end(l);
        }
    }
}

fn root_of(b: &Body, mut e: ExprId) -> Option<LocalId> {
    while let ExprKind::Field(x, _) = b.exprs[e].kind {
        e = x;
    }
    if let ExprKind::Local(l) = b.exprs[e].kind { Some(l) } else { None }
}

fn is_field_or_all_of(b: &Body, mut e: ExprId, l: LocalId) -> bool {
    while let ExprKind::Field(x, _) = b.exprs[e].kind {
        e = x;
    }
    matches!(b.exprs[e].kind, ExprKind::Local(m) if m == l)
}

fn only_reads(b: &Body, e: ExprId, l: LocalId, looks: bool) -> bool {
    let (mut root, mut inside) = (e, vec![]);
    loop {
        match b.exprs[root].kind {
            ExprKind::Index(x, i) => {
                inside.push(i);
                root = x;
            }
            ExprKind::Field(x, _) | ExprKind::Coerce(Coercion::ArrayToSlice | Coercion::VecToSlice | Coercion::StringToStr, x) => root = x,
            _ => break,
        }
    }
    if matches!(b.exprs[root].kind, ExprKind::Local(m) if m == l) {
        return (looks || crate::props::is_scalar(b.exprs[e].ty)) && inside.into_iter().all(|x| only_reads(b, x, l, false));
    }
    match b.exprs[e].kind {
        ExprKind::Assign { place, .. } | ExprKind::AssignOp { place, .. } if !only_reads(b, place, l, false) => false,
        ExprKind::Is(x, Mode::Read, pat) if !b.lends(pat) => only_reads(b, x, l, true),
        ExprKind::Match { scrut, mode: Mode::Read, arms } if !b.arms[arms].iter().any(|a| b.lends(a.pat)) => only_reads(b, scrut, l, true) && b.arms[arms].iter().all(|a| (a.guard.is_none() || only_reads(b, a.guard, l, false)) && only_reads(b, a.body, l, false)),
        ExprKind::For { pat, iter, mode: Mode::Read, ref invariants, body, .. } if !b.lends(pat) => only_reads(b, iter, l, true) && b.expr_lists[*invariants].iter().all(|x| only_reads(b, *x, l, false)) && only_reads(b, body, l, false),
        ExprKind::Closure(c) => {
            let c = &b.closures[c];
            let mut of = c.captures.iter().filter(|q| q.local == l).peekable();
            c.copies.iter().all(|x| only_reads(b, x.1, l, false)) && (of.peek().is_none() || of.all(|q| q.mode != Mode::Mut) && only_reads(b, c.body, l, false))
        }
        ExprKind::Block { stmts, tail } => {
            let goes = |s: &Stmt| matches!(s.kind, StmtKind::Let { init, mode: Mode::Move, .. } if init.is_some() && is_field_or_all_of(b, init, l));
            let mut only = true;
            for s in &b.stmts[stmts] {
                order::stmt_children(s, &mut |x| only = only && (goes(s) && is_field_or_all_of(b, x, l) || only_reads(b, x, l, false)));
            }
            only && (tail.is_none() || only_reads(b, tail, l, false))
        }
        ExprKind::Call { callee, args, .. } => {
            let of_callee = if let Callee::Value(f) = callee { only_reads(b, f, l, false) } else { true };
            of_callee && b.args[args].iter().all(|a| a.mode == Mode::Move && is_field_or_all_of(b, a.value, l) || only_reads(b, a.value, l, a.mode == Mode::Read))
        }
        _ => {
            let mut only = true;
            order::children(b, e, &mut |x| only = only && only_reads(b, x, l, matches!(b.exprs[e].kind, ExprKind::Len(_))));
            only
        }
    }
}

fn within_an_arena(body: &Body, block: ExprId, alloc: DefId, arena: DefId) -> (Body, LocalId) {
    let mut b = body.clone();
    let whole = b.exprs[block];
    let of = Ty::adt(arena, &[]);
    let handler = b.locals.push(Local { name: Symbol::intern("arena"), ty: of, mutable: false, kind: LocalKind::Var, span: whole.span });
    let tail = b.exprs.push(whole);
    let value = b.exprs.push(Expr { kind: ExprKind::Adt { variant: 0, fields: List::EMPTY, base: ExprId::NONE }, ty: of, span: whole.span });
    let provide = Stmt { kind: StmtKind::Provide { service: Ty::new(TyKind::Service(alloc, &[])), handler, value }, span: whole.span };
    let stmts = b.stmts.extend([provide]);
    b.exprs[block] = Expr { kind: ExprKind::Block { stmts, tail }, ..whole };
    (b, handler)
}
fn is_kept_as_it_is(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char | TyKind::View(_) | TyKind::Slice(_) | TyKind::Str)
}
