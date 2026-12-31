mod acts;
#[cfg(test)]
mod agree;
mod apart;
mod beside;
mod call;
mod calm;
mod check;
mod copied;
mod expr;
mod flow;
mod folded;
mod given;
mod goes_on;
mod handlers;
mod handed;
mod hides;
mod homes;
mod in_cells;
mod inner;
mod jump;
mod keeps;
mod kept;
mod later;
mod linear;
mod lost;
mod made;
mod mixed;
mod moved;
mod outlive;
mod parts;
mod path;
mod pattern;
mod pin;
mod place;
mod props;
mod puts;
mod raw_views;
mod reach;
mod refs;
mod regions;
mod report;
mod runs;
mod sealed;
mod sets;
mod shared;
mod shown;
pub use flow::holds_callback;
pub use outlive::runs_in_a_box;
pub use shown::shown_by_std;
pub use turns_alike::{TurnsAlike, turns_alike};
mod silent;
mod slices;
mod starts;
mod state;
mod through;
mod token;
mod turns_alike;
mod unseen;

use check::{Checker, Shared};
use dream_base::{BitSet, Diag, Span, Symbol};
use dream_base::par::par_map_heavy_first;
use dream_base::progress::{Work, counted};
use dream_thir::reads::{Read, Reads, separately};
use dream_sema::only_through_mut;
use dream_thir::*;
use flow::Flows;
use in_cells::InCells;
use state::Cell;
use std::cell::RefCell;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

pub use apart::Undisturbed;
pub use beside::RunsBeside;
pub use regions::{EndsWith, GivenBack, Homes, Leaving, Noticed, Outlives, VARIANT, Whose};

pub fn is_linear(p: &Program, t: Ty) -> bool {
    props::Props::for_a_few().of(p, t) & (props::LINEAR | props::STORES_LINEAR) != 0
}

pub fn may_change_what_others_name(p: &Program, t: Ty) -> bool {
    const HOLDS: u32 = props::EXCLUSIVE | props::ITERATOR | props::CONFINED | props::HOLDS_RUNS;
    !t.always_copy() && props::Props::for_a_few().of(p, t) & HOLDS != 0
}

pub struct Borrow<'p> {
    id: u64,
    program: &'p Program,
    flows: Flows<'p>,
}
static NEXT: AtomicU64 = AtomicU64::new(1);

#[derive(Default)]
pub struct Checked {
    pub diags: Vec<Diag>,
    pub moves: Vec<Span>,
    noticed: Noticed,
}

fn exclusive_changed(p: &Program, by: DefId, d: DefId, at: Span) -> Diag {
    let (by, name) = (p.defs[by].name, p.defs[d].name);
    Diag::warning("W0530", at, format!("`{by}` changes what the `ptr` of `{name}` leads to without `mut`, and `@exclusive` says that nobody does"))
        .note(format!("whoever calls `{by}` takes the `{name}` for unchanged, so memory that goes into it here may end before it, and nothing says so: write `mut` at the parameter, or leave `@exclusive` out"))
}

thread_local! {
    static SHARED: RefCell<(u64, Shared)> = RefCell::default();
}

impl<'p> Borrow<'p> {
    pub fn new(program: &'p Program) -> Self {
        Borrow::with(program, program)
    }
    pub fn with(program: &'p Program, bodies: &'p dyn Bodies) -> Self {
        Borrow { id: NEXT.fetch_add(1, Ordering::Relaxed), program, flows: Flows::new(program, bodies) }
    }
    pub fn check(&self, def: DefId) -> Checked {
        let Some(body) = self.flows.bodies.body(def) else { return Checked::default() };
        self.with_shared(|shared| {
            let mut out = self.flows.kept_look(def).unwrap_or_else(|| check_body(self.program, &self.flows, shared, def, body));
            let noticed = Noticed::of(&mut out);
            let Outcome { mut diags, moves, .. } = out;
            if !diags.iter().any(Diag::is_error) {
                diags.extend(raw_views::used_too_late(self.program, self.flows.bodies, def, body));
                if self.program.trusts() {
                    diags.extend(only_through_mut::changed_by_a_reader(self.program, def, body).into_iter().map(|(d, at)| exclusive_changed(self.program, def, d, at)));
                }
            }
            if !body.copies.is_empty() && !diags.iter().any(Diag::is_error) {
                copied::warn_of_copies(self.program, &self.flows, &mut shared.props, def, body, &mut diags);
            }
            if !body.asks.is_empty() && !diags.iter().any(Diag::is_error) {
                self.warn_unneeded(shared, def, body, &mut diags);
            }
            if diags.iter().any(kept::is_about_a_view) {
                self.advise_owned(shared, def, body, &mut diags);
            }
            Checked { diags, moves, noticed }
        })
    }
    fn with_shared<R>(&self, f: impl FnOnce(&mut Shared) -> R) -> R {
        SHARED.with_borrow_mut(|(owner, shared)| {
            if *owner != self.id {
                *owner = self.id;
                *shared = Shared::default();
            }
            shared.callbacks.clear();
            shared.tells_nobody = false;
            f(shared)
        })
    }
    fn asked<R>(&self, f: impl FnOnce(&mut Shared) -> R) -> R {
        self.with_shared(|shared| {
            shared.tells_nobody = true;
            f(shared)
        })
    }
    pub fn runs_beside(&self, def: DefId) -> Vec<(Symbol, Callbacks)> {
        let found = self.flows.found_beside(self.program, def);
        let named = |(k, how): (usize, &Callbacks)| Some((self.program.sig(def).generics.params.get(k)?.name, *how));
        found.iter().flat_map(|f| f.iter().enumerate()).filter(|x| *x.1 != Callbacks::IN_TURN).filter_map(named).collect()
    }
    pub fn closures_that_run_beside(&self, def: DefId) -> Vec<RunsBeside> {
        beside::closures_that_run_beside(self.program, &self.flows, def)
    }
    pub fn shown_in(&self, def: DefId, into: u32) -> Vec<Symbol> {
        shown::names_shown(self.program, &self.flows, &mut props::Props::default(), def, into)
    }
    pub fn check_all(&self) -> Vec<Diag> {
        self.check_from(0)
    }
    pub fn check_from(&self, first: usize) -> Vec<Diag> {
        self.check_each(&(first..self.program.bodies.len()).map(|i| DefId(i as u32)).collect::<Vec<_>>())
    }
    fn size(&self, d: DefId) -> usize {
        self.program.bodies[d].as_ref().map_or(0, |b| b.exprs.len())
    }
    pub fn check_each(&self, defs: &[DefId]) -> Vec<Diag> {
        let mut out: Vec<Vec<Diag>> = par_map_heavy_first(defs.len(), 16, |i| self.size(defs[i]), |i| self.check(defs[i]).diags);
        SHARED.with_borrow_mut(|s| s.0 = 0);
        out.iter_mut().flat_map(std::mem::take).collect()
    }
}

#[derive(Default)]
pub struct Kept {
    reads: Vec<(DefId, Arc<Reads>)>,
    dependents: Vec<(Read, DefId)>,
}
impl Kept {
    pub fn settle(&mut self) {
        SHARED.take();
        self.dependents = std::mem::take(&mut self.reads).iter().flat_map(|(d, reads)| reads.iter().map(|r| (*r, *d))).collect();
        self.dependents.sort_unstable();
    }
    pub fn redo(&self, program: &Program, changed: &[DefId], around: &[DefId]) -> (Vec<DefId>, Tracked) {
        let mut again = changed.to_vec();
        for r in changed.iter().map(|d| Read::body(*d)).chain(around.iter().map(|d| Read::around(*d))) {
            let first = self.dependents.partition_point(|x| x.0 < r);
            again.extend(self.dependents[first..].iter().take_while(|x| x.0 == r).map(|x| x.1));
        }
        again.sort_unstable();
        again.dedup();
        let found = check_tracked(program, &again);
        (again, found)
    }
}

#[derive(Default)]
pub struct Tracked {
    pub diags: Vec<(DefId, Diag)>,
    pub moves: Vec<(DefId, Span)>,
    pub noticed: Answers,
    pub kept: Kept,
}

#[derive(Clone, Default)]
pub struct Answers(Vec<(DefId, Arc<Noticed>, Arc<Reads>)>);
impl Answers {
    pub fn of(&self, d: DefId) -> Option<(&Arc<Noticed>, &Reads)> {
        let at = self.0.binary_search_by_key(&d, |x| x.0).ok()?;
        Some((&self.0[at].1, &self.0[at].2))
    }
}

pub fn check_tracked(program: &Program, defs: &[DefId]) -> Tracked {
    let mut borrow = Borrow::new(program);
    borrow.flows.keep_looks_at(defs);
    let out = counted(Work::of(defs.len(), "functions"), &|d| program.path(DefId(d)), |count| {
        par_map_heavy_first(defs.len(), 16, |i| borrow.size(defs[i]), |i| {
            let _busy = count.at(defs[i].0);
            separately(|| borrow.check(defs[i]))
        })
    });
    SHARED.with_borrow_mut(|s| s.0 = 0);
    let mut found = Tracked::default();
    found.kept.reads.reserve(defs.len());
    found.noticed.0.reserve(defs.len());
    for (d, (Checked { diags, moves, noticed }, read)) in defs.iter().zip(out) {
        let read = Arc::new(read);
        if program.has_body(*d) {
            found.noticed.0.push((*d, Arc::new(noticed), read.clone()));
        }
        found.diags.extend(diags.into_iter().map(|x| (*d, x)));
        found.moves.extend(moves.into_iter().map(|m| (*d, m)));
        found.kept.reads.push((*d, read));
    }
    found.noticed.0.sort_unstable_by_key(|x| x.0);
    found
}

pub fn check_places(program: &Program, defs: &[DefId]) -> Checked {
    let borrow = Borrow::new(program);
    let found = par_map_heavy_first(defs.len(), 16, |i| borrow.size(defs[i]), |i| borrow.check(defs[i]));
    SHARED.with_borrow_mut(|s| s.0 = 0);
    let mut all = Checked::default();
    for c in found {
        all.diags.extend(c.diags);
        all.moves.extend(c.moves);
    }
    all
}

pub fn check(program: &Program) -> Vec<Diag> {
    check_from(program, 0)
}

pub fn check_from(program: &Program, first: usize) -> Vec<Diag> {
    Borrow::new(program).check_from(first)
}

#[derive(Default)]
struct Outcome {
    diags: Vec<Diag>,
    moves: Vec<Span>,
    generator: pin::Generator,
    skipped: u64,
    shown: shown::Shown,
    followed: Vec<ExprId>,
    knows_more: bool,
    outlived: Option<u32>,
    homes: Option<regions::Homes>,
    undisturbed: Undisturbed,
    copied_before: BitSet,
    closures_that_show: Vec<(ClosureId, LocalId)>,
    closures_that_stay: Vec<(ClosureId, LocalId)>,
    parts: BitSet,
    only_lent: BitSet,
    shown_by_closures: Vec<[flow::Sources; 2]>,
    not_assumed: Option<Vec<in_cells::Entered>>,
    boxes_that_end: Vec<ExprId>,
}
#[derive(Clone, Copy, Default)]
struct Asks<'a> {
    region: Option<(LocalId, Leaving)>,
    homes: bool,
    handed: Option<&'a BitSet>,
    over: Option<&'a BitSet>,
    lent_alloc: bool,
    cells: bool,
    tasks_run: bool,
    texts: &'a [(regions::EndsWith, Vec<ExprId>)],
}

fn check_body(p: &Program, flows: &Flows<'_>, s: &mut Shared, def: DefId, b: &Body) -> Outcome {
    check_with(p, flows, s, def, b, Asks::default())
}
fn check_with(p: &Program, flows: &Flows<'_>, s: &mut Shared, def: DefId, b: &Body, asks: Asks<'_>) -> Outcome {
    if p.fns.get(&def).is_some_and(|f| f.flavor == FnFlavor::Ghost) || p.defs[def].kind == DefKind::Law {
        return Outcome::default();
    }
    settled(|known| {
        let mut c = Checker::new(p, flows, s, def, b, None);
        c.in_cells = known;
        run(c, asks)
    })
}
fn check_instance(p: &Program, flows: &Flows<'_>, s: &mut Shared, def: DefId, b: &Body, instance: &starts::Instance) -> Vec<Diag> {
    settled(|known| {
        let mut c = Checker::new(p, flows, s, def, b, Some(instance));
        c.in_cells = known;
        run(c, Asks::default())
    })
    .diags
}
fn settled(mut check: impl FnMut(InCells) -> Outcome) -> Outcome {
    let mut assumed = vec![];
    loop {
        let found = check(InCells::assuming(assumed));
        match found.not_assumed {
            None => return found,
            Some(more) => assumed = more,
        }
    }
}
fn run(mut c: Checker<'_>, asks: Asks<'_>) -> Outcome {
    let b = c.b;
    if let Some((region, when)) = asks.region {
        (c.region, c.when) = (region, when);
    }
    c.homes = asks.homes.then(|| regions::Homes::where_goes(asks.handed.cloned().unwrap_or_default(), asks.over.cloned().unwrap_or_default()));
    c.lent_alloc = asks.lent_alloc;
    c.tells_cells = asks.cells;
    c.tasks_run = asks.tasks_run;
    c.ends_with = asks.texts.iter().flat_map(|(l, made)| made.iter().map(|e| (*e, *l))).collect();
    c.open();
    for (i, l) in b.params.iter().enumerate() {
        c.params[l.0 as usize] = i.min(254) as u8;
    }
    for (i, l) in b.params.iter().enumerate() {
        let mode = match b.locals[*l].kind {
            LocalKind::Param(m) => m,
            _ => Mode::Read,
        };
        if mode == Mode::Mut && c.lends_elements(i) {
            c.sliced.insert(l.0 as usize);
        }
        let cell: Cell = c.param_cell(*l, mode);
        let cell = c.param_state(i, cell);
        c.declare(*l, cell);
    }
    c.check_generator_params();
    c.check_shared_roots();
    c.check_handles();
    let value = b.value.0;
    b.requires.iter().for_each(|r| c.learn(*r, true));
    if value.is_some() {
        let v = c.expr(value);
        c.parts_end_with(0, value);
        c.leave_fn(v, value, false);
    }
    if !c.unsure.is_empty() {
        c.check_unsure();
    }
    if !c.told_late.is_empty() {
        c.tell_what_callbacks_put();
    }
    c.announce();
    c.check_clauses_that_nothing_keeps();
    c.warn_unused();
    c.tell_what_is_kept();
    let not_assumed = c.not_assumed();
    let took = std::mem::take(&mut c.shows_what_it_took);
    let closures_that_show = took.iter().enumerate().filter_map(|(c, shown)| Some((ClosureId(c as u32), *shown.first()?))).collect();
    let closures_that_stay = goes_on::closures_that_go_on(b, &took);
    Outcome { diags: std::mem::take(&mut c.diags), moves: std::mem::take(&mut c.moves), generator: pin::Generator { pinned: c.pinned, closes: c.closes, is_open: false, lent: c.generics_lent, asks: intern_tys(&c.asks) }, skipped: c.skipped, shown: c.shown, followed: std::mem::take(&mut c.followed), knows_more: c.knows_more_to_tell, outlived: c.outlived, homes: c.homes.take(), undisturbed: c.undisturbed(), copied_before: std::mem::take(&mut c.copied_before), closures_that_show, closures_that_stay, parts: c.parts.that_stay(), only_lent: c.lent.only_lent(), shown_by_closures: std::mem::take(&mut c.shown_by_closures), not_assumed, boxes_that_end: std::mem::take(&mut c.boxes_that_end) }
}
