mod any_order;
pub mod audit;
mod ctx;
mod discharge;
mod ends;
mod exec;
mod infer;
mod judge;
mod keys;
mod law;
mod memory;
pub mod ledger;
mod locate;
mod ops;
mod on_demand;
mod parts;
mod quick;
mod circles;
mod course;
mod recall;
pub mod rat;
mod report;
mod shared;
pub mod show;
pub mod smt;
mod spec;
mod tables;
pub mod trails;
pub mod term;
mod unseen;
#[cfg(test)]
mod testing;
mod valid;
pub mod visit;
mod words;
mod world;

use ctx::{Obligation, Why};
use discharge::{Engine, Ground};
pub use circles::doings_of_std;
pub use discharge::Stats;
pub use keys::{ProofCache, paths_of_std, rest_on};
use dream_base::{Diag, Span, FxHashMap, FxHashSet, Hash128, par::{par_map, par_map_large}, progress::{Counter, Work, counted}};
use dream_thir::reads::{Read, Reads, What, replay, separately};
use dream_sema::only_through_mut;
use dream_thir::*;
use exec::{Exec, model_of};
use infer::Guesses;
use std::collections::BTreeMap;
use shared::{Several, Summary};
use std::sync::{Arc, Mutex, OnceLock};
use memory::Asked;
use ops::{Frame, Ops};
pub use on_demand::OnDemand;
pub use shared::{FnInfo, Shared};
use recall::{Effort, Trail};
use trails::Trails;

#[derive(Clone, Copy, Debug, Default)]
pub struct Options {
    pub check_proofs: bool,
    pub optimize: bool,
    pub first: usize,
    pub asks: bool,
    pub std_when_asked: bool,
}

#[derive(Debug, Default)]
pub struct Proof {
    pub facts: Vec<u8>,
    pub diags: Vec<Diag>,
    pub assumptions: Vec<Assumption>,
    pub law: Option<Law>,
    pub stats: Stats,
    trail: Vec<u8>,
}

pub struct Prover<'p> {
    ops: Ops<'p>,
    engine: Engine,
    owes_values: bool,
}

fn bounds_of(p: &Program, def: DefId) -> Vec<Bound> {
    p.fns.get(&def).map_or(vec![], |s| s.generics.bounds.to_vec())
}
fn promising_params(p: &Program, bounds: &[Bound]) -> Vec<u32> {
    let mut open = vec![];
    for b in bounds.iter().filter(|b| p.promises_something(b.trait_.def)) {
        b.ty.any(&mut |t| {
            if let TyKind::Param(i, _) = t.kind()
                && !open.contains(&i)
            {
                open.push(i);
            }
            false
        });
    }
    open
}
fn uses_pointers(b: &Body) -> bool {
    b.exprs.iter().any(|e| matches!(e.ty.kind(), TyKind::Ptr(_)))
}

fn stated(sh: &Shared, def: DefId, b: &Body) -> Vec<ExprId> {
    let mut all = [&b.requires[..], &b.ensures[..]].concat();
    let ghost = sh.p.defs[def].kind == DefKind::Law || sh.p.fns.get(&def).is_some_and(|s| s.flavor == FnFlavor::Ghost);
    if ghost && b.value.0.is_some() {
        all.push(b.value.0);
    }
    for s in &b.stmts.raw {
        match s.kind {
            StmtKind::Assert { cond, by } => all.extend([cond, by]),
            StmtKind::Assume(e) | StmtKind::Ghost(e) => all.push(e),
            _ => {}
        }
    }
    for e in &b.exprs.raw {
        match e.kind {
            ExprKind::Loop { invariants, decreases, .. } | ExprKind::While { invariants, decreases, .. } => all.extend(b.expr_lists[invariants].iter().chain(&b.expr_lists[decreases])),
            ExprKind::For { invariants, .. } => all.extend(&b.expr_lists[invariants]),
            _ => {}
        }
    }
    all.retain(|e| e.is_some());
    all
}
fn acting(sh: &Shared, def: DefId, b: &Body) -> Vec<Diag> {
    let mut found: Vec<ExprId> = stated(sh, def, b).into_iter().filter_map(|e| sh.effect(b, e).acts).collect();
    found.sort_unstable();
    found.dedup();
    let what = "a call that changes something shared cannot stand in a contract, an `assert`, a `law` or a `ghost fn`";
    let why = "they only state what holds: nothing may change when they are left out of the program; bind the result with `let` before";
    found.into_iter().map(|e| Diag::error("E0305", b.exprs[e].span, what).note(why)).collect()
}

fn relying(sh: &Shared, def: DefId, b: &Body) -> Vec<Diag> {
    if sh.speaks_for_memory(def) {
        return vec![];
    }
    let mut found: Vec<(Span, DefId)> = vec![];
    called(b, &mut |d, at| {
        if sh.relies_on_memory(d) {
            found.push((at, d));
        }
    });
    found.sort_unstable_by_key(|x| (x.0.lo, x.1));
    found.dedup();
    let note = "what a function requires of raw memory can only be shown in a module that begins with `@trusted`; call it there, behind a function that everybody may call";
    let promised = sh.promises_about_memory(def).map(|d| {
        let said = format!("`{}` promises something of raw memory, and only a module that begins with `@trusted` can show it", sh.p.defs[def].name);
        Diag::error("E0103", sh.p.defs[def].span, said).label(sh.p.defs[d].span, "promised here").note("a trusted module relies on this promise; take what it offers, or write this `impl` in a trusted module")
    });
    promised.into_iter().chain(found.into_iter().map(|(at, d)| Diag::error("E0103", at, format!("`{}` requires something of raw memory that nobody checks here", sh.p.defs[d].name)).label(sh.p.defs[d].span, "defined here").note(note))).collect()
}
fn called(b: &Body, each: &mut dyn FnMut(DefId, Span)) {
    let of = |c: Callee| match c {
        Callee::Fn { def, .. } | Callee::Trait { method: def, .. } | Callee::Service { method: def, .. } => def,
        Callee::Value(f) => model_of(b.exprs[f].ty),
    };
    let mut each = |d: DefId, at: Span| if d.is_some() { each(d, at) };
    for x in &b.exprs.raw {
        match x.kind {
            ExprKind::Call { callee, .. } => each(of(callee), x.span),
            ExprKind::FnItem(d, _) | ExprKind::For { source: IterSource::Next { method: d, .. }, .. } => each(d, x.span),
            ExprKind::Propagate { map: ErrorMap::From { def, .. }, .. } | ExprKind::PropagateResult { map: ErrorMap::From { def, .. }, .. } => each(def, x.span),
            ExprKind::Interp { parts, .. } => {
                for p in &b.interp[parts] {
                    if let InterpPart::Expr { method, .. } = p {
                        each(of(*method), x.span);
                    }
                }
            }
            _ => {}
        }
    }
    for p in &b.pats.raw {
        if let PatKind::IterSeq { next, .. } = p.kind {
            each(of(next), p.span);
        }
    }
}

pub(crate) fn calls_any(b: &Body, mut is: impl FnMut(DefId) -> bool) -> bool {
    let mut any = false;
    called(b, &mut |d, _| any = any || is(d));
    any
}

#[derive(Default)]
struct InAnyOrder {
    holds: bool,
    assumes: bool,
    facts: Vec<u8>,
}

impl<'p> Prover<'p> {
    pub fn aside(sh: &'p Shared<'p>) -> Prover<'p> {
        Prover::new(sh, Options { optimize: true, check_proofs: sh.certifies, ..Options::default() })
    }
    pub fn new(sh: &'p Shared<'p>, options: Options) -> Prover<'p> {
        let mut engine = Engine::default();
        engine.certify = options.check_proofs;
        engine.thorough = options.optimize;
        engine.asks = options.asks;
        let mut ops = Ops::new(sh);
        ops.ar.made = options.check_proofs.then(FxHashSet::default);
        Prover { ops, engine, owes_values: false }
    }

    pub fn prove(&mut self, def: DefId) -> Proof {
        let (work, gave_up) = (self.engine.effort, self.engine.gave_up);
        self.engine.begin_a_function();
        let mut out = self.prove_all_of(def);
        out.stats.work = self.engine.effort - work;
        out.stats.gave_up = self.engine.gave_up - gave_up;
        out
    }
    fn prove_all_of(&mut self, def: DefId) -> Proof {
        self.owes_values = false;
        let mut out = self.reason(def);
        if self.engine.recall.must_start_over(!out.diags.is_empty() || !self.engine.trusted.is_empty()) {
            self.engine.recall.be_careful();
            self.engine.judge.forget();
            out = self.reason(def);
        }
        if self.engine.certify {
            self.decide(def, &mut out);
        }
        if self.owes_values
            && out.diags.iter().all(|d| !d.is_error())
            && let Some(body) = self.ops.sh.p.body(def)
            && self.needs_laws(def, body)
        {
            out.facts[body.value.0.0 as usize] |= fact::NEEDS_LAWS;
        }
        out
    }
    fn prove_along(&mut self, def: DefId, trails: &Trails, known: Trail, guard: Option<u32>) -> (Proof, Walked) {
        self.engine.recall.is_on = true;
        self.engine.recall.worth = trails.worth;
        self.engine.recall.keeps_all = trails.checks;
        self.engine.recall.mark = 1 << self.engine.thorough as u8;
        self.engine.recall.begin(known.clone(), guard);
        let proof = self.prove(def);
        if !proof.diags.is_empty() {
            self.engine.recall.forget_course();
        }
        #[cfg(test)]
        let led = self.engine.recall.was_led.then(|| self.engine.recall.has_strayed());
        let (trail, effort) = self.engine.recall.end();
        let is_wrong = proof.diags.iter().any(Diag::is_error);
        (proof, Walked { def, known, trail, effort, is_wrong, #[cfg(test)] led })
    }
    fn decide(&mut self, def: DefId, out: &mut Proof) {
        let sh = self.ops.sh;
        if let Err(e) = self.engine.judge.decide(&mut self.ops.ar, def.0 as u64) {
            panic!("the proof of `{}` is wrong: {e}", sh.p.path(def));
        }
        if let Some(t) = self.engine.trusted.first() {
            let what = format!("a fact about `{}` is known, but no proof of it can be checked", sh.p.defs[def].name);
            out.diags.push(Diag::error("E0712", sh.p.defs[def].span, what).note(format!("{}: {}", t.what, show::raw(&self.ops.ar, t.goal))));
        }
    }
    fn reason(&mut self, def: DefId) -> Proof {
        self.engine.begin_a_function();
        self.ops.folded.is_off = false;
        (self.engine.guesses, self.engine.can_guess_more) = (Guesses::Few, false);
        let mut out = self.reason_once(def);
        if self.gives_up_folding(!out.diags.is_empty()) {
            self.ops.folded.is_off = true;
            out = self.reason_anew(def);
        }
        if self.engine.can_guess_more && out.diags.iter().any(Diag::is_error) {
            self.engine.guesses = Guesses::All;
            self.engine.begin_a_function();
            let with_all = self.reason_anew(def);
            let errors = |p: &Proof| p.diags.iter().filter(|d| d.is_error()).count();
            if errors(&with_all) < errors(&out) {
                return with_all;
            }
        }
        out
    }
    fn reason_anew(&mut self, def: DefId) -> Proof {
        self.engine.recall.be_careful();
        self.engine.judge.forget();
        let out = self.reason_once(def);
        self.engine.recall.forget_course();
        out
    }
    fn gives_up_folding(&self, failed: bool) -> bool {
        failed && self.ops.folded.is_used && !self.ops.folded.is_off
    }
    fn reason_once(&mut self, def: DefId) -> Proof {
        let sh = self.ops.sh;
        let Some(body) = sh.p.body(def) else { return Proof::default() };
        let wrong = [acting(sh, def, body), relying(sh, def, body)].concat();
        if !wrong.is_empty() {
            return Proof { facts: vec![0; body.exprs.len()], diags: wrong, ..Proof::default() };
        }
        self.ops.reset(bounds_of(sh.p, def), (sh.is_std(def) || sh.p.is_trusted(def)) && uses_pointers(body));
        self.ops.home = Some(sh.p.module_of(def));
        self.ops.about = Some(def);
        self.engine.reset();
        self.engine.stats = Stats::default();
        if sh.p.defs[def].kind == DefKind::Law {
            return self.law(def, body);
        }
        let mut out = Proof { facts: vec![0; body.exprs.len()], ..Proof::default() };
        let early = sh.p.fns.get(&def).is_some_and(|s| matches!(s.flavor, FnFlavor::Comptime | FnFlavor::Macro));
        if body.value.0.is_none() {
            self.stated_alone(def, body, &mut out);
            return out;
        }
        if early && !sh.touches_invariants(body) {
            return out;
        }
        if sh.p.fns.get(&def).is_some_and(|s| s.flavor == FnFlavor::Ghost) {
            self.ghost(def, body, &mut out);
            return out;
        }
        let mut frame = Frame::new(def, body, &[]);
        if self.ops.raw {
            frame.lent_out = self.ops.lent_out(&frame);
            frame.by_index_alone = visit::known_by_index_alone(body);
        }
        let mut x = Exec::new(&mut self.ops, frame);
        x.run();
        let Exec { tree, mut loops, obligations, expected, scenes, assumptions, believed, .. } = x;
        out.assumptions = assumptions;
        self.engine.testable = obligations.iter().filter_map(|o| if let Why::Assert(e) = o.why { report::checkable(sh, body, e).then_some(e) } else { None }).collect();
        self.engine.ends_at_a_failure = self.ops.folded.is_used;
        let failures = self.engine.run(&mut self.ops, &tree, &mut loops, &obligations, &expected, &mut out.facts);
        self.engine.ends_at_a_failure = false;
        out.stats = self.engine.stats;
        if self.gives_up_folding(!failures.is_empty()) {
            out.diags.push(Diag::error("E0710", sh.p.defs[def].span, ""));
            return out;
        }
        let contradictions = self.engine.contradictions(&mut self.ops, &tree, &mut loops, &believed);
        out.diags.extend(contradictions.into_iter().map(|x| report::contradicts(sh, def, x)));
        let mut ground = Ground { tree, loops, inductions: vec![] };
        for f in failures {
            let runs_with = f.obligation.runs_with;
            if runs_with.is_some() && out.facts[runs_with.0 as usize] & fact::HOLDS != 0 {
                continue;
            }
            out.diags.push(report::diagnose(&mut self.ops, &mut self.engine, &mut ground, body, &f, &scenes));
        }
        self.owes_values = !sh.is_std(def) && obligations.iter().any(|o| matches!(o.why, Why::Valid { .. }));
        out
    }
    fn needs_laws(&mut self, def: DefId, body: &'p Body) -> bool {
        let sh = self.ops.sh;
        let matters = |o: &Obligation| match o.why {
            Why::Valid { .. } | Why::Entry(_) | Why::Preserved(_) | Why::Unsupported(..) | Why::Handled { .. } => true,
            Why::Assert(e) => !report::checkable(sh, body, e),
            _ => false,
        };
        !promising_params(sh.p, &bounds_of(sh.p, def)).is_empty() && !self.along_in_any_order(def, body, false, matters).holds
    }
    fn keeps_its_promise_in_any_order(&mut self, def: DefId) -> bool {
        let sh = self.ops.sh;
        let Some(body) = sh.p.body(def) else { return false };
        if !acting(sh, def, body).is_empty() || !relying(sh, def, body).is_empty() || sh.p.is_trusted(def) && uses_pointers(body) {
            return false;
        }
        let matters = |o: &Obligation| match o.why {
            Why::Assert(e) => sh.is_ghost(def) || !report::checkable(sh, body, e),
            Why::Check(..) | Why::Checked(_) => sh.is_ghost(def),
            _ => o.why.is_contract(),
        };
        self.found_in_any_order(def, body, matters).is_some()
    }
    fn facts_in_any_order(&mut self, def: DefId, body: &'p Body) -> Option<Vec<u8>> {
        let sh = self.ops.sh;
        if !acting(sh, def, body).is_empty() || !relying(sh, def, body).is_empty() {
            return None;
        }
        self.ops.raw = (sh.is_std(def) || sh.p.is_trusted(def)) && uses_pointers(body);
        self.found_in_any_order(def, body, |o| o.why.is_contract() || matches!(o.why, Why::Check(..) | Why::Checked(_)))
    }
    fn found_in_any_order(&mut self, def: DefId, body: &'p Body, matters: impl Fn(&Obligation) -> bool) -> Option<Vec<u8>> {
        self.engine.guesses = Guesses::All;
        let mut found = self.along_in_any_order(def, body, true, &matters);
        if self.gives_up_folding(!found.holds) {
            self.ops.folded.is_off = true;
            found = self.along_in_any_order(def, body, true, &matters);
        }
        (found.holds && !found.assumes).then_some(found.facts)
    }
    fn along_in_any_order(&mut self, def: DefId, body: &'p Body, with_its_promise: bool, matters: impl Fn(&Obligation) -> bool) -> InAnyOrder {
        let sh = self.ops.sh;
        let bounds = bounds_of(sh.p, def);
        let (raw, open) = (self.ops.raw, promising_params(sh.p, &bounds));
        self.ops.reset(bounds, raw);
        self.ops.home = Some(sh.p.module_of(def));
        self.ops.lawless = open;
        self.ops.lawless_of = with_its_promise.then_some(def);
        self.engine.reset();
        let mut frame = Frame::new(def, body, &[]);
        if raw {
            frame.lent_out = self.ops.lent_out(&frame);
            frame.by_index_alone = visit::known_by_index_alone(body);
        }
        let mut x = Exec::new(&mut self.ops, frame);
        if sh.is_ghost(def) { x.ghost() } else { x.run() }
        let Exec { tree, mut loops, obligations, expected, assumptions, .. } = x;
        if self.ops.partly_lawless {
            return InAnyOrder::default();
        }
        self.engine.until_one_fails = Some(obligations.iter().map(matters).collect());
        let mut out = Proof { facts: vec![0; body.exprs.len()], ..Proof::default() };
        let failures = self.engine.run(&mut self.ops, &tree, &mut loops, &obligations, &expected, &mut out.facts);
        if self.engine.certify {
            self.decide(def, &mut out);
        }
        InAnyOrder { holds: !self.ops.partly_lawless && failures.is_empty() && out.diags.is_empty(), assumes: !assumptions.is_empty(), facts: out.facts }
    }
    fn stated_alone(&mut self, def: DefId, body: &'p Body, out: &mut Proof) {
        if !self.ops.sh.speaks_of_parts(body) {
            return;
        }
        let mut x = Exec::new(&mut self.ops, Frame::new(def, body, &[]));
        x.stated_alone();
        let Exec { tree, mut loops, obligations, expected, scenes, .. } = x;
        let failures = self.engine.run(&mut self.ops, &tree, &mut loops, &obligations, &expected, &mut out.facts);
        let mut ground = Ground { tree, loops, inductions: vec![] };
        for f in failures {
            out.diags.push(report::diagnose(&mut self.ops, &mut self.engine, &mut ground, body, &f, &scenes));
        }
    }
    fn ghost(&mut self, def: DefId, body: &'p Body, out: &mut Proof) {
        let sh = self.ops.sh;
        if sh.info(def).recursive && !law::terminates_somehow(sh, def) {
            let span = sh.p.defs[def].span;
            let diag = Diag::error("E0705", span, format!("cannot prove that `{}` terminates", sh.p.defs[def].name));
            out.diags.push(if law::is_given_up(sh, def) {
                diag.note("there are too many ways in which its arguments may get smaller, and the search for the right one was given up: the function, or one of those that call it and are called by it, has many arguments that are passed on more than once; give it fewer of them, or put those that never get smaller into one struct")
            } else {
                diag.note("some argument must get smaller in every recursive call: an integer that stays at or above 0, the distance from an index to the end of a list, a sequence, or a part of a value; functions that call each other are looked at together")
            });
            return;
        }
        let proves = !body.ensures.is_empty() || sh.contracts(def, &[]).iter().any(|s| s.def != def) || body.stmts.raw.iter().any(|s| matches!(s.kind, StmtKind::Assert { .. }));
        if !proves && !(sh.speaks_of_parts(body) && shared::simple(body, body.value.0)) {
            return;
        }
        if !shared::simple(body, body.value.0) {
            out.diags.push(Diag::error("E0708", sh.p.defs[def].span, format!("cannot prove what `{}` promises", sh.p.defs[def].name)).note("a ghost function that proves something consists of `let`, `if`, `match` and `assert`: no loops, assignments or early exits"));
            return;
        }
        let mut x = Exec::new(&mut self.ops, Frame::new(def, body, &[]));
        x.ghost();
        let Exec { tree, mut loops, obligations, expected, scenes, believed, .. } = x;
        let failures = self.engine.run(&mut self.ops, &tree, &mut loops, &obligations, &expected, &mut out.facts);
        let contradictions = self.engine.contradictions(&mut self.ops, &tree, &mut loops, &believed);
        out.diags.extend(contradictions.into_iter().map(|x| report::contradicts(sh, def, x)));
        let mut ground = Ground { tree, loops, inductions: vec![] };
        for f in failures {
            out.diags.push(report::diagnose(&mut self.ops, &mut self.engine, &mut ground, body, &f, &scenes));
        }
    }
    fn law(&mut self, def: DefId, body: &'p Body) -> Proof {
        let mut out = Proof { facts: vec![0; body.exprs.len()], ..Proof::default() };
        let sh = self.ops.sh;
        if sh.p.laws[&def].sampled {
            out.diags.extend(report::cannot_run(sh, def));
            return out;
        }
        if sh.family(def).binary_search(&def).is_ok() {
            out.diags.push(Diag::error("E0707", sh.p.defs[def].span, "this law is used in its own proof"));
        } else {
            let (diags, shapes, assumptions) = law::prove_law(&mut self.ops, &mut self.engine, def);
            out.diags.extend(diags);
            out.assumptions = assumptions;
            if out.diags.is_empty() {
                out.law = Some(Law { proven: true, sampled: false, shapes });
            }
        }
        out.law.get_or_insert(Law { proven: false, sampled: false, shapes: vec![] });
        out.stats = self.engine.stats;
        out
    }
}

#[derive(Debug, Default)]
pub struct Conditions {
    pub stated: [usize; 3],
    pub proven: [usize; 3],
    pub assumed: Vec<Assumption>,
    pub by_module: BTreeMap<String, [usize; 2]>,
}

impl<'p> Prover<'p> {
    fn conditions(&mut self, def: DefId, body: &'p Body, out: &mut Conditions) {
        let sh = self.ops.sh;
        self.ops.reset(bounds_of(sh.p, def), true);
        self.ops.home = Some(sh.p.module_of(def));
        self.ops.memory.on = true;
        self.ops.memory.only_asks = sh.only_asks_of_memory(body);
        self.engine.reset();
        let mut frame = Frame::new(def, body, &[]);
        frame.by_index_alone = visit::known_by_index_alone(body);
        let mut x = Exec::new(&mut self.ops, frame);
        x.run();
        let Exec { tree, mut loops, mut obligations, asked, .. } = x;
        obligations.iter_mut().filter(|o| !matches!(o.why, Why::Raw(_))).for_each(|o| o.goal = term::Arena::TRUE);
        let mut facts = vec![0; body.exprs.len()];
        let mut sites: FxHashMap<_, usize> = FxHashMap::default();
        let mut all: Vec<(&Asked, bool)> = vec![];
        for a in &asked {
            let at = *sites.entry((a.by, a.span, &a.what)).or_insert(all.len());
            if at == all.len() {
                all.push((a, false));
            }
            self.engine.places.push(at as u32);
        }
        let failures = self.engine.run(&mut self.ops, &tree, &mut loops, &obligations, &[], &mut facts);
        for f in failures {
            if let Why::Raw(i) = f.obligation.why {
                all[self.engine.places[i as usize] as usize].1 = true;
                #[cfg(test)]
                if std::env::var_os("PROVE_OPEN").is_some() {
                    println!("OPEN {} {}\n   {}", asked[i as usize].what, sh.p.path(def), self.ops.said(f.obligation.goal, 9));
                }
            }
        }
        let module = out.by_module.entry(sh.p.path(sh.p.module_of(def))).or_default();
        for (a, open) in all {
            module[0] += 1;
            module[1] += !open as usize;
            out.stated[a.by as usize] += 1;
            out.proven[a.by as usize] += !open as usize;
            if open {
                out.assumed.push(Assumption { span: a.span, owner: def, what: dream_base::Symbol::intern(&a.what), raw: true, outside: a.outside.as_deref().map(dream_base::Symbol::intern) });
            }
        }
    }
}

fn believes_c(p: &Program, d: DefId) -> bool {
    let sig = &p.fns[&d];
    let says = |q: &Param| q.mode == Mode::Mut || matches!(q.ty.kind(), TyKind::View(_)) || q.ty.as_adt().is_some_and(|(a, _)| p.unit_of_c_text(a).is_some());
    let asks = || p.body(d).is_some_and(|b| !b.requires.is_empty() || !b.raw_requires.is_empty());
    matches!(sig.c, Some(CFn::Called { .. })) && (sig.params.iter().any(says) || asks())
}
pub fn conditions_of_trusted(p: &Program) -> Conditions {
    conditions_of_trusted_in(p, |_| true)
}
pub fn conditions_of_trusted_in(p: &Program, asked: impl Fn(DefId) -> bool) -> Conditions {
    if !p.trusts() {
        return Conditions::default();
    }
    let mut all = conditions(p, |d| is_own_promise(p, d) && asked(d));
    all.assumed.extend(believed(p, &asked));
    all
}
fn is_own_promise(p: &Program, d: DefId) -> bool {
    p.is_trusted(d) && !p.is_std(d)
}
fn believed(p: &Program, asked: &dyn Fn(DefId) -> bool) -> Vec<Assumption> {
    let mut all = Conditions::default();
    believe_marked(p, |d| is_own_promise(p, d) && asked(d), &mut all);
    let mut called: Vec<DefId> = p.of_c().map(|f| f.0).filter(|d| p.is_trusted(*d) && believes_c(p, *d)).collect();
    called.sort();
    all.assumed.extend(called.into_iter().filter(|d| asked(*d)).map(|owner| Assumption { span: p.defs[owner].span, owner, what: dream_base::Symbol::intern("C passes what the parameters say"), raw: true, outside: Some(p.defs[owner].name) }));
    all.assumed
}
pub fn assumed_by_word(p: &Program, of: impl IntoIterator<Item = DefId>) -> Vec<Assumption> {
    let mut all = vec![];
    for (owner, b) in of.into_iter().filter_map(|d| Some((d, p.contract(d)?))) {
        for s in &b.stmts.raw {
            if let StmtKind::Assume(c) = s.kind {
                all.push(Assumption { span: s.span, owner, what: dream_base::Symbol::intern(&words::Words { p, b, names: &Default::default() }.whole(c)), raw: false, outside: None });
            }
        }
    }
    all
}
pub fn conditions_of_std(p: &Program) -> Conditions {
    let own = |d: DefId| p.is_std(d);
    let mut all = conditions(p, own);
    believe_marked(p, own, &mut all);
    let promised = |d: &DefId| own(*d) && p.fns[d].intrinsic.is_some() && p.contract(*d).is_some_and(|b| !b.raw_ensures.is_empty());
    let mut promised: Vec<DefId> = p.fns.keys().copied().filter(promised).collect();
    promised.sort();
    for owner in promised {
        let b = p.contract(owner).unwrap();
        for c in &b.raw_ensures {
            let what = dream_base::Symbol::intern(&format!("{} ensures {}", p.defs[owner].name, words::Words { p, b, names: &Default::default() }.whole(*c)));
            all.assumed.push(Assumption { span: p.defs[owner].span, owner, what, raw: true, outside: Some(what) });
        }
    }
    all
}
fn believe_marked(p: &Program, own: impl Fn(DefId) -> bool, all: &mut Conditions) {
    let marks = |d: DefId| [(p.defs[d].shared && !memory::guard::shares_by_rules(p, d), "several threads may use it at once"), (p.defs[d].exclusive && !only_through_mut::breaches(p, d).is_empty(), only_through_mut::PROMISE)];
    let mut marked: Vec<DefId> = p.adts.keys().copied().filter(|d| marks(*d).iter().any(|m| m.0) && own(*d)).collect();
    marked.sort();
    for owner in marked {
        let said = marks(owner).into_iter().filter(|m| m.0);
        all.assumed.extend(said.map(|m| Assumption { span: p.defs[owner].span, owner, what: dream_base::Symbol::intern(m.1), raw: true, outside: None }));
    }
}
fn may_ask(p: &Program, d: DefId) -> bool {
    p.fns.get(&d).is_none_or(|s| s.flavor == FnFlavor::Normal) && matches!(p.defs[d].kind, DefKind::Fn) && p.contract(d).is_some_and(|b| b.value.0.is_some())
}
fn conditions_each(several: &Several, work: &[DefId]) -> Vec<(DefId, Conditions, Reads)> {
    par_map(work.len(), 1, |i| {
        let (d, p) = (work[i], several.wide.p);
        let sh = several.of(d);
        let (out, reads) = separately(|| {
            let mut out = Conditions::default();
            p.changeable.note(d);
            if let Some(b) = p.body(d).filter(|b| sh.touches_memory(d, b)) {
                Prover::new(sh, Options { optimize: true, ..Options::default() }).conditions(d, b, &mut out);
            }
            out
        });
        (d, out, reads)
    })
}
pub fn conditions(p: &Program, of: impl Fn(DefId) -> bool) -> Conditions {
    let wide = Shared::new(p);
    let several = Several::around(&wide);
    let work: Vec<DefId> = p.with_bodies().filter(|d| of(*d) && may_ask(p, *d)).collect();
    let parts = conditions_each(&several, &work).into_iter().map(|x| x.1);
    parts.fold(Conditions::default(), |mut all, x| {
        for k in 0..3 {
            all.stated[k] += x.stated[k];
            all.proven[k] += x.proven[k];
        }
        all.assumed.extend(x.assumed);
        for (module, [stated, proven]) in x.by_module {
            let sum = all.by_module.entry(module).or_default();
            *sum = [sum[0] + stated, sum[1] + proven];
        }
        all
    })
}

pub fn prove(p: &Program, def: DefId, options: Options) -> Proof {
    let sh = Shared::new(p);
    Prover::new(&sh, options).prove(def)
}

impl Proof {
    fn encode(&self, mentions: &[DefId]) -> Option<Vec<u8>> {
        if !self.diags.is_empty() || !self.assumptions.is_empty() {
            return None;
        }
        let shapes = self.law.as_ref().map_or(&[][..], |l| &l.shapes);
        let mut out = vec![if self.law.is_some() { shapes.len() as u8 + 1 } else { 0 }];
        for s in shapes {
            let place = |d: DefId| Some(mentions.iter().position(|m| *m == d)? as u32);
            let (kind, other) = match s.kind {
                LawKind::Associative => (0, s.of),
                LawKind::Commutative => (1, s.of),
                LawKind::LeftIdentity => (2, s.of),
                LawKind::RightIdentity => (3, s.of),
                LawKind::Idempotent => (4, s.of),
                LawKind::Undoes(d) => (5, d),
            };
            out.push(kind << 1 | s.defined_alike as u8);
            [place(s.of)?, place(other)?, s.at.0].iter().for_each(|x| out.extend(x.to_le_bytes()));
        }
        out.extend(&self.facts);
        out.extend(&self.trail);
        Some(out)
    }
    fn decode(data: &[u8], mentions: &[DefId], exprs: usize) -> Option<Proof> {
        let (count, mut data) = data.split_first()?;
        let mut shapes = vec![];
        for _ in 1..*count {
            let (shape, rest) = data.split_at_checked(13)?;
            let word = |i: usize| u32::from_le_bytes(shape[1 + i * 4..][..4].try_into().unwrap());
            let named = |i: usize| mentions.get(word(i) as usize).copied();
            let kind = match shape[0] >> 1 {
                0 => LawKind::Associative,
                1 => LawKind::Commutative,
                2 => LawKind::LeftIdentity,
                3 => LawKind::RightIdentity,
                4 => LawKind::Idempotent,
                _ => LawKind::Undoes(named(1)?),
            };
            shapes.push(LawShape { kind, of: named(0)?, at: ExprId(word(2)), defined_alike: shape[0] & 1 != 0 });
            data = rest;
        }
        let (facts, trail) = data.split_at_checked(exprs)?;
        Some(Proof { facts: facts.to_vec(), trail: trail.to_vec(), law: (*count > 0).then_some(Law { proven: true, sampled: false, shapes }), ..Proof::default() })
    }
}

const GROUP: usize = 16;
const LARGE: usize = 400;
const EACH_RECORDED: usize = 400;

fn expected_work(p: &Program, def: DefId) -> usize {
    let Some(b) = p.body(def) else { return 0 };
    let promised = |e: &Expr| match e.kind {
        ExprKind::Call { callee: Callee::Fn { def, .. }, .. } => p.body(def).and_then(|c| c.requires.iter().chain(&c.ensures).max()).map_or(0, |last| last.0 as usize + 1),
        _ => 0,
    };
    let loops = b.exprs.raw.iter().filter(|e| matches!(e.kind, ExprKind::Loop { .. } | ExprKind::While { .. } | ExprKind::For { .. })).count();
    (b.exprs.len() + b.exprs.raw.iter().map(promised).sum::<usize>()) * (2 + loops) / 2
}

fn large_first(sizes: &[usize]) -> Vec<Vec<usize>> {
    let mut order: Vec<usize> = (0..sizes.len()).collect();
    order.sort_by_key(|i| std::cmp::Reverse(sizes[*i]));
    let mut groups: Vec<Vec<usize>> = vec![];
    let mut size = LARGE;
    for i in order {
        if size >= LARGE || groups.last().is_none_or(|g| g.len() == GROUP) {
            groups.push(vec![]);
            size = 0;
        }
        groups.last_mut().unwrap().push(i);
        size += sizes[i];
    }
    groups
}

struct Walked {
    def: DefId,
    known: Trail,
    trail: Trail,
    effort: Effort,
    is_wrong: bool,
    #[cfg(test)]
    led: Option<bool>,
}
impl Walked {
    fn note(self, p: &Program, trails: &Trails, has_a_guard: bool, mark: u8) -> Option<Walked> {
        #[cfg(test)]
        trails.led.lock().unwrap().extend(self.led.map(|strayed| (p.path(self.def), strayed)));
        if self.is_wrong {
            return None;
        }
        trails.compare(p, self.def, &self.known, &self.trail, mark);
        if !has_a_guard && !self.trail.courses.is_empty() {
            return Some(self);
        }
        trails.found(p, self.def, &self.known, (&self.trail, self.effort), mark);
        None
    }
    fn data(&self) -> Vec<u8> {
        if self.is_wrong || self.trail.is_empty() {
            return vec![];
        }
        [self.effort.searched, self.effort.wasted].into_iter().flat_map(u64::to_le_bytes).chain(self.trail.encode()).collect()
    }
}

pub fn prove_each<'p>(several: &'p Several<'p>, defs: &[DefId], options: Options, cache: Option<&dyn ProofCache>, trails: Option<&Trails>) -> (Vec<(DefId, Proof, Evidence)>, keys::Closures) {
    let p = several.wide.p;
    debug_assert_eq!(several.wide.certifies, options.check_proofs);
    let owed = par_map(defs.len(), 256, |i| if p.is_std(defs[i]) { options.optimize && (!options.std_when_asked || p.laws.contains_key(&defs[i])) } else if options.optimize { several.of(defs[i]).may_owe_proof(defs[i]) } else { several.of(defs[i]).owes_proof(defs[i]) });
    let work: Vec<DefId> = defs.iter().zip(owed).filter(|(_, owed)| *owed).map(|(d, _)| *d).collect();
    let cache = cache.filter(|_| !options.check_proofs && !work.is_empty());
    let mark = 1 << options.optimize as u8;
    let keys_of = |some: &[usize], of: keys::Of| separately(|| keys::keys(several, &some.iter().map(|i| work[*i]).collect::<Vec<_>>(), options.optimize as u64, of, &p.left_out)).0;
    let known_trails: Vec<Trail> = match trails {
        Some(t) if cache.is_none() => par_map(work.len(), 64, |i| t.of(p, work[i])),
        _ => vec![],
    };
    let guarded: Vec<usize> = (0..work.len()).filter(|i| cache.is_some() || known_trails.get(*i).is_some_and(|t| t.has_course_for(mark))).collect();
    let is_led = |i: usize| cache.is_none() && guarded.binary_search(&i).is_ok();
    let looks_for_what_is_left_out = !p.left_out.is_empty() && !work.is_empty();
    let knows_all = cache.is_some() || looks_for_what_is_left_out;
    let (keys, closures) = if knows_all { keys_of(&(0..work.len()).collect::<Vec<_>>(), keys::Of { proofs: true, courses: trails.is_some() }) } else { Default::default() };
    let by_path = keys::ByPath::new(several.wide, &closures);
    let answers = keys::Answers::new(several);
    let of_courses: OnceLock<Vec<keys::Key>> = OnceLock::new();
    let only_courses = keys::Of { proofs: false, courses: true };
    let find_courses = || of_courses.get_or_init(|| keys_of(&guarded, only_courses).0);
    let key_of = |i: usize| if knows_all { keys.get(i) } else { guarded.binary_search(&i).ok().map(|at| &find_courses()[at]) };
    let must_presume = || !knows_all && of_courses.get().is_none();
    let guard_of = |t: &Trails, i: usize| key_of(i).map(|k| t.guard(k.of_course));
    let sizes: Vec<usize> = work.iter().enumerate().map(|(i, d)| if is_led(i) { expected_work(p, *d) / 3 + known_trails[i].len() * EACH_RECORDED } else { expected_work(p, *d) }).collect();
    let mut of_world: BTreeMap<(u32, bool), Vec<usize>> = BTreeMap::new();
    work.iter().enumerate().for_each(|(i, d)| of_world.entry((several.number_of(*d), is_led(i))).or_default().push(i));
    let grouped = |((w, _), all): ((u32, bool), Vec<usize>)| large_first(&all.iter().map(|i| sizes[*i]).collect::<Vec<_>>()).into_iter().map(move |g| (w, g.into_iter().map(|i| all[i]).collect::<Vec<_>>())).collect::<Vec<_>>();
    let mut groups: Vec<(u32, Vec<usize>)> = of_world.into_iter().flat_map(grouped).collect();
    groups.sort_by_key(|g| std::cmp::Reverse(g.1.iter().map(|i| sizes[*i]).sum::<usize>()));
    let later: Mutex<Vec<(usize, Walked)>> = Mutex::default();
    let presumed: Mutex<Vec<(usize, u32, Walked)>> = Mutex::default();
    let search = |prover: &mut Prover<'p>, i: usize| {
        let Some(t) = trails else { return prover.prove(work[i]) };
        let trail = known_trails.get(i).cloned().unwrap_or_else(|| t.of(p, work[i]));
        if let Some(guard) = trail.only_guard(mark).filter(|_| is_led(i) && !t.checks && must_presume()) {
            let (proof, walked) = prover.prove_along(work[i], t, trail.clone(), Some(guard));
            if must_presume() {
                presumed.lock().unwrap().push((i, guard, walked));
                return proof;
            }
            if guard_of(t, i) == Some(guard) {
                walked.note(p, t, true, mark);
                return proof;
            }
        }
        let guard = guard_of(t, i);
        let (mut proof, walked) = prover.prove_along(work[i], t, trail, guard);
        proof.trail = if cache.is_some() { walked.data() } else { vec![] };
        later.lock().unwrap().extend(walked.note(p, t, guard.is_some(), mark).map(|w| (i, w)));
        proof
    };
    let known = |prover: &mut Prover<'p>, i: usize| {
        let d = work[i];
        if let Some(key) = keys.get(i).filter(|k| k.leads_there) {
            return (Proof { facts: vec![0; p.body(d).map_or(0, |b| b.exprs.len())], ..Proof::default() }, Some(key.node));
        }
        let (Some(cache), Some(key)) = (cache, keys.get(i)) else { return (search(prover, i), None) };
        let world = several.number_of(d);
        let mut at = key.hash;
        let mut found = None;
        for _ in 0..2 {
            let Some(data) = cache.get(at) else { break };
            let known = by_path.entry(&data).map(|(answered, asked, reads, data)| (answered, answers.to(world, &asked, &by_path), asked, reads, data));
            match known {
                Some((answered, now, asked, reads, data)) if answered == now => {
                    if reads.is_some() || asked.is_empty() || !p.changeable.says_what_is_read() {
                        found = p.body(d).and_then(|b| Some((reads, Proof::decode(data, &key.mentions, b.exprs.len())?)));
                    }
                    break;
                }
                Some((_, now, ..)) => at = keys::besides(key.hash, now),
                None => at = keys::besides(key.hash, Hash128::default()),
            }
        }
        if let Some((reads, proof)) = found {
            if let (Some(t), Some((effort, trail))) = (trails, proof.trail.split_first_chunk::<16>())
                && let Some(trail) = Trail::decode(trail)
            {
                let half = |i: usize| u64::from_le_bytes(effort[i..i + 8].try_into().unwrap());
                let effort = Effort { searched: half(0), wasted: half(8) };
                t.found(p, d, &t.of(p, d), (&trail, effort), mark);
            }
            reads.iter().for_each(|r| replay(r));
            return (proof, reads.is_none().then_some(key.node));
        }
        let (proof, reads) = separately(|| search(prover, i));
        replay(&reads);
        if let Some(proof) = proof.encode(&key.mentions).filter(|_| p.changeable.says_what_is_read() && !reads.contains(&Read::unread())) {
            let mut data = vec![];
            let asked = keys::asked(several.wide, &reads);
            by_path.encode_entry(answers.to(world, &asked, &by_path), &asked, Some(&reads), &mut data);
            data.extend(proof);
            cache.put(at, &data);
        }
        (proof, None)
    };
    let takes_long = work.len() >= GROUP || groups.first().is_some_and(|g| g.1.iter().map(|i| sizes[*i]).sum::<usize>() >= LARGE);
    let has_courses = !knows_all && !guarded.is_empty();
    let one = |count: &Counter, prover: &mut Prover<'p>, i: usize, is_again: bool| {
        let _busy = count.at(work[i].0);
        let ((proof, closure), reads) = separately(|| known(prover, i));
        let around = closure.or(keys.get(i).filter(|_| looks_for_what_is_left_out).map(|k| k.node));
        ((i, !is_again), (work[i], proof, Evidence { reads: if closure.is_some() { Default::default() } else { reads }, around }))
    };
    let all_misled = |count: &Counter| {
        let presumed = std::mem::take(&mut *presumed.lock().unwrap());
        let is_misled = |(i, guard, walked): (usize, u32, Walked)| match trails.filter(|t| guard_of(t, i) == Some(guard)) {
            Some(t) => {
                walked.note(p, t, true, mark);
                None
            }
            None => Some(i),
        };
        let misled: Vec<usize> = presumed.into_iter().filter_map(is_misled).collect();
        par_map(misled.len(), 1, |m| one(count, &mut Prover::new(several.of(work[misled[m]]), options), misled[m], true))
    };
    let each_group = |count: &Counter, g: usize| {
        let Some(g) = g.checked_sub(has_courses as usize) else {
            find_courses();
            return all_misled(count);
        };
        let mut prover = Prover::new(several.numbered(groups[g].0), options);
        groups[g].1.iter().map(|i| one(count, &mut prover, *i, false)).collect::<Vec<_>>()
    };
    let tasks = groups.len() + has_courses as usize;
    let mut results = counted(Work::of(work.len(), "functions"), &|d| p.path(DefId(d)), |count| {
        let results = if takes_long { par_map_large(tasks, |g| each_group(count, g)) } else { par_map(tasks, 1, |g| each_group(count, g)) };
        results.into_iter().flatten().chain(all_misled(count)).collect::<Vec<_>>()
    });
    results.sort_unstable_by_key(|r| r.0);
    results.dedup_by_key(|r| r.0.0);
    let mut later = later.into_inner().unwrap();
    if let (Some(t), false) = (trails, later.is_empty()) {
        later.sort_unstable_by_key(|l| l.0);
        let is_worth_it = later.iter().map(|(_, u)| u.effort.searched + u.effort.wasted).sum::<u64>() >= t.worth_a_change;
        let keys = if is_worth_it { keys_of(&later.iter().map(|l| l.0).collect::<Vec<_>>(), only_courses).0 } else { vec![] };
        for (at, (_, mut u)) in later.into_iter().enumerate() {
            u.trail.guard_with(keys.get(at).map(|k| t.guard(k.of_course)));
            t.found(p, u.def, &u.known, (&u.trail, u.effort), mark);
        }
    }
    (results.into_iter().map(|r| r.1).collect(), closures)
}

pub type Asks<'a> = &'a dyn Fn(&Program, DefId) -> bool;

pub struct Evidence {
    reads: Reads,
    around: Option<keys::Node>,
}

#[derive(Default)]
pub struct Kept {
    proofs: Vec<(DefId, Reads)>,
    known: Vec<(keys::Node, DefId)>,
    closures: keys::Closures,
    orders: Vec<(DefId, bool, Reads)>,
    trusted: Vec<(DefId, Vec<Assumption>, Reads)>,
    summaries: Vec<Summary>,
    circles: Vec<circles::Known>,
    deeds: Vec<(DefId, Hash128)>,
    dependents: Vec<(Read, Dependent)>,
    settled: keys::Settled,
    shape: Vec<(Vec<u64>, bool, bool)>,
    defs: usize,
}

fn orders<'s>(sh: &'s Shared, options: Options) -> impl Iterator<Item = DefId> + 's {
    let of_order = |i: &ImplOf| matches!(i, ImplOf::Trait(t) if [sh.ids.ord, sh.ids.eq].contains(&t.def));
    sh.p.impls.iter_from(if options.first >= sh.p.library.defs { sh.p.library.impls } else { 0 }).filter(move |(d, i)| d.0 as usize >= options.first && !sh.is_std(**d) && of_order(&i.of)).map(|(d, _)| *d)
}

fn lawful_orders<'p>(several: &'p Several<'p>, all: &[DefId]) -> Vec<(DefId, bool, Reads)> {
    par_map(all.len(), 1, |i| {
        let (lawful, reads) = separately(|| law::lawful(several.of(all[i]), all[i]));
        (all[i], lawful, reads)
    })
}

fn note_types(t: Ty, all: &mut FxHashSet<DefId>) {
    t.any(&mut |t| {
        if let TyKind::Adt(d, _) = t.kind() {
            all.insert(d);
        }
        false
    });
}
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Dependent {
    Proof(DefId),
    Order(u32),
    Summary(u32),
    Circle(u32),
    Trusted(DefId),
}

pub struct Redone {
    pub proofs: Vec<(DefId, Proof)>,
    pub stats: Stats,
    pub unlawful: Option<FxHashSet<DefId>>,
    pub trusted: Vec<Assumption>,
}

impl Kept {
    pub fn settle(&mut self, p: &Program) {
        self.defs = p.defs.len();
        self.shape = Several::around(&Shared::new(p)).shape();
        self.settled = keys::Settled::new(p, std::mem::take(&mut self.closures));
        self.known.sort_unstable();
        let mut all: Vec<(Read, Dependent)> = vec![];
        let mut add = |reads: &[Read], d: Dependent| all.extend(reads.iter().map(|r| (*r, d)));
        std::mem::take(&mut self.proofs).iter().for_each(|(d, reads)| add(reads, Dependent::Proof(*d)));
        self.orders.iter().enumerate().for_each(|(i, o)| add(&o.2, Dependent::Order(i as u32)));
        self.trusted.iter_mut().for_each(|t| add(&std::mem::take(&mut t.2), Dependent::Trusted(t.0)));
        self.summaries.iter().enumerate().for_each(|(i, s)| add(&s.reads, Dependent::Summary(i as u32)));
        let once = |k: &&circles::Known| k.circle.members[0].def == k.def;
        self.circles.iter().enumerate().filter(|(_, k)| once(k)).for_each(|(i, k)| add(&k.circle.reads, Dependent::Circle(i as u32)));
        all.sort_unstable();
        self.dependents = all;
        let seen = self.summaries.iter().map(|s| &s.reads).chain(self.circles.iter().filter(once).map(|k| &k.circle.reads)).flatten().filter_map(|r| if let What::Body(d) = r.what() { Some(d) } else { None });
        let mut seen: Vec<DefId> = seen.collect();
        seen.sort_unstable();
        seen.dedup();
        self.deeds = seen.into_iter().filter_map(|d| Some((d, shared::deeds(p, p.body(d)?)))).collect();
    }
    fn places_of<T, K: Fn(&T) -> (u32, DefId) + Copy>(&self, d: DefId, all: &[T], key: K) -> impl Iterator<Item = u32> {
        (0..self.shape.len() as u32).filter_map(move |w| all.binary_search_by_key(&(w, d), key).ok()).map(|i| i as u32)
    }
    fn with_its_circle(&self, i: u32) -> impl Iterator<Item = u32> {
        let k = &self.circles[i as usize];
        k.circle.members.iter().filter_map(|m| self.circles.binary_search_by_key(&(k.world, m.def), |k| (k.world, k.def)).ok()).map(|i| i as u32)
    }
    fn callers(&self, d: DefId) -> impl Iterator<Item = DefId> {
        let of_its_circle = self.on(Read::body(d)).filter(|on| matches!(on, Dependent::Circle(_)));
        self.on(Read::summary(d)).chain(of_its_circle).flat_map(|on| match on {
            Dependent::Circle(i) => self.circles[i as usize].circle.members.iter().map(|m| m.def).collect(),
            Dependent::Summary(i) => vec![self.summaries[i as usize].def],
            _ => vec![],
        })
    }
    fn above(&self, from: Vec<DefId>) -> FxHashSet<DefId> {
        let mut open: Vec<DefId> = from;
        let mut seen: FxHashSet<DefId> = open.iter().copied().collect();
        while let Some(d) = open.pop() {
            open.extend(self.callers(d).filter(|c| seen.insert(*c)));
        }
        seen
    }
    fn closes_a_circle(&self, now: &Shared, restless: &[DefId]) -> bool {
        let before = |d: DefId| self.circles.binary_search_by_key(&(shared::WIDE, d), |k| (k.world, k.def)).ok().map(|i| &self.circles[i].circle);
        let leads_to = |d: DefId| -> Vec<DefId> {
            before(d).map_or_else(Vec::new, |c| c.members.iter().map(|m| m.def).chain(c.reads.iter().filter_map(|r| if let What::Summary(d) = r.what() { Some(d) } else { None })).collect())
        };
        if self.shape.len() > 1 && restless.iter().filter_map(|d| before(*d)).any(|c| c.members.len() > 1 && !c.around.is_empty()) {
            return true;
        }
        let known: Vec<DefId> = restless.iter().copied().filter(|d| before(*d).is_some()).collect();
        let is_a_leaf = |d: DefId| now.p.library.doings.binary_search_by_key(&d, |x| x.0).is_ok() || now.p.body(d).is_none();
        let mut new: FxHashMap<DefId, Vec<DefId>> = FxHashMap::default();
        let mut from: FxHashMap<DefId, Vec<DefId>> = FxHashMap::default();
        for d in &known {
            let old: FxHashSet<DefId> = leads_to(*d).into_iter().collect();
            let mut more = now.leads_to(*d);
            more.retain(|to| !old.contains(to) && !is_a_leaf(*to));
            if more.iter().any(|to| before(*to).is_none()) {
                return true;
            }
            more.iter().for_each(|to| from.entry(*to).or_default().push(*d));
            new.insert(*d, more);
        }
        let below = |d: DefId| leads_to(d).into_iter().chain(new.get(&d).into_iter().flatten().copied()).collect::<Vec<_>>();
        let above = |d: DefId| self.callers(d).chain(from.get(&d).into_iter().flatten().copied()).collect::<Vec<_>>();
        known.iter().any(|d| {
            let mut down: (FxHashSet<DefId>, Vec<DefId>) = (new[d].iter().copied().collect(), new[d].clone());
            let mut up: (FxHashSet<DefId>, Vec<DefId>) = ([*d].into_iter().collect(), vec![*d]);
            loop {
                if down.0.contains(d) {
                    return true;
                }
                let Some(x) = down.1.pop() else { return false };
                if up.0.contains(&x) {
                    return true;
                }
                down.1.extend(below(x).into_iter().filter(|y| down.0.insert(*y)));
                let Some(x) = up.1.pop() else { return false };
                let more: Vec<DefId> = above(x).into_iter().filter(|y| up.0.insert(*y)).collect();
                if more.iter().any(|y| down.0.contains(y)) {
                    return true;
                }
                up.1.extend(more);
            }
        })
    }
    fn on(&self, r: Read) -> impl Iterator<Item = Dependent> {
        let first = self.dependents.partition_point(|d| d.0 < r);
        self.dependents[first..].iter().take_while(move |d| d.0 == r).map(|d| d.1)
    }

    pub fn redo<'p>(&'p self, p: &'p Program, changed: &[DefId], reshaped: Option<&[DefId]>, options: Options, asked: Asks<'_>, cache: Option<&dyn ProofCache>, trails: Option<&Trails>) -> Option<Redone> {
        let is_reshaped = reshaped.is_some();
        let around: Vec<Read> = reshaped.into_iter().flatten().map(|d| Read::around(*d)).collect();
        let mut reads: Vec<Read> = changed.iter().map(|d| Read::body(*d)).chain(around.iter().copied()).collect();
        let summaries_on = |r: Read| self.on(r).filter_map(|d| if let Dependent::Summary(i) = d { Some(i) } else { None });
        let circles_on = |r: Read| self.on(r).filter_map(|d| if let Dependent::Circle(i) = d { Some(i) } else { None }).flat_map(|i| self.with_its_circle(i));
        let does_the_same = |d: DefId| self.deeds.binary_search_by_key(&d, |x| x.0).is_ok_and(|i| p.body(d).is_some_and(|b| shared::deeds(p, b) == self.deeds[i].1));
        let (mut touched, mut untied): (FxHashSet<u32>, FxHashSet<u32>) = Default::default();
        let mut restless: Vec<DefId> = vec![];
        for d in changed {
            let is_same = does_the_same(*d);
            touched.extend(summaries_on(Read::body(*d)).filter(|i| is_reshaped || !is_same || self.summaries[*i as usize].def == *d));
            if !is_same {
                untied.extend(circles_on(Read::body(*d)));
                restless.push(*d);
            }
        }
        for r in &around {
            touched.extend(summaries_on(*r));
            untied.extend(circles_on(*r));
            restless.extend(self.on(*r).filter_map(|d| if let Dependent::Circle(i) = d { Some(i) } else { None }).flat_map(|i| self.circles[i as usize].circle.members.iter().map(|m| m.def)));
        }
        restless.sort_unstable();
        restless.dedup();
        let mut rises: Vec<DefId> = vec![];
        let mut is_first = true;
        let any = self.shape.first().filter(|_| !is_reshaped).map(|s| (s.1, s.2));
        let (wide, summaries) = loop {
            if !rises.is_empty() {
                let above = self.above(std::mem::take(&mut rises));
                untied.extend(above.iter().flat_map(|d| self.places_of(*d, &self.circles, |k| (k.world, k.def))));
                touched.extend(above.iter().flat_map(|d| self.places_of(*d, &self.summaries, |s| (s.world, s.def))));
            }
            let of_circles: Vec<u32> = untied.iter().flat_map(|i| self.places_of(self.circles[*i as usize].def, &self.summaries, |s| (s.world, s.def))).collect();
            touched.extend(of_circles);
            let (known, loose) = (Arc::new(touched.clone()), Arc::new(untied.clone()));
            let wide = Shared::after(p, shared::Before { summaries: &self.summaries, touched: known.clone(), circles: &self.circles, untied: loose.clone(), settled: (!is_reshaped).then_some(&self.settled) }, any);
            if std::mem::take(&mut is_first) && self.closes_a_circle(&wide, &restless) {
                rises.clone_from(&restless);
                continue;
            }
            let new = {
                let several = Several::around(&wide);
                if is_reshaped && self.shape != several.shape() {
                    return None;
                }
                let others: Vec<DefId> = loose.iter().map(|i| &self.circles[*i as usize]).filter(|k| k.is_other_than(several.numbered(k.world).circle(k.def))).map(|k| k.def).collect();
                if self.above(others.clone()).iter().any(|d| self.places_of(*d, &self.circles, |k| (k.world, k.def)).any(|i| !loose.contains(&i))) {
                    rises = others;
                    continue;
                }
                let is_noted = |w: u32, d: DefId| self.summaries.binary_search_by_key(&(w, d), |s| (s.world, s.def)).is_ok();
                let differs = |s: &Summary| several.numbered(s.world).info(s.def) != s.info || s.world == shared::WIDE && (1..).zip(&several.narrow).any(|(w, sh)| !is_noted(w, s.def) && sh.info(s.def) != s.info);
                let new: FxHashSet<Read> = known.iter().map(|i| &self.summaries[*i as usize]).filter(|s| differs(s)).map(|s| Read::summary(s.def)).collect();
                new
            };
            touched.extend(new.iter().flat_map(|r| summaries_on(*r)));
            if touched.len() == known.len() {
                break (wide, new);
            }
        };
        let several = Several::around(&wide);
        reads.extend(summaries);
        let mut again: Vec<DefId> = changed.to_vec();
        let mut orders: FxHashSet<u32> = FxHashSet::default();
        let mut trusted: Vec<DefId> = changed.to_vec();
        for d in reads.iter().flat_map(|r| self.on(*r)) {
            match d {
                Dependent::Proof(d) => again.push(d),
                Dependent::Trusted(d) => trusted.push(d),
                Dependent::Order(i) => _ = orders.insert(i),
                Dependent::Summary(_) | Dependent::Circle(_) => {}
            }
        }
        for n in self.settled.closures_with(&reads) {
            let first = self.known.partition_point(|k| k.0 < n);
            again.extend(self.known[first..].iter().take_while(|k| k.0 == n).map(|k| k.1));
        }
        again.retain(|d| p.body(*d).is_some());
        again.sort_unstable();
        again.dedup();
        if orders.iter().map(|i| &self.orders[*i as usize]).any(|o| p.impls.contains_key(&o.0) && law::lawful(several.of(o.0), o.0) != o.1) {
            return None;
        }
        let unlawful = if is_reshaped { Some(self.unlawful_now(&several, options)?) } else { None };
        let proofs: Vec<(DefId, Proof)> = prove_each(&several, &again, options, cache, trails).0.into_iter().map(|(d, proof, _)| (d, proof)).collect();
        let mut stats = Stats::default();
        proofs.iter().for_each(|(_, proof)| stats.add(&proof.stats));
        trusted.sort_unstable();
        trusted.dedup();
        let still_asks = |d: DefId| is_own_promise(p, d) && p.body(d).is_some() && may_ask(p, d) && asked(p, d);
        let mut all: Vec<(DefId, Vec<Assumption>)> = self.trusted.iter().filter(|t| trusted.binary_search(&t.0).is_err() && still_asks(t.0)).map(|t| (t.0, t.1.clone())).collect();
        trusted.retain(|d| still_asks(*d));
        all.extend(conditions_each(&several, &trusted).into_iter().map(|(d, c, _)| (d, c.assumed)));
        all.sort_by_key(|t| t.0);
        let trusted = all.into_iter().flat_map(|t| t.1).chain(if p.trusts() { believed(p, &|d| asked(p, d)) } else { vec![] }).collect();
        Some(Redone { proofs, stats, unlawful, trusted })
    }

    fn unlawful_now(&self, several: &Several, options: Options) -> Option<FxHashSet<DefId>> {
        let known: FxHashMap<DefId, bool> = self.orders.iter().map(|o| (o.0, o.1)).collect();
        let mut unlawful = FxHashSet::default();
        let (old, new): (Vec<DefId>, Vec<DefId>) = orders(several.wide, options).partition(|d| known.contains_key(d));
        let new = lawful_orders(several, &new).into_iter().map(|(d, lawful, _)| (d, lawful));
        for (d, _) in old.into_iter().map(|d| (d, known[&d])).chain(new).filter(|(_, lawful)| !lawful) {
            note_types(several.wide.p.impls[&d].ty, &mut unlawful);
        }
        let stays = |d: &&DefId| (d.0 as usize) < self.defs && several.wide.p.adts.contains_key(*d);
        let same = several.wide.p.unlawful.symmetric_difference(&unlawful).find(stays).is_none();
        same.then_some(unlawful)
    }
}

pub struct Proved {
    pub diags: Vec<(DefId, Diag)>,
    pub assumptions: Vec<Assumption>,
    pub stats: Stats,
    pub trusted: Vec<Assumption>,
    pub kept: Kept,
}

pub fn prove_all(p: &mut Program, options: Options, cache: Option<&dyn ProofCache>) -> (Vec<Diag>, Vec<Assumption>, Stats) {
    let Proved { diags, assumptions, stats, .. } = prove_and_keep(p, options, &|_, _| false, cache, None);
    (diags.into_iter().map(|d| d.1).collect(), assumptions, stats)
}

pub fn prove_and_keep(p: &mut Program, options: Options, asked: Asks<'_>, cache: Option<&dyn ProofCache>, trails: Option<&Trails>) -> Proved {
    let work: Vec<DefId> = p.with_bodies_from(options.first).collect();
    let wide = Shared::that_certifies(p, options.check_proofs);
    let several = Several::around(&wide);
    let (results, closures) = prove_each(&several, &work, options, cache, trails);
    trails.into_iter().for_each(|t| t.note_what_is_there(p));
    let mut unlawful = FxHashSet::default();
    let mut found = vec![];
    for (d, lawful, reads) in lawful_orders(&several, &orders(&wide, options).collect::<Vec<_>>()) {
        found.push((d, lawful, reads));
        if !lawful {
            note_types(p.impls[&d].ty, &mut unlawful);
        }
    }
    let asking: Vec<DefId> = if p.trusts() { p.with_bodies().filter(|d| is_own_promise(p, *d) && may_ask(p, *d) && asked(p, *d)).collect() } else { vec![] };
    let trusted: Vec<_> = conditions_each(&several, &asking).into_iter().map(|(d, c, reads)| (d, c.assumed, reads)).collect();
    let assumed = trusted.iter().flat_map(|t| &t.1).copied().chain(if p.trusts() { believed(p, &|d| asked(p, d)) } else { vec![] }).collect();
    let mut kept = Kept { trusted, orders: found, summaries: several.summaries(), circles: several.circles(), closures, ..Kept::default() };
    let worked_out = wide.values.get().map_or(vec![], |v| v.take_worked_out());
    p.keep_worked_out(worked_out);
    p.unlawful = unlawful;
    let (mut diags, mut assumptions, mut stats) = (vec![], vec![], Stats::default());
    for (d, r, evidence) in results {
        kept.proofs.push((d, evidence.reads));
        kept.known.extend(evidence.around.map(|node| (node, d)));
        diags.extend(r.diags.into_iter().map(|x| (d, x)));
        assumptions.extend(r.assumptions);
        stats.add(&r.stats);
        if let Some(b) = p.bodies[d].as_mut() {
            b.facts = r.facts;
        }
        if let (Some(l), Some(slot)) = (r.law, p.laws.get_mut(&d)) {
            *slot = l;
        }
    }
    Proved { diags, assumptions, stats, trusted: assumed, kept }
}
