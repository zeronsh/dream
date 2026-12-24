pub mod audit;
mod ctx;
mod discharge;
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
pub mod rat;
mod report;
mod shared;
pub mod show;
pub mod smt;
mod spec;
pub mod term;
mod unseen;
#[cfg(test)]
mod testing;
mod valid;
pub mod visit;
mod words;

use ctx::{Obligation, Why};
use discharge::{Engine, Ground};
pub use discharge::Stats;
pub use keys::{ProofCache, rest_on};
use dream_base::{Diag, Span, FxHashMap, FxHashSet, Hash128, par::par_map};
use dream_thir::reads::{Read, Reads, What, separately};
use dream_thir::*;
use exec::{Exec, model_of};
use std::collections::BTreeMap;
use memory::Asked;
use ops::{Frame, Ops};
pub use on_demand::OnDemand;
pub use shared::{FnInfo, Shared};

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
}

pub struct Prover<'p> {
    ops: Ops<'p>,
    engine: Engine,
    owes_values: bool,
}

fn bounds_of(p: &Program, def: DefId) -> Vec<Bound> {
    p.fns.get(&def).map_or(vec![], |s| s.generics.bounds.clone())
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

impl<'p> Prover<'p> {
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
        self.owes_values = false;
        let mut out = self.reason(def);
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
        let sh = self.ops.sh;
        let Some(body) = sh.p.body(def) else { return Proof::default() };
        let wrong = [acting(sh, def, body), relying(sh, def, body)].concat();
        if !wrong.is_empty() {
            return Proof { facts: vec![0; body.exprs.len()], diags: wrong, ..Proof::default() };
        }
        self.ops.reset(bounds_of(sh.p, def), (sh.is_std(def) || sh.p.is_trusted(def)) && uses_pointers(body));
        self.ops.home = Some(sh.p.module_of(def));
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
        }
        let mut x = Exec::new(&mut self.ops, frame);
        x.run();
        let Exec { tree, mut loops, obligations, expected, scenes, assumptions, believed, .. } = x;
        out.assumptions = assumptions;
        self.engine.testable = obligations.iter().filter_map(|o| if let Why::Assert(e) = o.why { report::checkable(sh, body, e).then_some(e) } else { None }).collect();
        let failures = self.engine.run(&mut self.ops, &tree, &mut loops, &obligations, &expected, &mut out.facts);
        out.stats = self.engine.stats;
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
        let bounds = bounds_of(sh.p, def);
        let open = promising_params(sh.p, &bounds);
        if open.is_empty() {
            return false;
        }
        let raw = self.ops.raw;
        self.ops.reset(bounds, raw);
        self.ops.home = Some(sh.p.module_of(def));
        self.ops.lawless = open;
        self.engine.reset();
        let mut frame = Frame::new(def, body, &[]);
        if raw {
            frame.lent_out = self.ops.lent_out(&frame);
        }
        let mut x = Exec::new(&mut self.ops, frame);
        x.run();
        let Exec { tree, mut loops, obligations, expected, .. } = x;
        if self.ops.partly_lawless {
            return true;
        }
        let matters = |o: &Obligation| match o.why {
            Why::Valid { .. } | Why::Entry(_) | Why::Preserved(_) | Why::Unsupported(..) | Why::Handled { .. } => true,
            Why::Assert(e) => !report::checkable(sh, body, e),
            _ => false,
        };
        self.engine.until_one_fails = Some(obligations.iter().map(matters).collect());
        let failures = self.engine.run(&mut self.ops, &tree, &mut loops, &obligations, &expected, &mut vec![0; body.exprs.len()]);
        if self.engine.certify {
            self.decide(def, &mut Proof::default());
        }
        self.ops.partly_lawless || !failures.is_empty()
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
        if sh.info(def).recursive && !law::terminates(sh, def) {
            let span = sh.p.defs[def].span;
            out.diags.push(Diag::error("E0705", span, format!("cannot prove that `{}` terminates", sh.p.defs[def].name)).note("some argument must get smaller in every recursive call: an integer that stays at or above 0, the distance from an index to the end of a list, a sequence, or a part of a value; functions that call each other are looked at together"));
            return;
        }
        let proves = !body.ensures.is_empty() || body.stmts.raw.iter().any(|s| matches!(s.kind, StmtKind::Assert { .. }));
        if !proves && !(sh.speaks_of_parts(body) && shared::simple(body, body.value.0, true)) {
            return;
        }
        if !shared::simple(body, body.value.0, true) {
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
        if sh.family(def).contains(&def) {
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
        let mut x = Exec::new(&mut self.ops, Frame::new(def, body, &[]));
        x.run();
        let Exec { tree, mut loops, mut obligations, asked, .. } = x;
        obligations.iter_mut().filter(|o| !matches!(o.why, Why::Raw(_))).for_each(|o| o.goal = term::Arena::TRUE);
        let mut facts = vec![0; body.exprs.len()];
        let failures = self.engine.run(&mut self.ops, &tree, &mut loops, &obligations, &[], &mut facts);
        let mut open = vec![false; asked.len()];
        for f in failures {
            if let Why::Raw(i) = f.obligation.why {
                open[i as usize] = true;
                #[cfg(test)]
                if std::env::var_os("PROVE_OPEN").is_some() {
                    println!("OPEN {} {}\n   {}", asked[i as usize].what, sh.p.path(def), self.ops.said(f.obligation.goal, 9));
                }
            }
        }
        let mut sites: FxHashMap<_, usize> = FxHashMap::default();
        let mut all: Vec<(&Asked, bool)> = vec![];
        for (a, open) in asked.iter().zip(open) {
            let at = *sites.entry((a.by, a.span, &a.what)).or_insert(all.len());
            match all.get_mut(at) {
                Some(x) => x.1 |= open,
                None => all.push((a, open)),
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
    let own = |d: DefId| p.is_trusted(d) && !p.is_std(d) && asked(d);
    let mut all = conditions(p, own);
    believe_marked(p, own, &mut all);
    let mut called: Vec<DefId> = p.of_c().map(|f| f.0).filter(|d| p.is_trusted(*d) && believes_c(p, *d)).collect();
    called.sort();
    all.assumed.extend(called.into_iter().filter(|d| asked(*d)).map(|owner| Assumption { span: p.defs[owner].span, owner, what: dream_base::Symbol::intern("C passes what the parameters say"), raw: true, outside: Some(p.defs[owner].name) }));
    all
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
    let marks = |d: DefId| [(p.defs[d].shared && !memory::guard::shares_by_rules(p, d), "several threads may use it at once"), (p.defs[d].exclusive, "it changes only through mut")];
    let mut marked: Vec<DefId> = p.adts.keys().copied().filter(|d| marks(*d).iter().any(|m| m.0) && own(*d)).collect();
    marked.sort();
    for owner in marked {
        let said = marks(owner).into_iter().filter(|m| m.0);
        all.assumed.extend(said.map(|m| Assumption { span: p.defs[owner].span, owner, what: dream_base::Symbol::intern(m.1), raw: true, outside: None }));
    }
}
pub fn conditions(p: &Program, of: impl Fn(DefId) -> bool) -> Conditions {
    let sh = Shared::new(p);
    let work: Vec<DefId> = p.with_bodies().filter(|d| of(*d) && p.contract(*d).is_some_and(|b| b.value.0.is_some())).collect();
    let normal = |d: &DefId| p.fns.get(d).is_none_or(|s| s.flavor == FnFlavor::Normal) && matches!(p.defs[*d].kind, DefKind::Fn);
    let work: Vec<DefId> = work.into_iter().filter(normal).filter(|d| sh.touches_memory(*d, p.body(*d).unwrap())).collect();
    let parts = par_map(work.len(), 1, |i| {
        let mut prover = Prover::new(&sh, Options { optimize: true, ..Options::default() });
        let mut out = Conditions::default();
        prover.conditions(work[i], p.body(work[i]).unwrap(), &mut out);
        out
    });
    parts.into_iter().fold(Conditions::default(), |mut all, x| {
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
        (data.len() == exprs).then(|| Proof { facts: data.to_vec(), law: (*count > 0).then_some(Law { proven: true, sampled: false, shapes }), ..Proof::default() })
    }
}

const GROUP: usize = 16;
const LARGE: usize = 400;

fn expected_work(p: &Program, def: DefId) -> usize {
    let Some(b) = p.body(def) else { return 0 };
    let promised = |e: &Expr| match e.kind {
        ExprKind::Call { callee: Callee::Fn { def, .. }, .. } => p.body(def).and_then(|c| c.requires.iter().chain(&c.ensures).max()).map_or(0, |last| last.0 as usize + 1),
        _ => 0,
    };
    b.exprs.len() + b.exprs.raw.iter().map(promised).sum::<usize>()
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

pub fn prove_each<'p>(sh: &'p Shared<'p>, defs: &[DefId], options: Options, cache: Option<&dyn ProofCache>) -> (Vec<(DefId, Proof, Evidence)>, keys::Closures) {
    let owed = par_map(defs.len(), 256, |i| if sh.is_std(defs[i]) { options.optimize && (!options.std_when_asked || sh.p.laws.contains_key(&defs[i])) } else { options.optimize || sh.owes_proof(defs[i]) });
    let work: Vec<DefId> = defs.iter().zip(owed).filter(|(_, owed)| *owed).map(|(d, _)| *d).collect();
    let cache = cache.filter(|_| !options.check_proofs && !work.is_empty());
    let (keys, closures) = cache.map_or_else(Default::default, |_| separately(|| keys::keys(sh, &work, options.optimize as u64)).0);
    let groups = large_first(&work.iter().map(|d| expected_work(sh.p, *d)).collect::<Vec<_>>());
    let known = |prover: &mut Prover<'p>, i: usize| {
        let d = work[i];
        if keys::rests_on_what_is_left_out(sh, d) {
            return (Proof { facts: vec![0; sh.p.body(d).map_or(0, |b| b.exprs.len())], ..Proof::default() }, None);
        }
        let Some(cache) = cache else { return (prover.prove(d), None) };
        let key = &keys[i];
        if let Some(proof) = cache.get(key.hash).and_then(|data| Proof::decode(&data, &key.mentions, sh.p.body(d)?.exprs.len())) {
            return (proof, Some(key.node));
        }
        let proof = prover.prove(d);
        if let Some(data) = proof.encode(&key.mentions) {
            cache.put(key.hash, &data);
        }
        (proof, None)
    };
    let results = par_map(groups.len(), 1, |g| {
        let mut prover = Prover::new(sh, options);
        let one = |&i: &usize| {
            let ((proof, closure), reads) = separately(|| known(&mut prover, i));
            (i, (work[i], proof, closure.map_or(Evidence::Read(reads), Evidence::Closure)))
        };
        groups[g].iter().map(one).collect::<Vec<_>>()
    });
    let mut results: Vec<_> = results.into_iter().flatten().collect();
    results.sort_unstable_by_key(|r| r.0);
    (results.into_iter().map(|r| r.1).collect(), closures)
}

pub enum Evidence {
    Read(Reads),
    Closure(keys::Node),
}

#[derive(Default)]
pub struct Kept {
    proofs: Vec<(DefId, Reads)>,
    known: Vec<(keys::Node, DefId)>,
    closures: keys::Closures,
    orders: Vec<(DefId, bool, Reads)>,
    summaries: Vec<(DefId, FnInfo, Reads)>,
    deeds: Vec<(DefId, Hash128)>,
    dependents: Vec<(Read, Dependent)>,
    settled: keys::Settled,
    rare: (bool, bool),
    defs: usize,
}

fn orders<'s>(sh: &'s Shared, options: Options) -> impl Iterator<Item = DefId> + 's {
    let of_order = |i: &ImplOf| matches!(i, ImplOf::Trait(t) if [sh.ids.ord, sh.ids.eq].contains(&t.def));
    sh.p.impls.iter_from(if options.first >= sh.p.library.defs { sh.p.library.impls } else { 0 }).filter(move |(d, i)| d.0 as usize >= options.first && !sh.is_std(**d) && of_order(&i.of)).map(|(d, _)| *d)
}

fn lawful_orders<'p>(sh: &'p Shared<'p>, all: &[DefId]) -> Vec<(DefId, bool, Reads)> {
    par_map(all.len(), 1, |i| {
        let (lawful, reads) = separately(|| law::lawful(sh, all[i]));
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
}

pub struct Redone {
    pub proofs: Vec<(DefId, Proof)>,
    pub stats: Stats,
    pub unlawful: Option<FxHashSet<DefId>>,
}

impl Kept {
    pub fn settle(&mut self, p: &Program) {
        self.defs = p.defs.len();
        self.rare = Shared::new(p).rare();
        self.settled = keys::Settled::new(p, std::mem::take(&mut self.closures));
        self.known.sort_unstable();
        let mut all: Vec<(Read, Dependent)> = vec![];
        let mut add = |reads: &[Read], d: Dependent| all.extend(reads.iter().map(|r| (*r, d)));
        std::mem::take(&mut self.proofs).iter().for_each(|(d, reads)| add(reads, Dependent::Proof(*d)));
        self.orders.iter().enumerate().for_each(|(i, o)| add(&o.2, Dependent::Order(i as u32)));
        self.summaries.iter().enumerate().for_each(|(i, s)| add(&s.2, Dependent::Summary(i as u32)));
        all.sort_unstable();
        self.dependents = all;
        let seen = self.summaries.iter().flat_map(|s| &s.2).filter_map(|r| if let What::Body(d) = r.what() { Some(d) } else { None });
        let mut seen: Vec<DefId> = seen.collect();
        seen.sort_unstable();
        seen.dedup();
        self.deeds = seen.into_iter().filter_map(|d| Some((d, shared::deeds(p, p.body(d)?)))).collect();
    }
    fn on(&self, r: Read) -> impl Iterator<Item = Dependent> {
        let first = self.dependents.partition_point(|d| d.0 < r);
        self.dependents[first..].iter().take_while(move |d| d.0 == r).map(|d| d.1)
    }

    pub fn redo<'p>(&'p self, p: &'p Program, changed: &[DefId], reshaped: Option<&[DefId]>, options: Options, cache: Option<&dyn ProofCache>) -> Option<Redone> {
        let is_reshaped = reshaped.is_some();
        let around: Vec<Read> = reshaped.into_iter().flatten().map(|d| Read::around(*d)).collect();
        let mut reads: Vec<Read> = changed.iter().map(|d| Read::body(*d)).chain(around.iter().copied()).collect();
        let summaries_on = |r: Read| self.on(r).filter_map(|d| if let Dependent::Summary(i) = d { Some(i) } else { None });
        let does_the_same = |d: DefId| !is_reshaped && self.deeds.binary_search_by_key(&d, |x| x.0).is_ok_and(|i| p.body(d).is_some_and(|b| shared::deeds(p, b) == self.deeds[i].1));
        let mut touched: FxHashSet<u32> = FxHashSet::default();
        for d in changed {
            let is_same = does_the_same(*d);
            touched.extend(summaries_on(Read::body(*d)).filter(|i| !is_same || self.summaries[*i as usize].0 == *d));
        }
        touched.extend(around.iter().flat_map(|r| summaries_on(*r)));
        let (sh, summaries) = loop {
            let sh = Shared::after(p, shared::Before { summaries: &self.summaries, touched: touched.clone(), settled: (!is_reshaped).then_some(&self.settled) });
            let differs = |i: &u32| sh.info(self.summaries[*i as usize].0) != self.summaries[*i as usize].1;
            let new: Vec<Read> = touched.iter().filter(|i| differs(i)).map(|i| Read::summary(self.summaries[*i as usize].0)).collect();
            let known = touched.len();
            touched.extend(new.iter().flat_map(|r| summaries_on(*r)));
            if touched.len() == known {
                break (sh, new);
            }
        };
        if is_reshaped && self.rare != sh.rare() {
            return None;
        }
        reads.extend(summaries);
        let mut again: Vec<DefId> = changed.to_vec();
        let mut orders: FxHashSet<u32> = FxHashSet::default();
        for d in reads.iter().flat_map(|r| self.on(*r)) {
            match d {
                Dependent::Proof(d) => again.push(d),
                Dependent::Order(i) => _ = orders.insert(i),
                Dependent::Summary(_) => {}
            }
        }
        for n in self.settled.closures_with(&reads) {
            let first = self.known.partition_point(|k| k.0 < n);
            again.extend(self.known[first..].iter().take_while(|k| k.0 == n).map(|k| k.1));
        }
        again.retain(|d| p.body(*d).is_some());
        again.sort_unstable();
        again.dedup();
        if orders.iter().map(|i| &self.orders[*i as usize]).any(|o| p.impls.contains_key(&o.0) && law::lawful(&sh, o.0) != o.1) {
            return None;
        }
        let unlawful = if is_reshaped { Some(self.unlawful_now(&sh, options)?) } else { None };
        let proofs: Vec<(DefId, Proof)> = prove_each(&sh, &again, options, cache).0.into_iter().map(|(d, proof, _)| (d, proof)).collect();
        let mut stats = Stats::default();
        proofs.iter().for_each(|(_, proof)| stats.add(&proof.stats));
        Some(Redone { proofs, stats, unlawful })
    }

    fn unlawful_now(&self, sh: &Shared, options: Options) -> Option<FxHashSet<DefId>> {
        let known: FxHashMap<DefId, bool> = self.orders.iter().map(|o| (o.0, o.1)).collect();
        let mut unlawful = FxHashSet::default();
        let (old, new): (Vec<DefId>, Vec<DefId>) = orders(sh, options).partition(|d| known.contains_key(d));
        let new = lawful_orders(sh, &new).into_iter().map(|(d, lawful, _)| (d, lawful));
        for (d, _) in old.into_iter().map(|d| (d, known[&d])).chain(new).filter(|(_, lawful)| !lawful) {
            note_types(sh.p.impls[&d].ty, &mut unlawful);
        }
        let stays = |d: &&DefId| (d.0 as usize) < self.defs && sh.p.adts.contains_key(*d);
        let same = sh.p.unlawful.symmetric_difference(&unlawful).find(stays).is_none();
        same.then_some(unlawful)
    }
}

pub struct Proved {
    pub diags: Vec<(DefId, Diag)>,
    pub assumptions: Vec<Assumption>,
    pub stats: Stats,
    pub kept: Kept,
}

pub fn prove_all(p: &mut Program, options: Options, cache: Option<&dyn ProofCache>) -> (Vec<Diag>, Vec<Assumption>, Stats) {
    let Proved { diags, assumptions, stats, .. } = prove_and_keep(p, options, cache);
    (diags.into_iter().map(|d| d.1).collect(), assumptions, stats)
}

pub fn prove_and_keep(p: &mut Program, options: Options, cache: Option<&dyn ProofCache>) -> Proved {
    let work: Vec<DefId> = p.with_bodies().filter(|d| d.0 as usize >= options.first).collect();
    let sh = Shared::new(p);
    let (results, closures) = prove_each(&sh, &work, options, cache);
    let mut unlawful = FxHashSet::default();
    let mut found = vec![];
    for (d, lawful, reads) in lawful_orders(&sh, &orders(&sh, options).collect::<Vec<_>>()) {
        found.push((d, lawful, reads));
        if !lawful {
            note_types(p.impls[&d].ty, &mut unlawful);
        }
    }
    let mut kept = Kept { orders: found, summaries: sh.summaries(), closures, ..Kept::default() };
    p.unlawful = unlawful;
    let (mut diags, mut assumptions, mut stats) = (vec![], vec![], Stats::default());
    for (d, r, evidence) in results {
        match evidence {
            Evidence::Read(reads) => kept.proofs.push((d, reads)),
            Evidence::Closure(node) => kept.known.push((node, d)),
        }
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
    Proved { diags, assumptions, stats, kept }
}
