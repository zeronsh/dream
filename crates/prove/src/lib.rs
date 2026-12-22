pub mod audit;
mod ctx;
mod discharge;
mod exec;
mod infer;
mod keys;
mod law;
pub mod ledger;
mod ops;
mod quick;
pub mod rat;
mod report;
mod shared;
pub mod show;
pub mod smt;
mod spec;
pub mod term;
#[cfg(test)]
mod testing;
mod visit;

use ctx::Why;
use discharge::Engine;
pub use discharge::Stats;
pub use keys::ProofCache;
use dream_base::{Diag, FxHashSet, par::par_map};
use dream_thir::*;
use exec::Exec;
use ops::{Frame, Ops};
pub use shared::Shared;

#[derive(Clone, Copy, Debug, Default)]
pub struct Options {
    pub check_proofs: bool,
    pub optimize: bool,
    pub first: usize,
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
}

fn bounds_of(p: &Program, def: DefId) -> Vec<Bound> {
    p.fns.get(&def).map_or(vec![], |s| s.generics.bounds.clone())
}
fn uses_pointers(b: &Body) -> bool {
    b.exprs.iter().any(|e| matches!(e.ty.kind(), TyKind::Ptr(_)))
}

impl<'p> Prover<'p> {
    pub fn new(sh: &'p Shared<'p>, options: Options) -> Prover<'p> {
        let mut engine = Engine::default();
        engine.certify = options.check_proofs;
        engine.thorough = options.optimize;
        Prover { ops: Ops::new(sh), engine }
    }

    pub fn prove(&mut self, def: DefId) -> Proof {
        let sh = self.ops.sh;
        let Some(body) = sh.p.body(def) else { return Proof::default() };
        self.ops.reset(bounds_of(sh.p, def), sh.is_std(def) && uses_pointers(body));
        self.engine.reset();
        self.engine.stats = Stats::default();
        if sh.p.defs[def].kind == DefKind::Law {
            return self.law(def, body);
        }
        let mut out = Proof { facts: vec![0; body.exprs.len()], ..Proof::default() };
        if body.value.0.is_none() || sh.p.fns.get(&def).is_some_and(|s| matches!(s.flavor, FnFlavor::Comptime | FnFlavor::Macro)) {
            return out;
        }
        if sh.p.fns.get(&def).is_some_and(|s| s.flavor == FnFlavor::Ghost) {
            self.ghost(def, body, &mut out);
            return out;
        }
        let mut x = Exec::new(&mut self.ops, Frame::new(def, body, &[]));
        x.run();
        let Exec { tree, mut loops, obligations, expected, scenes, assumptions, .. } = x;
        out.assumptions = assumptions;
        let failures = self.engine.run(&mut self.ops, &tree, &mut loops, &obligations, &expected, &mut out.facts);
        for f in failures {
            if let Why::Assert(e) = f.obligation.why
                && report::checkable(sh, body, e)
            {
                continue;
            }
            out.diags.push(report::diagnose(&mut self.ops, def, body, &f, &scenes));
        }
        out.stats = self.engine.stats;
        out
    }
    fn ghost(&mut self, def: DefId, body: &'p Body, out: &mut Proof) {
        let sh = self.ops.sh;
        if sh.info(def).recursive && !law::terminates(sh, def) {
            let span = sh.p.defs[def].span;
            out.diags.push(Diag::error("E0705", span, format!("cannot prove that `{}` terminates", sh.p.defs[def].name)).note("some argument must get smaller in every recursive call: an integer that stays at or above 0, a sequence, or a part of a value"));
            return;
        }
        if body.ensures.is_empty() {
            return;
        }
        let mut x = Exec::new(&mut self.ops, Frame::new(def, body, &[]));
        x.ghost();
        let Exec { tree, mut loops, obligations, expected, scenes, .. } = x;
        for f in self.engine.run(&mut self.ops, &tree, &mut loops, &obligations, &expected, &mut out.facts) {
            out.diags.push(report::diagnose(&mut self.ops, def, body, &f, &scenes));
        }
    }
    fn law(&mut self, def: DefId, body: &'p Body) -> Proof {
        let mut out = Proof { facts: vec![0; body.exprs.len()], ..Proof::default() };
        let sh = self.ops.sh;
        let uses = law::law_uses(body);
        let circular = uses.iter().any(|u| *u == def || law::uses_law(sh, *u, def));
        if circular {
            out.diags.push(Diag::error("E0707", sh.p.defs[def].span, "this law is used in its own proof"));
        } else {
            let (failures, shapes, scenes, assumptions) = law::prove_law(&mut self.ops, &mut self.engine, def);
            out.diags.extend(failures.iter().map(|f| report::diagnose(&mut self.ops, def, body, f, &scenes)));
            out.assumptions = assumptions;
            if out.diags.is_empty() {
                out.law = Some(Law { proven: true, shapes });
            }
        }
        out.law.get_or_insert(Law { proven: false, shapes: vec![] });
        out.stats = self.engine.stats;
        out
    }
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
            let (kind, d) = match *s {
                LawShape::Associative(d) => (0, d),
                LawShape::Commutative(d) => (1, d),
                LawShape::LeftIdentity(d) => (2, d),
                LawShape::RightIdentity(d) => (3, d),
                LawShape::Idempotent(d) => (4, d),
            };
            out.push(kind);
            out.extend((mentions.iter().position(|m| *m == d)? as u32).to_le_bytes());
        }
        out.extend(&self.facts);
        Some(out)
    }
    fn decode(data: &[u8], mentions: &[DefId], exprs: usize) -> Option<Proof> {
        let (count, mut data) = data.split_first()?;
        let mut shapes = vec![];
        for _ in 1..*count {
            let (shape, rest) = data.split_at_checked(5)?;
            let d = *mentions.get(u32::from_le_bytes(shape[1..].try_into().ok()?) as usize)?;
            shapes.push([LawShape::Associative, LawShape::Commutative, LawShape::LeftIdentity, LawShape::RightIdentity, LawShape::Idempotent].get(shape[0] as usize)?(d));
            data = rest;
        }
        (data.len() == exprs).then(|| Proof { facts: data.to_vec(), law: (*count > 0).then_some(Law { proven: true, shapes }), ..Proof::default() })
    }
}

pub fn prove_all(p: &mut Program, options: Options, cache: Option<&dyn ProofCache>) -> (Vec<Diag>, Vec<Assumption>, Stats) {
    let work: Vec<DefId> = p.bodies.iter_enumerated().skip(options.first).filter(|b| b.1.is_some()).map(|b| b.0).collect();
    let sh = Shared::new(p);
    let work: Vec<DefId> = work.into_iter().filter(|d| options.optimize || !sh.is_std(*d) && sh.owes_proof(*d)).collect();
    let cache = cache.filter(|_| !options.check_proofs && !work.is_empty());
    let keys = cache.map_or(vec![], |_| keys::keys(&sh, &work, options.optimize as u64));
    let known = |prover: &mut Prover, i: usize| {
        let d = work[i];
        let Some(cache) = cache else { return prover.prove(d) };
        let (key, mentions) = &keys[i];
        if let Some(proof) = cache.get(*key).and_then(|data| Proof::decode(&data, mentions, p.body(d)?.exprs.len())) {
            return proof;
        }
        let proof = prover.prove(d);
        if let Some(data) = proof.encode(mentions) {
            cache.put(*key, &data);
        }
        proof
    };
    let chunk = 16;
    let results = par_map(work.len().div_ceil(chunk), 1, |i| {
        let mut prover = Prover::new(&sh, options);
        (i * chunk..work.len().min((i + 1) * chunk)).map(|i| (work[i], known(&mut prover, i))).collect::<Vec<_>>()
    });
    let mut unlawful = FxHashSet::default();
    for (d, i) in p.impls.iter() {
        if d.0 as usize >= options.first
            && !sh.is_std(*d)
            && matches!(i.of, ImplOf::Trait(t) if [sh.ids.ord, sh.ids.eq].contains(&t.def))
            && !law::lawful(&sh, *d)
        {
            i.ty.any(&mut |t| {
                if let TyKind::Adt(d, _) = t.kind() {
                    unlawful.insert(d);
                }
                false
            });
        }
    }
    drop(sh);
    p.unlawful = unlawful;
    let (mut diags, mut assumptions, mut stats) = (vec![], vec![], Stats::default());
    for (d, r) in results.into_iter().flatten() {
        diags.extend(r.diags);
        assumptions.extend(r.assumptions);
        stats.add(&r.stats);
        if let Some(b) = p.bodies[d].as_mut() {
            b.facts = r.facts;
        }
        if let (Some(l), Some(slot)) = (r.law, p.laws.get_mut(&d)) {
            *slot = l;
        }
    }
    (diags, assumptions, stats)
}
