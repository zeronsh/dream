use crate::{Options, Prover, Shared};
use dream_base::Slots;
use dream_thir::{Bodies, Body, DefId, Program, Ty};
use dream_thir::reads::separately;
use std::sync::OnceLock;

pub struct OnDemand<'p> {
    p: &'p Program,
    shared: OnceLock<Shared<'p>>,
    facts: Slots<Vec<u8>>,
}

impl<'p> OnDemand<'p> {
    pub fn new(p: &'p Program) -> OnDemand<'p> {
        OnDemand { p, shared: OnceLock::new(), facts: Slots::new(p.defs.len()) }
    }
    fn prove(&self, d: DefId) -> Vec<u8> {
        let sh = self.shared.get_or_init(|| Shared::new(self.p));
        separately(|| Prover::new(sh, Options { optimize: true, ..Options::default() }).prove(d).facts).0
    }
}

impl Bodies for OnDemand<'_> {
    fn body(&self, d: DefId) -> Option<&Body> {
        self.p.body(d)
    }
    fn contract(&self, d: DefId) -> Option<&Body> {
        self.p.contract(d)
    }
    fn is_there(&self, d: DefId) -> bool {
        Bodies::is_there(self.p, d)
    }
    fn hidden(&self, d: DefId) -> Option<Ty> {
        Bodies::hidden(self.p, d)
    }
    fn facts(&self, d: DefId) -> &[u8] {
        match self.p.contract(d) {
            Some(b) if b.facts.is_empty() && self.p.is_std(d) => self.facts.get_or_init(d.0 as usize, || self.prove(d)),
            b => b.map_or(&[], |b| &b.facts),
        }
    }
}
