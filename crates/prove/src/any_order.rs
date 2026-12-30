use crate::law::Asked;
use crate::shared::Shared;
use crate::{Options, Prover, promising_params};
use dream_thir::*;

pub fn is_told_of(sh: &Shared, def: DefId) -> bool {
    let Some(sig) = sh.p.fns.get(&def) else { return false };
    let has_a_proof = |b: &Body| b.value.0.is_some() && (sig.flavor == FnFlavor::Normal || sig.flavor == FnFlavor::Ghost && !sh.info(def).recursive);
    !sh.is_std(def)
        && sig.intrinsic.is_none()
        && !promising_params(sh.p, &sig.generics.bounds).is_empty()
        && sh.contracts(def, &[]).iter().any(|s| !s.body.ensures.is_empty())
        && sh.p.body(def).is_some_and(has_a_proof)
}

pub fn holds<'p>(sh: &'p Shared<'p>, def: DefId) -> bool {
    if !is_told_of(sh, def) {
        return false;
    }
    let sh = sh.as_wide_as_possible(def);
    crate::law::once(&sh.in_any_order, Asked::InAnyOrder, def, || Prover::new(sh, Options { optimize: true, ..Options::default() }).keeps_its_promise_in_any_order(def))
}
