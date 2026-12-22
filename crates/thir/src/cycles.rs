use crate::{Bodies, Ty, TyKind, flags};
use crate::DefId;
use dream_base::FxHashSet;

pub fn iterators_in(bodies: &dyn Bodies, def: DefId) -> Vec<Ty> {
    let Some(body) = bodies.body(def) else { return vec![] };
    let (mut seen, mut found) = (FxHashSet::default(), vec![]);
    let types = body.exprs.iter().map(|e| e.ty).chain(body.locals.iter().map(|l| l.ty));
    for t in types.chain(bodies.hidden(def)).filter(|t| t.has(flags::OPAQUE)) {
        if seen.insert(t) {
            found.push(t);
        }
    }
    found
}

pub fn names_itself(bodies: &dyn Bodies, def: DefId) -> bool {
    let (mut seen, mut left) = (FxHashSet::default(), vec![def]);
    while let Some(d) = left.pop() {
        for t in iterators_in(bodies, d) {
            let mut found = false;
            t.any(&mut |x| {
                if let TyKind::Opaque(o, _) = x.kind() {
                    found |= o == def;
                    if seen.insert(o) {
                        left.push(o);
                    }
                }
                false
            });
            if found {
                return true;
            }
        }
    }
    false
}
