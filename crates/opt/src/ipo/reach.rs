use super::graph::{GLOBAL, Links, Order};
use dream_base::BitSet;
use dream_ir::*;

pub fn reachable<'l>(m: &Module, order: Option<&Order>, also: impl Iterator<Item = FuncId>, links: impl Fn(FuncId) -> Links<'l>) -> BitSet {
    let nf = m.decls.len();
    let mut seen = BitSet::new(nf + m.globals.len());
    let all = || order.map_or_else(|| m.decls.ids().collect(), |o| o.functions.clone());
    let mut work: Vec<usize> = all().into_iter().filter(|f| m.decls[*f].attrs.export || m.entry == Some(*f)).map(|f| f.0 as usize).collect();
    if work.is_empty() {
        work = all().into_iter().map(|f| f.0 as usize).collect();
    }
    work.extend(also.map(|f| f.0 as usize));
    work.iter().for_each(|i| {
        seen.insert(*i);
    });
    while let Some(i) = work.pop() {
        let mut visit = |k: usize| {
            if seen.insert(k) {
                work.push(k);
            }
        };
        if i >= nf {
            for (_, s, _) in &m.globals.raw[i - nf].relocs {
                visit(match s {
                    Sym::Func(f) => f.0 as usize,
                    Sym::Global(g) => nf + g.0 as usize,
                });
            }
            continue;
        }
        let Links { calls, refs } = links(FuncId(i as u32));
        for &t in calls.iter().chain(refs) {
            visit(if t < GLOBAL { t as usize } else { nf + (t & !GLOBAL) as usize });
        }
    }
    seen
}
