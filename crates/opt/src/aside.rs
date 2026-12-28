use crate::Opts;
use crate::ipo::graph::{GLOBAL, scan};
use dream_base::BitSet;
use dream_ir::*;

pub struct Aside {
    bodies: Vec<(FuncId, Function)>,
    held: Vec<FuncId>,
}

pub fn set_aside(m: &mut Module, opts: &Opts, which: impl Fn(&str) -> bool) -> Option<Aside> {
    if !opts.cpu.has_vectors() {
        m.without_vectors();
    }
    let chosen: Vec<FuncId> = m.decls.iter_enumerated().filter(|(_, d)| which(&d.name)).map(|d| d.0).collect();
    let bodies: Vec<(FuncId, Function)> = chosen.into_iter().filter_map(|f| Some((f, m.bodies[f].take()?))).collect();
    if bodies.is_empty() {
        return None;
    }
    let functions = m.decls.len();
    let mut seen = BitSet::new(functions + m.globals.len());
    let place = |t: u32| if t < GLOBAL { t as usize } else { functions + (t & !GLOBAL) as usize };
    let mut work: Vec<usize> = bodies.iter().flat_map(|(_, f)| {
        let out = scan(f);
        out.calls.into_iter().chain(out.refs).map(place)
    }).collect();
    let mut held = vec![];
    while let Some(i) = work.pop() {
        if !seen.insert(i) {
            continue;
        }
        if i >= functions {
            work.extend(m.globals.raw[i - functions].relocs.iter().map(|(_, s, _)| match s {
                Sym::Func(f) => f.0 as usize,
                Sym::Global(g) => functions + g.0 as usize,
            }));
        } else if !std::mem::replace(&mut m.decls.raw[i].attrs.export, true) {
            held.push(FuncId(i as u32));
        }
    }
    Some(Aside { bodies, held })
}

impl Aside {
    pub fn put_back(self, m: &mut Module) {
        self.held.into_iter().for_each(|g| m.decls[g].attrs.export = false);
        self.bodies.into_iter().for_each(|(f, body)| m.bodies[f] = Some(body));
    }
}
