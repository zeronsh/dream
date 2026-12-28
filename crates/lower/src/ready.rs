use crate::cx::{LangIds, Opts};
use crate::lean::Lean;
use crate::scan::{Info, scan};
use dream_base::FxHashMap;
use dream_base::par::par_map;
use dream_thir::program::Prepared;
use dream_thir::*;
use std::any::Any;
use std::cell::Cell;
use std::sync::Arc;

const NONE: u32 = u32::MAX;

#[derive(Clone, Default, PartialEq)]
pub struct OfStd {
    at: Vec<u32>,
    infos: Vec<Info>,
}
impl OfStd {
    pub(crate) fn of(p: &Program) -> Option<&OfStd> {
        p.library.prepared.as_ref()?.as_any().downcast_ref()
    }
    pub fn count(&self) -> usize {
        self.at.iter().filter(|a| **a != NONE).count()
    }
    #[inline]
    pub(crate) fn info(&self, d: DefId) -> Option<&Info> {
        self.infos.get(*self.at.get(d.0 as usize)? as usize)
    }
}
impl Prepared for OfStd {
    fn as_any(&self) -> &dyn Any {
        self
    }
    fn copied(&self) -> Arc<dyn Prepared> {
        Arc::new(self.clone())
    }
}

fn differs_by_how_it_is_built(b: &Body) -> bool {
    b.stmts.raw.iter().any(|s| matches!(s.kind, StmtKind::Assert { .. } | StmtKind::Assume(_)))
}

fn info_in_every_program(p: &Program, bodies: &Lean, lang: &LangIds, opts: &Opts, d: DefId) -> Option<Info> {
    if differs_by_how_it_is_built(p.body(d)?) {
        return None;
    }
    let asks = Cell::new(false);
    let hands = std::cell::OnceCell::new();
    let hands = || {
        asks.set(true);
        hands.get_or_init(crate::hands::Hands::default)
    };
    let noticed = || {
        asks.set(true);
        Arc::default()
    };
    let texts = |_: &[(dream_borrow::EndsWith, Vec<ExprId>)]| {
        asks.set(true);
        vec![]
    };
    let info = scan(p, bodies, &hands, &noticed, &texts, lang, opts.target, opts.card, d);
    (!asks.get() && !info.asks_for_the_target).then_some(info)
}

pub fn prepared(p: &Program, opts: &Opts) -> OfStd {
    let bodies = Lean::new(p, p, opts);
    let lang = LangIds::load(p);
    let found = par_map(p.defs.len(), 32, |i| info_in_every_program(p, &bodies, &lang, opts, DefId(i as u32)));
    let mut of_std = OfStd::default();
    let mut alike: FxHashMap<[u32; 4], Vec<u32>> = FxHashMap::default();
    for info in found {
        let Some(info) = info else {
            of_std.at.push(NONE);
            continue;
        };
        let known = alike.entry([info.size, info.calls, info.returns, info.loops]).or_default();
        let at = known.iter().copied().find(|i| of_std.infos[*i as usize] == info).unwrap_or_else(|| {
            of_std.infos.push(info);
            known.push(of_std.infos.len() as u32 - 1);
            of_std.infos.len() as u32 - 1
        });
        of_std.at.push(at);
    }
    of_std
}
