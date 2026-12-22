use crate::alias::{Pointers, Root};
use crate::ipo::summarize::classify;
use crate::pm::{Body, Change, Pass};
use dream_base::{FxHashMap, List};
use dream_ir::*;

pub const TAIL_RECURSION: Pass = Pass { name: "tail-recursion", run: loop_back };
pub const TAIL_CALLS: Pass = Pass { name: "tail-calls", run: form };

const MAX_HOPS: u32 = 3;

struct Site {
    block: Block,
    callee: Callee,
    args: List<Value>,
}

fn hands_back(f: &Function, b: Block, results: &mut FxHashMap<Value, usize>, n: usize, fails: bool, hops: u32) -> bool {
    match f.blocks[b].term {
        Term::Ret(l) if !fails => exactly(f, l, results, n),
        Term::Fail(l) if fails => exactly(f, l, results, n),
        Term::Jump(t) => enters(f, t, 0, results, n, fails, hops),
        _ => false,
    }
}
fn exactly(f: &Function, l: List<Value>, results: &FxHashMap<Value, usize>, n: usize) -> bool {
    l.len() == n && f.vals[l].iter().enumerate().all(|(k, v)| results.get(v) == Some(&k))
}
fn enters(f: &Function, t: Target, lead: usize, results: &mut FxHashMap<Value, usize>, n: usize, fails: bool, hops: u32) -> bool {
    let to = &f.blocks[t.block];
    if hops == 0 || !to.insts.is_empty() {
        return false;
    }
    for k in 0..to.params.len() {
        let result = if k < lead { Some(k) } else { results.get(&f.vals[t.args][k - lead]).copied() };
        match result {
            Some(r) => results.insert(to.params[k], r),
            None => results.remove(&to.params[k]),
        };
    }
    hands_back(f, t.block, results, n, fails, hops - 1)
}

fn site(f: &Function, m: &Module, b: Block) -> Option<Site> {
    let returns_alike = |c: Callee| {
        let s = m.callee_sig(c);
        s.rets == f.sig.rets && s.errs == f.sig.errs
    };
    let bd = &f.blocks[b];
    match bd.term {
        Term::TailCall(callee, args) => Some(Site { block: b, callee, args }),
        Term::Invoke { callee, args, ok, err, .. } => {
            let (rets, errs) = (f.sig.rets.len(), f.sig.errs.as_ref()?.len());
            let tail = returns_alike(callee) && enters(f, ok, rets, &mut FxHashMap::default(), rets, false, MAX_HOPS) && enters(f, err, errs, &mut FxHashMap::default(), errs, true, MAX_HOPS);
            tail.then_some(Site { block: b, callee, args })
        }
        Term::Ret(_) | Term::Jump(_) => {
            let node = &f.insts[*bd.insts.last()?];
            let Inst::Call(callee, args) = node.op else { return None };
            let mut results = node.results().enumerate().map(|(k, v)| (v, k)).collect();
            (returns_alike(callee) && hands_back(f, b, &mut results, node.count as usize, false, MAX_HOPS)).then_some(Site { block: b, callee, args })
        }
        _ => None,
    }
}

fn sites(body: &mut Body, wanted: impl Fn(Callee) -> bool) -> Vec<Site> {
    let cfg = body.cfg();
    let mut found: Vec<Site> = cfg.rpo.iter().filter_map(|b| site(&body.f, body.cx.m, *b)).filter(|s| wanted(s.callee)).collect();
    if !found.is_empty() && !body.f.slots.is_empty() {
        let ptrs = Pointers::compute(&body.f, &cfg, body.cx);
        if body.f.slots.ids().any(|s| ptrs.is_captured(Root::Slot(s))) {
            return vec![];
        }
        found.retain(|s| !body.f.vals[s.args].iter().any(|v| matches!(ptrs.root(*v), Root::Slot(_))));
    }
    found
}

fn leave(f: &mut Function, s: &Site, term: Term) {
    let bd = &mut f.blocks[s.block];
    if matches!(bd.term, Term::Ret(_) | Term::Jump(_)) {
        let call = bd.insts.pop().unwrap();
        bd.term_span = f.spans[call];
    }
    bd.term = term;
}

fn form(body: &mut Body) -> Change {
    let found: Vec<Site> = sites(body, |_| true).into_iter().filter(|s| !matches!(body.f.blocks[s.block].term, Term::TailCall(..))).collect();
    for s in &found {
        leave(&mut body.f, s, Term::TailCall(s.callee, s.args));
    }
    Change::cfg(!found.is_empty())
}

fn loop_back(body: &mut Body) -> Change {
    let id = body.id;
    let found = sites(body, |c| c == Callee::Func(id));
    if found.is_empty() {
        return Change::None;
    }
    let own = &body.f.blocks[Function::ENTRY].params;
    let promised = |k: usize| body.f.sig.params[k].has(Param::NOALIAS | Param::READONLY);
    let changes = |s: &Site| body.f.vals[s.args].iter().zip(own).enumerate().any(|(k, (v, p))| v != p && promised(k));
    if found.iter().any(|s| matches!(body.f.blocks[s.block].term, Term::TailCall(..)) && changes(s)) {
        return Change::None;
    }
    let cfg = body.cfg();
    let ptrs = Pointers::compute(&body.f, &cfg, body.cx);
    classify(&mut body.f, &cfg, &ptrs);
    let f = &mut body.f;
    let context = f.sig.params.iter().position(|p| p.has(Param::CTX));
    let same_context = context.is_some_and(|k| found.iter().all(|s| f.vals[s.args][k] == f.blocks[Function::ENTRY].params[k]));
    let dropped = Mem::INVARIANT | Mem::DEREF | if same_context { 0 } else { Mem::APART };
    f.alias.iter_mut().for_each(|a| a.depth += 1);
    for node in f.insts.iter_mut() {
        if let Inst::Load(.., m) | Inst::Store(.., m) | Inst::MaskLoad(.., m) | Inst::MaskStore(.., m) = &mut node.op {
            m.flags &= !dropped;
        }
    }
    let header = f.add_block();
    let old = f.blocks[Function::ENTRY].params.clone();
    let new: Vec<Value> = old.iter().map(|v| f.add_param(header, f.ty(*v))).collect();
    let entry = &mut f.blocks[Function::ENTRY];
    let (insts, term, span) = (std::mem::take(&mut entry.insts), entry.term, entry.term_span);
    f.blocks[header].insts = insts;
    f.blocks[header].term = term;
    f.blocks[header].term_span = span;
    let renamed = |v: Value| old.iter().position(|o| *o == v).map_or(v, |k| new[k]);
    for b in f.blocks.ids().skip(1) {
        for k in 0..f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[k];
            f.map_operands(i, renamed);
        }
        f.map_term_operands(b, renamed);
    }
    for s in &found {
        let block = if s.block == Function::ENTRY { header } else { s.block };
        leave(f, &Site { block, ..*s }, Term::Jump(Target { block: header, args: s.args }));
    }
    let args = f.vals.extend(old);
    f.blocks[Function::ENTRY].term = Term::Jump(Target { block: header, args });
    Change::Cfg
}
