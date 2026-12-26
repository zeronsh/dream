use crate::shader::{Home, Input, Shader};
use dream_base::{FxHashSet, IndexVec};
use dream_ir::cfg::{Cfg, Loop, Loops};
use dream_ir::{Block, Function, Inst, InstId, Term, Value};

const MOST_ASKED: usize = 2;

#[derive(Default)]
pub struct Alike {
    pub told_apart: FxHashSet<Value>,
    pub read_anew: FxHashSet<InstId>,
}

pub fn alike(s: &Shader) -> Alike {
    let f = s.f;
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    let mut out = Alike::default();
    if loops.loops.is_empty() {
        return out;
    }
    let differs = differing(s, &cfg);
    for l in loops.loops.iter() {
        let own = || l.blocks.iter().flat_map(|b| &f.blocks[*b].insts);
        for &i in own() {
            if let Inst::Load(_, p, ..) = f.insts[i].op
                && !differs[p]
                && let Some(h) = home(s, p).filter(|h| !s.is_shared(*h))
                && own().any(|i| changes(s, *i) == Some(h))
            {
                out.read_anew.insert(i);
            }
        }
        let ends: Vec<Value> = l.blocks.iter().filter_map(|b| ends(f, l, *b)).collect();
        let is_deep = l.parent.is_some();
        if !ends.iter().any(|c| differs[*c]) && (is_deep && l.blocks.iter().any(|b| is_changed_by_all(s, &differs, l, *b)) || is_left_with_two(f, &differs, l) || moves_its_own(s, l) || chooses_for_all(f, &differs, l)) {
            out.told_apart.extend(ends);
        }
    }
    out
}

fn differing(s: &Shader, cfg: &Cfg) -> IndexVec<Value, bool> {
    let f = s.f;
    let mut differs = IndexVec::from_elem(false, f.values.len());
    for (v, i) in f.blocks[Function::ENTRY].params.iter().zip(&s.face.inputs) {
        differs[*v] = !matches!(i, Input::Buffer { .. } | Input::Given | Input::Lent(_) | Input::Picture { .. } | Input::Shadow { .. } | Input::Numbers { .. } | Input::Canvas { .. });
    }
    let mut again = true;
    while again {
        again = false;
        let mut set = |differs: &mut IndexVec<Value, bool>, v: Value| again |= !std::mem::replace(&mut differs[v], true);
        for &b in &cfg.rpo {
            for &i in &f.blocks[b].insts {
                let mut any = false;
                f.operands(&f.insts[i].op, |v| any |= differs[v]);
                if any {
                    f.insts[i].results().for_each(|v| set(&mut differs, v));
                }
            }
            for (p, a) in s.moves(b) {
                if differs[a] {
                    set(&mut differs, p);
                }
            }
        }
    }
    differs
}

fn home(s: &Shader, p: Value) -> Option<Home> {
    s.at[p].as_ref().map(|at| at.home).filter(|h| matches!(h, Home::Buffer(_)))
}

fn changes(s: &Shader, i: InstId) -> Option<Home> {
    match s.f.insts[i].op {
        Inst::Store(_, p, ..) => home(s, p),
        _ => puts_to(s, i),
    }
}

fn puts_to(s: &Shader, i: InstId) -> Option<Home> {
    let Inst::Call(_, args) = s.f.insts[i].op else { return None };
    s.puts(&s.f.insts[i].op).and_then(|_| s.at_start(s.f.vals[args][0]))
}

fn is_changed_by_all(s: &Shader, differs: &IndexVec<Value, bool>, l: &Loop, b: Block) -> bool {
    let f = s.f;
    f.blocks[b].insts.iter().any(|&i| {
        let to = match f.insts[i].op {
            Inst::Store(_, p, ..) if !differs[p] => home(s, p),
            Inst::Call(_, args) if s.puts(&f.insts[i].op).is_some() && !differs[f.vals[args][1]] => puts_to(s, i),
            _ => None,
        };
        let reads = |i: InstId| matches!(f.insts[i].op, Inst::Load(_, p, ..) if home(s, p) == to);
        to.is_some() && l.blocks.iter().flat_map(|b| &f.blocks[*b].insts).any(|i| reads(*i))
    })
}

fn moves_its_own(s: &Shader, l: &Loop) -> bool {
    let f = s.f;
    let own = |p: Value| s.at[p].as_ref().map(|at| at.home).filter(|h| matches!(h, Home::Slot(_)));
    let insts = || l.blocks.iter().flat_map(|b| &f.blocks[*b].insts).map(|i| f.insts[*i].op);
    let read: FxHashSet<Home> = insts().filter_map(|op| if let Inst::Load(_, p, ..) = op { own(p) } else { None }).collect();
    insts().any(|op| match op {
        Inst::Store(_, p, ..) => own(p).is_some_and(|h| read.contains(&h)),
        Inst::Call(_, args) if s.puts(&op).is_some() => s.at_start(f.vals[args][0]).is_some_and(|h| read.contains(&h)),
        _ => false,
    })
}

fn ends(f: &Function, l: &Loop, b: Block) -> Option<Value> {
    let Term::Br { cond, then, els, .. } = f.blocks[b].term else { return None };
    (l.blocks.contains(&then.block) != l.blocks.contains(&els.block)).then_some(cond)
}

fn is_left_with_two(f: &Function, differs: &IndexVec<Value, bool>, l: &Loop) -> bool {
    let within: FxHashSet<Block> = l.blocks.iter().copied().collect();
    let made: FxHashSet<Value> = l.blocks.iter().flat_map(|b| f.blocks[*b].params.iter().copied().chain(f.blocks[*b].insts.iter().flat_map(|i| f.insts[*i].results()))).collect();
    let mut kept = FxHashSet::default();
    for b in f.blocks.ids().filter(|b| !within.contains(b)) {
        let mut look = |v: Value| {
            if made.contains(&v) && !differs[v] {
                kept.insert(v);
            }
        };
        f.blocks[b].insts.iter().for_each(|i| f.operands(&f.insts[*i].op, &mut look));
        f.term_operands(&f.blocks[b].term, &mut look);
    }
    kept.len() > 1
}

fn chooses_for_all(f: &Function, differs: &IndexVec<Value, bool>, l: &Loop) -> bool {
    let meets = |b: &&Block| **b != l.header && f.blocks[**b].params.iter().any(|v| !differs[*v]);
    let asks = l.blocks.iter().filter(|b| matches!(f.blocks[**b].term, Term::Br { cond, .. } if ends(f, l, **b).is_none() && !differs[cond])).count();
    asks >= MOST_ASKED && l.blocks.iter().any(|b| meets(&b))
}
