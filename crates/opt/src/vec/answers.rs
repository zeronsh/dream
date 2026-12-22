use crate::control::{constant, evaluate};
use crate::edit::Emitter;
use crate::loops::edit::{Subst, push_args, replace_uses};
use crate::loops::known::Known;
use dream_base::FxHashMap;
use dream_ir::*;

const STEPS: u32 = 16;
const MOST_EDGES: usize = 64;

struct Question {
    block: Block,
    asked: Value,
    answers: Vec<(Block, bool)>,
}

pub fn on_edges(f: &mut Function, k: &mut Known) -> bool {
    let (cfg, _) = k.cfg(f);
    let mut memo = FxHashMap::default();
    let mut found = vec![];
    for &b in &cfg.rpo {
        for &i in &f.blocks[b].insts {
            let Inst::Cmp(cc, x, y) = f.insts[i].op else { continue };
            let (Def::Param(at, n), Some(limit)) = (f.values[x].def, constant(f, y)) else { continue };
            let preds = &cfg.preds[at];
            if at == Function::ENTRY || !(2..=MOST_EDGES).contains(&preds.len()) {
                continue;
            }
            let mut answers = vec![];
            let all = preds.iter().all(|&p| {
                let plain = matches!(f.blocks[p].term, Term::Jump(_) | Term::Br { .. } | Term::Switch { .. });
                let mut answer = None;
                let mut same = true;
                f.successors(p, |t| {
                    if t.block == at {
                        let known = f.vals[t.args].get(n as usize).and_then(|v| value(f, *v, STEPS, &mut memo));
                        let is = known.map(|v| crate::fold::cmp(cc, f.ty(x), v, limit));
                        same &= is.is_some() && answer.is_none_or(|a| Some(a) == is);
                        answer = is;
                    }
                });
                answers.extend(answer.filter(|_| !answers.iter().any(|a: &(Block, bool)| a.0 == p)).map(|a| (p, a)));
                plain && same
            });
            if all {
                found.push(Question { block: at, asked: f.insts[i].first, answers });
            }
        }
    }
    if found.is_empty() {
        return false;
    }
    let mut e = Emitter::new(f);
    let truth = [e.constant(Type::B1, 0), e.constant(Type::B1, 1)];
    e.flush_leaves();
    let mut to = Subst::default();
    for q in found {
        let answer = f.add_param(q.block, Type::B1);
        for (p, is) in q.answers {
            push_args(f, p, q.block, &[truth[is as usize]]);
        }
        to.insert(q.asked, answer);
    }
    replace_uses(f, cfg.rpo.iter().copied(), &to);
    k.insts();
    true
}

fn value(f: &Function, v: Value, steps: u32, memo: &mut FxHashMap<Value, Option<u64>>) -> Option<u64> {
    if let Some(known) = memo.get(&v) {
        return *known;
    }
    let known = constant(f, v).or_else(|| {
        let op = f.def_inst(v).filter(|op| steps > 0 && matches!(op, Inst::Bin(..) | Inst::Cast(..)))?;
        let mut parts = vec![];
        f.operands(&op, |o| parts.push(o));
        let mut all = vec![];
        for p in parts {
            all.push((p, value(f, p, steps - 1, memo)));
        }
        evaluate(f, &op, |o| all.iter().find(|a| a.0 == o)?.1)
    });
    memo.insert(v, known);
    known
}
