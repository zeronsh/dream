use crate::edit::{Emitter, append_args};
use crate::pm::{Body, Change, Pass};
use dream_base::List;
use dream_ir::cfg::Cfg;
use dream_ir::*;

pub const CARRY_KEYS: Pass = Pass { name: "carry-keys", run };

const KEYED: Type = Type::I8.vec(16);

fn is_keyed(o: DigestOp) -> bool {
    matches!(o, DigestOp::AesKeyed | DigestOp::AesKeyedLast | DigestOp::AesUnkeyed | DigestOp::AesUnkeyedLast)
}

fn is_nothing(f: &Function, v: Value) -> bool {
    matches!(f.def_inst(v), Some(Inst::Vconst(_, c)) if f.consts[c].iter().all(|b| *b == 0))
}

fn without_key(f: &Function, i: InstId) -> Option<(DigestOp, Value)> {
    match f.insts[i].op {
        Inst::Digest(o, x, k) if is_keyed(o) && is_nothing(f, k) => Some((o, x)),
        Inst::Digest(o, k, x) if is_keyed(o) && is_nothing(f, k) => Some((o, x)),
        _ => None,
    }
}

struct Carried {
    param: Value,
    states: Vec<Value>,
    keys: Vec<Option<Value>>,
}

fn arriving(f: &Function, cfg: &Cfg, b: Block) -> Option<Vec<List<Value>>> {
    let preds = &cfg.preds[b];
    preds
        .iter()
        .map(|p| match f.blocks[*p].term {
            Term::Jump(t) => Some(t.args),
            Term::Br { then, els, .. } if then.block != els.block => Some(if then.block == b { then.args } else { els.args }),
            _ => None,
        })
        .collect()
}

pub fn has_rounds(f: &Function) -> bool {
    f.insts.iter().any(|i| matches!(i.op, Inst::Digest(o, ..) if is_keyed(o)))
}

fn run(body: &mut Body) -> Change {
    let cfg = body.cfg();
    let f = &mut body.f;
    let mut uses = vec![0u32; f.values.len()];
    let mut absorbed = vec![0u32; f.values.len()];
    for &b in &cfg.rpo {
        for &i in &f.blocks[b].insts {
            f.operands(&f.insts[i].op, |v| uses[v.0 as usize] += 1);
            if let Some((_, x)) = without_key(f, i) {
                absorbed[x.0 as usize] += 1;
            }
        }
        f.term_operands(&f.blocks[b].term, |v| uses[v.0 as usize] += 1);
    }
    let mut key_of = vec![Value::NONE; f.values.len()];
    let mut state_of = vec![Value::NONE; f.values.len()];
    let mut nothing = None;
    for &b in &cfg.rpo {
        let Some(edges) = (b != Function::ENTRY).then(|| arriving(f, &cfg, b)).flatten() else { continue };
        let mut found: Vec<Carried> = vec![];
        for (at, &param) in f.blocks[b].params.iter().enumerate() {
            if f.ty(param) != KEYED || absorbed[param.0 as usize] == 0 || absorbed[param.0 as usize] != uses[param.0 as usize] {
                continue;
            }
            let parts = |v: Value| match f.def_inst(v) {
                Some(Inst::Bin(BinOp::Xor, x, k)) => {
                    let is_state = |v: Value| matches!(f.def_inst(v), Some(Inst::Digest(o, ..)) if is_keyed(o));
                    if is_state(k) || !is_state(x) && uses[k.0 as usize] < uses[x.0 as usize] { (k, Some(x)) } else { (x, Some(k)) }
                }
                _ => (v, None),
            };
            let (states, keys): (Vec<Value>, Vec<Option<Value>>) = edges.iter().map(|args| parts(f.vals[*args][at])).unzip();
            if keys.iter().any(Option::is_some) {
                found.push(Carried { param, states, keys });
            }
        }
        if found.is_empty() {
            continue;
        }
        let mut distinct: Vec<(Vec<Option<Value>>, Value)> = vec![];
        let mut added: Vec<Vec<Value>> = vec![vec![]; edges.len()];
        for c in found {
            let state = f.add_param(b, KEYED);
            added.iter_mut().zip(&c.states).for_each(|(a, s)| a.push(*s));
            let known = distinct.iter().find(|d| d.0 == c.keys).map(|d| d.1);
            let key = known.unwrap_or_else(|| {
                let key = f.add_param(b, KEYED);
                for (a, k) in added.iter_mut().zip(&c.keys) {
                    a.push(k.unwrap_or_else(|| {
                        *nothing.get_or_insert_with(|| {
                            let mut e = Emitter::new(f);
                            let zero = e.constant(KEYED, 0);
                            e.flush_leaves();
                            zero
                        })
                    }));
                }
                distinct.push((c.keys, key));
                key
            });
            (state_of[c.param.0 as usize], key_of[c.param.0 as usize]) = (state, key);
        }
        for (&p, new) in cfg.preds[b].iter().zip(added) {
            append_args(f, p, |_, s| if s == b { new.clone() } else { vec![] });
        }
    }
    let mut changed = false;
    for &b in &cfg.rpo {
        for k in 0..f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[k];
            let Some((o, x)) = without_key(f, i) else { continue };
            if let Some(&key) = key_of.get(x.0 as usize).filter(|k| !k.is_none()) {
                f.insts[i].op = Inst::Digest(o, state_of[x.0 as usize], key);
                changed = true;
            }
        }
    }
    Change::cfg(changed)
}
