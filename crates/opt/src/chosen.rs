use crate::pm::{Body, Change, Pass};
use dream_base::FxHashMap;
use dream_ir::*;

pub const CHOOSE_LOADED: Pass = Pass { name: "choose-loaded", run };

const DEEPEST: usize = 8;
const MOST_KNOWN: usize = 32;

#[derive(Clone, Copy, PartialEq)]
struct Place {
    base: Value,
    index: Value,
    scale: i64,
    at: i64,
}

struct Known {
    place: Place,
    ty: Type,
    v: Value,
}

type Multiples = FxHashMap<Value, Option<(Value, i64)>>;

fn multiple_of(f: &Function, v: Value) -> Option<(Value, i64)> {
    let Def::Param(b, at) = f.values[v].def else { return None };
    let mut given: Vec<Vec<Value>> = vec![];
    for p in f.blocks.ids() {
        let is_invoke = matches!(f.blocks[p].term, Term::Invoke { .. });
        f.successors(p, |t| {
            if t.block == b {
                given.push(if is_invoke { vec![] } else { f.vals[t.args].to_vec() });
            }
        });
    }
    let shifted = |x: Value, y: Value| match f.def_inst(x) {
        Some(Inst::Bin(BinOp::Shl, z, k)) if z == y => f.as_iconst(k).filter(|k| (1..16).contains(k)),
        _ => None,
    };
    let params = &f.blocks[b].params;
    if b == Function::ENTRY || given.iter().any(|g| g.len() != params.len()) {
        return None;
    }
    (0..params.len()).filter(|j| *j != at as usize && f.ty(params[*j]) == Type::I64).find_map(|j| {
        let by = given.iter().find_map(|g| shifted(g[at as usize], g[j]))?;
        let holds = given.iter().all(|g| match (f.as_iconst(g[at as usize]), f.as_iconst(g[j])) {
            (Some(x), Some(y)) => x == y.wrapping_shl(by as u32),
            _ => shifted(g[at as usize], g[j]) == Some(by),
        });
        holds.then_some((params[j], by))
    })
}

fn place_of(f: &Function, multiples: &mut Multiples, p: Value, off: i32) -> (Place, Option<(Value, i64)>) {
    let mut place = Place { base: p, index: Value::NONE, scale: 0, at: off as i64 };
    let mut choice = None;
    while let Some(Inst::Addr { base, index, scale, disp }) = f.def_inst(place.base) {
        if index.is_some() && place.index.is_some() {
            break;
        }
        place.at = place.at.wrapping_add(disp as i64);
        place.base = base;
        if index.is_some() {
            (place.index, place.scale) = (index, scale as i64);
        }
    }
    let flag = |v: Value| match f.def_inst(v) {
        Some(Inst::Cast(CastOp::Zext, Type::I64, c)) if f.ty(c) == Type::B1 => Some(c),
        _ => None,
    };
    for _ in 0..DEEPEST {
        if place.index.is_none() {
            break;
        }
        match f.def_inst(place.index) {
            Some(Inst::Bin(BinOp::Add, x, y)) => {
                if let Some(k) = f.as_iconst(y) {
                    place.at = place.at.wrapping_add(k.wrapping_mul(place.scale));
                    place.index = x;
                } else if choice.is_none() && let Some((c, rest)) = flag(y).map(|c| (c, x)).or_else(|| flag(x).map(|c| (c, y))) {
                    choice = Some((c, place.scale));
                    place.index = rest;
                } else {
                    break;
                }
            }
            Some(Inst::Bin(BinOp::Shl, x, k)) if let Some(k) = f.as_iconst(k).filter(|k| (0..16).contains(k)) => {
                place.scale = place.scale.wrapping_shl(k as u32);
                place.index = x;
            }
            Some(Inst::Iconst(_, k)) => {
                place.at = place.at.wrapping_add(k.wrapping_mul(place.scale));
                (place.index, place.scale) = (Value::NONE, 0);
            }
            None if f.ty(place.index) == Type::I64 => {
                let Some((x, by)) = *multiples.entry(place.index).or_insert_with(|| multiple_of(f, place.index)) else { break };
                place.scale = place.scale.wrapping_shl(by as u32);
                place.index = x;
            }
            _ => break,
        }
    }
    (place, choice)
}

fn run(body: &mut Body) -> Change {
    let f = &mut body.f;
    let mut known: Vec<Known> = vec![];
    let mut changed = false;
    let mut multiples = Multiples::default();
    for b in f.blocks.ids() {
        known.clear();
        for i in f.blocks[b].insts.clone() {
            let node = f.insts[i];
            let Inst::Load(ty, p, off, m) = node.op else {
                if node.op.writes_mem() || node.op.has_effect() && !matches!(node.op, Inst::Check(..) | Inst::Ck(..) | Inst::Assume(_) | Inst::Valid(..) | Inst::Prefetch(_)) {
                    known.clear();
                }
                continue;
            };
            if m.has(Mem::VOLATILE) {
                known.clear();
                continue;
            }
            let (place, choice) = place_of(f, &mut multiples, p, off);
            if let Some((c, step)) = choice {
                let find = |at: i64| known.iter().rev().find(|k| k.ty == ty && k.place == Place { at, ..place }).map(|k| k.v);
                if let (Some(first), Some(second)) = (find(place.at), find(place.at.wrapping_add(step))) {
                    f.insts[i].op = Inst::Select(c, second, first);
                    changed = true;
                }
                continue;
            }
            if known.len() == MOST_KNOWN {
                known.remove(0);
            }
            known.push(Known { place, ty, v: node.first });
        }
    }
    Change::insts(changed)
}
