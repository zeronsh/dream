use super::edit::Emit;
use super::poly::{Fac, FacKind, Poly};
use super::scev::*;
use dream_ir::cfg::LoopId;
use dream_ir::*;

const MOST_BOUNDS: usize = 6;
const DEPTH: u32 = 4;
const WORD: i64 = 1 << 32;

#[derive(Clone, PartialEq)]
pub enum Most {
    Number(i64),
    Value(Value),
    Widened(Fac),
    Sum(Vec<Most>),
    Product(Box<Most>, Box<Most>),
}
impl Most {
    pub fn fits_always(&self) -> bool {
        matches!(self, Most::Number(_) | Most::Widened(_))
    }
}

pub fn checked_word(f: &Function, op: Inst) -> Option<Value> {
    let Inst::Check(c, TrapCode::Overflow) = op else { return None };
    match f.def_inst(c)? {
        Inst::Cmp(Cc::Ult, x, end) if f.ty(x) == Type::I64 && f.as_iconst(end) == Some(WORD) => Some(x),
        _ => None,
    }
}

pub fn bounds_of(s: &mut Scev, top: LoopId, words: impl Iterator<Item = Value>) -> Option<Vec<Most>> {
    s.focus_nest(top);
    let mut bounds: Vec<Most> = vec![];
    for x in words {
        let p = s.poly(x);
        let most = most_of(s, top, &p, DEPTH)?;
        if !bounds.contains(&most) {
            bounds.push(most);
        }
    }
    (bounds.len() <= MOST_BOUNDS).then_some(bounds)
}

fn most_of(s: &mut Scev, top: LoopId, p: &Poly, depth: u32) -> Option<Most> {
    if p.c < 0 || p.c >= WORD || p.terms().iter().any(|m| m.k <= 0 || m.k >= WORD) {
        return None;
    }
    let mut terms = vec![];
    for m in p.terms() {
        let mut term = most_of_factor(s, top, m.a, depth)?;
        if m.b != Fac::ONE {
            term = Most::Product(Box::new(term), Box::new(most_of_factor(s, top, m.b, depth)?));
        }
        terms.push(if m.k == 1 { term } else { Most::Product(Box::new(term), Box::new(Most::Number(m.k))) });
    }
    if p.c != 0 || terms.is_empty() {
        terms.push(Most::Number(p.c));
    }
    Some(if terms.len() == 1 { terms.remove(0) } else { Most::Sum(terms) })
}

fn most_of_factor(s: &mut Scev, top: LoopId, x: Fac, depth: u32) -> Option<Most> {
    match x.kind() {
        FacKind::Val(v) if s.f.ty(v) == Type::I64 && !s.n.defined_in(top, v) => Some(Most::Value(v)),
        FacKind::Zext(v) if !s.n.defined_in(top, v) => Some(Most::Widened(x)),
        FacKind::Iter(l) => {
            let trip = s.exit_trip(l, s.n.shape[l].as_ref()?.latch)?;
            if let Some(k) = trip.known {
                return (k < WORD as u64).then_some(Most::Number(k as i64));
            }
            if depth == 0 {
                return None;
            }
            if let Some((cc, _, end)) = trip.clamp {
                return if cc == Cc::Ult { most_of(s, top, &end.plus(1), depth - 1) } else { None };
            }
            let turns = trip.num;
            let whole = if turns.c < 0 {
                let whole = turns.plus(turns.c.checked_neg()?);
                if !s.prove(l, Cc::Ule, &Poly::konst(-turns.c), &whole) {
                    return None;
                }
                whole
            } else {
                turns
            };
            most_of(s, top, &whole, depth - 1)
        }
        _ => None,
    }
}

fn emit(e: &mut Emit, m: &Most, met: &mut Vec<Value>) -> Value {
    let v = match m {
        Most::Number(k) => return e.iconst(Type::I64, *k),
        Most::Value(v) => *v,
        Most::Widened(x) => return emit_fac64(e, *x),
        Most::Sum(all) => {
            let mut sum = emit(e, &all[0], met);
            for x in &all[1..] {
                let x = emit(e, x, met);
                sum = e.bin(BinOp::Add, sum, x);
                met.push(sum);
            }
            return sum;
        }
        Most::Product(a, b) => {
            let (a, b) = (emit(e, a, met), emit(e, b, met));
            e.bin(BinOp::Mul, a, b)
        }
    };
    met.push(v);
    v
}

pub fn all_fit(e: &mut Emit, bounds: &[Most]) -> Option<Value> {
    let mut met = vec![];
    for m in bounds {
        emit(e, m, &mut met);
    }
    met.sort_unstable();
    met.dedup();
    let all = met.into_iter().reduce(|a, b| e.bin(BinOp::Or, a, b))?;
    let end = e.iconst(Type::I64, WORD);
    Some(e.cmp(Cc::Ult, all, end))
}
