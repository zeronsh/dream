use crate::shader::Shader;
use dream_base::IndexVec;
use dream_ir::cfg::Cfg;
use dream_ir::floats;
use dream_ir::{BinOp, CastOp, Cc, Def, Fcc, Function, Inst, Value};

#[derive(Clone, Copy, PartialEq)]
enum Reach {
    Run,
    Within(f64, f64),
    Any,
}

use Reach::{Any, Run, Within};

impl Reach {
    fn join(self, o: Reach) -> Reach {
        match (self, o) {
            (Run, x) | (x, Run) => x,
            (Within(a, b), Within(c, d)) => Within(a.min(c), b.max(d)),
            _ => Any,
        }
    }
}

fn fits(f: &Function, x: Value, signed: bool) -> bool {
    let reach = floats::span(f, x);
    reach.holds(signed, 32)
}

const SURE: f64 = 2145386496.0;

pub fn is_a_word(reach: floats::Span, signed: bool) -> bool {
    !reach.nan && reach.hi <= SURE && reach.lo >= if signed { -SURE } else { -0.5 }
}

pub fn past_the_words(s: &Shader) -> Vec<Value> {
    let f = s.f;
    let asked: Vec<(Value, bool)> = f.blocks.iter().flat_map(|b| &b.insts).filter_map(|i| match f.insts[*i].op {
        Inst::Cast(o @ (CastOp::FpToSi | CastOp::FpToUi), _, x) => Some((x, o == CastOp::FpToSi)),
        _ => None,
    }).filter(|(x, signed)| !fits(f, *x, *signed)).collect();
    if asked.is_empty() {
        return vec![];
    }
    let known = reaches(s);
    let holds = |lo: f64, hi: f64, signed: bool| if signed { lo >= -2147483648.0 && hi < 2147483648.0 } else { lo > -1.0 && hi < 4294967296.0 };
    asked.into_iter().filter(|(x, signed)| match known[*x] {
        Run => false,
        Within(lo, hi) => !holds(lo, hi, *signed),
        Any => true,
    }).map(|a| a.0).collect()
}

fn reaches(s: &Shader) -> IndexVec<Value, Reach> {
    let f = s.f;
    let cfg = Cfg::compute(f);
    let mut known = IndexVec::from_elem(Run, f.values.len());
    let mut stored = Run;
    let mut again = true;
    while again {
        again = false;
        for &b in &cfg.rpo {
            for &i in &f.blocks[b].insts {
                let op = f.insts[i].op;
                let r = match op {
                    Inst::Load(_, p, ..) => if is_a_table(f, p) { Any } else { stored },
                    Inst::Store(v, ..) => {
                        let all = stored.join(known[v]);
                        again |= all != stored;
                        stored = all;
                        continue;
                    }
                    Inst::Cmp(Cc::Eq | Cc::Ne, x, y) | Inst::Fcmp(Fcc::Eq | Fcc::Ne, x, y) => {
                        let both = if known[x] == Run || known[y] == Run { known[x].join(known[y]) } else { continue };
                        for v in [x, y] {
                            again |= known[v] != both;
                            known[v] = both;
                        }
                        continue;
                    }
                    _ => of(f, &known, &op),
                };
                for v in f.insts[i].results() {
                    let r = known[v].join(r);
                    again |= r != known[v];
                    known[v] = r;
                }
            }
            for (p, a) in s.moves(b) {
                let r = known[p].join(known[a]);
                again |= r != known[p];
                known[p] = r;
            }
        }
    }
    known
}

fn is_a_table(f: &Function, mut p: Value) -> bool {
    loop {
        match f.values[p].def {
            Def::Inst(i, 0) if let Inst::Addr { base, .. } = f.insts[i].op => p = base,
            Def::Inst(i, _) => return matches!(f.insts[i].op, Inst::GlobalAddr(..)),
            _ => return false,
        }
    }
}

fn of(f: &Function, known: &IndexVec<Value, Reach>, op: &Inst) -> Reach {
    let exact = |c: f64| if c.is_nan() { Any } else { Within(c, c) };
    match *op {
        Inst::Fconst(t, bits) => exact(floats::of_bits(t, bits)),
        Inst::Select(_, x, y) => known[x].join(known[y]),
        Inst::Bin(BinOp::FMin | BinOp::FMax | BinOp::SMin | BinOp::SMax | BinOp::UMin | BinOp::UMax, x, y) => known[x].join(known[y]),
        Inst::Splat(_, x) | Inst::Extract(x, _) => known[x],
        Inst::Insert(x, y, _) | Inst::Shuffle(x, y, _) => known[x].join(known[y]),
        _ => {
            let mut all = true;
            f.operands(op, |v| all &= known[v] != Run);
            if all { Any } else { Run }
        }
    }
}
