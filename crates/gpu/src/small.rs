use crate::within::leaves;
use dream_ir::cfg::Cfg;
use dream_ir::{BinOp, Block, CastOp, Cc, Def, Function, Inst, Term, Type, Value};

const DEEPEST: u32 = 8;
const MOST: u64 = u32::MAX as u64;

struct Look<'a> {
    f: &'a Function,
    cfg: &'a Cfg,
}

impl Look<'_> {
    fn number(&self, v: Value) -> Option<u64> {
        self.f.as_iconst(v).map(|k| k as u32 as u64)
    }
    fn most(&self, v: Value, depth: u32) -> Option<u64> {
        let f = self.f;
        let by_type = Some(f.ty(v).scalar_bits()).filter(|n| *n < 32).map(|n| (1 << n) - 1);
        if let Some(k) = self.number(v) {
            return Some(by_type.map_or(k, |m: u64| k & m));
        }
        let of = |x: Value| self.most(x, depth.checked_sub(1)?);
        let own = match f.values[v].def {
            Def::Param(b, k) => self.counted(b, k as usize, v, depth),
            Def::Inst(..) => match f.def_inst(v)? {
                Inst::Cast(CastOp::Zext, _, x) => of(x),
                Inst::Bin(BinOp::And | BinOp::UMin, a, b) => [of(a), of(b)].into_iter().flatten().min(),
                Inst::Bin(BinOp::URem, _, b) => self.number(b)?.checked_sub(1),
                Inst::Bin(BinOp::UDiv, a, b) => of(a).unwrap_or(MOST).checked_div(self.number(b)?),
                Inst::Bin(BinOp::LShr, a, b) => Some(of(a).unwrap_or(MOST) >> (self.number(b)? & 31)),
                Inst::Bin(BinOp::Add, a, b) => of(a)?.checked_add(of(b)?),
                Inst::Bin(BinOp::Mul, a, b) => of(a)?.checked_mul(of(b)?),
                Inst::Select(_, a, b) => Some(of(a)?.max(of(b)?)),
                _ => None,
            },
        };
        [own.filter(|k| *k <= MOST), by_type].into_iter().flatten().min()
    }
    fn counted(&self, b: Block, k: usize, v: Value, depth: u32) -> Option<u64> {
        if b == Function::ENTRY {
            return None;
        }
        let f = self.f;
        let mut most = 0;
        let mut steps = vec![];
        for &by in &self.cfg.preds[b] {
            let mut given = vec![];
            f.successors(by, |t| {
                if t.block == b {
                    given.push(f.vals[t.args][k]);
                }
            });
            for x in given.iter().copied().filter(|x| *x != v) {
                match f.def_inst(x) {
                    Some(Inst::Bin(BinOp::Add, a, s)) if a == v => steps.push((by, x, self.number(s).filter(|s| *s <= 1 << 16)?)),
                    _ => most = most.max(self.most(x, depth.checked_sub(1)?)?),
                }
            }
        }
        let first = most;
        for (by, next, step) in steps {
            most = most.max(self.ended(by, b, v, next, step, first)?);
        }
        Some(most)
    }
    fn ended(&self, by: Block, head: Block, v: Value, next: Value, step: u64, first: u64) -> Option<u64> {
        let f = self.f;
        let (mut at, mut to) = (by, head);
        loop {
            if let Term::Br { cond, then, els, .. } = f.blocks[at].term
                && then.block != els.block
                && (to == then.block || to == els.block)
                && (to == head || self.cfg.preds[to].len() == 1)
            {
                let holds = to == then.block;
                let mut all = vec![];
                leaves(f, if holds { BinOp::And } else { BinOp::Or }, cond, &mut all);
                let below = |x: Value, less: u64| {
                    if x == next { Some(less) } else if x == v { less.checked_add(step) } else { None }
                };
                let said = all.into_iter().filter_map(|c| {
                    let Inst::Cmp(cc, x, y) = f.def_inst(c)? else { return None };
                    let cc = if holds { cc } else { cc.negate() };
                    let (cc, x, k) = if let Some(k) = self.number(y) { (cc, x, k) } else { (cc.swap(), y, self.number(x)?) };
                    match cc {
                        Cc::Ult => below(x, k.checked_sub(1)?),
                        Cc::Ule => below(x, k),
                        Cc::Ne if x == next && step == 1 && first < k => Some(k - 1),
                        _ => None,
                    }
                }).min();
                if said.is_some() {
                    return said;
                }
            }
            if at == head || at == Function::ENTRY {
                return None;
            }
            to = at;
            at = self.cfg.idom[at];
        }
    }
}

pub fn quotients_of_halves(f: &Function) -> Vec<Value> {
    let asked: Vec<Value> = f.blocks.iter().flat_map(|b| &b.insts).filter_map(|i| match f.insts[*i].op {
        Inst::Bin(BinOp::UDiv | BinOp::URem, x, k) if f.ty(x) == Type::I32 && f.as_iconst(x).is_none() && f.as_iconst(k).is_some_and(|k| (3..=u16::MAX as u32).contains(&(k as u32)) && !(k as u32).is_power_of_two()) => Some(x),
        _ => None,
    }).collect();
    if asked.is_empty() {
        return asked;
    }
    let cfg = Cfg::compute(f);
    let look = Look { f, cfg: &cfg };
    asked.into_iter().filter(|x| look.most(*x, DEEPEST).is_some_and(|k| k <= u16::MAX as u64)).collect()
}
