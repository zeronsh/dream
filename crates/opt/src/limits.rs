use dream_base::FxHashMap;
use dream_ir::cfg::Cfg;
use dream_ir::*;

const DEPTH: u32 = 4;

#[derive(Default)]
pub struct Limits(FxHashMap<Value, Vec<(Block, u64)>>);

impl Limits {
    pub fn at_most(&self, f: &Function, cfg: &Cfg, v: Value, b: Block) -> u64 {
        self.within(f, cfg, v, b, DEPTH)
    }
    fn within(&self, f: &Function, cfg: &Cfg, v: Value, b: Block, depth: u32) -> u64 {
        let ty = f.ty(v);
        if !ty.is_int() || ty.is_vector() {
            return u64::MAX;
        }
        let whole = u64::MAX >> (64 - ty.scalar_bits().min(64));
        let known = self.0.get(&v).into_iter().flatten().filter(|(d, _)| cfg.dominates(*d, b)).map(|l| l.1).min().unwrap_or(whole);
        if depth == 0 {
            return known;
        }
        let of = |x: Value| self.within(f, cfg, x, b, depth - 1);
        let constant = |x: Value| f.as_iconst(x).map(|k| k as u64 & whole);
        let fits = |x: Option<u64>| x.filter(|x| *x <= whole).unwrap_or(whole);
        let made = match f.def_inst(v) {
            Some(Inst::Iconst(..)) => constant(v).unwrap_or(whole),
            Some(Inst::Cast(CastOp::Zext, _, x)) => of(x),
            Some(Inst::Bin(BinOp::And | BinOp::UMin, x, y)) => of(x).min(of(y)),
            Some(Inst::Bin(BinOp::Add, x, y) | Inst::Ck(CkOp::UAdd, x, y)) => fits(of(x).checked_add(of(y))),
            Some(Inst::Bin(BinOp::Mul, x, y) | Inst::Ck(CkOp::UMul, x, y)) => fits(of(x).checked_mul(of(y))),
            Some(Inst::Bin(BinOp::Shl, x, y)) => fits(constant(y).filter(|k| *k < 64).and_then(|k| of(x).checked_mul(1 << k))),
            Some(Inst::Bin(BinOp::LShr, x, y)) => constant(y).filter(|k| *k < ty.scalar_bits() as u64).map_or(whole, |k| of(x) >> k),
            Some(Inst::Bin(BinOp::URem, _, y)) => constant(y).filter(|k| *k > 0).map_or(whole, |k| k - 1),
            Some(Inst::Select(_, x, y)) => of(x).max(of(y)),
            _ => whole,
        };
        made.min(known)
    }
    pub fn learn(&mut self, f: &Function, cond: Value, holds: bool, b: Block) {
        let Some(Inst::Cmp(op, x, y)) = f.def_inst(cond) else { return };
        let Some(k) = f.as_iconst(y).filter(|_| f.ty(y).is_int()) else { return };
        let k = k as u64 & u64::MAX >> (64 - f.ty(y).scalar_bits().min(64));
        let most = match (op, holds) {
            (Cc::Ult, true) | (Cc::Uge, false) if k > 0 => k - 1,
            (Cc::Ule, true) | (Cc::Ugt, false) => k,
            _ => return,
        };
        self.0.entry(x).or_default().push((b, most));
    }
    pub fn learn_from_the_end(&mut self, f: &Function, cfg: &Cfg, b: Block) {
        if let Term::Br { cond, then, els, .. } = f.blocks[b].term
            && then.block != els.block
        {
            for (t, holds) in [(then.block, true), (els.block, false)] {
                if cfg.preds[t].len() == 1 {
                    self.learn(f, cond, holds, t);
                }
            }
        }
    }
}
