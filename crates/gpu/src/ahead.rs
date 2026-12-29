use crate::top::holds_at_first;
use dream_base::{FxHashMap, FxHashSet, Span};
use dream_ir::cfg::LoopId;
use dream_ir::{BinOp, Block, CastOp, Cc, CkOp, Def, Function, Hint, Inst, InstId, Param, Target, Term, Type, Value};
use dream_opt::clone::Cloner;
use dream_opt::loops::unroll::is_asked;
use dream_opt::loops::{canon, unroll};
use dream_opt::loops::edit::Emit;
use dream_opt::loops::known::Known;
use dream_opt::loops::scev::{Nest, edge_args};
use dream_opt::loops::small::in_two_versions;

const MOST_WRITTEN_OUT: usize = 512;
pub const LEVELS_WRITTEN_OUT: usize = 3;
const MOST_COPIED: usize = 400;
const MOST_LOOKED_AT: usize = 4000;
const MOST_ASKED: usize = 24;
const MOST_ASKED_FOR_ALL: usize = 80;
const MOST_LOOKS: usize = 3000;
const DEEPEST_LOOK: usize = 100;
const MOST_BETWEEN: u32 = 8;

type Needs = Vec<(Value, bool)>;

#[derive(Clone)]
struct Range {
    lo: Value,
    hi: Value,
    needs: Needs,
}

type Fact = (Cc, Value, Value);

struct Ahead<'a> {
    e: Emit<'a>,
    n: &'a Nest,
    inside: &'a [bool],
    same: Option<&'a [bool]>,
    limits: &'a [(u32, i64)],
    facts: Vec<Fact>,
    looks: usize,
    deep: usize,
    ranges: FxHashMap<(Value, bool), Option<Range>>,
    made: FxHashMap<Inst, Value>,
}

struct Plan {
    gone: Vec<InstId>,
    needs: Needs,
    emitted: Vec<InstId>,
}

fn join(to: &mut Needs, from: &Needs) {
    for n in from {
        if !to.contains(n) {
            to.push(*n);
        }
    }
}

impl Ahead<'_> {
    fn ins(&mut self, op: Inst) -> Value {
        if let Some(v) = self.made.get(&op) {
            return *v;
        }
        let v = self.e.ins(op);
        self.made.insert(op, v);
        v
    }
    fn int(&mut self, k: i64) -> Value {
        self.ins(Inst::Iconst(Type::I32, k as i32 as i64))
    }
    fn known(&self, v: Value) -> Option<i64> {
        self.e.f.as_iconst(v)
    }
    fn bin(&mut self, op: BinOp, a: Value, b: Value) -> Value {
        if let (Some(x), Some(y)) = (self.known(a), self.known(b)) {
            let (ux, uy) = (x as u32, y as u32);
            let k = match op {
                BinOp::Add => Some(x.wrapping_add(y)),
                BinOp::Sub => Some(x.wrapping_sub(y)),
                BinOp::Mul => Some(x.wrapping_mul(y)),
                BinOp::UMin => Some(ux.min(uy) as i64),
                BinOp::UMax => Some(ux.max(uy) as i64),
                BinOp::SMin => Some(x.min(y)),
                BinOp::SMax => Some(x.max(y)),
                BinOp::LShr if y < 32 => Some((ux >> y) as i64),
                BinOp::UDiv if uy != 0 => Some((ux / uy) as i64),
                _ => None,
            };
            if let Some(k) = k {
                return self.int(k);
            }
        }
        match (op, self.known(a), self.known(b)) {
            (BinOp::Add | BinOp::Sub, _, Some(0)) | (BinOp::Mul, _, Some(1)) | (BinOp::UMax, _, Some(0)) => a,
            (BinOp::Add | BinOp::UMax, Some(0), _) | (BinOp::Mul, Some(1), _) => b,
            _ if a == b && matches!(op, BinOp::UMin | BinOp::UMax | BinOp::SMin | BinOp::SMax) => a,
            _ => self.ins(Inst::Bin(op, a, b)),
        }
    }
    fn exact(&mut self, op: CkOp, a: Value, b: Value, needs: &mut Needs) -> Option<Value> {
        if let (Some(x), Some(y)) = (self.known(a), self.known(b)) {
            let signed = matches!(op, CkOp::SAdd | CkOp::SSub | CkOp::SMul);
            let (x, y) = if signed { (x as i128, y as i128) } else { (x as u32 as i128, y as u32 as i128) };
            let k = match op.wrapping() {
                BinOp::Add => x + y,
                BinOp::Sub => x - y,
                _ => x * y,
            };
            let fits = if signed { i32::try_from(k).is_ok() } else { u32::try_from(k).is_ok() };
            return fits.then(|| self.int(k as i64));
        }
        match (op.wrapping(), self.known(a), self.known(b)) {
            (BinOp::Add | BinOp::Sub, _, Some(0)) | (BinOp::Mul, _, Some(1)) => return Some(a),
            (BinOp::Add, Some(0), _) | (BinOp::Mul, Some(1), _) => return Some(b),
            (BinOp::Mul, Some(0), _) => return Some(a),
            (BinOp::Mul, _, Some(0)) => return Some(b),
            _ => {}
        }
        let v = self.ins(Inst::Ovf(op, a, b));
        join(needs, &vec![(Value(v.0 + 1), false)]);
        Some(v)
    }
    fn need(&mut self, cc: Cc, a: Value, b: Value, needs: &mut Needs) -> Option<()> {
        let is_known = if a == b { Some(cc.holds(0, 0)) } else { self.known(a).zip(self.known(b)).map(|(x, y)| if matches!(cc, Cc::Ult | Cc::Ule | Cc::Ugt | Cc::Uge) { cc.holds(x as u32 as i64, y as u32 as i64) } else { cc.holds(x, y) }) };
        match is_known {
            Some(true) => Some(()),
            Some(false) => None,
            None => {
                let c = self.ins(Inst::Cmp(cc, a, b));
                join(needs, &vec![(c, true)]);
                Some(())
            }
        }
    }
    fn is_inside(&self, v: Value) -> bool {
        let home = self.n.home.get(v).copied().filter(|b| b.is_some());
        home.is_some_and(|b| self.inside[b.0 as usize]) || self.same.is_some_and(|s| !s.get(v.0 as usize).copied().unwrap_or(true))
    }
    fn under<T>(&mut self, more: Vec<Fact>, run: impl FnOnce(&mut Self) -> T) -> T {
        if more.is_empty() || self.same.is_none() {
            return run(self);
        }
        let (was, ranges) = (self.facts.len(), std::mem::take(&mut self.ranges));
        self.facts.extend(more);
        let r = run(self);
        self.facts.truncate(was);
        self.ranges = ranges;
        r
    }
    fn facts_of(&self, c: Value, holds: bool, out: &mut Vec<Fact>) {
        match self.e.f.def_inst(c) {
            Some(Inst::Cmp(cc, x, y)) => out.push((if holds { cc } else { cc.negate() }, x, y)),
            Some(Inst::Bin(BinOp::And, x, y)) if holds => [x, y].iter().for_each(|c| self.facts_of(*c, holds, out)),
            Some(Inst::Bin(BinOp::Or, x, y)) if !holds => [x, y].iter().for_each(|c| self.facts_of(*c, holds, out)),
            Some(Inst::Bin(BinOp::Xor, x, y)) if self.known(y).is_some_and(|k| k & 1 != 0) => self.facts_of(x, !holds, out),
            _ => {}
        }
    }
    fn facts_on_the_way(&self, mut b: Block, until: Block) -> Vec<Fact> {
        let mut out = vec![];
        while b != until && b != Function::ENTRY {
            if let [from] = self.n.cfg.preds[b][..]
                && let Term::Br { cond, then, els, .. } = self.e.f.blocks[from].term
                && then.block != els.block
            {
                self.facts_of(cond, then.block == b, &mut out);
            }
            b = self.n.cfg.idom[b];
        }
        out
    }
    fn refined(&mut self, v: Value, r: Option<Range>, signed: bool) -> Option<Range> {
        let mut out = r;
        for k in 0..self.facts.len() {
            let (cc, x, y) = self.facts[k];
            let (cc, wide, y) = if self.stripped(x, v) {
                (cc, x, y)
            } else if self.stripped(y, v) {
                (cc.swap(), y, x)
            } else {
                continue;
            };
            let own = match cc {
                Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge => true,
                Cc::Ult | Cc::Ule | Cc::Ugt | Cc::Uge => false,
                _ => signed,
            };
            if !self.tells_through(wide, v, cc, signed) {
                continue;
            }
            if own != signed || out.is_none() && (signed || !matches!(cc, Cc::Ult | Cc::Ule | Cc::Eq)) {
                continue;
            }
            let Some(by) = self.range(y, signed) else { continue };
            let mut r = match &out {
                Some(r) => r.clone(),
                None => Range { lo: self.int(0), hi: self.int(-1), needs: vec![] },
            };
            if by.needs.iter().any(|n| !r.needs.contains(n)) {
                continue;
            }
            let (least, most) = if signed { (BinOp::SMin, BinOp::SMax) } else { (BinOp::UMin, BinOp::UMax) };
            let one = self.int(1);
            match cc {
                Cc::Ult | Cc::Slt => {
                    let end = self.bin(BinOp::Sub, by.hi, one);
                    r.hi = self.bin(least, r.hi, end);
                }
                Cc::Ule | Cc::Sle => r.hi = self.bin(least, r.hi, by.hi),
                Cc::Ugt | Cc::Sgt => {
                    let start = self.bin(BinOp::Add, by.lo, one);
                    r.lo = self.bin(most, r.lo, start);
                }
                Cc::Uge | Cc::Sge => r.lo = self.bin(most, r.lo, by.lo),
                Cc::Eq => {
                    r.lo = self.bin(most, r.lo, by.lo);
                    r.hi = self.bin(least, r.hi, by.hi);
                }
                Cc::Ne if by.lo == by.hi => {
                    let (up, down) = (self.bin(BinOp::Add, r.lo, one), self.bin(BinOp::Sub, r.hi, one));
                    r.lo = self.other(r.lo, by.lo, up);
                    r.hi = self.other(r.hi, by.lo, down);
                }
                Cc::Ne => {}
            }
            out = Some(r);
        }
        out
    }
    fn other(&mut self, end: Value, is: Value, then: Value) -> Value {
        if end == is {
            return then;
        }
        if let (Some(x), Some(y)) = (self.known(end), self.known(is)) {
            return if x == y { then } else { end };
        }
        let c = self.ins(Inst::Cmp(Cc::Eq, end, is));
        self.ins(Inst::Select(c, then, end))
    }
    fn met(&mut self, b: Block, k: usize, signed: bool) -> Option<Range> {
        self.same?;
        let until = self.n.cfg.idom[b];
        let mut ways = vec![];
        for &p in &self.n.cfg.preds[b] {
            let near = self.facts_on_the_way(p, until);
            let term = self.e.f.blocks[p].term;
            let mut add = |t: dream_ir::Target, side: Option<(Value, bool)>| {
                if t.block == b {
                    let mut facts = near.clone();
                    if let Some((c, holds)) = side {
                        self.facts_of(c, holds, &mut facts);
                    }
                    ways.push((self.e.f.vals[t.args][k], facts));
                }
            };
            match term {
                Term::Jump(t) => add(t, None),
                Term::Br { cond, then, els, .. } => {
                    add(then, Some((cond, true)));
                    add(els, Some((cond, false)));
                }
                _ => return None,
            }
        }
        let mut out: Option<Range> = None;
        for (v, facts) in ways {
            let r = self.under(facts, |a| a.range(v, signed))?;
            out = Some(match out {
                None => r,
                Some(o) => self.either(o, r, signed),
            });
        }
        out
    }
    fn either(&mut self, a: Range, b: Range, signed: bool) -> Range {
        let (least, most) = if signed { (BinOp::SMin, BinOp::SMax) } else { (BinOp::UMin, BinOp::UMax) };
        let mut needs = a.needs;
        join(&mut needs, &b.needs);
        Range { lo: self.bin(least, a.lo, b.lo), hi: self.bin(most, a.hi, b.hi), needs }
    }
    fn copied(&mut self, v: Value) -> Option<Value> {
        if !self.same?.get(v.0 as usize).copied().unwrap_or(false) || !matches!(self.e.f.ty(v), Type::I32 | Type::B1) {
            return None;
        }
        if !self.is_inside(v) {
            return Some(v);
        }
        let Def::Inst(i, 0) = self.e.f.values[v].def else { return None };
        let op = self.e.f.insts[i].op;
        let of = |a: &mut Self, v: Value| a.copied(v);
        let op = match op {
            Inst::Iconst(..) => op,
            Inst::Bin(o, x, y) if !o.is_div() && !matches!(o, BinOp::Shl | BinOp::LShr | BinOp::AShr) => Inst::Bin(o, of(self, x)?, of(self, y)?),
            Inst::Bin(o @ (BinOp::Shl | BinOp::LShr), x, y) => Inst::Bin(o, of(self, x)?, of(self, y)?),
            Inst::Cmp(cc, x, y) => Inst::Cmp(cc, of(self, x)?, of(self, y)?),
            Inst::Select(c, x, y) => Inst::Select(of(self, c)?, of(self, x)?, of(self, y)?),
            _ => return None,
        };
        Some(self.ins(op))
    }
    fn range(&mut self, v: Value, signed: bool) -> Option<Range> {
        if let Some(r) = self.ranges.get(&(v, signed)) {
            return r.clone();
        }
        self.ranges.insert((v, signed), None);
        self.looks += 1;
        if self.looks > MOST_LOOKS || self.deep == DEEPEST_LOOK {
            return None;
        }
        self.deep += 1;
        let r = match self.copied(v) {
            Some(v) => Some(Range { lo: v, hi: v, needs: vec![] }),
            None => self.range_of(v, signed),
        };
        let r = if self.same.is_some() && self.is_inside(v) { self.refined(v, r, signed) } else { r };
        self.deep -= 1;
        self.ranges.insert((v, signed), r.clone());
        r
    }
    fn seen(&mut self, r: Option<Range>, from: bool, to: bool) -> Option<Range> {
        let mut r = r?;
        if from != to {
            let zero = self.int(0);
            let end = if from { r.lo } else { r.hi };
            self.need(Cc::Sge, end, zero, &mut r.needs)?;
        }
        Some(r)
    }
    fn one_of_two(&self, v: Value, more: Value) -> Option<[i64; 2]> {
        let own = match self.e.f.def_inst(v)? {
            Inst::Select(_, x, y) => [self.known(x)?, self.known(y)?],
            Inst::Cast(CastOp::Sext, _, x) if self.e.f.ty(x) == Type::B1 => [-1, 0],
            Inst::Cast(CastOp::Zext, _, x) if self.e.f.ty(x) == Type::B1 => [0, 1],
            _ => return None,
        };
        let more = self.known(more)?;
        Some(own.map(|k| k.wrapping_add(more)))
    }
    fn range_of(&mut self, v: Value, signed: bool) -> Option<Range> {
        use BinOp::*;
        let ty = self.e.f.ty(v);
        if ty != Type::I32 && ty != Type::I64 {
            return None;
        }
        let one = |v: Value| Range { lo: v, hi: v, needs: vec![] };
        if ty == Type::I32 && !self.is_inside(v) {
            return Some(match self.known(v) {
                Some(k) => one(self.int(k)),
                None => one(v),
            });
        }
        let i = match self.e.f.values[v].def {
            Def::Param(Function::ENTRY, k) if let Some((_, most)) = self.limits.iter().find(|l| l.0 == k) => return Some(Range { lo: self.int(0), hi: self.int(*most), needs: vec![] }),
            Def::Param(b, k) if self.is_inside(v) => return self.counted(b, k as usize, signed),
            Def::Inst(i, 0) => i,
            _ => return None,
        };
        match self.e.f.insts[i].op {
            Inst::Iconst(ty, k) => {
                let fits = ty == Type::I32 || if signed { i32::try_from(k).is_ok() } else { u32::try_from(k).is_ok() };
                fits.then(|| one(self.int(k)))
            }
            Inst::Cast(CastOp::Zext, _, x) => match self.e.f.ty(x) {
                Type::I32 => {
                    let r = self.range(x, false);
                    self.seen(r, false, signed)
                }
                small @ (Type::B1 | Type::I8 | Type::I16) => Some(Range { lo: self.int(0), hi: self.int((1i64 << small.scalar_bits()) - 1), needs: vec![] }),
                _ => None,
            },
            Inst::Cast(CastOp::Sext, _, x) if self.e.f.ty(x) == Type::I32 => {
                let r = self.range(x, true);
                self.seen(r, true, signed)
            }
            Inst::Cast(CastOp::Trunc, Type::I32, x) if self.is_inside(v) => self.range(x, signed),
            _ if ty == Type::I64 && !self.is_inside(v) => None,
            Inst::Ck(o, x, y) => {
                let own = matches!(o, CkOp::SAdd | CkOp::SSub | CkOp::SMul);
                let r = self.sums(o.wrapping(), x, y, own);
                self.seen(r, own, signed)
            }
            Inst::Bin(Add, x, y) if ty == Type::I32 && let Some([x, y]) = self.one_of_two(x, y) => {
                let (x, y) = (one(self.int(x)), one(self.int(y)));
                Some(self.either(x, y, signed))
            }
            Inst::Bin(Add, x, y) if !signed && self.known(y).is_some_and(|k| (i32::MIN as i64..0).contains(&k)) => {
                let by = self.int(-self.known(y).unwrap());
                let a = self.range(x, false)?;
                self.sum_of(Sub, a, one(by), false)
            }
            Inst::Bin(op @ (Add | Sub | Mul), x, y) => self.sums(op, x, y, signed),
            Inst::Bin(Shl, x, y) if self.known(y).is_none() => {
                let by = self.range(y, false).filter(|by| by.lo == by.hi && by.needs.is_empty())?.lo;
                let mut r = self.range(x, false)?;
                let hi = self.ins(Inst::Bin(Shl, r.hi, by));
                let back = self.ins(Inst::Bin(LShr, hi, by));
                self.need(Cc::Eq, back, r.hi, &mut r.needs)?;
                let lo = if r.lo == r.hi { hi } else { self.ins(Inst::Bin(Shl, r.lo, by)) };
                self.seen(Some(Range { lo, hi, ..r }), false, signed)
            }
            Inst::Bin(Shl, x, y) => {
                let k = self.known(y).filter(|k| (0..31).contains(k))?;
                let by = self.int(1 << k);
                let r = self.range(x, signed)?;
                self.product(r, one(by), signed)
            }
            Inst::Bin(op @ (LShr | AShr), x, y) => {
                let k = self.known(y).filter(|k| (0..31).contains(k))?;
                let by = self.int(k);
                let own = op == AShr;
                let r = self.range(x, own)?;
                let r = Range { lo: self.bin(op, r.lo, by), hi: self.bin(op, r.hi, by), ..r };
                self.seen(Some(r), own, signed)
            }
            Inst::Bin(op @ (UDiv | SDiv), x, y) => {
                let own = op == SDiv;
                let d = self.range(y, own)?;
                if d.lo != d.hi || own && self.known(d.lo).is_none_or(|k| k <= 0) {
                    return None;
                }
                let least = self.int(1);
                let by = if own { d.lo } else { self.bin(UMax, d.lo, least) };
                let mut r = self.range(x, own)?;
                join(&mut r.needs, &d.needs);
                let r = Range { lo: self.bin(op, r.lo, by), hi: self.bin(op, r.hi, by), ..r };
                self.seen(Some(r), own, signed)
            }
            Inst::Bin(URem, x, y) => {
                let d = self.range(y, false)?;
                let least = self.int(1);
                let most = self.bin(Sub, d.hi, least);
                let zero = self.int(0);
                let r = match self.range(x, false) {
                    Some(mut r) if r.needs.is_empty() => {
                        r.needs = d.needs;
                        Range { lo: zero, hi: self.bin(UMin, r.hi, most), ..r }
                    }
                    _ => {
                        let mut needs = d.needs;
                        self.need(Cc::Ne, d.lo, zero, &mut needs)?;
                        Range { lo: zero, hi: most, needs }
                    }
                };
                self.seen(Some(r), false, signed)
            }
            Inst::Bin(SRem, x, y) => {
                let k = self.known(y).filter(|k| *k > 0)?;
                let mut r = self.range(x, true)?;
                let (zero, most) = (self.int(0), self.int(k - 1));
                self.need(Cc::Sge, r.lo, zero, &mut r.needs)?;
                let r = Range { lo: zero, hi: self.bin(SMin, r.hi, most), ..r };
                self.seen(Some(r), true, signed)
            }
            Inst::Bin(And, x, y) => {
                let zero = self.int(0);
                if let Some(k) = self.known(y).or(self.known(x)).filter(|k| (0..=i32::MAX as i64).contains(k)) {
                    return Some(Range { lo: zero, hi: self.int(k), needs: vec![] });
                }
                let r = match (self.range(x, false), self.range(y, false)) {
                    (Some(a), Some(b)) if a.needs.is_empty() && b.needs.is_empty() => Range { hi: self.bin(UMin, a.hi, b.hi), ..a },
                    (Some(a), Some(b)) => if a.needs.len() < b.needs.len() { a } else { b },
                    (a, b) => a.or(b)?,
                };
                self.seen(Some(Range { lo: zero, ..r }), false, signed)
            }
            Inst::Bin(Or, x, y) => {
                let mut r = self.both(UMax, UMax, x, y, false)?;
                let (a, b) = (self.range(x, false)?, self.range(y, false)?);
                r.hi = self.exact(CkOp::UAdd, a.hi, b.hi, &mut r.needs)?;
                self.seen(Some(r), false, signed)
            }
            Inst::Bin(op @ (UMin | UMax | SMin | SMax), x, y) => {
                let own = matches!(op, SMin | SMax);
                let r = self.both(op, op, x, y, own);
                self.seen(r, own, signed)
            }
            Inst::Select(c, x, y) => {
                let (mut yes, mut no) = (vec![], vec![]);
                self.facts_of(c, true, &mut yes);
                self.facts_of(c, false, &mut no);
                let a = self.under(yes, |a| a.range(x, signed))?;
                let b = self.under(no, |a| a.range(y, signed))?;
                Some(self.either(a, b, signed))
            }
            _ => None,
        }
    }
    fn both(&mut self, least: BinOp, most: BinOp, x: Value, y: Value, signed: bool) -> Option<Range> {
        let (a, b) = (self.range(x, signed)?, self.range(y, signed)?);
        let mut needs = a.needs;
        join(&mut needs, &b.needs);
        Some(Range { lo: self.bin(least, a.lo, b.lo), hi: self.bin(most, a.hi, b.hi), needs })
    }
    fn sums(&mut self, op: BinOp, x: Value, y: Value, signed: bool) -> Option<Range> {
        let (a, b) = (self.range(x, signed)?, self.range(y, signed)?);
        if op == BinOp::Mul { self.product(a, b, signed) } else { self.sum_of(op, a, b, signed) }
    }
    fn sum_of(&mut self, op: BinOp, a: Range, b: Range, signed: bool) -> Option<Range> {
        let ck = match (op, signed) {
            (BinOp::Add, true) => CkOp::SAdd,
            (BinOp::Add, false) => CkOp::UAdd,
            (_, true) => CkOp::SSub,
            (_, false) => CkOp::USub,
        };
        let mut needs = a.needs.clone();
        join(&mut needs, &b.needs);
        let (low, high) = if op == BinOp::Add { (b.lo, b.hi) } else { (b.hi, b.lo) };
        if a.lo == a.hi && low == high {
            let v = self.exact(ck, a.lo, low, &mut needs)?;
            return Some(Range { lo: v, hi: v, needs });
        }
        let lo = if signed || op == BinOp::Sub { self.exact(ck, a.lo, low, &mut needs)? } else { self.bin(op, a.lo, low) };
        let hi = if signed || op == BinOp::Add { self.exact(ck, a.hi, high, &mut needs)? } else { self.bin(op, a.hi, high) };
        Some(Range { lo, hi, needs })
    }
    fn product(&mut self, a: Range, b: Range, signed: bool) -> Option<Range> {
        let mut needs = a.needs;
        join(&mut needs, &b.needs);
        if signed {
            let zero = self.int(0);
            self.need(Cc::Sge, a.lo, zero, &mut needs)?;
            self.need(Cc::Sge, b.lo, zero, &mut needs)?;
        }
        let hi = self.exact(if signed { CkOp::SMul } else { CkOp::UMul }, a.hi, b.hi, &mut needs)?;
        let lo = if a.lo == a.hi && b.lo == b.hi { hi } else { self.bin(BinOp::Mul, a.lo, b.lo) };
        Some(Range { lo, hi, needs })
    }
    fn counted(&mut self, b: Block, k: usize, wanted: bool) -> Option<Range> {
        let l = self.n.loops.of[b];
        if l.is_none() || self.n.loops.loops[l].header != b {
            return self.met(b, k, wanted);
        }
        if self.facts.is_empty() {
            return self.counted_in(l, k, wanted);
        }
        let n = self.n;
        let kept = self.facts.iter().copied().filter(|(_, x, y)| !n.defined_in(l, *x) && !n.defined_in(l, *y)).collect();
        let (facts, ranges) = (std::mem::replace(&mut self.facts, kept), std::mem::take(&mut self.ranges));
        let r = self.counted_in(l, k, wanted);
        (self.facts, self.ranges) = (facts, ranges);
        r
    }
    fn counted_in(&mut self, l: LoopId, k: usize, wanted: bool) -> Option<Range> {
        let shape = self.n.shape[l].as_ref()?;
        let b = shape.header;
        let p = self.e.f.blocks[b].params[k];
        let (init, next) = (edge_args(self.e.f, shape.pre, b)[k], edge_args(self.e.f, shape.latch, b)[k]);
        let (own, step) = match self.e.f.def_inst(next)? {
            Inst::Ck(o @ (CkOp::SAdd | CkOp::UAdd), x, y) if x == p || y == p => (Some(o == CkOp::SAdd), if x == p { y } else { x }),
            Inst::Bin(BinOp::Add, x, y) if x == p || y == p => (None, if x == p { y } else { x }),
            _ => return None,
        };
        let Term::Br { cond, then, els, .. } = self.e.f.blocks[shape.latch].term else { return None };
        let stays = then.block == b;
        if stays == (els.block == b) {
            return None;
        }
        let Some(Inst::Cmp(cc, x, y)) = self.e.f.def_inst(cond) else { return None };
        let cc = if stays { cc } else { cc.negate() };
        let (cc, x, limit) = if self.stripped(x, next) || self.stripped(x, p) { (cc, x, y) } else { (cc.swap(), y, x) };
        let asks_next = self.stripped(x, next);
        if !asks_next && !self.stripped(x, p) {
            return None;
        }
        let signed = match cc {
            Cc::Ult | Cc::Ule => false,
            Cc::Slt | Cc::Sle => true,
            Cc::Ne => own.unwrap_or(wanted),
            _ => return None,
        };
        if !self.tells_through(x, if asks_next { next } else { p }, cc, signed) {
            return None;
        }
        let by = self.range(step, signed)?;
        let start = self.range(init, signed)?;
        let end = self.range(limit, signed)?;
        let mut needs = by.needs;
        join(&mut needs, &start.needs);
        join(&mut needs, &end.needs);
        let (zero, one) = (self.int(0), self.int(1));
        if signed {
            self.need(Cc::Sge, by.lo, zero, &mut needs)?;
        }
        if cc == Cc::Ne {
            if by.lo != one || by.hi != one || self.n.defined_in(l, limit) || !asks_next {
                return None;
            }
            self.need(if signed { Cc::Slt } else { Cc::Ult }, start.hi, end.lo, &mut needs)?;
        }
        let most = if signed { BinOp::SMax } else { BinOp::UMax };
        let is_begun = asks_next && by.hi == one && x == next && matches!(cc, Cc::Ult | Cc::Slt) && holds_at_first(self.e.f, &self.n.cfg, shape.pre, cc, init, limit);
        let is_one = |r: &Range| r.lo == r.hi;
        let last = if is_begun {
            self.bin(BinOp::Sub, end.hi, one)
        } else if matches!(cc, Cc::Ule | Cc::Sle) {
            end.hi
        } else {
            let least = self.int(if signed { i32::MIN as i64 + 1 } else { 1 });
            let end = self.bin(most, end.hi, least);
            self.bin(BinOp::Sub, end, one)
        };
        let ck = if signed { CkOp::SAdd } else { CkOp::UAdd };
        let last = if asks_next { last } else { self.exact(ck, last, by.hi, &mut needs)? };
        let hi = if is_begun && is_one(&start) && is_one(&end) { last } else { self.bin(most, start.hi, last) };
        let never_wraps = is_begun || own == Some(signed) || by.hi == one && cc != Cc::Ule && cc != Cc::Sle && asks_next && self.known(start.hi).is_some_and(|k| if signed { k != i32::MAX as i64 } else { k as u32 != u32::MAX });
        if !never_wraps {
            self.exact(ck, hi, by.hi, &mut needs)?;
        }
        self.seen(Some(Range { lo: start.lo, hi, needs }), signed, wanted)
    }
    fn tells_through(&self, wide: Value, of: Value, cc: Cc, signed: bool) -> bool {
        let is_kept = wide == of || matches!(cc, Cc::Slt | Cc::Sle | Cc::Ult | Cc::Ule | Cc::Eq);
        is_kept || matches!((self.e.f.def_inst(wide), signed), (Some(Inst::Cast(CastOp::Zext, ..)), false) | (Some(Inst::Cast(CastOp::Sext, ..)), true))
    }
    fn stripped(&self, mut v: Value, of: Value) -> bool {
        while v != of {
            match self.e.f.def_inst(v) {
                Some(Inst::Cast(CastOp::Zext | CastOp::Sext, _, x)) if self.e.f.ty(x) == Type::I32 => v = x,
                _ => return false,
            }
        }
        true
    }
    fn holds(&mut self, c: Value, wanted: bool) -> Option<Needs> {
        if let Some(k) = self.known(c) {
            return (wanted == (k & 1 != 0)).then(Vec::new);
        }
        if !self.is_inside(c) {
            return Some(vec![(c, wanted)]);
        }
        if let Some(c) = self.copied(c) {
            return Some(vec![(c, wanted)]);
        }
        match self.e.f.def_inst(c)? {
            Inst::Bin(BinOp::Xor, x, y) if self.known(y).is_some_and(|k| k & 1 != 0) => self.holds(x, !wanted),
            Inst::Bin(BinOp::And, x, y) if wanted => self.all_hold(x, y, wanted),
            Inst::Bin(BinOp::Or, x, y) if !wanted => self.all_hold(x, y, wanted),
            Inst::Cmp(cc, x, y) => {
                let cc = if wanted { cc } else { cc.negate() };
                let (cc, x, y) = if matches!(cc, Cc::Ugt | Cc::Uge | Cc::Sgt | Cc::Sge) { (cc.swap(), y, x) } else { (cc, x, y) };
                match cc {
                    Cc::Eq => None,
                    Cc::Ne => {
                        let (a, b) = (self.range(x, false)?, self.range(y, false)?);
                        let mut needs = a.needs;
                        join(&mut needs, &b.needs);
                        let is_less = self.known(a.lo) == Some(0) && self.known(a.hi) == Some(0);
                        let (low, high) = if is_less { (a.hi, b.lo) } else { (b.hi, a.lo) };
                        self.need(Cc::Ult, low, high, &mut needs)?;
                        Some(needs)
                    }
                    _ => {
                        let signed = matches!(cc, Cc::Slt | Cc::Sle);
                        let (a, b) = (self.range(x, signed)?, self.range(y, signed)?);
                        let mut needs = a.needs;
                        join(&mut needs, &b.needs);
                        self.need(cc, a.hi, b.lo, &mut needs)?;
                        Some(needs)
                    }
                }
            }
            _ => None,
        }
    }
    fn whole_group_is_below(&mut self, i: InstId, own: u32) -> Option<Value> {
        let Inst::Cmp(Cc::Ult, x, end) = self.e.f.insts[i].op else { return None };
        let Inst::Bin(BinOp::Add, a, b) = self.e.f.def_inst(x)? else { return None };
        let lanes = |v: Value| match self.e.f.values[v].def {
            Def::Param(Function::ENTRY, k) => self.limits.iter().find(|l| l.0 == k).map(|l| l.1 + 1),
            _ => None,
        };
        let (first, lanes) = lanes(a).map(|n| (b, n)).or_else(|| lanes(b).map(|n| (a, n)))?;
        let (group, by) = match self.e.f.def_inst(first)? {
            Inst::Bin(BinOp::Shl, g, k) => (g, 1i64.checked_shl(self.known(k)? as u32)?),
            Inst::Bin(BinOp::Mul, g, k) => (g, self.known(k)?),
            _ => return None,
        };
        if by != lanes || by < 2 || !matches!(self.e.f.values[group].def, Def::Param(Function::ENTRY, k) if k == own) {
            return None;
        }
        let end = self.range(end, false).filter(|r| r.lo == r.hi && r.needs.is_empty())?.lo;
        let by = self.int(by);
        let groups = self.bin(BinOp::UDiv, end, by);
        Some(self.ins(Inst::Cmp(Cc::Ult, group, groups)))
    }
    fn all_hold(&mut self, x: Value, y: Value, wanted: bool) -> Option<Needs> {
        let mut needs = self.holds(x, wanted)?;
        join(&mut needs, &self.holds(y, wanted)?);
        Some(needs)
    }
}

fn is_run(f: &Function, n: &Nest, l: LoopId) -> bool {
    let (Some(shape), parent) = (&n.shape[l], n.loops.loops[l].parent) else { return false };
    let Some(around) = n.shape.get(parent).and_then(|s| s.as_ref()) else { return false };
    if n.cfg.dominates(shape.pre, around.latch) {
        return true;
    }
    let [from] = n.cfg.preds[shape.pre][..] else { return false };
    let Term::Br { cond: asked, .. } = f.blocks[from].term else { return false };
    let Term::Br { cond: again, .. } = f.blocks[shape.latch].term else { return false };
    let limits = |c: Value| if let Some(Inst::Cmp(_, x, y)) = f.def_inst(c) { [x, y] } else { [Value::NONE; 2] };
    let same = |x: Value, y: Value| x.is_some() && y.is_some() && (x == y || f.as_iconst(x).is_some() && f.as_iconst(x) == f.as_iconst(y));
    n.cfg.dominates(from, around.latch) && limits(asked).iter().any(|x| limits(again).iter().any(|y| same(*x, *y)))
}

fn asked(a: &mut Ahead, i: InstId) -> Option<Needs> {
    match a.e.f.insts[i].op {
        Inst::Check(c, _) => a.holds(c, true),
        Inst::Ck(o, x, y) => a.sums(o.wrapping(), x, y, matches!(o, CkOp::SAdd | CkOp::SSub | CkOp::SMul)).map(|r| r.needs),
        _ => None,
    }
}

fn marked(f: &Function, blocks: &[Block]) -> Vec<bool> {
    let mut all = vec![false; f.blocks.len()];
    blocks.iter().for_each(|b| all[b.0 as usize] = true);
    all
}

fn depends_on(f: &Function, v: Value, on: &[Value], depth: u32) -> bool {
    if on.contains(&v) {
        return true;
    }
    let mut any = false;
    if depth > 0 && let Some(op @ (Inst::Bin(..) | Inst::Un(..) | Inst::Cast(..) | Inst::Cmp(..) | Inst::Select(..) | Inst::Ck(..) | Inst::Ovf(..))) = f.def_inst(v) {
        f.operands(&op, |x| any = any || depends_on(f, x, on, depth - 1));
    }
    any
}

fn is_kept_from_the_ends(f: &Function, n: &Nest, header: Block, b: Block) -> bool {
    let counts: Vec<Value> = f.blocks[header].params.iter().copied().filter(|p| f.ty(*p) == Type::I32).collect();
    let on_counts = |v: Value| depends_on(f, v, &counts, MOST_BETWEEN);
    let mut at = b;
    while at != header {
        let before = n.cfg.idom[at];
        if let Term::Br { cond, .. } = f.blocks[before].term
            && on_counts(cond)
        {
            let mut open = vec![cond];
            while let Some(c) = open.pop() {
                match f.def_inst(c) {
                    Some(Inst::Bin(BinOp::And | BinOp::Or | BinOp::Xor, x, y)) if f.ty(c) == Type::B1 => open.extend([x, y]),
                    Some(Inst::Cmp(Cc::Eq | Cc::Ne, x, y)) if f.as_iconst(x).is_none() && f.as_iconst(y).is_none() => {}
                    Some(Inst::Fcmp(..) | Inst::Iconst(..)) => {}
                    _ if !on_counts(c) => {}
                    _ => return true,
                }
            }
        }
        at = before;
    }
    false
}

fn plan(f: &mut Function, n: &Nest, l: LoopId, asks_perhaps: bool) -> Option<Plan> {
    let blocks = &n.loops.loops[l].blocks;
    let shape = n.shape[l].as_ref()?;
    let size: usize = blocks.iter().map(|b| f.blocks[*b].insts.len()).sum();
    if size > MOST_COPIED {
        return None;
    }
    let mut surely: Vec<InstId> = vec![];
    let mut perhaps: Vec<InstId> = vec![];
    for &b in blocks {
        let mut at = n.loops.of[b];
        let mut is_sure = n.shape[at].as_ref().is_some_and(|s| n.cfg.dominates(b, s.latch));
        while is_sure && at != l {
            is_sure = is_run(f, n, at);
            at = n.loops.loops[at].parent;
        }
        let own = f.blocks[b].insts.iter().copied().filter(|i| is_asked(&f.insts[*i].op));
        is_sure |= asks_perhaps && !f.blocks[b].cold && !is_kept_from_the_ends(f, n, shape.header, b);
        if is_sure { surely.extend(own) } else { perhaps.extend(own) }
    }
    let inside = marked(f, blocks);
    let mut a = Ahead { e: Emit::new(f, Span::NONE), n, inside: &inside, same: None, limits: &[], facts: vec![], looks: 0, deep: 0, ranges: FxHashMap::default(), made: FxHashMap::default() };
    let mut out = Plan { gone: vec![], needs: vec![], emitted: vec![] };
    for i in surely {
        if let Some(needs) = asked(&mut a, i) {
            join(&mut out.needs, &needs);
            out.gone.push(i);
        }
    }
    for i in perhaps {
        if let Some(needs) = asked(&mut a, i)
            && needs.iter().all(|x| out.needs.contains(x))
        {
            out.gone.push(i);
        }
    }
    out.emitted = a.e.out;
    (!out.gone.is_empty() && out.needs.len() <= MOST_ASKED).then_some(out)
}

fn chosen(f: &mut Function, n: &Nest, l: LoopId) -> Vec<(LoopId, Plan)> {
    let own = plan(f, n, l, false);
    let children: Vec<LoopId> = n.loops.loops.ids().filter(|c| n.loops.loops[*c].parent == l).collect();
    let inner: Vec<(LoopId, Plan)> = children.into_iter().flat_map(|c| chosen(f, n, c)).collect();
    match own {
        Some(p) if inner.iter().all(|(_, q)| q.gone.iter().all(|i| p.gone.contains(i))) => vec![(l, p)],
        _ => inner,
    }
}

fn holds_all(f: &mut Function, pre: Block, needs: &Needs) -> Value {
    let mut e = Emit::new(f, Span::NONE);
    let mut joined = |all: Vec<Value>, op: BinOp| {
        let mut all = all;
        while all.len() > 1 {
            all = all.chunks(2).map(|p| if let [x, y] = p { e.ins(Inst::Bin(op, *x, *y)) } else { p[0] }).collect();
        }
        all.first().copied()
    };
    let pick = |wanted: bool| needs.iter().filter(|n| n.1 == wanted).map(|n| n.0).collect::<Vec<_>>();
    let (good, bad) = (joined(pick(true), BinOp::And), joined(pick(false), BinOp::Or));
    let one = e.ins(Inst::Iconst(Type::B1, 1));
    let bad = bad.map(|b| e.ins(Inst::Bin(BinOp::Xor, b, one)));
    let all = match (good, bad) {
        (Some(x), Some(y)) => e.ins(Inst::Bin(BinOp::And, x, y)),
        (x, y) => x.or(y).unwrap_or(one),
    };
    e.append_to(pre);
    all
}

fn free_of(f: &mut Function, gone: &[InstId]) {
    for i in gone {
        f.insts[*i].op = match f.insts[*i].op {
            Inst::Ck(o, x, y) => Inst::Bin(o.wrapping(), x, y),
            _ => Inst::Nop,
        };
    }
}

fn base(f: &Function, mut p: Value) -> Value {
    while let Some(Inst::Addr { base, .. }) = f.def_inst(p) {
        p = base;
    }
    p
}

fn only_read(f: &Function, n: &Nest) -> impl Fn(&Function, Value) -> bool + use<> {
    let mut is_written = vec![false; f.values.len()];
    for b in &n.cfg.rpo {
        for i in &f.blocks[*b].insts {
            if !matches!(f.insts[*i].op, Inst::Load(..) | Inst::Addr { .. } | Inst::Valid(..)) {
                f.operands(&f.insts[*i].op, |v| if f.ty(v).is_ptr() { is_written[base(f, v).0 as usize] = true });
            }
        }
        f.term_operands(&f.blocks[*b].term, |v| if f.ty(v).is_ptr() { is_written[base(f, v).0 as usize] = true });
    }
    move |f, p| matches!(f.values[p].def, Def::Param(Function::ENTRY, k) if f.sig.params[k as usize].has(Param::NOALIAS)) && !is_written[p.0 as usize]
}

fn same_for_all(f: &Function, n: &Nest) -> Vec<bool> {
    let is_given = only_read(f, n);
    let mut same = vec![false; f.values.len()];
    for b in &n.cfg.rpo {
        for i in &f.blocks[*b].insts {
            let node = &f.insts[*i];
            let is_same = match node.op {
                Inst::Load(_, p, ..) => is_given(f, p),
                op if op.is_const() => true,
                Inst::Bin(..) | Inst::Un(..) | Inst::Cast(..) | Inst::Cmp(..) | Inst::Select(..) | Inst::Ck(..) => {
                    let mut all = true;
                    f.operands(&node.op, |v| all &= same[v.0 as usize]);
                    all
                }
                _ => false,
            };
            node.results().for_each(|v| same[v.0 as usize] = is_same);
        }
    }
    same
}

fn start(f: &Function, n: &Nest, only_tells: &impl Fn(&Inst) -> bool) -> (Block, usize) {
    let mut b = Function::ENTRY;
    loop {
        if let Some(k) = f.blocks[b].insts.iter().position(|i| is_asked(&f.insts[*i].op) || f.insts[*i].op.has_effect() && !only_tells(&f.insts[*i].op)) {
            return (b, k);
        }
        let end = (b, f.blocks[b].insts.len());
        let is_left = |t: Block| f.blocks[t].insts.is_empty() && matches!(f.blocks[t].term, Term::Ret(_));
        let next = match f.blocks[b].term {
            Term::Jump(t) => t.block,
            Term::Br { then, els, .. } if is_left(then.block) => els.block,
            Term::Br { then, els, .. } if is_left(els.block) => then.block,
            _ => return end,
        };
        if n.cfg.preds[next].len() != 1 || !f.blocks[next].params.is_empty() {
            return end;
        }
        b = next;
    }
}

pub type Limits = Vec<(u32, i64)>;

pub fn limits(f: &Function) -> Limits {
    let all = f.blocks[Function::ENTRY].insts.iter();
    all.filter_map(|i| {
        let Inst::Assume(c) = f.insts[*i].op else { return None };
        let Some(Inst::Cmp(Cc::Ult, x, y)) = f.def_inst(c) else { return None };
        let Def::Param(Function::ENTRY, k) = f.values[x].def else { return None };
        f.as_iconst(y).filter(|end| *end > 0).map(|end| (k, end - 1))
    })
    .collect()
}

pub fn ask_for_all(f: &mut Function, limits: &Limits, group: Option<u32>, only_tells: &impl Fn(&Inst) -> bool) {
    let mut k = Known::default();
    canon::run(f, &mut k);
    let n = k.take(f);
    let asked_at: Vec<Block> = n.cfg.rpo.iter().copied().filter(|b| f.blocks[*b].insts.iter().any(|i| is_asked(&f.insts[*i].op))).collect();
    let size: usize = n.cfg.rpo.iter().map(|b| f.blocks[*b].insts.len()).sum();
    if asked_at.is_empty() || size > MOST_LOOKED_AT {
        return;
    }
    let (pre, at) = start(f, &n, only_tells);
    let later = f.blocks[pre].insts.split_off(at);
    let first = f.add_block();
    f.blocks[first].insts = later;
    f.blocks[first].term = std::mem::replace(&mut f.blocks[pre].term, Term::Jump(Target { block: first, args: Default::default() }));
    f.blocks[first].term_span = f.blocks[pre].term_span;
    let mut k = Known::default();
    let n = k.take(f);
    let blocks: Vec<Block> = n.cfg.rpo.iter().copied().filter(|b| n.cfg.dominates(first, *b)).collect();
    let inside = marked(f, &blocks);
    let same = same_for_all(f, &n);
    let ends: Vec<Block> = blocks.iter().copied().filter(|b| {
        let mut leaves = matches!(f.blocks[*b].term, Term::Ret(_));
        f.successors(*b, |t| leaves |= !inside[t.block.0 as usize]);
        leaves
    }).collect();
    let mut a = Ahead { e: Emit::new(f, Span::NONE), n: &n, inside: &inside, same: Some(&same), limits, facts: vec![], looks: 0, deep: 0, ranges: FxHashMap::default(), made: FxHashMap::default() };
    a.facts = a.facts_on_the_way(first, Function::ENTRY);
    let (mut gone, mut needs): (Vec<InstId>, Needs) = (vec![], vec![]);
    let mut is_certain = true;
    for &b in &blocks {
        let items: Vec<InstId> = a.e.f.blocks[b].insts.iter().copied().filter(|i| is_asked(&a.e.f.insts[*i].op)).collect();
        if items.is_empty() {
            continue;
        }
        let is_sure = ends.iter().all(|e| n.cfg.dominates(b, *e));
        let facts = a.facts_on_the_way(b, first);
        let found = a.under(facts, |a| items.iter().map(|i| asked(a, *i)).collect::<Vec<_>>());
        for (i, own) in items.into_iter().zip(found) {
            match own {
                Some(own) => {
                    is_certain &= is_sure || own.iter().all(|x| needs.contains(x));
                    join(&mut needs, &own);
                    gone.push(i);
                }
                None => is_certain = false,
            }
        }
    }
    let (mut whole, mut groups): (Vec<InstId>, Needs) = (vec![], vec![]);
    if let Some(group) = group.filter(|_| !needs.is_empty()) {
        let all: Vec<InstId> = blocks.iter().flat_map(|b| &a.e.f.blocks[*b].insts).copied().collect();
        for i in all {
            if let Some(c) = a.whole_group_is_below(i, group) {
                join(&mut groups, &vec![(c, true)]);
                whole.push(i);
            }
        }
    }
    let emitted = a.e.out;
    if gone.is_empty() || needs.len() > MOST_ASKED_FOR_ALL {
        return;
    }
    f.blocks[pre].insts.extend(emitted);
    if !needs.is_empty() {
        let fits = holds_all(f, pre, &needs);
        let mut twin = Cloner::default();
        twin.region(f, &blocks);
        let to = |block| Target { block, args: Default::default() };
        let mut pre = pre;
        for (cond, _) in std::iter::once((fits, true)).chain(groups) {
            let next = f.add_block();
            f.blocks[pre].term = Term::Br { cond, then: to(next), els: to(twin.block(first)), hint: Hint::Likely };
            pre = next;
        }
        f.blocks[pre].term = Term::Jump(to(first));
        if is_certain {
            blocks.iter().for_each(|b| f.blocks[twin.block(*b)].cold = true);
        }
    }
    free_of(f, &gone);
    whole.iter().for_each(|i| f.insts[*i].op = Inst::Iconst(Type::B1, 1));
}

pub fn write_out_what_asks(f: &mut Function) -> bool {
    let mut k = Known::default();
    let asking = |f: &Function, k: &mut Known| -> Vec<Block> {
        let asks = |b: &Block| !f.blocks[*b].cold && f.blocks[*b].insts.iter().any(|i| is_asked(&f.insts[*i].op));
        k.cfg(f).1.loops.iter().filter(|l| l.blocks.iter().any(asks)).map(|l| l.header).collect()
    };
    if asking(f, &mut k).is_empty() {
        return false;
    }
    let is_turned = canon::run(f, &mut k);
    let asking = asking(f, &mut k);
    unroll::full_up_to(f, &mut k, |h| asking.contains(&h), MOST_WRITTEN_OUT) | is_turned
}

pub fn ask_before_loops(f: &mut Function, meets: &impl Fn(&Inst) -> bool) {
    let mut k = Known::default();
    if k.cfg(f).1.loops.is_empty() {
        return;
    }
    canon::run(f, &mut k);
    let n = k.take(f);
    let tops: Vec<LoopId> = n.loops.loops.ids().filter(|l| n.loops.loops[*l].parent.is_none()).collect();
    for l in tops {
        let found = chosen(f, &n, l);
        ask(f, &n, found, meets);
    }
    let mut k = Known::default();
    let n = k.take(f);
    let innermost: Vec<LoopId> = n.shape.iter_enumerated().filter(|(_, s)| s.as_ref().is_some_and(|s| s.innermost)).map(|(l, _)| l).collect();
    for l in innermost {
        let found = plan(f, &n, l, true).map(|p| (l, p));
        ask(f, &n, found, meets);
    }
}

fn reached(f: &Function, blocks: &[Block], header: Block, from: Block, without: Option<Block>) -> Vec<Block> {
    let (mut met, mut open) = (vec![], vec![from]);
    while let Some(b) = open.pop() {
        f.successors(b, |t| if t.block != header && Some(t.block) != without && blocks.contains(&t.block) && !met.contains(&t.block) {
            met.push(t.block);
            open.push(t.block);
        });
    }
    met
}

fn may_ask_alone(f: &Function, n: &Nest, l: LoopId) -> bool {
    let blocks = &n.loops.loops[l].blocks;
    let all = || blocks.iter().flat_map(|b| &f.blocks[*b].insts).map(|i| &f.insts[*i].op);
    if all().any(|op| op.writes_mem()) {
        return false;
    }
    let is_given = only_read(f, n);
    let mut open: Vec<Value> = vec![];
    all().filter(|op| is_asked(op)).for_each(|op| f.operands(op, |v| open.push(v)));
    let shape = n.shape[l].as_ref().unwrap();
    let ends: Vec<Block> = shape.exits.iter().map(|e| e.0).chain([shape.latch]).collect();
    let decides = |b: Block| if let Term::Br { cond, .. } | Term::Switch { val: cond, .. } = f.blocks[b].term { Some(cond) } else { None };
    let matters = |b: Block| ends.contains(&b) || f.blocks[b].insts.iter().any(|i| is_asked(&f.insts[*i].op));
    let branches: Vec<(Block, Value, Vec<Block>)> = blocks.iter().filter_map(|b| Some((*b, decides(*b)?, reached(f, blocks, shape.header, *b, None)))).collect();
    for (b, cond, after) in &branches {
        let may_be_left_out = |x: Block| x != *b && ends.iter().any(|e| *e != x && (e == b || reached(f, blocks, shape.header, *b, Some(x)).contains(e)));
        if ends.contains(b) || after.iter().any(|x| matters(*x) && may_be_left_out(*x)) {
            open.push(*cond);
        }
    }
    let mut met: FxHashSet<Value> = FxHashSet::default();
    let mut steps = 0;
    while let Some(v) = open.pop() {
        if !n.defined_in(l, v) || !met.insert(v) {
            continue;
        }
        match f.values[v].def {
            Def::Param(b, k) => {
                n.cfg.preds[b].iter().for_each(|from| f.successors(*from, |t| if t.block == b { open.push(f.vals[t.args][k as usize]) }));
                if b != shape.header {
                    open.extend(branches.iter().filter(|(_, _, after)| after.contains(&b)).map(|x| x.1));
                }
            }
            Def::Inst(i, _) => {
                let op = &f.insts[i].op;
                if !(op.is_pure() || is_asked(op) || matches!(op, Inst::Load(_, p, ..) if is_given(f, base(f, *p)))) {
                    return false;
                }
                steps += 1;
                f.operands(op, |v| open.push(v));
            }
        }
    }
    steps * 2 <= all().count()
}

fn ask_alone(f: &mut Function, first_new: usize, to: Block) {
    for b in (first_new..f.blocks.len()).map(|b| Block(b as u32)).filter(|b| *b != to) {
        f.map_targets(b, |t| if (t.block.0 as usize) < first_new { Target { block: to, args: Default::default() } } else { t });
    }
}

fn is_the_same(f: &Function, x: Value, y: Value, deep: usize) -> bool {
    let (Some(a), Some(b)) = (f.def_inst(x), f.def_inst(y)) else { return x == y };
    x == y || a == b && a.is_pure() || deep > 0 && match (a, b) {
        (Inst::Bin(o, a, b), Inst::Bin(p, c, d)) => o == p && f.ty(x) == f.ty(y) && is_the_same(f, a, c, deep - 1) && is_the_same(f, b, d, deep - 1),
        (Inst::Cmp(o, a, b), Inst::Cmp(p, c, d)) => {
            let same = |c, d| is_the_same(f, a, c, deep - 1) && is_the_same(f, b, d, deep - 1);
            o == p && same(c, d) || o == p.swap() && same(d, c)
        }
        _ => false,
    }
}

fn is_refused(f: &Function, n: &Nest, at: Block, cond: Value) -> bool {
    const DEEPEST: usize = 6;
    let mut b = at;
    while b != Function::ENTRY {
        if let [from] = n.cfg.preds[b][..]
            && let Term::Br { cond: own, then, els, .. } = f.blocks[from].term
            && els.block == b
            && then.block != b
            && is_the_same(f, own, cond, DEEPEST)
        {
            return true;
        }
        b = n.cfg.idom[b];
    }
    false
}

fn ask(f: &mut Function, n: &Nest, found: impl IntoIterator<Item = (LoopId, Plan)>, meets: &impl Fn(&Inst) -> bool) {
    for (l, p) in found {
        let shape = n.shape[l].as_ref().unwrap();
        if f.blocks[shape.pre].cold || f.blocks[shape.header].cold {
            continue;
        }
        let pre = shape.pre;
        f.blocks[pre].insts.extend(p.emitted);
        if n.loops.loops[l].blocks.iter().flat_map(|b| &f.blocks[*b].insts).any(|i| meets(&f.insts[*i].op)) {
            let same = same_for_all(f, n);
            if !p.needs.iter().all(|(v, _)| same[v.0 as usize]) {
                continue;
            }
        }
        if !p.needs.is_empty() {
            let fits = holds_all(f, pre, &p.needs);
            if is_refused(f, n, pre, fits) {
                continue;
            }
            let (is_alone, first_new) = (may_ask_alone(f, n, l), f.blocks.len());
            let fast = in_two_versions(f, n, l, fits);
            if is_alone {
                ask_alone(f, first_new, fast);
            }
        }
        free_of(f, &p.gone);
    }
}
