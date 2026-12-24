use crate::facts::Fact;
use crate::fold;
use dream_ir::cfg::Cfg;
use dream_ir::*;

const LOOKS: u32 = 16;
const MAX_CHANGES: u8 = 4;

struct Number {
    index: u32,
    by: u64,
    least: u64,
}

struct Counter {
    index: u32,
    down: i128,
    up: i128,
}

struct Head {
    block: Block,
    numbers: Vec<Number>,
    counters: Vec<Counter>,
    turns: Option<u32>,
    changes: u8,
}

#[derive(Default)]
pub struct Dwindling {
    heads: Vec<Head>,
}

struct Ways<'a> {
    f: &'a Function,
    cfg: &'a Cfg,
    head: Block,
    looks: u32,
}

impl Ways<'_> {
    fn handed(&self, to: Block, index: usize) -> Option<Vec<Value>> {
        let count = self.f.blocks[to].params.len();
        let mut all = vec![];
        let mut whole = true;
        for (k, p) in self.cfg.preds[to].iter().enumerate() {
            if self.cfg.preds[to][..k].contains(p) || to == self.head && !self.cfg.dominates(to, *p) {
                continue;
            }
            self.f.successors(*p, |t| {
                if t.block == to {
                    match index.checked_sub(count - t.args.len()) {
                        Some(at) => all.push(self.f.vals[t.args][at]),
                        None => whole = false,
                    }
                }
            });
        }
        (whole && !all.is_empty()).then_some(all)
    }
    fn joined<T>(&mut self, v: Value, each: fn(&mut Self, Value, Value) -> Option<T>, both: fn(T, T) -> T, start: Value) -> Option<T> {
        let Def::Param(d, k) = self.f.values[v].def else { return None };
        let place = self.cfg.place(d);
        if d == self.head || !self.cfg.dominates(self.head, d) || self.cfg.preds[d].iter().any(|p| self.cfg.place(*p) >= place) {
            return None;
        }
        self.every(self.handed(d, k as usize)?, each, both, start)
    }
    fn every<T>(&mut self, all: Vec<Value>, each: fn(&mut Self, Value, Value) -> Option<T>, both: fn(T, T) -> T, start: Value) -> Option<T> {
        let mut found = None;
        for v in all {
            let one = each(self, v, start)?;
            found = Some(match found {
                Some(x) => both(x, one),
                None => one,
            });
        }
        found
    }
    fn divided(&mut self, v: Value, start: Value) -> Option<u64> {
        if v == start {
            return Some(1);
        }
        self.looks = self.looks.checked_sub(1)?;
        let bits = self.f.ty(v).scalar_bits();
        match self.f.def_inst(v) {
            Some(Inst::Bin(BinOp::UDiv, x, k)) => {
                let k = self.f.as_iconst(k)? as u64 & fold::mask(bits);
                (k > 0).then_some(self.divided(x, start)?.saturating_mul(k))
            }
            Some(Inst::Bin(BinOp::LShr, x, k)) => {
                let k = self.f.as_iconst(k)? as u64 & (bits as u64 - 1);
                Some(self.divided(x, start)?.saturating_mul(1 << k))
            }
            Some(Inst::Select(_, x, y)) => Some(self.divided(x, start)?.min(self.divided(y, start)?)),
            Some(_) => None,
            None => self.joined(v, Self::divided, u64::min, start),
        }
    }
    fn stepped(&mut self, v: Value, start: Value) -> Option<(i128, i128)> {
        if v == start {
            return Some((0, 0));
        }
        self.looks = self.looks.checked_sub(1)?;
        let both = |a: (i128, i128), b: (i128, i128)| (a.0.min(b.0), a.1.max(b.1));
        let (x, k, up) = match self.f.def_inst(v) {
            Some(Inst::Bin(BinOp::Add, x, k) | Inst::Ck(CkOp::UAdd | CkOp::SAdd, x, k)) => (x, k, true),
            Some(Inst::Bin(BinOp::Sub, x, k) | Inst::Ck(CkOp::USub | CkOp::SSub, x, k)) => (x, k, false),
            Some(Inst::Select(_, x, y)) => return Some(both(self.stepped(x, start)?, self.stepped(y, start)?)),
            Some(_) => return None,
            None => return self.joined(v, Self::stepped, both, start),
        };
        let k = self.f.as_iconst(k)? as i128;
        let k = if up { k } else { -k };
        let (down, up) = self.stepped(x, start)?;
        Some((down + k, up + k))
    }
    fn round<T>(&mut self, index: usize, each: fn(&mut Self, Value, Value) -> Option<T>, both: fn(T, T) -> T) -> Option<T> {
        let start = self.f.blocks[self.head].params[index];
        if !Fact::tracks(self.f.ty(start)) || !self.f.ty(start).is_int() || self.f.ty(start) == Type::B1 {
            return None;
        }
        self.looks = LOOKS;
        self.every(self.handed(self.head, index)?, each, both, start)
    }
}

impl Dwindling {
    pub fn of(f: &Function, cfg: &Cfg) -> Dwindling {
        let mut heads = vec![];
        if !f.blocks.iter().any(|b| b.insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Bin(BinOp::UDiv | BinOp::LShr, _, k) if f.as_iconst(k).is_some()))) {
            return Dwindling { heads };
        }
        for &head in &cfg.rpo {
            if head == Function::ENTRY || !cfg.preds[head].iter().any(|p| cfg.place(*p) >= cfg.place(head)) {
                continue;
            }
            let mut ways = Ways { f, cfg, head, looks: 0 };
            let params = 0..f.blocks[head].params.len();
            let numbers: Vec<_> = params.clone().filter_map(|k| Some(Number { index: k as u32, by: ways.round(k, Ways::divided, u64::min)?, least: u64::MAX })).filter(|n| n.by > 1).collect();
            if numbers.is_empty() {
                continue;
            }
            let both = |a: (i128, i128), b: (i128, i128)| (a.0.min(b.0), a.1.max(b.1));
            let counters: Vec<_> =
                params.filter_map(|k| ways.round(k, Ways::stepped, both).filter(|s| *s != (0, 0)).map(|(down, up)| Counter { index: k as u32, down: down.min(0), up: up.max(0) })).collect();
            if !counters.is_empty() {
                heads.push(Head { block: head, numbers, counters, turns: Some(0), changes: 0 });
            }
        }
        Dwindling { heads }
    }

    pub fn find(&self, b: Block) -> Option<usize> {
        self.heads.iter().position(|h| h.block == b)
    }

    pub fn goes_round(&mut self, h: usize, handed: &[Value], f: &Function, at: &[Fact]) {
        let params = &f.blocks[self.heads[h].block].params;
        for n in &mut self.heads[h].numbers {
            let (now, next) = (params[n.index as usize], handed[n.index as usize + handed.len() - params.len()]);
            n.least = n.least.min(at[now.0 as usize].umin.max(at[next.0 as usize].umin.saturating_mul(n.by)));
        }
    }

    pub fn turns_seen(&self, h: usize, first: impl Fn(usize) -> Fact) -> Option<u32> {
        let head = &self.heads[h];
        let seen = head.numbers.iter().filter(|n| n.least > 0).map(|n| {
            let (mut most, mut turns) = (first(n.index as usize).umax, 0);
            while most >= n.least {
                most /= n.by;
                turns += 1;
            }
            turns
        });
        Some(seen.min()?.max(head.turns?))
    }

    pub fn begin(&mut self, h: usize, first: impl Fn(usize) -> Fact) {
        let turns = self.turns_seen(h, first);
        let head = &mut self.heads[h];
        head.changes += (turns != head.turns) as u8;
        head.turns = turns.filter(|_| head.changes <= MAX_CHANGES);
        head.numbers.iter_mut().for_each(|n| n.least = u64::MAX);
    }

    pub fn has_settled(&self, h: usize, first: impl Fn(usize) -> Fact) -> bool {
        self.heads[h].turns.is_none() || self.turns_seen(h, first) == self.heads[h].turns
    }

    pub fn reach(&self, h: usize, k: usize, first: &Fact, ty: Type) -> Option<Fact> {
        let head = &self.heads[h];
        let (turns, c) = (head.turns? as i128, head.counters.iter().find(|c| c.index as usize == k)?);
        if first.is_empty() {
            return None;
        }
        let (down, up, top) = (c.down * turns, c.up * turns, Fact::top(ty));
        let (low, high) = (first.umin as i128 + down, first.umax as i128 + up);
        let mut reach = top;
        if low >= 0 && high <= top.umax as i128 {
            reach = reach.meet(&Fact::unsigned(ty, low as u64, high as u64), ty);
        }
        let (low, high) = (first.smin as i128 + down, first.smax as i128 + up);
        if low >= top.smin as i128 && high <= top.smax as i128 {
            reach = reach.meet(&Fact::signed(ty, low as i64, high as i64), ty);
        }
        (reach != top).then_some(reach)
    }
}
