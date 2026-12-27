use crate::sure::Sure;
use dream_base::FxHashMap;
use dream_ir::cfg::Cfg;
use dream_ir::floats::{self, Span};
use dream_ir::{BinOp, Block, CastOp, Function, Inst, InstId, Term, Type, Value};
use std::cell::Cell;

const MOST_USES: u32 = 64;

#[derive(Clone, Copy, PartialEq)]
pub enum Unfit {
    MayNotRun,
    IsSomething,
    IsAWord,
}

pub struct Needs<'a> {
    f: &'a Function,
    cfg: &'a Cfg,
    users: Vec<Vec<(InstId, Block)>>,
    ends: FxHashMap<Value, Vec<Block>>,
    made_of_words: Vec<bool>,
    unfit: Unfit,
    left: Cell<u32>,
}

impl<'a> Needs<'a> {
    pub fn new(f: &'a Function, cfg: &'a Cfg, unfit: Unfit) -> Needs<'a> {
        let mut all = Needs { f, cfg, users: vec![vec![]; f.values.len()], ends: FxHashMap::default(), made_of_words: vec![false; f.values.len()], unfit, left: Cell::new(0) };
        for &b in &cfg.rpo {
            for &i in &f.blocks[b].insts {
                let op = &f.insts[i].op;
                let mut is_made = matches!(op, Inst::Cast(CastOp::FpToSi | CastOp::FpToUi, ..));
                f.operands(op, |v| {
                    is_made |= all.made_of_words[v.0 as usize];
                    let own = &mut all.users[v.0 as usize];
                    if own.last().is_none_or(|u| u.0 != i) {
                        own.push((i, b));
                    }
                });
                f.insts[i].results().for_each(|r| all.made_of_words[r.0 as usize] = is_made);
            }
            f.term_operands(&f.blocks[b].term, |v| {
                let own = all.ends.entry(v).or_default();
                if own.last() != Some(&b) {
                    own.push(b);
                }
            });
        }
        all
    }
    pub fn of(&self, s: &Sure<'a>, b: Block, cast: InstId, x: Value) -> Span {
        if self.unfit == Unfit::MayNotRun {
            return s.of(x, floats::DEPTH);
        }
        self.left.set(MOST_USES);
        let mut all = None;
        if self.is_used(s, b, self.f.insts[cast].first, x, &mut all) { all.unwrap_or(Span::ANY) } else { s.of(x, floats::DEPTH) }
    }
    fn learn(&self, s: &mut Sure, cond: Value, is: bool) {
        s.holds_but(cond, is, &|v| self.made_of_words[v.0 as usize]);
    }
    fn on_the_way(&self, s: &Sure<'a>, from: Block, to: Block) -> Option<Sure<'a>> {
        let mut way = vec![];
        let mut at = to;
        while at != from {
            way.push(at);
            if at == Function::ENTRY || self.cfg.idom[at] == Block::NONE {
                return None;
            }
            at = self.cfg.idom[at];
        }
        let mut s = s.again();
        for b in way.into_iter().rev() {
            if let [p] = self.cfg.preds[b][..]
                && let Term::Br { cond, then, els, .. } = self.f.blocks[p].term
                && then.block != els.block
            {
                self.learn(&mut s, cond, then.block == b);
            }
        }
        Some(s)
    }
    fn is_used(&self, s: &Sure<'a>, b: Block, v: Value, x: Value, all: &mut Option<Span>) -> bool {
        if self.left.get() == 0 {
            return false;
        }
        self.left.set(self.left.get() - 1);
        let f = self.f;
        let note = |s: &Sure, all: &mut Option<Span>| {
            let own = s.of(x, floats::DEPTH);
            let now = all.map_or(own, |a| a.join(own));
            *all = Some(now);
            !now.nan || now.hi < f64::INFINITY
        };
        for &(i, to) in &self.users[v.0 as usize] {
            let Some(mut s) = self.on_the_way(s, b, to) else { return false };
            let own = &f.insts[i];
            match own.op {
                Inst::Select(c, p, q) if c != v && p != q => self.learn(&mut s, c, p == v),
                Inst::Bin(o @ (BinOp::And | BinOp::Or), p, q) if self.unfit == Unfit::IsAWord && f.ty(v) == Type::B1 && p != q => self.learn(&mut s, if p == v { q } else { p }, o == BinOp::And),
                _ => {}
            }
            let goes_on = own.op.is_pure() && !own.op.may_ub() && own.count == 1;
            if !(if goes_on { self.is_used(&s, to, own.first, x, all) } else { note(&s, all) }) {
                return false;
            }
        }
        for &to in self.ends.get(&v).into_iter().flatten() {
            let Some(mut s) = self.on_the_way(s, b, to) else { return false };
            if let Term::Br { cond, then, els, .. } = f.blocks[to].term
                && cond != v
            {
                let [yes, no] = [then, els].map(|t| f.vals[t.args].contains(&v));
                if yes != no {
                    self.learn(&mut s, cond, yes);
                }
            }
            if !note(&s, all) {
                return false;
            }
        }
        true
    }
}
