use crate::cfg::{Cfg, LoopId, Loops};
use crate::{Block, Function};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Label {
    After(Block),
    Loop(Block),
}

pub trait Nesting {
    type Out;
    fn open(&mut self, label: Label, out: &mut Self::Out);
    fn close(&mut self, out: &mut Self::Out);
    fn go(&mut self, label: Label, out: &mut Self::Out);
    fn own(&mut self, plan: &mut Plan, b: Block, fall: Option<Block>, out: &mut Self::Out) -> bool;
}

pub struct Plan<'a> {
    cfg: &'a Cfg,
    under: Vec<Vec<Block>>,
    joins: Vec<bool>,
    children: Vec<Vec<Block>>,
}

pub fn nest<N: Nesting>(mut plan: Plan, to: &mut N, out: &mut N::Out) -> bool {
    plan.tree(to, Function::ENTRY, None, out)
}

impl<'a> Plan<'a> {
    pub fn new(cfg: &'a Cfg, loops: &Loops, labelled: impl Fn(Block) -> Vec<Block>) -> Plan<'a> {
        Plan::leaving_inside(cfg, loops, labelled, |_| false)
    }
    pub fn leaving_inside(cfg: &'a Cfg, loops: &Loops, labelled: impl Fn(Block) -> Vec<Block>, passes_on: impl Fn(Block) -> bool) -> Plan<'a> {
        let n = cfg.order.len();
        let mut home = loops.of.clone();
        for &b in &cfg.rpo {
            if let [from] = cfg.preds[b][..]
                && passes_on(b)
            {
                home[b] = home[from];
            }
        }
        let some = |l: LoopId| l.is_some().then_some(l);
        let within = |l: LoopId, b: Block| std::iter::successors(some(home[b]), |l| some(loops.loops[*l].parent)).any(|x| x == l);
        let mut p = Plan { cfg, under: vec![vec![]; n], joins: vec![false; n], children: vec![vec![]; n] };
        for &b in &cfg.rpo {
            let forward = cfg.preds[b].iter().filter(|q| !p.is_back(**q, b)).count();
            p.joins[b.0 as usize] |= forward > 1;
            for t in labelled(b).into_iter().filter(|t| cfg.order[*t] > cfg.order[b]) {
                p.joins[t.0 as usize] = true;
            }
        }
        for &b in cfg.rpo.iter().skip(1) {
            let above = cfg.idom[b];
            let mut outermost = None;
            let mut l = home[above];
            while l.is_some() {
                if !within(l, b) {
                    outermost = Some(l);
                }
                l = loops.loops[l].parent;
            }
            if let Some(l) = outermost {
                p.joins[b.0 as usize] = true;
                p.under[loops.loops[l].header.0 as usize].push(b);
            } else {
                p.children[above.0 as usize].push(b);
            }
        }
        p
    }

    fn is_back(&self, from: Block, to: Block) -> bool {
        self.cfg.order[to] <= self.cfg.order[from]
    }
    pub fn label(&self, from: Block, to: Block) -> Label {
        if self.is_back(from, to) { Label::Loop(to) } else { Label::After(to) }
    }
    pub fn has_label(&self, from: Block, to: Block) -> bool {
        self.is_back(from, to) || self.joins[to.0 as usize]
    }
    pub fn falls_to(&self, from: Block, to: Block, fall: Option<Block>) -> bool {
        fall == Some(to) && !self.is_back(from, to)
    }

    pub fn tree<N: Nesting>(&mut self, to: &mut N, b: Block, fall: Option<Block>, out: &mut N::Out) -> bool {
        let mut outside = std::mem::take(&mut self.under[b.0 as usize]);
        let is_loop = self.cfg.preds[b].iter().any(|p| self.is_back(*p, b));
        let mut inside: Vec<Block> = std::mem::take(&mut self.children[b.0 as usize]).into_iter().filter(|c| self.joins[c.0 as usize]).collect();
        if !is_loop {
            outside.append(&mut inside);
        }
        self.wrapped(to, outside, fall, out, |s, to, fall, out| {
            if !is_loop {
                return to.own(s, b, fall, out);
            }
            to.open(Label::Loop(b), out);
            let falls = s.wrapped(to, inside, fall, out, |s, to, fall, out| to.own(s, b, fall, out));
            to.close(out);
            falls
        })
    }

    fn wrapped<N: Nesting>(&mut self, to: &mut N, mut joins: Vec<Block>, fall: Option<Block>, out: &mut N::Out, first: impl FnOnce(&mut Self, &mut N, Option<Block>, &mut N::Out) -> bool) -> bool {
        joins.sort_by_key(|j| self.cfg.order[*j]);
        joins.iter().rev().for_each(|j| to.open(Label::After(*j), out));
        let mut falls = first(self, to, joins.first().copied().or(fall), out);
        for (k, &j) in joins.iter().enumerate() {
            to.close(out);
            falls = self.tree(to, j, joins.get(k + 1).copied().or(fall), out);
        }
        falls
    }

    pub fn go<N: Nesting>(&mut self, to: &mut N, from: Block, target: Block, fall: Option<Block>, out: &mut N::Out) -> bool {
        if !self.has_label(from, target) {
            return self.tree(to, target, fall, out);
        }
        if self.falls_to(from, target, fall) {
            return true;
        }
        to.go(self.label(from, target), out);
        false
    }
}
