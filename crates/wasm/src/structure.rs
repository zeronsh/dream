use crate::code::{Label, Op};
use crate::locals::Locals;
use crate::op::*;
use crate::select::{Body, End, Piece};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{Block, Function};
use std::collections::HashSet;

struct Shaper<'a> {
    body: &'a mut Body,
    cfg: &'a Cfg,
    loops: &'a Loops,
    under: Vec<Vec<Block>>,
    joins: Vec<bool>,
    children: Vec<Vec<Block>>,
    tables: Vec<Vec<Label>>,
}

pub struct Shaped {
    pub ops: Vec<Op>,
    pub tables: Vec<Vec<Label>>,
}

pub fn shape(body: &mut Body, cfg: &Cfg, loops: &Loops) -> Shaped {
    let n = body.pieces.len();
    let mut s = Shaper { body, cfg, loops, under: vec![vec![]; n], joins: vec![false; n], children: vec![vec![]; n], tables: vec![] };
    s.plan();
    let mut ops = vec![];
    let falls = s.tree(Function::ENTRY, None, &mut ops);
    if falls {
        ops.push(Op::Plain(unreachable_));
    }
    Shaped { ops, tables: s.tables }
}

impl Shaper<'_> {
    fn is_back(&self, from: Block, to: Block) -> bool {
        self.cfg.order[to] <= self.cfg.order[from]
    }
    fn plan(&mut self) {
        for &b in &self.cfg.rpo {
            let forward = self.cfg.preds[b].iter().filter(|p| !self.is_back(**p, b)).count();
            self.joins[b.0 as usize] |= forward > 1;
            if let Some(End::Table(list, other)) = self.body.pieces[b].as_ref().map(|p| &p.end) {
                list.iter().chain([other]).for_each(|t| self.joins[t.0 as usize] = true);
            }
        }
        for &b in self.cfg.rpo.iter().skip(1) {
            let above = self.cfg.idom[b];
            let mut outermost = None;
            let mut l = self.loops.of[above];
            while l.is_some() {
                if !self.loops.contains(l, b) {
                    outermost = Some(l);
                }
                l = self.loops.loops[l].parent;
            }
            if let Some(l) = outermost {
                self.joins[b.0 as usize] = true;
                self.under[self.loops.loops[l].header.0 as usize].push(b);
            } else {
                self.children[above.0 as usize].push(b);
            }
        }
    }

    fn tree(&mut self, b: Block, fall: Option<Block>, out: &mut Vec<Op>) -> bool {
        let mut outside = std::mem::take(&mut self.under[b.0 as usize]);
        let is_loop = self.cfg.preds[b].iter().any(|p| self.is_back(*p, b));
        let mut inside: Vec<Block> = std::mem::take(&mut self.children[b.0 as usize]).into_iter().filter(|c| self.joins[c.0 as usize]).collect();
        if !is_loop {
            outside.append(&mut inside);
        }
        self.wrapped(outside, fall, out, |s, fall, out| {
            if !is_loop {
                return s.own(b, fall, out);
            }
            out.push(Op::Loop(Label::Loop(b)));
            let falls = s.wrapped(inside, fall, out, |s, fall, out| s.own(b, fall, out));
            out.push(Op::End);
            falls
        })
    }

    fn wrapped(&mut self, mut joins: Vec<Block>, fall: Option<Block>, out: &mut Vec<Op>, first: impl FnOnce(&mut Self, Option<Block>, &mut Vec<Op>) -> bool) -> bool {
        joins.sort_by_key(|j| self.cfg.order[*j]);
        joins.iter().rev().for_each(|j| out.push(Op::Block(Label::After(*j))));
        let mut falls = first(self, joins.first().copied().or(fall), out);
        for (k, &j) in joins.iter().enumerate() {
            out.push(Op::End);
            falls = self.tree(j, joins.get(k + 1).copied().or(fall), out);
        }
        falls
    }

    fn own(&mut self, b: Block, fall: Option<Block>, out: &mut Vec<Op>) -> bool {
        let piece = self.body.pieces[b].take().expect("a block is placed once");
        out.extend_from_slice(&piece.ops);
        match piece.end {
            End::Leave => false,
            End::Jump(t) => self.go(b, t, fall, out),
            End::Table(list, other) => {
                let labels = list.iter().chain([&other]).map(|t| self.label(b, *t)).collect();
                self.tables.push(labels);
                out.push(Op::Table(self.tables.len() as u32 - 1));
                false
            }
            End::Branch(yes, no) => self.branch(b, yes, no, fall, out),
        }
    }
    fn label(&self, from: Block, to: Block) -> Label {
        if self.is_back(from, to) { Label::Loop(to) } else { Label::After(to) }
    }
    fn has_label(&self, from: Block, to: Block) -> bool {
        self.is_back(from, to) || self.joins[to.0 as usize]
    }
    fn go(&mut self, from: Block, to: Block, fall: Option<Block>, out: &mut Vec<Op>) -> bool {
        if !self.has_label(from, to) {
            return self.tree(to, fall, out);
        }
        if fall == Some(to) && !self.is_back(from, to) {
            return true;
        }
        out.push(Op::Br(self.label(from, to)));
        false
    }
    fn through(&self, from: Block, side: Block) -> Block {
        match &self.body.pieces[side] {
            Some(Piece { ops, end: End::Jump(to) }) if !self.has_label(from, side) && self.has_label(side, *to) && ops.iter().all(|op| matches!(op, Op::At(_))) => *to,
            _ => side,
        }
    }
    fn branch(&mut self, b: Block, yes: Block, no: Block, fall: Option<Block>, out: &mut Vec<Op>) -> bool {
        let (yes, no) = (self.through(b, yes), self.through(b, no));
        if yes == no {
            out.push(Op::Plain(drop));
            return self.go(b, yes, fall, out);
        }
        let falls_to = |s: &Self, t: Block| fall == Some(t) && !s.is_back(b, t);
        match (self.has_label(b, yes), self.has_label(b, no)) {
            (true, _) if !falls_to(self, yes) => {
                out.push(Op::BrIf(self.label(b, yes)));
                self.go(b, no, fall, out)
            }
            (_, true) if !falls_to(self, no) => {
                invert(out);
                out.push(Op::BrIf(self.label(b, no)));
                self.go(b, yes, fall, out)
            }
            (true, _) => {
                invert(out);
                out.push(Op::If);
                self.tree(no, fall, out);
                out.push(Op::End);
                true
            }
            (_, true) => {
                out.push(Op::If);
                self.tree(yes, fall, out);
                out.push(Op::End);
                true
            }
            _ => {
                let (mut first, mut second) = (vec![], vec![]);
                let mut falls = [self.tree(yes, fall, &mut first), self.tree(no, fall, &mut second)];
                if falls[0] && !falls[1] {
                    invert(out);
                    std::mem::swap(&mut first, &mut second);
                    falls.swap(0, 1);
                }
                out.push(Op::If);
                out.append(&mut first);
                if !falls[0] {
                    out.push(Op::End);
                    out.append(&mut second);
                    return falls[1];
                }
                out.push(Op::Else);
                out.append(&mut second);
                out.push(Op::End);
                true
            }
        }
    }
}

fn before_moves(ops: &[Op]) -> usize {
    let mut k = ops.len();
    let mut wanted = 0;
    while k > 0 {
        match ops[k - 1] {
            Op::At(_) => {}
            Op::Set(_) => wanted += 1,
            Op::Get(_) | Op::I32(_) | Op::I64(_) | Op::F32(_) | Op::F64(_) | Op::V128(_) | Op::Global(..) | Op::Func(_) | Op::ThreadBlock if wanted > 0 => wanted -= 1,
            _ => break,
        }
        k -= 1;
    }
    if wanted == 0 { k } else { ops.len() }
}

pub fn invert(ops: &mut Vec<Op>) {
    let k = before_moves(ops);
    if k == 0 {
        ops.push(Op::Plain(i32_eqz));
        return;
    }
    let other = match ops[k - 1] {
        Op::Plain(code) => match code {
            i32_eqz => {
                ops.remove(k - 1);
                return;
            }
            i32_eq => i32_ne,
            i32_ne => i32_eq,
            i32_lt_s => i32_ge_s,
            i32_lt_u => i32_ge_u,
            i32_gt_s => i32_le_s,
            i32_gt_u => i32_le_u,
            i32_le_s => i32_gt_s,
            i32_le_u => i32_gt_u,
            i32_ge_s => i32_lt_s,
            i32_ge_u => i32_lt_u,
            i64_eq => i64_ne,
            i64_ne => i64_eq,
            i64_lt_s => i64_ge_s,
            i64_lt_u => i64_ge_u,
            i64_gt_s => i64_le_s,
            i64_gt_u => i64_le_u,
            i64_le_s => i64_gt_s,
            i64_le_u => i64_gt_u,
            i64_ge_s => i64_lt_s,
            i64_ge_u => i64_lt_u,
            f32_eq => f32_ne,
            f32_ne => f32_eq,
            f64_eq => f64_ne,
            f64_ne => f64_eq,
            _ => {
                ops.insert(k, Op::Plain(i32_eqz));
                return;
            }
        },
        _ => {
            ops.insert(k, Op::Plain(i32_eqz));
            return;
        }
    };
    ops[k - 1] = Op::Plain(other);
}

pub fn finish(shaped: &Shaped, locals: &Locals) -> Vec<Op> {
    let ops = &shaped.ops;
    let mut used: HashSet<Label> = shaped.tables.iter().flatten().copied().collect();
    used.extend(ops.iter().filter_map(|op| if let Op::Br(l) | Op::BrIf(l) = op { Some(*l) } else { None }));
    let mut open: Vec<bool> = vec![];
    let mut out: Vec<Op> = Vec::with_capacity(ops.len());
    let place = |v: crate::code::Var| crate::code::Var(locals.of[v.0 as usize]);
    for &op in ops {
        let op = match op {
            Op::Block(l) | Op::Loop(l) => {
                open.push(used.contains(&l));
                if !used.contains(&l) {
                    continue;
                }
                op
            }
            Op::If => {
                open.push(true);
                op
            }
            Op::End => {
                if !open.pop().unwrap() {
                    continue;
                }
                if out.last() == Some(&Op::Else) {
                    out.pop();
                }
                op
            }
            Op::Get(v) => Op::Get(place(v)),
            Op::Set(v) => Op::Set(place(v)),
            Op::Tee(v) => Op::Tee(place(v)),
            Op::Plain(i32_eqz) if ends_in_test(&out) => {
                invert(&mut out);
                continue;
            }
            Op::Plain(nop) => continue,
            op => op,
        };
        match op {
            Op::Set(x) => {
                if let Some(k) = untouched(&out, x) {
                    out.remove(k);
                    continue;
                }
            }
            Op::Tee(x) if out.last() == Some(&Op::Get(x)) => continue,
            Op::BrIf(_) | Op::If | Op::TrapIf(..) | Op::Plain(select) => {
                let k = before_moves(&out);
                if matches!(out[..k], [.., Op::Plain(i32_eqz), Op::Plain(i32_eqz)]) {
                    out.drain(k - 2..k);
                }
            }
            Op::Get(x) if out.last() == Some(&Op::Set(x)) => {
                *out.last_mut().unwrap() = Op::Tee(x);
                continue;
            }
            _ => {}
        }
        out.push(op);
    }
    if out.last() == Some(&Op::Plain(return_)) {
        out.pop();
    }
    out
}

fn ends_in_test(ops: &[Op]) -> bool {
    let at = |k: usize| ops.len().checked_sub(k).map(|k| ops[k]);
    match at(1) {
        Some(Op::Plain(i32_eqz)) => matches!(at(2), Some(Op::Plain(code)) if (i32_eqz.0..=f64_ge.0).contains(&code.0)),
        Some(Op::Plain(code)) => (i32_eq.0..=i32_ge_u.0).contains(&code.0) || (i64_eq.0..=i64_ge_u.0).contains(&code.0) || matches!(code, f32_eq | f32_ne | f64_eq | f64_ne),
        _ => false,
    }
}

fn untouched(ops: &[Op], x: crate::code::Var) -> Option<usize> {
    let mut depth = 0;
    for (k, op) in ops.iter().enumerate().rev().take(32) {
        match op {
            Op::Get(y) if depth == 0 => return (*y == x).then_some(k),
            Op::Get(_) | Op::I32(_) | Op::I64(_) | Op::F32(_) | Op::F64(_) | Op::V128(_) if depth > 0 => depth -= 1,
            Op::Set(y) if *y != x => depth += 1,
            _ => return None,
        }
    }
    None
}
