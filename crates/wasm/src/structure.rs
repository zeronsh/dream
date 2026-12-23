use crate::code::Op;
use crate::locals::Locals;
use crate::op::*;
use crate::select::{Body, End, Follows, Piece};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::Block;
use dream_ir::nest::{Label, Nesting, Plan, nest};
use dream_base::Span;
use std::collections::HashSet;

pub struct Shaped {
    pub ops: Vec<Op>,
    pub tables: Vec<Vec<Label>>,
}

struct Writer<'a> {
    body: &'a mut Body,
    tables: Vec<Vec<Label>>,
}

pub fn shape(body: &mut Body, cfg: &Cfg, loops: &Loops) -> Shaped {
    let ends = |b: Block| match body.pieces[b].as_ref().map(|p| &p.end) {
        Some(End::Table(list, other)) => list.iter().chain([other]).copied().collect(),
        _ => vec![],
    };
    let plan = Plan::new(cfg, loops, ends);
    let mut ops = vec![];
    let mut w = Writer { body, tables: vec![] };
    if nest(plan, &mut w, &mut ops) {
        ops.push(Op::Plain(unreachable_));
    }
    Shaped { ops, tables: w.tables }
}

impl Writer<'_> {
    fn through(&self, p: &Plan, from: Block, side: Block) -> Block {
        match &self.body.pieces[side] {
            Some(Piece { ops, end: End::Jump(to) }) if !p.has_label(from, side) && p.has_label(side, *to) && ops.iter().all(|op| matches!(op, Op::At(_))) => *to,
            _ => side,
        }
    }
    fn branch(&mut self, p: &mut Plan, b: Block, (yes, no, follows): (Block, Block, Follows), fall: Option<Block>, out: &mut Vec<Op>) -> bool {
        let (yes, no) = (self.through(p, b, yes), self.through(p, b, no));
        if yes == no {
            out.push(Op::Plain(drop));
            return p.go(self, b, yes, fall, out);
        }
        match (p.has_label(b, yes), p.has_label(b, no)) {
            (true, _) if !p.falls_to(b, yes, fall) => {
                out.push(Op::BrIf(p.label(b, yes)));
                p.go(self, b, no, fall, out)
            }
            (_, true) if !p.falls_to(b, no, fall) => {
                invert(out);
                out.push(Op::BrIf(p.label(b, no)));
                p.go(self, b, yes, fall, out)
            }
            (true, _) => {
                invert(out);
                out.push(Op::If);
                p.tree(self, no, fall, out);
                out.push(Op::End);
                true
            }
            (_, true) => {
                out.push(Op::If);
                p.tree(self, yes, fall, out);
                out.push(Op::End);
                true
            }
            _ => {
                let (mut first, mut second) = (vec![], vec![]);
                let mut falls = [p.tree(self, yes, fall, &mut first), p.tree(self, no, fall, &mut second)];
                if falls[0] && !falls[1] || falls[0] && follows == Follows::Yes {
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

impl Nesting for Writer<'_> {
    type Out = Vec<Op>;
    fn open(&mut self, label: Label, out: &mut Vec<Op>) {
        out.push(if let Label::Loop(_) = label { Op::Loop(label) } else { Op::Block(label) });
    }
    fn close(&mut self, out: &mut Vec<Op>) {
        out.push(Op::End);
    }
    fn go(&mut self, label: Label, out: &mut Vec<Op>) {
        out.push(Op::Br(label));
    }
    fn own(&mut self, p: &mut Plan, b: Block, fall: Option<Block>, out: &mut Vec<Op>) -> bool {
        let piece = self.body.pieces[b].take().expect("a block is placed once");
        out.extend_from_slice(&piece.ops);
        match piece.end {
            End::Leave => false,
            End::Jump(t) => p.go(self, b, t, fall, out),
            End::Table(list, other) => {
                let labels = list.iter().chain([&other]).map(|t| p.label(b, *t)).collect();
                self.tables.push(labels);
                out.push(Op::Table(self.tables.len() as u32 - 1));
                false
            }
            End::Branch(yes, no, follows) => self.branch(p, b, (yes, no, follows), fall, out),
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
            Op::Get(_) | Op::I32(_) | Op::I64(_) | Op::F32(_) | Op::F64(_) | Op::V128(_) | Op::Global(..) | Op::Func(_) | Op::ThreadBlock | Op::StackLimit if wanted > 0 => wanted -= 1,
            _ => break,
        }
        k -= 1;
    }
    if wanted == 0 { k } else { ops.len() }
}

enum Edit {
    Remove(usize),
    Replace(usize, Op),
    Insert(usize, Op),
}

fn inverted(ops: &[Op]) -> Edit {
    let k = before_moves(ops);
    let other = match k.checked_sub(1).map(|k| ops[k]) {
        Some(Op::Plain(code)) => match code {
            i32_eqz => return Edit::Remove(k - 1),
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
            _ => return Edit::Insert(k, Op::Plain(i32_eqz)),
        },
        _ => return Edit::Insert(k, Op::Plain(i32_eqz)),
    };
    Edit::Replace(k - 1, Op::Plain(other))
}

fn invert(ops: &mut Vec<Op>) {
    match inverted(ops) {
        Edit::Remove(k) => _ = ops.remove(k),
        Edit::Replace(k, op) => ops[k] = op,
        Edit::Insert(k, op) => ops.insert(k, op),
    }
}

#[derive(Default)]
pub struct Finished {
    pub ops: Vec<Op>,
    pub spans: Vec<Span>,
}
impl Finished {
    pub fn extend(&mut self, from: &Finished, part: std::ops::Range<usize>) {
        self.ops.extend_from_slice(&from.ops[part.clone()]);
        self.spans.extend_from_slice(&from.spans[part]);
    }
    pub fn remove(&mut self, k: usize) {
        self.ops.remove(k);
        self.spans.remove(k);
    }
    pub fn push(&mut self, op: Op, span: Span) {
        self.ops.push(op);
        self.spans.push(span);
    }
    fn invert(&mut self) {
        match inverted(&self.ops) {
            Edit::Remove(k) => self.remove(k),
            Edit::Replace(k, op) => self.ops[k] = op,
            Edit::Insert(k, op) => {
                self.ops.insert(k, op);
                self.spans.insert(k, self.spans[k - 1]);
            }
        }
    }
}

pub fn finish(shaped: &Shaped, locals: &Locals) -> Finished {
    let ops = &shaped.ops;
    let mut used: HashSet<Label> = shaped.tables.iter().flatten().copied().collect();
    used.extend(ops.iter().filter_map(|op| if let Op::Br(l) | Op::BrIf(l) = op { Some(*l) } else { None }));
    let mut open: Vec<bool> = vec![];
    let mut out = Finished::default();
    let mut span = Span::NONE;
    let place = |v: crate::code::Var| crate::code::Var(locals.of[v.0 as usize]);
    for &op in ops {
        let op = match op {
            Op::At(s) => {
                span = s;
                continue;
            }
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
                if out.ops.last() == Some(&Op::Else) {
                    out.remove(out.ops.len() - 1);
                }
                op
            }
            Op::Get(v) => Op::Get(place(v)),
            Op::Set(v) => Op::Set(place(v)),
            Op::Tee(v) => Op::Tee(place(v)),
            Op::Plain(i32_eqz) if ends_in_test(&out.ops) => {
                out.invert();
                continue;
            }
            Op::Plain(nop) => continue,
            op => op,
        };
        match op {
            Op::Set(x) => {
                if let Some(k) = untouched(&out.ops, x) {
                    out.remove(k);
                    continue;
                }
            }
            Op::Tee(x) if out.ops.last() == Some(&Op::Get(x)) => continue,
            Op::BrIf(_) | Op::If | Op::TrapIf(..) | Op::Plain(select) => {
                let k = before_moves(&out.ops);
                if matches!(out.ops[..k], [.., Op::Plain(i32_eqz), Op::Plain(i32_eqz)]) {
                    out.remove(k - 1);
                    out.remove(k - 2);
                }
            }
            Op::Get(x) if out.ops.last() == Some(&Op::Set(x)) => {
                *out.ops.last_mut().unwrap() = Op::Tee(x);
                continue;
            }
            _ => {}
        }
        out.push(op, span);
    }
    if out.ops.last() == Some(&Op::Plain(return_)) {
        out.remove(out.ops.len() - 1);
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
