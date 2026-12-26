use crate::shader::{How, Shader, writes};
use dream_base::FxHashMap;
use dream_ir::cfg::{Cfg, Loop, Loops};
use dream_ir::{BinOp, Block, Cc, Function, Inst, Target, Term, Type, Value};

#[derive(Clone, Copy, PartialEq)]
pub enum Up {
    One,
    Double,
}

#[derive(Clone, Copy)]
pub struct Round {
    pub index: Value,
    pub until: u32,
    pub up: Up,
    pub first: Option<Value>,
    pub is_whole: bool,
    pub last: Option<Last>,
}

#[derive(Clone, Copy)]
pub struct Last {
    pub asked: Value,
    pub unsaid: [Option<Value>; 2],
}

const LAST: u32 = u32::MAX;

pub fn rounds(s: &Shader) -> FxHashMap<Block, Round> {
    let cfg = Cfg::compute(s.f);
    let loops = Loops::compute(s.f, &cfg);
    loops.loops.iter().filter_map(|l| round(s, &cfg, l).map(|r| (l.header, r))).collect()
}

fn round(s: &Shader, cfg: &Cfg, l: &Loop) -> Option<Round> {
    let f = s.f;
    let head = l.header;
    let args = |b: Block| match f.blocks[b].term {
        Term::Jump(t) if t.block == head => Some(&f.vals[t.args]),
        _ => None,
    };
    let (mut before, mut again) = (vec![], vec![]);
    for &b in &cfg.preds[head] {
        if l.blocks.contains(&b) { again.push(args(b)?) } else { before.push(args(b)?) }
    }
    let [first] = before[..] else { return None };
    if again.is_empty() {
        return None;
    }
    let next_by = |up: Up, v: Value, i: Value| {
        let op = if up == Up::One { BinOp::Add } else { BinOp::Shl };
        matches!(f.def_inst(v), Some(Inst::Bin(own, x, by)) if own == op && x == i && f.as_iconst(by) == Some(1))
    };
    let is_inside = |b: &Block| l.blocks.contains(b);
    let mut found = None;
    for (k, &index) in f.blocks[head].params.iter().enumerate() {
        if f.ty(index) != Type::I32 || s.how[index] != How::Param {
            continue;
        }
        let Some(up) = [Up::One, Up::Double].into_iter().find(|up| again.iter().all(|a| next_by(*up, a[k], index))) else { continue };
        let next = |v: Value, i: Value| next_by(up, v, i);
        let init = f.as_iconst(first[k]).map(|k| k as u32);
        for &b in &l.blocks {
            let Term::Br { cond, then, els, .. } = f.blocks[b].term else { continue };
            let stays = match (is_inside(&then.block), is_inside(&els.block)) {
                (true, false) => true,
                (false, true) => false,
                _ => continue,
            };
            let Some((x, y, more)) = below(f, cond, stays).into_iter().find(|t| t.0 == index || next(t.0, index)) else { continue };
            if !cfg.preds[head].iter().filter(|p| is_inside(p)).all(|p| dominates(cfg, b, *p)) {
                continue;
            }
            let out: Target = if stays { els } else { then };
            let limit = match f.as_iconst(y) {
                Some(k) => match (k as u32).checked_add(more) {
                    Some(k) => Some(k).filter(|k| *k != LAST),
                    None => continue,
                },
                None if more > 0 => continue,
                None => None,
            };
            let is_first = b == head && x == index && matches!(f.def_inst(cond), Some(Inst::Cmp(..)));
            let is_plain = is_first && out.args.is_empty() && is_bare(s, l, head);
            let made = match limit {
                Some(until) if is_plain && up == Up::Double => Round { index, until, up, first: Some(cond), is_whole: is_shown_alone(s, head), last: None },
                _ if up == Up::Double => continue,
                Some(until) if is_plain => Round { index, until, up, first: Some(cond), is_whole: is_shown_alone(s, head), last: None },
                Some(until) if x != index && init.is_some_and(|i| i < until) => {
                    let is_last = again.len() == 1 && ends_alone(f, l, b, head) && out.args.is_empty() && matches!(f.def_inst(cond), Some(Inst::Cmp(..)));
                    let is_left = is_last && f.blocks[head].params.iter().all(|p| !is_read_after(s, cfg, l, *p));
                    let is_alone = uses(f, cond) == 1;
                    let unsaid = [is_alone.then_some(cond), (is_alone && uses(f, x) == 2).then_some(x)];
                    Round { index, until, up, first: None, is_whole: false, last: is_left.then_some(Last { asked: cond, unsaid }) }
                }
                Some(_) if x == index && init.is_some_and(|i| i < LAST) => Round { index, until: LAST, up, first: None, is_whole: false, last: None },
                None if is_plain => Round { index, until: LAST, up, first: Some(cond), is_whole: false, last: None },
                _ if x != index && init.is_some_and(|i| i < LAST) => Round { index, until: LAST, up, first: None, is_whole: false, last: None },
                _ => continue,
            };
            if found.is_none_or(|r: Round| r.until == LAST && made.until != LAST) {
                found = Some(made);
            }
        }
    }
    found.filter(|r| !is_read_after(s, cfg, l, r.index))
}

fn ends_alone(f: &Function, l: &Loop, b: Block, head: Block) -> bool {
    let Term::Br { then, els, .. } = f.blocks[b].term else { return false };
    [then.block, els.block].into_iter().filter(|t| l.blocks.contains(t)).all(|t| f.blocks[t].insts.is_empty() && matches!(f.blocks[t].term, Term::Jump(t) if t.block == head))
}

fn uses(f: &Function, wanted: Value) -> u32 {
    let mut n = 0;
    for b in f.blocks.ids() {
        let mut look = |v: Value| n += (v == wanted) as u32;
        f.blocks[b].insts.iter().for_each(|i| f.operands(&f.insts[*i].op, &mut look));
        f.term_operands(&f.blocks[b].term, &mut look);
    }
    n
}

fn below(f: &Function, cond: Value, holds: bool) -> Vec<(Value, Value, u32)> {
    let mut open = vec![cond];
    let mut out = vec![];
    while let Some(c) = open.pop() {
        match f.def_inst(c) {
            Some(Inst::Bin(BinOp::And, a, b)) if holds => open.extend([a, b]),
            Some(Inst::Bin(BinOp::Or, a, b)) if !holds => open.extend([a, b]),
            Some(Inst::Cmp(cc, a, b)) => match if holds { cc } else { cc.negate() } {
                Cc::Ult => out.push((a, b, 0)),
                Cc::Ugt => out.push((b, a, 0)),
                Cc::Ule => out.push((a, b, 1)),
                Cc::Uge => out.push((b, a, 1)),
                _ => {}
            },
            _ => {}
        }
    }
    out
}

fn dominates(cfg: &Cfg, a: Block, mut b: Block) -> bool {
    while b != a {
        let up = cfg.idom[b];
        if up == b || up.is_none() {
            return false;
        }
        b = up;
    }
    true
}

fn is_bare(s: &Shader, l: &Loop, head: Block) -> bool {
    let f = s.f;
    let own: Vec<Value> = f.blocks[head].insts.iter().flat_map(|i| f.insts[*i].results()).collect();
    if f.blocks[head].insts.iter().any(|i| writes(&f.insts[*i].op) && !s.is_pure_call(&f.insts[*i].op)) {
        return false;
    }
    let mut is_read = false;
    for b in f.blocks.ids().filter(|b| !l.blocks.contains(b)) {
        let mut look = |v: Value| is_read |= f.as_iconst(v).is_none() && own.contains(&v);
        f.blocks[b].insts.iter().for_each(|i| f.operands(&f.insts[*i].op, &mut look));
        f.term_operands(&f.blocks[b].term, &mut look);
    }
    !is_read
}

fn is_shown_alone(s: &Shader, head: Block) -> bool {
    s.f.blocks[head].insts.iter().all(|i| s.f.insts[*i].results().all(|v| matches!(s.how[v], How::Inline | How::Unused)))
}

fn is_read_after(s: &Shader, cfg: &Cfg, l: &Loop, index: Value) -> bool {
    let f = s.f;
    let mut is_read = false;
    for &b in cfg.rpo.iter().filter(|b| !l.blocks.contains(b)) {
        let mut look = |v: Value| is_read |= s.reads(v, index);
        f.blocks[b].insts.iter().for_each(|i| f.operands(&f.insts[*i].op, &mut look));
        f.term_operands(&f.blocks[b].term, &mut look);
    }
    is_read
}
