use crate::finish::successors;
use crate::machine::{DONE, LEAVING, MOVED};
use dream_base::{BitSet, List, Span};
use dream_ir::{Block, Callee, Cc, FuncId, Function, Hint, Inst, InstId, Mem, Target, Term, Type, Value};

fn next_blocks(f: &Function) -> Vec<Vec<Block>> {
    f.blocks
        .iter()
        .map(|d| {
            let mut out = vec![];
            successors(f, &d.term, |t| out.push(t.block));
            out
        })
        .collect()
}

fn state_store(f: &Function, i: InstId, me: Value, state: i32) -> Option<i64> {
    match f.insts[i].op {
        Inst::Store(v, p, off, _) if p == me && off == state => f.as_iconst(v),
        _ => None,
    }
}

fn is_own(f: &Function, me: Value, mut p: Value) -> bool {
    while p != me && p.is_some() {
        let Some(Inst::Addr { base, .. }) = f.def_inst(p) else { return false };
        p = base;
    }
    p == me
}

const MOST_IN_TURN: usize = 3;

pub struct Own<'a> {
    pub me: Value,
    pub out: Option<Value>,
    pub state: i32,
    pub given: &'a [Block],
    pub asked: &'a [FuncId],
}

fn repeats(f: &Function, op: &Inst, me: Value, out: Option<Value>) -> bool {
    match op {
        Inst::Load(_, p, _, m) => !m.has(Mem::VOLATILE) && is_own(f, me, *p),
        Inst::Store(_, p, _, m) => !m.has(Mem::VOLATILE) && out.is_some_and(|out| is_own(f, out, *p)),
        Inst::Valid(..) | Inst::Assume(_) | Inst::Check(..) | Inst::Ck(..) => true,
        op => op.is_pure(),
    }
}

pub fn ends_again(f: &mut Function, own: Own) -> bool {
    let Own { me, out, state, .. } = own;
    let Term::Switch { cases, .. } = f.blocks[Function::ENTRY].term else { return false };
    let [(0, first)] = f.cases[cases] else { return false };
    let next = next_blocks(f);
    let mut before = vec![vec![]; next.len()];
    for (b, out) in next.iter().enumerate().skip(1) {
        out.iter().for_each(|t| before[t.0 as usize].push(b));
    }
    let is_cell = |v: &Value| match f.def_inst(*v) {
        Some(Inst::Load(_, p, off, _)) if p == me => Some(off),
        _ => None,
    };
    let (head, cells) = match f.blocks[first.block].term {
        Term::Jump(entry) if before[entry.block.0 as usize].len() > 1 => {
            let Some(cells) = f.vals[entry.args].iter().map(is_cell).collect::<Option<Vec<i32>>>() else { return false };
            (entry.block, cells)
        }
        _ => (first.block, vec![]),
    };
    if head != first.block && !f.blocks[first.block].insts.iter().all(|i| repeats(f, &f.insts[*i].op, me, None)) {
        return false;
    }
    let mut inside = BitSet::new(next.len());
    let mut work = vec![head.0 as usize];
    inside.insert(head.0 as usize);
    while let Some(b) = work.pop() {
        work.extend(next[b].iter().map(|t| t.0 as usize).filter(|t| inside.insert(*t)));
    }
    if !before[first.block.0 as usize].is_empty() {
        return false;
    }
    let ends: Vec<usize> = inside.iter().filter(|b| f.blocks[Block(*b as u32)].insts.iter().any(|i| state_store(f, *i, me, state) == Some(DONE))).collect();
    let mut last = BitSet::new(next.len());
    let mut work = ends.clone();
    ends.iter().for_each(|b| {
        last.insert(*b);
    });
    while let Some(b) = work.pop() {
        if b != head.0 as usize {
            work.extend(before[b].iter().copied().filter(|p| inside.contains(*p) && last.insert(*p)));
        }
    }
    let asks = |op: &Inst| match op {
        Inst::Call(Callee::Func(id), args) => own.asked.contains(id) && f.vals[*args].iter().all(|v| is_own(f, me, *v)),
        _ => false,
    };
    let calm = |b: usize| {
        let d = &f.blocks[Block(b as u32)];
        let questions = d.insts.iter().filter(|i| asks(&f.insts[**i].op)).count();
        let is_answered = questions == 0 || questions == 1 && next[b].iter().any(|t| own.given.contains(t));
        is_answered && !matches!(d.term, Term::Invoke { .. }) && d.insts.iter().all(|i| state_store(f, *i, me, state).is_some() || asks(&f.insts[*i].op) || repeats(f, &f.insts[*i].op, me, out))
    };
    let goes_on = own.given.iter().any(|b| b.is_some() && last.contains(b.0 as usize));
    if goes_on || !last.iter().all(calm) {
        return false;
    }
    let params = f.blocks[head].params.clone();
    for b in 0..next.len() {
        let block = Block(b as u32);
        let kept: Vec<InstId> = f.blocks[block].insts.iter().copied().filter(|i| state_store(f, *i, me, state).is_none()).collect();
        f.blocks[block].insts = kept;
        if ends.contains(&b) {
            for (v, at) in params.iter().zip(&cells) {
                let i = f.make_inst(Inst::Store(*v, me, *at, Mem::natural(f.ty(*v))), &[], Span::NONE);
                f.blocks[block].insts.push(i);
            }
        }
    }
    f.blocks[Function::ENTRY].term = Term::Jump(first);
    f.blocks[Function::ENTRY].insts.retain(|i| !matches!(f.insts[*i].op, Inst::Load(_, p, off, _) if p == me && off == state));
    true
}

fn reach(next: &[Vec<Block>], from: impl IntoIterator<Item = Block>) -> BitSet {
    let mut seen = BitSet::new(next.len());
    let mut work: Vec<Block> = from.into_iter().filter(|b| seen.insert(b.0 as usize)).collect();
    while let Some(b) = work.pop() {
        work.extend(next[b.0 as usize].iter().copied().filter(|t| seen.insert(t.0 as usize)));
    }
    seen
}

pub fn keep_known_states(f: &mut Function, me: Value, state: i32) -> Vec<i64> {
    let Term::Switch { cases, default, .. } = f.blocks[Function::ENTRY].term else { return vec![] };
    let cases = f.cases[cases].to_vec();
    let next = next_blocks(f);
    let comes_again = |(k, t): &(i64, Target)| {
        let after = reach(&next, [t.block]);
        after.iter().any(|b| f.blocks[Block(b as u32)].insts.iter().any(|i| state_store(f, *i, me, state) == Some(*k)))
    };
    let usual: Vec<(i64, Target)> = cases.iter().copied().filter(comes_again).collect();
    let others = cases.iter().filter(|c| c.0 != 0).map(|c| c.1.block).chain([default.block]).collect();
    keep_within(f, me, state, others);
    for (_, t) in &usual {
        keep_within(f, me, state, vec![t.block]);
    }
    usual.iter().map(|c| c.0).collect()
}

pub fn usual_first(f: &mut Function, at: Block, usual: &[i64]) {
    let Term::Switch { val, cases, default } = f.blocks[at].term else { return };
    let (mut first, others): (Vec<(i64, Target)>, Vec<(i64, Target)>) = f.cases[cases].iter().partition(|c| usual.contains(&c.0));
    if let ([(k, to)], true) = (&first[..], others.len() >= MOST_IN_TURN) {
        let k = f.make_inst(Inst::Iconst(Type::I32, *k), &[Type::I32], Span::NONE);
        let same = f.make_inst(Inst::Cmp(Cc::Eq, val, f.insts[k].first), &[Type::B1], Span::NONE);
        f.blocks[at].insts.extend([k, same]);
        let rest = f.add_block();
        let cases = f.cases.extend(others);
        f.blocks[rest].term = Term::Switch { val, cases, default };
        f.blocks[at].term = Term::Br { cond: f.insts[same].first, then: *to, els: Target { block: rest, args: List::EMPTY }, hint: Hint::Likely };
        return;
    }
    first.extend(others);
    let cases = f.cases.extend(first);
    f.blocks[at].term = Term::Switch { val, cases, default };
}

fn keep_within(f: &mut Function, me: Value, state: i32, from: Vec<Block>) {
    let Term::Switch { cases, default, .. } = f.blocks[Function::ENTRY].term else { return };
    let cases = f.cases[cases].to_vec();
    let next = next_blocks(f);
    let n = next.len();
    let resumed = reach(&next, from);
    let stores = |b: usize| f.blocks[Block(b as u32)].insts.iter().rev().find_map(|i| state_store(f, *i, me, state));
    let mut known: Vec<Option<Option<i64>>> = vec![None; n];
    let mut work = vec![];
    let meet = |known: &mut Vec<Option<Option<i64>>>, work: &mut Vec<usize>, b: Block, v: Option<i64>| {
        let old = known[b.0 as usize];
        let new = if old.is_none_or(|o| o == v) { v } else { None };
        if old != Some(new) {
            known[b.0 as usize] = Some(new);
            work.push(b.0 as usize);
        }
    };
    meet(&mut known, &mut work, default.block, None);
    for (k, t) in &cases {
        meet(&mut known, &mut work, t.block, Some(*k));
    }
    let starts = |b: usize| !resumed.contains(b);
    while let Some(b) = work.pop() {
        let out = stores(b).or(known[b].flatten());
        for t in &next[b] {
            if !starts(b) || starts(t.0 as usize) {
                meet(&mut known, &mut work, *t, out);
            }
        }
    }
    let mut spared = vec![];
    for b in 1..n {
        let mut now = known[b].flatten();
        let block = Block(b as u32);
        for i in f.blocks[block].insts.clone() {
            if let Some(k) = state_store(f, i, me, state) {
                if now == Some(k) {
                    spared.push((block, i));
                }
                now = Some(k);
            }
        }
    }
    let wants = |b: usize, t: Target| {
        let has = stores(b).or(known[b].flatten());
        known[t.block.0 as usize].flatten().filter(|k| resumed.contains(t.block.0 as usize) && has != Some(*k))
    };
    let mut entering: Vec<(Block, Vec<(Target, i64)>)> = vec![];
    for b in (1..n).filter(|b| starts(*b) && known[*b].is_some()) {
        let block = Block(b as u32);
        let mut list = vec![];
        successors(f, &f.blocks[block].term, |t| list.extend(wants(b, t).map(|k| (t, k))));
        if !list.is_empty() {
            entering.push((block, list));
        }
    }
    if spared.is_empty() || entering.iter().any(|(b, _)| matches!(f.blocks[*b].term, Term::Invoke { .. })) {
        return;
    }
    for (b, i) in &spared {
        f.blocks[*b].insts.retain(|x| x != i);
    }
    for (block, list) in entering {
        let ways: Vec<(Target, Block)> = list
            .into_iter()
            .map(|(t, k)| {
                let between = f.add_block();
                set_state(f, between, me, state, k);
                f.blocks[between].term = Term::Jump(t);
                (t, between)
            })
            .collect();
        f.map_targets(block, |t| ways.iter().find(|w| w.0 == t).map_or(t, |w| Target { block: w.1, args: List::EMPTY }));
    }
}

pub fn start_at_home(f: &mut Function, me: Value, home: i32, word: Type) -> Block {
    let Term::Switch { val, cases, default } = f.blocks[Function::ENTRY].term else { return Function::ENTRY };
    let cases = f.cases[cases].to_vec();
    let to = |k: i64| cases.iter().find(|c| c.0 == k).map_or(default, |c| c.1);
    let straight = |block| Target { block, args: List::EMPTY };
    let (running, elsewhere, first) = (f.add_block(), f.add_block(), f.add_block());
    let mut add = |b: Block, op: Inst, results: &[Type]| {
        let i = f.make_inst(op, results, Span::NONE);
        f.blocks[b].insts.push(i);
        f.insts[i].first
    };
    let began = add(Function::ENTRY, Inst::Load(word, me, home, Mem::natural(word).with(Mem::DEREF)), &[word]);
    let same = add(Function::ENTRY, Inst::Cmp(Cc::Eq, began, me), &[Type::B1]);
    let zero = add(elsewhere, Inst::Iconst(Type::I32, 0), &[Type::I32]);
    let new = add(elsewhere, Inst::Cmp(Cc::Eq, val, zero), &[Type::B1]);
    add(first, Inst::Store(me, me, home, Mem::natural(word)), &[]);
    f.blocks[Function::ENTRY].term = Term::Br { cond: same, then: straight(running), els: straight(elsewhere), hint: Hint::Likely };
    let other = match cases.iter().find(|c| c.0 == LEAVING) {
        Some(unstarted) => {
            let (block, only) = (f.add_block(), f.cases.extend([*unstarted]));
            f.blocks[block].term = Term::Switch { val, cases: only, default: to(MOVED) };
            straight(block)
        }
        None => to(MOVED),
    };
    f.blocks[elsewhere].term = Term::Br { cond: new, then: straight(first), els: other, hint: Hint::Likely };
    f.blocks[first].term = Term::Jump(to(0));
    let cases = f.cases.extend(cases.iter().copied().filter(|c| c.0 != 0 && c.0 != MOVED && c.0 != LEAVING));
    f.blocks[running].term = Term::Switch { val, cases, default };
    running
}

pub fn close_gap(f: &mut Function, me: Value, end: u32, spare: u32) -> bool {
    let all: Vec<InstId> = f.blocks.iter().flat_map(|b| b.insts.iter().copied()).collect();
    let mut uses = 0;
    let mut based = 0;
    for i in &all {
        let op = f.insts[*i].op;
        f.operands(&op, |v| uses += (v == me) as u32);
        based += matches!(op, Inst::Load(_, p, ..) | Inst::Store(_, p, ..) | Inst::Addr { base: p, .. } if p == me) as u32;
    }
    for b in f.blocks.ids() {
        f.term_operands(&f.blocks[b].term, |v| uses += (v == me) as u32);
    }
    if uses != based {
        return false;
    }
    for i in all {
        match &mut f.insts[i].op {
            Inst::Load(_, p, at, _) | Inst::Store(_, p, at, _) | Inst::Addr { base: p, disp: at, .. } if *p == me && *at >= end as i32 => *at -= spare as i32,
            _ => {}
        }
    }
    true
}

fn set_state(f: &mut Function, b: Block, me: Value, state: i32, k: i64) {
    let c = f.make_inst(Inst::Iconst(Type::I32, k), &[Type::I32], Span::NONE);
    let v = f.insts[c].first;
    let s = f.make_inst(Inst::Store(v, me, state, Mem::natural(Type::I32)), &[], Span::NONE);
    f.blocks[b].insts.extend([c, s]);
}
