use dream_base::FxHashSet;
use dream_ir::cfg::{Cfg, LoopId, Loops};
use dream_ir::entries::block_that_jumps;
use dream_ir::nest::{Label, Nesting, Plan, nest};
use dream_ir::{BinOp, Block, Function, Inst, Target, Term, Value};

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Cond {
    Is(Value),
    Not(Value),
    Went(u32, u32),
}

impl Cond {
    fn turned(self) -> Option<Cond> {
        match self {
            Cond::Is(v) => Some(Cond::Not(v)),
            Cond::Not(v) => Some(Cond::Is(v)),
            Cond::Went(..) => None,
        }
    }
}

#[derive(Clone, PartialEq, Debug)]
pub enum Step {
    Run(Block),
    Give(Block),
    If(Cond, Vec<Step>, Vec<Step>),
    Loop(Vec<Step>),
    Leave,
    Again,
    Next(Vec<Step>),
    Go(u32, u32),
    Return(Block),
    Never,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Jumps {
    None,
    Written,
    Merged,
}

pub struct Tree {
    pub steps: Vec<Step>,
    pub ways: u32,
}

pub fn ask_nothing_in_vain(f: &mut Function) {
    let past = |f: &Function, t: Target| match f.blocks[t.block].term {
        Term::Jump(on) if t.args.is_empty() && on.args.is_empty() && f.blocks[t.block].insts.iter().all(|i| f.insts[*i].op.is_pure()) => on,
        _ => t,
    };
    let mut all: Vec<Block> = f.blocks.ids().collect();
    while let Some(b) = all.pop() {
        if let Term::Br { then, els, .. } = f.blocks[b].term {
            let ways = [then, past(f, then)];
            let met = [els, past(f, els)].into_iter().find(|e| e.args.is_empty() && ways.iter().any(|t| t.block == e.block && t.args.is_empty()));
            if let Some(on) = met {
                f.blocks[b].term = Term::Jump(on);
                all = f.blocks.ids().collect();
            }
        }
    }
}

pub fn settle_edges(f: &mut Function) {
    for b in f.blocks.ids() {
        let Term::Br { mut then, mut els, cond, hint } = f.blocks[b].term else { continue };
        for t in [&mut then, &mut els] {
            if !t.args.is_empty() {
                *t = block_that_jumps(f, *t, &[], b);
            }
        }
        f.blocks[b].term = Term::Br { cond, then, els, hint };
    }
}

enum Item {
    Run(Block),
    If(Value, Vec<Item>, Vec<Item>),
    Held(Label, Vec<Item>),
    Go(Label),
    Return(Block),
    Never,
}

struct Writer<'a> {
    f: &'a Function,
}

#[derive(Default)]
struct Out {
    open: Vec<(Label, Vec<Item>)>,
    items: Vec<Item>,
}

impl Nesting for Writer<'_> {
    type Out = Out;
    fn open(&mut self, label: Label, out: &mut Out) {
        out.open.push((label, std::mem::take(&mut out.items)));
    }
    fn close(&mut self, out: &mut Out) {
        let (label, before) = out.open.pop().unwrap();
        let inside = std::mem::replace(&mut out.items, before);
        out.items.push(Item::Held(label, inside));
    }
    fn go(&mut self, label: Label, out: &mut Out) {
        out.items.push(Item::Go(label));
    }
    fn own(&mut self, p: &mut Plan, b: Block, _: Option<Block>, out: &mut Out) -> bool {
        out.items.push(Item::Run(b));
        match self.f.blocks[b].term {
            Term::Jump(t) => p.go(self, b, t.block, None, out),
            Term::Br { cond, then, els, .. } => {
                let mut sides = [then.block, els.block].map(|to| {
                    let mut own = Out::default();
                    p.go(self, b, to, None, &mut own);
                    own.items
                });
                let no = std::mem::take(&mut sides[1]);
                let yes = std::mem::take(&mut sides[0]);
                out.items.push(Item::If(cond, yes, no));
                false
            }
            Term::Ret(_) => {
                out.items.push(Item::Return(b));
                false
            }
            _ => {
                out.items.push(Item::Never);
                false
            }
        }
    }
}

pub fn tree(f: &Function, jumps: Jumps) -> Tree {
    shaped(f, jumps, false)
}

pub fn tree_that_asks_ways_in_a_row(f: &Function, jumps: Jumps) -> Tree {
    shaped(f, jumps, true)
}

fn shaped(f: &Function, jumps: Jumps, in_a_row: bool) -> Tree {
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    let mut out = Out::default();
    let passes_on = |b: Block| match f.blocks[b].term {
        Term::Jump(_) => f.blocks[b].params.is_empty() && f.blocks[b].insts.iter().all(|i| f.insts[*i].op.is_const()),
        _ => false,
    };
    let last_in_loops = last_in_loops(f, &cfg, &loops);
    nest(Plan::leaving_inside(&cfg, &loops, |_| vec![], |b| passes_on(b) || last_in_loops.contains(&b)), &mut Writer { f }, &mut out);
    let mut s = Shaper { f, jumps, in_a_row, ways: 0, inside: vec![] };
    let steps = flat(s.steps(out.items));
    Tree { steps, ways: s.ways }
}

fn last_in_loops(f: &Function, cfg: &Cfg, loops: &Loops) -> FxHashSet<Block> {
    let mut stay = FxHashSet::default();
    let mut home = loops.of.clone();
    let mut again = true;
    while std::mem::take(&mut again) {
        let mut left: Vec<(LoopId, Vec<Block>)> = vec![];
        for &b in &cfg.rpo {
            let own = home[b];
            if own.is_none() {
                continue;
            }
            f.successors(b, |t| {
                let is_inside = std::iter::successors(Some(home[t.block]).filter(|l| l.is_some()), |l| Some(loops.loops[*l].parent).filter(|l| l.is_some())).any(|l| l == own);
                if !is_inside {
                    let k = left.iter().position(|l| l.0 == own).unwrap_or_else(|| {
                        left.push((own, vec![]));
                        left.len() - 1
                    });
                    if !left[k].1.contains(&t.block) {
                        left[k].1.push(t.block);
                    }
                }
            });
        }
        for (own, ways) in left.into_iter().filter(|l| l.1.len() > 1) {
            let is_free = |b: Block| matches!(cfg.preds[b][..], [_]) && !cfg.preds[b].iter().any(|p| cfg.order[*p] >= cfg.order[b]);
            let is_end = |b: Block| is_free(b) && matches!(f.blocks[b].term, Term::Ret(_));
            let on = |b: Block| match f.blocks[b].term {
                Term::Jump(t) if is_free(b) => t.block,
                Term::Br { then, els, .. } if is_free(b) && is_end(then.block) => els.block,
                Term::Br { then, els, .. } if is_free(b) && is_end(els.block) => then.block,
                _ => b,
            };
            let ends: Vec<Block> = ways.iter().copied().filter(|b| is_end(*b)).collect();
            let mut others: Vec<Block> = ways.iter().copied().filter(|b| !ends.contains(b)).collect();
            let mut after: Vec<Block> = others.iter().map(|b| on(*b)).collect();
            after.sort_unstable_by_key(|b| b.0);
            after.dedup();
            if after.len() >= others.len() {
                others.clear();
            }
            for b in ends.into_iter().chain(others.into_iter().filter(|b| on(*b) != *b)) {
                if home[b] != own && stay.insert(b) {
                    home[b] = own;
                    again = true;
                }
            }
        }
    }
    stay
}

fn leaves(steps: &[Step]) -> bool {
    match steps.last() {
        Some(Step::Leave | Step::Again | Step::Return(_) | Step::Never) => true,
        Some(Step::If(_, yes, no)) => leaves(yes) && leaves(no),
        _ => false,
    }
}

fn ways_out(steps: &[Step]) -> usize {
    let of = |s: &Step| match s {
        Step::Leave => 1,
        Step::If(_, yes, no) => ways_out(yes) + ways_out(no),
        _ => 0,
    };
    steps.iter().map(of).sum()
}

fn last_words(inside: &mut [Step]) -> Vec<Step> {
    if ways_out(inside) != 1 {
        return vec![];
    }
    let only = inside.iter_mut().find_map(|s| match s {
        Step::If(_, yes, no) if no.is_empty() && matches!(yes[..], [Step::Run(_), Step::Give(_), Step::Leave]) => Some(yes),
        _ => None,
    });
    only.map(|yes| yes.drain(..2).collect()).unwrap_or_default()
}

fn flat(steps: Vec<Step>) -> Vec<Step> {
    let mut out = vec![];
    for s in steps {
        match s {
            Step::Loop(mut inside) => {
                let next = inside.pop_if(|s| matches!(s, Step::Next(_)));
                let mut inside = flat(inside);
                let after = last_words(&mut inside);
                inside.extend(next);
                out.push(Step::Loop(inside));
                out.extend(after);
            }
            Step::If(c, yes, no) => {
                let (yes, no) = (flat(yes), flat(no));
                if leaves(&yes) && !no.is_empty() {
                    out.push(Step::If(c, yes, vec![]));
                    out.extend(no);
                } else if leaves(&no) && !yes.is_empty() && let Some(other) = c.turned() {
                    out.push(Step::If(other, no, vec![]));
                    out.extend(yes);
                } else {
                    out.push(Step::If(c, yes, no));
                }
            }
            s => out.push(s),
        }
        if leaves(&out) {
            break;
        }
    }
    out
}

pub fn depth(steps: &[Step]) -> usize {
    let of = |s: &Step| match s {
        Step::Loop(inside) => 1 + depth(inside),
        Step::If(_, yes, no) => 1 + depth(yes).max(depth(no)),
        _ => 0,
    };
    steps.iter().map(of).max().unwrap_or(0)
}

const DEEP: usize = 24;
const DEEPEST_JUMP: usize = 3;

struct Region {
    own: Label,
    next: Option<Block>,
    is_left: bool,
    exits: Vec<Label>,
    way: Option<u32>,
}
struct Shaper<'a> {
    f: &'a Function,
    jumps: Jumps,
    in_a_row: bool,
    ways: u32,
    inside: Vec<Region>,
}

fn levels(items: &[Item]) -> usize {
    items.iter().rev().fold(0, |after, i| match i {
        Item::If(_, yes, no) => after.max(1 + levels(yes).max(levels(no))),
        Item::Held(own, inside) => {
            let mut all = vec![];
            exits(inside, &mut all);
            all.retain(|l| l != own);
            (after + !all.is_empty() as usize).max(levels(inside))
        }
        _ => after,
    })
}

fn exits(items: &[Item], out: &mut Vec<Label>) {
    for i in items {
        match i {
            Item::If(_, a, b) => {
                exits(a, out);
                exits(b, out);
            }
            Item::Held(l, inside) => {
                let mut own = vec![];
                exits(inside, &mut own);
                for x in own {
                    if x != *l && !out.contains(&x) {
                        out.push(x);
                    }
                }
            }
            Item::Go(l) if !out.contains(l) => out.push(*l),
            _ => {}
        }
    }
}

fn goes(items: &[Item], to: Label) -> usize {
    let of = |i: &Item| match i {
        Item::Go(l) => (*l == to) as usize,
        Item::If(_, a, b) => goes(a, to) + goes(b, to),
        Item::Held(_, a) => goes(a, to),
        _ => 0,
    };
    items.iter().map(of).sum()
}

fn deepest_way(items: &[Item], to: Label) -> usize {
    let of = |i: &Item| match i {
        Item::If(_, a, b) => match deepest_way(a, to).max(deepest_way(b, to)) {
            0 => 0,
            k => k + 1,
        },
        Item::Held(_, a) => deepest_way(a, to),
        Item::Go(l) => (*l == to) as usize,
        _ => 0,
    };
    items.iter().map(of).max().unwrap_or(0)
}

fn last_joined(items: &[Item], own: Label) -> Option<Block> {
    if let [.., Item::Held(Label::After(l), _), Item::Run(b), Item::Go(to)] = items
        && l == b
        && *to == own
    {
        return Some(*b);
    }
    items.iter().find_map(|i| match i {
        Item::If(_, a, b) => last_joined(a, own).or_else(|| last_joined(b, own)),
        Item::Held(_, a) => last_joined(a, own),
        _ => None,
    })
}

fn is_light(op: &Inst) -> bool {
    matches!(op, Inst::Iconst(..) | Inst::Fconst(..) | Inst::Bin(BinOp::Add | BinOp::Sub | BinOp::And | BinOp::Or | BinOp::Xor, ..))
}

impl Shaper<'_> {
    fn next_of(&self, own: Label, inside: &[Item]) -> Option<Block> {
        if self.jumps == Jumps::None || !matches!(own, Label::Loop(_)) || goes(inside, own) != 1 {
            return None;
        }
        last_joined(inside, own).filter(|b| self.f.blocks[*b].insts.iter().all(|i| is_light(&self.f.insts[*i].op)))
    }
    fn around(&self) -> Option<usize> {
        self.inside.iter().rposition(|r| r.is_left)
    }

    fn go(&mut self, to: Label, out: &mut Vec<Step>) {
        let r = self.inside.last().expect("a jump goes to a place around it");
        if matches!(r.own, Label::Loop(_)) && to == r.own {
            return;
        }
        if self.jumps != Jumps::None
            && !(r.way.is_some() && r.exits.contains(&to))
            && let Some(k) = self.around()
            && self.inside[k + 1..].iter().all(|r| r.own != to)
        {
            let around = &self.inside[k];
            if matches!(around.own, Label::Loop(_)) && (to == around.own || around.next.is_some_and(|b| to == Label::After(b))) {
                if self.jumps == Jumps::Written
                    && let Some(b) = around.next
                {
                    out.extend([Step::Run(b), Step::Give(b)]);
                }
                out.push(Step::Again);
                return;
            }
            if let Some(way) = around.way {
                out.push(Step::Go(way, around.exits.iter().position(|x| *x == to).unwrap() as u32));
            }
            out.push(Step::Leave);
            return;
        }
        if let Some(way) = r.way {
            out.push(Step::Go(way, r.exits.iter().position(|x| *x == to).unwrap() as u32));
        }
        if r.is_left {
            out.push(Step::Leave);
        }
    }

    fn steps(&mut self, items: Vec<Item>) -> Vec<Step> {
        let mut out = vec![];
        let mut items = items.into_iter();
        while let Some(i) = items.next() {
            match i {
                Item::Run(b) => {
                    out.push(Step::Run(b));
                    out.push(Step::Give(b));
                }
                Item::If(c, yes, no) => {
                    let (yes, no) = (self.steps(yes), self.steps(no));
                    out.push(if yes.is_empty() && !no.is_empty() { Step::If(Cond::Not(c), no, yes) } else { Step::If(Cond::Is(c), yes, no) });
                }
                Item::Go(l) => self.go(l, &mut out),
                Item::Return(b) => out.push(Step::Return(b)),
                Item::Never => out.push(Step::Never),
                Item::Held(Label::After(l), inside) if self.inside.iter().any(|r| r.next == Some(l)) => {
                    out.extend(self.steps(inside));
                    return out;
                }
                Item::Held(own, inside) => {
                    let mut all = vec![];
                    exits(&inside, &mut all);
                    let next = self.next_of(own, &inside);
                    if let Some(b) = next {
                        all.retain(|l| *l != Label::After(b));
                    }
                    if let Label::Loop(_) = own {
                        all.retain(|l| *l != own);
                    } else {
                        all.sort_by_key(|l| *l != own);
                    }
                    let is_left = matches!(own, Label::Loop(_)) || levels(&inside) > DEEP;
                    if self.jumps != Jumps::None
                        && !is_left
                        && let Some(k) = self.around()
                    {
                        let is_far = |l: Label| self.jumps == Jumps::Written && deepest_way(&inside, l) > DEEPEST_JUMP + 1;
                        all.retain(|l| *l == own || is_far(*l) || self.inside[k + 1..].iter().any(|r| r.own == *l));
                    }
                    let way = (all.len() > 1).then(|| {
                        self.ways += 1;
                        self.ways - 1
                    });
                    self.inside.push(Region { own, next, is_left, exits: all.clone(), way });
                    let mut inner = self.steps(inside);
                    if let Some(b) = next {
                        match self.jumps {
                            Jumps::Written if leaves(&inner) => {}
                            Jumps::Written => inner.extend([Step::Run(b), Step::Give(b)]),
                            _ => inner.push(Step::Next(vec![Step::Run(b), Step::Give(b)])),
                        }
                    }
                    self.inside.pop();
                    if is_left {
                        out.push(Step::Loop(inner));
                    } else {
                        out.extend(inner);
                    }
                    let rest: Vec<Item> = items.collect();
                    let after = |s: &mut Self, l: Label, rest: &mut Vec<Item>| {
                        if l == own {
                            return s.steps(std::mem::take(rest));
                        }
                        let mut steps = vec![];
                        s.go(l, &mut steps);
                        steps
                    };
                    let mut rest = rest;
                    let (mut last, mut leaves) = (vec![], vec![]);
                    match all.split_first() {
                        None => {}
                        Some((first, others)) => {
                            last = after(self, *first, &mut rest);
                            let mut is_asked = false;
                            for (k, l) in others.iter().enumerate() {
                                let there = after(self, *l, &mut rest);
                                let c = Cond::Went(way.unwrap(), k as u32 + 1);
                                if last.is_empty() && there.is_empty() {
                                    continue;
                                }
                                if matches!(there[..], [.., Step::Leave | Step::Again]) {
                                    leaves.push(Step::If(c, there, vec![]));
                                    continue;
                                }
                                if self.in_a_row {
                                    leaves.push(Step::If(c, there, vec![]));
                                    is_asked = true;
                                    continue;
                                }
                                last = vec![Step::If(c, there, last)];
                            }
                            if is_asked && !last.is_empty() {
                                last = vec![Step::If(Cond::Went(way.unwrap(), 0), last, vec![])];
                            }
                        }
                    }
                    out.extend(leaves);
                    out.extend(last);
                    return out;
                }
            }
        }
        out
    }
}
