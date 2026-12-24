use dream_ir::cfg::{Cfg, Loops};
use dream_ir::entries::block_that_jumps;
use dream_ir::nest::{Label, Nesting, Plan, nest};
use dream_ir::{Block, Function, Term, Value};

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
    Go(u32, u32),
    Return(Block),
    Never,
}

pub struct Tree {
    pub steps: Vec<Step>,
    pub ways: u32,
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

pub fn tree(f: &Function) -> Tree {
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    let mut out = Out::default();
    let passes_on = |b: Block| match f.blocks[b].term {
        Term::Jump(_) => f.blocks[b].params.is_empty() && f.blocks[b].insts.iter().all(|i| f.insts[*i].op.is_const()),
        _ => false,
    };
    nest(Plan::leaving_inside(&cfg, &loops, |_| vec![], passes_on), &mut Writer { f }, &mut out);
    let mut s = Shaper { ways: 0, inside: vec![] };
    let steps = flat(s.steps(out.items));
    Tree { steps, ways: s.ways }
}

fn leaves(steps: &[Step]) -> bool {
    match steps.last() {
        Some(Step::Leave | Step::Return(_) | Step::Never) => true,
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
            Step::Loop(inside) => {
                let mut inside = flat(inside);
                let after = last_words(&mut inside);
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

struct Region {
    own: Label,
    is_left: bool,
    exits: Vec<Label>,
    way: Option<u32>,
}
struct Shaper {
    ways: u32,
    inside: Vec<Region>,
}

fn levels(items: &[Item]) -> usize {
    let of = |i: &Item| match i {
        Item::If(_, yes, no) => 1 + levels(yes).max(levels(no)),
        Item::Held(_, inside) => levels(inside),
        _ => 0,
    };
    items.iter().map(of).max().unwrap_or(0)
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

impl Shaper {
    fn go(&mut self, to: Label, out: &mut Vec<Step>) {
        let r = self.inside.last().expect("a jump goes to a place around it");
        if matches!(r.own, Label::Loop(_)) && to == r.own {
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
                Item::Held(own, inside) => {
                    let mut all = vec![];
                    exits(&inside, &mut all);
                    if let Label::Loop(_) = own {
                        all.retain(|l| *l != own);
                    } else {
                        all.sort_by_key(|l| *l != own);
                    }
                    let way = (all.len() > 1).then(|| {
                        self.ways += 1;
                        self.ways - 1
                    });
                    let is_left = matches!(own, Label::Loop(_)) || levels(&inside) > DEEP;
                    self.inside.push(Region { own, is_left, exits: all.clone(), way });
                    let inner = self.steps(inside);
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
                    let mut last = vec![];
                    match all.split_first() {
                        None => {}
                        Some((first, others)) => {
                            last = after(self, *first, &mut rest);
                            for (k, l) in others.iter().enumerate() {
                                let there = after(self, *l, &mut rest);
                                let c = Cond::Went(way.unwrap(), k as u32 + 1);
                                if last.is_empty() && there.is_empty() {
                                    continue;
                                }
                                last = vec![Step::If(c, there, last)];
                            }
                        }
                    }
                    out.extend(last);
                    return out;
                }
            }
        }
        out
    }
}
