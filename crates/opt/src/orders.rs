use crate::edit::Emitter;
use crate::fold;
use crate::pm::{Body, Change, Pass};
use dream_base::FxHashMap;
use dream_ir::cfg::Cfg;
use dream_ir::claims::Claims;
use dream_ir::*;

pub const JOIN_ORDERS: Pass = Pass { name: "join-orders", run };

const MAX_INSTS: usize = 8;
const MAX_STEPS: u32 = 200;
const MAX_DEPTH: u32 = 4;
const MAX_MADE: usize = 24;

type Pair = (Value, Value);

#[derive(Clone, Copy, PartialEq, Debug)]
enum Side {
    Less,
    Equal,
    More,
}
const SIDES: [Side; 3] = [Side::Less, Side::Equal, Side::More];

#[derive(Clone, PartialEq, Debug)]
struct Exit {
    block: Block,
    args: Vec<Value>,
}

#[derive(Debug)]
enum Tree {
    Leaf(Vec<Exit>),
    Order { pair: Pair, sides: Box<[Tree; 3]>, stops: Vec<Exit> },
    Flag { flag: Value, sides: Box<[Tree; 2]>, stops: Vec<Exit> },
}
impl Tree {
    fn stops(&self) -> &[Exit] {
        match self {
            Tree::Leaf(s) | Tree::Order { stops: s, .. } | Tree::Flag { stops: s, .. } => s,
        }
    }
}

enum Test {
    Known(bool),
    Order(Pair, Cc),
    Flag(Value),
}

#[derive(Clone, Default)]
struct Path {
    params: Vec<(Value, Value)>,
    sides: Vec<(Pair, Side)>,
    flags: Vec<(Value, bool)>,
    blocks: Vec<Block>,
    split: u32,
    level: bool,
}

struct Walk<'a> {
    f: &'a Function,
    claims: &'a Claims,
    cfg: &'a Cfg,
    signs: &'a FxHashMap<Pair, Option<bool>>,
    home: &'a FxHashMap<Value, Block>,
    from: Block,
    region: Vec<Block>,
    steps: u32,
}

fn in_order(a: Value, b: Value) -> Pair {
    if a.0 <= b.0 { (a, b) } else { (b, a) }
}
fn scalar(f: &Function, v: Value) -> bool {
    f.ty(v).is_gpr() && f.ty(v) != Type::B1
}
fn sign(k: Cc) -> Option<bool> {
    match k {
        Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge => Some(true),
        Cc::Ult | Cc::Ule | Cc::Ugt | Cc::Uge => Some(false),
        Cc::Eq | Cc::Ne => None,
    }
}
fn holds(k: Cc, s: Side) -> bool {
    match k {
        Cc::Eq => s == Side::Equal,
        Cc::Ne => s != Side::Equal,
        Cc::Slt | Cc::Ult => s == Side::Less,
        Cc::Sle | Cc::Ule => s != Side::More,
        Cc::Sgt | Cc::Ugt => s == Side::More,
        Cc::Sge | Cc::Uge => s != Side::Less,
    }
}
fn common(sides: &[Tree]) -> Option<Vec<Exit>> {
    if !sides.iter().all(|s| matches!(s, Tree::Leaf(_))) {
        return None;
    }
    let shared: Vec<Exit> = sides[0].stops().iter().filter(|e| sides[1..].iter().all(|s| s.stops().contains(e))).cloned().collect();
    (!shared.is_empty()).then_some(shared)
}

impl Walk<'_> {
    fn defined_at(&self, v: Value) -> Option<Block> {
        match self.f.values[v].def {
            Def::Param(b, _) => Some(b),
            Def::Inst(..) => self.home.get(&v).copied(),
        }
    }
    fn stands(&self, v: Value, path: &Path, depth: u32) -> bool {
        if self.defined_at(v).is_none_or(|b| self.cfg.dominates(b, self.from)) {
            return true;
        }
        let Some(op) = self.f.def_inst(v) else { return false };
        let mut all = depth > 0 && op.is_pure() && !op.may_ub() && !matches!(self.f.values[v].def, Def::Inst(_, 1..));
        self.f.operands(&op, |x| all = all && self.stands(x, path, depth - 1));
        all
    }
    fn resolve(&self, v: Value, path: &Path) -> Option<Value> {
        if let Some((_, to)) = path.params.iter().rev().find(|p| p.0 == v) {
            return Some(*to);
        }
        if let Some(Inst::Select(k, a, b)) = self.f.def_inst(v)
            && self.f.ty(v).is_gpr()
            && let Some(Test::Known(k)) = self.test(k, path)
        {
            return self.resolve(if k { a } else { b }, path);
        }
        self.stands(v, path, MAX_DEPTH).then_some(v)
    }
    fn test(&self, v: Value, path: &Path) -> Option<Test> {
        let v = path.params.iter().rev().find(|p| p.0 == v).map_or(v, |p| p.1);
        if let Some(k) = self.f.as_iconst(v) {
            return Some(Test::Known(k & 1 != 0));
        }
        if let Some((_, k)) = path.flags.iter().find(|p| p.0 == v) {
            return Some(Test::Known(*k));
        }
        match self.f.def_inst(v) {
            Some(Inst::Cmp(k, a, b)) if scalar(self.f, a) => {
                let (a, b) = (self.resolve(a, path)?, self.resolve(b, path)?);
                if let (Some(x), Some(y)) = (self.f.as_iconst(a), self.f.as_iconst(b)) {
                    let mask = fold::mask(self.f.ty(a).scalar_bits());
                    return Some(Test::Known(fold::cmp(k, self.f.ty(a), x as u64 & mask, y as u64 & mask)));
                }
                if a == b {
                    return Some(Test::Known(holds(k, Side::Equal)));
                }
                let pair = in_order(a, b);
                let k = if pair == (a, b) { k } else { k.swap() };
                let known = self.signs.get(&pair)?;
                if sign(k).is_some_and(|s| *known != Some(s)) {
                    return None;
                }
                match path.sides.iter().find(|s| s.0 == pair) {
                    Some((_, s)) => Some(Test::Known(holds(k, *s))),
                    None => Some(Test::Order(pair, k)),
                }
            }
            Some(Inst::Un(UnOp::Not, a)) => match self.test(a, path)? {
                Test::Known(k) => Some(Test::Known(!k)),
                _ => self.stands(v, path, MAX_DEPTH).then_some(Test::Flag(v)),
            },
            _ => self.stands(v, path, MAX_DEPTH).then_some(Test::Flag(v)),
        }
    }
    fn enters(&self, b: Block, path: &Path) -> bool {
        let bd = &self.f.blocks[b];
        let passes = |i: &InstId| self.f.insts[*i].op.is_pure() || matches!(self.f.insts[*i].op, Inst::Assume(_) | Inst::Valid(..) | Inst::Nop);
        !path.blocks.contains(&b) && !bd.cold && self.claims.size(self.f, &[b]) <= MAX_INSTS && !self.cfg.dominates(b, self.from) && bd.insts.iter().all(passes)
    }
    fn walk(&mut self, t: Target, mut path: Path, mut stops: Vec<Exit>) -> Tree {
        let args: Option<Vec<Value>> = self.f.vals[t.args].iter().map(|v| self.resolve(*v, &path)).collect();
        let Some(args) = args else { return Tree::Leaf(stops) };
        stops.push(Exit { block: t.block, args: args.clone() });
        self.steps += 1;
        if self.steps > MAX_STEPS || !self.enters(t.block, &path) {
            return Tree::Leaf(stops);
        }
        if !self.region.contains(&t.block) {
            self.region.push(t.block);
        }
        path.blocks.push(t.block);
        path.params.extend(self.f.blocks[t.block].params.iter().copied().zip(args));
        match self.f.blocks[t.block].term {
            Term::Jump(to) => self.walk(to, path, stops),
            Term::Switch { val, cases, default } => {
                let Some(k) = self.resolve(val, &path).and_then(|v| self.f.as_iconst(v)) else { return Tree::Leaf(stops) };
                let to = self.f.cases[cases].iter().find(|c| c.0 == k).map_or(default, |c| c.1);
                self.walk(to, path, stops)
            }
            Term::Br { cond, then, els, .. } => self.branch(cond, then, els, path, stops),
            _ => Tree::Leaf(stops),
        }
    }
    fn branch(&mut self, cond: Value, then: Target, els: Target, path: Path, stops: Vec<Exit>) -> Tree {
        let on = |k: bool| if k { then } else { els };
        let split = path.split + 1;
        let level = path.level;
        match self.test(cond, &path) {
            Some(Test::Known(k)) => self.walk(on(k), path, stops),
            Some(_) if split > MAX_DEPTH => Tree::Leaf(stops),
            Some(Test::Order(pair, k)) => {
                let sides = SIDES.map(|s| {
                    let mut p = Path { split, level: level && s == Side::Equal, ..path.clone() };
                    p.sides.push((pair, s));
                    self.walk(on(holds(k, s)), p, vec![])
                });
                match common(&sides) {
                    Some(same) => Tree::Leaf(stops.into_iter().chain(same).collect()),
                    None if level => Tree::Order { pair, sides: Box::new(sides), stops },
                    None => Tree::Leaf(stops),
                }
            }
            Some(Test::Flag(flag)) => {
                let sides = [true, false].map(|k| {
                    let mut p = Path { split, level: false, ..path.clone() };
                    p.flags.push((flag, k));
                    self.walk(on(k), p, vec![])
                });
                match common(&sides) {
                    Some(same) => Tree::Leaf(stops.into_iter().chain(same).collect()),
                    None if level => Tree::Flag { flag, sides: Box::new(sides), stops },
                    None => Tree::Leaf(stops),
                }
            }
            None => Tree::Leaf(stops),
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Way {
    Yes,
    No,
}

struct Ends {
    yes: Vec<Exit>,
    no: Vec<Exit>,
}
impl Ends {
    fn meet(&mut self, stops: &[Exit]) -> Option<Way> {
        let mut found = None;
        for (way, end) in [(Way::Yes, &mut self.yes), (Way::No, &mut self.no)] {
            if end.iter().any(|e| stops.contains(e)) {
                end.retain(|e| stops.contains(e));
                found = Some(way);
                break;
            }
        }
        found
    }
    fn decide(&mut self, t: &Tree) -> Option<Choice> {
        match t {
            Tree::Leaf(s) => self.meet(s).map(Choice::Is),
            Tree::Order { pair, sides, stops } => {
                let inside = (|| {
                    let Choice::Is(less) = self.decide(&sides[0])? else { return None };
                    let Choice::Is(more) = self.decide(&sides[2])? else { return None };
                    Some(Choice::Order(*pair, less, Box::new(self.decide(&sides[1])?), more))
                })();
                inside.or_else(|| self.meet(stops).map(Choice::Is))
            }
            Tree::Flag { flag, sides, stops } => {
                let inside = (|| {
                    let Choice::Is(a) = self.decide(&sides[0])? else { return None };
                    let Choice::Is(b) = self.decide(&sides[1])? else { return None };
                    Some(if a == b { Choice::Is(a) } else { Choice::Flag(*flag, a) })
                })();
                inside.or_else(|| self.meet(stops).map(Choice::Is))
            }
        }
    }
}

enum Choice {
    Is(Way),
    Order(Pair, Way, Box<Choice>, Way),
    Flag(Value, Way),
}

struct Maker<'a, 'b> {
    e: Emitter<'a>,
    walk_from: Block,
    cfg: &'b Cfg,
    home: &'b FxHashMap<Value, Block>,
    copies: FxHashMap<Value, Value>,
}
impl Maker<'_, '_> {
    fn place(&mut self, v: Value) -> Value {
        if let Some(c) = self.copies.get(&v) {
            return *c;
        }
        let at = match self.e.f.values[v].def {
            Def::Param(b, _) => Some(b),
            Def::Inst(..) => self.home.get(&v).copied(),
        };
        if at.is_none_or(|b| self.cfg.dominates(b, self.walk_from)) {
            return v;
        }
        let mut op = self.e.f.def_inst(v).unwrap();
        visit_direct(&mut op, |x| *x = self.place(*x));
        let c = self.e.emit(op);
        self.copies.insert(v, c);
        c
    }
    fn value(&mut self, c: &Choice, signs: &FxHashMap<Pair, Option<bool>>) -> Value {
        match c {
            Choice::Is(w) => self.e.emit(Inst::Iconst(Type::B1, (*w == Way::Yes) as i64)),
            Choice::Flag(v, w) => {
                let v = self.place(*v);
                if *w == Way::Yes { v } else { self.e.emit(Inst::Un(UnOp::Not, v)) }
            }
            Choice::Order(pair, less, equal, more) => {
                let (a, b) = (self.place(pair.0), self.place(pair.1));
                let signed = signs[pair] == Some(true);
                let (lt, le) = if signed { (Cc::Slt, Cc::Sle) } else { (Cc::Ult, Cc::Ule) };
                let strict = match (less, more) {
                    (Way::Yes, Way::No) => Some((a, b)),
                    (Way::No, Way::Yes) => Some((b, a)),
                    _ => None,
                };
                if let Choice::Is(w) = **equal {
                    return match strict {
                        Some((x, y)) => self.e.emit(Inst::Cmp(if w == Way::Yes { le } else { lt }, x, y)),
                        None if w == *less => self.value(equal, signs),
                        None => self.e.emit(Inst::Cmp(if w == Way::Yes { Cc::Eq } else { Cc::Ne }, a, b)),
                    };
                }
                let rest = self.value(equal, signs);
                match strict {
                    Some((x, y)) => {
                        let first = self.e.emit(Inst::Cmp(lt, x, y));
                        let same = self.e.emit(Inst::Cmp(Cc::Eq, x, y));
                        let both = self.e.bin(BinOp::And, same, rest);
                        self.e.bin(BinOp::Or, first, both)
                    }
                    None if *less == Way::No => {
                        let same = self.e.emit(Inst::Cmp(Cc::Eq, a, b));
                        self.e.bin(BinOp::And, same, rest)
                    }
                    None => {
                        let other = self.e.emit(Inst::Cmp(Cc::Ne, a, b));
                        self.e.bin(BinOp::Or, other, rest)
                    }
                }
            }
        }
    }
}

fn made(c: &Choice) -> usize {
    match c {
        Choice::Is(_) => 0,
        Choice::Flag(..) => 1,
        Choice::Order(_, _, x, _) => 4 + made(x),
    }
}

fn defined_in(f: &Function, b: Block) -> Vec<Value> {
    let bd = &f.blocks[b];
    bd.params.iter().copied().chain(bd.insts.iter().flat_map(|i| f.insts[*i].results())).collect()
}
fn used_in(f: &Function, home: &FxHashMap<Value, Block>) -> FxHashMap<Value, Vec<Block>> {
    let mut users: FxHashMap<Value, Vec<Block>> = FxHashMap::default();
    for b in f.blocks.ids() {
        let mut note = |v: Value| {
            let at = match f.values[v].def {
                Def::Param(p, _) => Some(p),
                _ => home.get(&v).copied(),
            };
            if at != Some(b) {
                let u = users.entry(v).or_default();
                if u.last() != Some(&b) {
                    u.push(b);
                }
            }
        };
        f.blocks[b].insts.iter().for_each(|i| f.operands(&f.insts[*i].op, &mut note));
        f.term_operands(&f.blocks[b].term, note);
    }
    users
}

fn run(body: &mut Body) -> Change {
    let f = &body.f;
    let mut signs: FxHashMap<Pair, Option<bool>> = FxHashMap::default();
    let mut mixed = vec![];
    let mut equals = vec![];
    let mut home = FxHashMap::default();
    for b in f.blocks.ids() {
        for i in &f.blocks[b].insts {
            if let Inst::Cmp(k, x, y) = f.insts[*i].op
                && scalar(f, x)
            {
                let pair = in_order(x, y);
                match sign(k) {
                    None => {
                        equals.push(pair);
                        signs.entry(pair).or_insert(None);
                    }
                    s => match signs.insert(pair, s) {
                        Some(Some(old)) if Some(old) != s => mixed.push(pair),
                        _ => {}
                    },
                }
            }
        }
    }
    mixed.iter().for_each(|p| _ = signs.remove(p));
    let starts = |f: &Function, b: Block| match f.blocks[b].term {
        Term::Br { cond, hint: Hint::None, .. } => match f.def_inst(cond) {
            Some(Inst::Cmp(k, x, y)) if sign(k).is_some() && scalar(f, x) => equals.contains(&in_order(x, y)) && signs.contains_key(&in_order(x, y)),
            _ => false,
        },
        _ => false,
    };
    if equals.is_empty() || !f.blocks.ids().any(|b| starts(f, b)) {
        return Change::None;
    }
    for b in f.blocks.ids() {
        for i in &f.blocks[b].insts {
            f.insts[*i].results().for_each(|v| _ = home.insert(v, b));
        }
    }
    let cfg = body.cfg();
    let claims = Claims::of(&body.f);
    let mut taken: FxHashMap<Block, Block> = FxHashMap::default();
    let mut renamed: FxHashMap<Value, (Block, Value)> = FxHashMap::default();
    let mut users = None;
    let mut entered: Vec<Block> = vec![];
    for b in cfg.rpo.clone() {
        let f = &mut body.f;
        if taken.contains_key(&b) || !starts(f, b) {
            continue;
        }
        let Term::Br { cond, then, els, .. } = f.blocks[b].term else { unreachable!() };
        let mut w = Walk { f, cfg: &cfg, claims: &claims, signs: &signs, home: &home, from: b, region: vec![], steps: 0 };
        let tree = w.branch(cond, then, els, Path { level: true, ..Path::default() }, vec![]);
        let Tree::Order { sides, .. } = &tree else { continue };
        let (Tree::Leaf(yes), Tree::Leaf(no)) = (&sides[0], &sides[2]) else { continue };
        let apart = |a: &[Exit], b: &[Exit]| a.iter().filter(|e| !b.contains(e)).cloned().collect();
        let mut ends = Ends { yes: apart(yes, no), no: apart(no, yes) };
        if w.region.iter().any(|r| taken.contains_key(r)) {
            continue;
        }
        let Some(choice @ Choice::Order(..)) = ends.decide(&tree) else { continue };
        let (Some(yes), Some(no)) = (ends.yes.first(), ends.no.first()) else { continue };
        let direct = |t: Target, e: &Exit| t.block == e.block && f.vals[t.args] == e.args[..];
        if direct(then, yes) && direct(els, no) || direct(then, no) && direct(els, yes) || made(&choice) > MAX_MADE {
            continue;
        }
        let users = users.get_or_insert_with(|| used_in(f, &home));
        let mut region = vec![];
        let mut open = vec![b];
        while let Some(at) = open.pop() {
            f.successors(at, |t| {
                if w.region.contains(&t.block) && !region.contains(&t.block) && t.block != yes.block && t.block != no.block {
                    region.push(t.block);
                    open.push(t.block);
                }
            });
        }
        loop {
            let before = region.len();
            let known = region.clone();
            region.retain(|r| !entered.contains(r) && cfg.preds[*r].iter().all(|p| *p == b || known.contains(p)));
            if region.len() == before {
                break;
            }
        }
        let inside = |b: &Block| region.contains(b);
        let skipped = |r: &&Block| [yes, no].iter().any(|e| **r != e.block && cfg.dominates(**r, e.block));
        let left: Vec<Value> = w.region.iter().filter(skipped).flat_map(|r| defined_in(f, *r)).filter(|v| users.get(v).is_some_and(|u| !u.iter().all(inside))).collect();
        let is_entered_past_it = || entered.iter().any(|e| *e != b && cfg.dominates(b, *e));
        if !left.is_empty() && is_entered_past_it() || !left.iter().all(|v| !renamed.contains_key(v) && w.stands(*v, &Path::default(), MAX_DEPTH) && home.get(v).is_some_and(|r| cfg.dominates(b, *r))) {
            continue;
        }
        let span = f.blocks[b].term_span;
        let mut m = Maker { e: Emitter::new(f), walk_from: b, cfg: &cfg, home: &home, copies: FxHashMap::default() };
        m.e.span = span;
        let cond = m.value(&choice, &signs);
        let ends = [yes, no].map(|e| (e.block, e.args.iter().map(|v| m.place(*v)).collect::<Vec<_>>()));
        renamed.extend(left.iter().map(|v| (*v, (b, m.place(*v)))));
        let out = m.e.out;
        entered.extend(ends.iter().map(|e| e.0));
        let [then, els] = ends.map(|(block, args)| Target { block, args: f.vals.extend(args) });
        f.blocks[b].term = Term::Br { cond, then, els, hint: Hint::None };
        out.iter().for_each(|i| f.operands(&f.insts[*i].op, |v| users.entry(v).or_default().push(b)));
        f.term_operands(&f.blocks[b].term, |v| users.entry(v).or_default().push(b));
        f.blocks[b].insts.extend(out);
        taken.extend(region.into_iter().chain([b]).map(|r| (r, b)));
    }
    if !renamed.is_empty() {
        let f = &mut body.f;
        for b in cfg.rpo.iter().copied() {
            let from = taken.get(&b).copied();
            let to = |v: Value| renamed.get(&v).filter(|r| Some(r.0) != from).map_or(v, |r| r.1);
            for k in 0..f.blocks[b].insts.len() {
                f.map_operands(f.blocks[b].insts[k], to);
            }
            f.map_term_operands(b, to);
        }
    }
    Change::cfg(!taken.is_empty())
}
