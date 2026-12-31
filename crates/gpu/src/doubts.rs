use crate::Ready;
use crate::beside::tells;
use crate::ends;
use crate::own::OWN;
use crate::within::{first_and_last, home_of, leaves};
use dream_base::{FxHashMap, FxHashSet};
use dream_ir::cfg::{Cfg, Loop, LoopId, Loops};
use dream_ir::entries;
use dream_ir::{BinOp, Block, Builder, Callee, CastOp, Cc, Def, Function, Hint, Inst, InstId, Mem, Slot, SlotData, Target, Term, Type, Value};
use dream_opt::clone::Cloner;

const MOST_DONE_TWICE: usize = 700;
const MOST_BEHIND: usize = 48;
const MOST_HELD: u32 = 1 << 20;
const MOST_BESIDE: u32 = 8;
const MATH: [&str; 24] = ["half_wide", "half_near", "atan2", "sin", "cos", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh", "asinh", "acosh", "atanh", "exp", "exp2", "log", "log2", "pow", "min", "max", "held", "root_under_one"];

struct Asked {
    at: Block,
    next: Target,
    index: Value,
    len: Value,
    more: u32,
}

#[derive(Clone, Copy)]
enum Settled {
    AtNothing { is_then: bool },
    Beside { is_then: bool },
}

struct Turn<'a> {
    names: &'a [String],
    own: &'a [(u32, Ready)],
    f: &'a Function,
    cfg: &'a Cfg,
    loops: &'a Loops,
    l: LoopId,
    held: Value,
    asked: Option<Asked>,
    seen: FxHashMap<Block, bool>,
    settled: FxHashMap<Block, Settled>,
}

pub fn is_quiet(names: &[String], own: &[(u32, Ready)], op: &Inst) -> bool {
    let Inst::Call(Callee::Func(g), _) = op else { return op.is_pure() && !op.may_ub() };
    let name = &names[g.0 as usize];
    if let Some(k) = name.strip_prefix(OWN) {
        let which = k.split(':').next().and_then(|k| k.parse::<u32>().ok());
        return own.iter().any(|(k, r)| Some(*k) == which && calculates(r));
    }
    name.strip_prefix("gpu.").is_some_and(|n| MATH.contains(&n))
}

fn calculates(r: &Ready) -> bool {
    let f = r.function();
    let names: Vec<String> = r.module.decls.iter().map(|d| d.name.clone()).collect();
    f.blocks.iter().flat_map(|b| &b.insts).all(|i| is_quiet(&names, &r.own, &f.insts[*i].op)) && Loops::compute(f, &Cfg::compute(f)).loops.is_empty()
}

fn asks_for_nothing(f: &Function, cond: Value, held: Value) -> Option<bool> {
    let is_nothing = |x: Value, y: Value| x == held && f.as_iconst(y) == Some(0);
    match f.def_inst(cond)? {
        Inst::Cmp(Cc::Eq, x, y) if is_nothing(x, y) => Some(true),
        Inst::Cmp(Cc::Ne, x, y) if is_nothing(x, y) => Some(false),
        _ => None,
    }
}

fn is_full(f: &Function, cond: Value, is_turned: bool) -> Option<(Value, u32)> {
    let (held, most) = match f.def_inst(cond)? {
        Inst::Cmp(Cc::Ugt, x, k) if !is_turned => (x, f.as_iconst(k)? as u32 as u64 + 1),
        Inst::Cmp(Cc::Uge, x, k) if !is_turned => (x, f.as_iconst(k)? as u32 as u64),
        Inst::Cmp(Cc::Ule, k, x) if !is_turned => (x, f.as_iconst(k)? as u32 as u64),
        Inst::Cmp(Cc::Ule, x, k) if is_turned => (x, f.as_iconst(k)? as u32 as u64 + 1),
        Inst::Cmp(Cc::Ult, x, k) if is_turned => (x, f.as_iconst(k)? as u32 as u64),
        _ => return None,
    };
    (f.ty(held) == Type::I32 && (1..=MOST_HELD as u64).contains(&most)).then_some((held, most as u32))
}

fn sides(f: &Function, b: Block) -> Option<(Value, bool, Target)> {
    let Term::Br { cond, then, els, .. } = f.blocks[b].term else { return None };
    match (tells(f, then), tells(f, els)) {
        (true, false) => Some((cond, false, els)),
        (false, true) => Some((cond, true, then)),
        _ => None,
    }
}

fn the_later_of(f: &Function, v: Value) -> Option<(Value, u32)> {
    let Inst::Bin(BinOp::UMax, x, y) = f.def_inst(v)? else { return None };
    [(x, y), (y, x)].into_iter().find_map(|(first, last)| match f.def_inst(last)? {
        Inst::Bin(BinOp::Add, a, k) if a == first => f.as_iconst(k).map(|k| (first, k as u32)).filter(|k| (1..=MOST_BESIDE).contains(&k.1)),
        _ => None,
    })
}

fn asked(f: &Function, cfg: &Cfg, b: Block) -> Option<Asked> {
    let (cond, is_turned, next) = sides(f, b)?;
    if !next.args.is_empty() || cfg.preds[next.block].len() != 1 || !f.blocks[next.block].params.is_empty() {
        return None;
    }
    let mut all = vec![];
    leaves(f, if is_turned { BinOp::And } else { BinOp::Or }, cond, &mut all);
    if is_turned {
        let [v] = all[..] else { return None };
        let Some(Inst::Cmp(Cc::Ult, index, len)) = f.def_inst(v) else { return None };
        return (f.ty(index) == Type::I32).then_some(Asked { at: b, next, index, len, more: 0 });
    }
    if let [v] = all[..]
        && let Some(Inst::Cmp(Cc::Ule, len, index)) = f.def_inst(v)
    {
        let (index, more) = the_later_of(f, index).unwrap_or((index, 0));
        return (f.ty(index) == Type::I32).then_some(Asked { at: b, next, index, len, more });
    }
    let (index, len, more, said) = first_and_last(f, &all)?;
    (said.len() == all.len()).then_some(Asked { at: b, next, index, len, more })
}

fn is_some(f: &Function, cfg: &Cfg, mut b: Block, len: Value) -> bool {
    if f.as_iconst(len).is_some_and(|n| n as u32 > 0) {
        return true;
    }
    while b != Function::ENTRY {
        if let [from] = cfg.preds[b][..]
            && let Term::Br { cond, then, els, .. } = f.blocks[from].term
            && then.block != els.block
        {
            let holds = then.block == b;
            let mut all = vec![];
            leaves(f, if holds { BinOp::And } else { BinOp::Or }, cond, &mut all);
            let nothing = |v: Value| f.as_iconst(v) == Some(0);
            let is_said = |v: Value| match f.def_inst(v) {
                Some(Inst::Cmp(Cc::Ne, x, y)) => holds && x == len && nothing(y),
                Some(Inst::Cmp(Cc::Eq, x, y)) => !holds && x == len && nothing(y),
                Some(Inst::Cmp(Cc::Ult, _, x)) => holds && x == len,
                Some(Inst::Cmp(Cc::Ule, x, _)) => !holds && x == len,
                _ => false,
            };
            if all.into_iter().any(is_said) {
                return true;
            }
        }
        b = cfg.idom[b];
    }
    false
}

fn element(f: &Function, a: &Asked, p: Value, off: i32, ty: Type) -> Option<(Value, u32, u32, i32)> {
    let Inst::Addr { base, index, scale, disp } = f.def_inst(p)? else { return None };
    let Some(Inst::Cast(CastOp::Zext, _, i)) = index.is_some().then(|| f.def_inst(index)).flatten() else { return None };
    let first = if i == a.index { 0 } else { added(f, a, i)? };
    let at = disp as i64 + off as i64;
    if scale == 0 || at < 0 {
        return None;
    }
    let which = first as i64 + at / scale as i64;
    let at = at % scale as i64;
    (which <= a.more as i64 && at + ty.bytes() as i64 <= scale as i64).then_some((base, scale, which as u32, at as i32))
}

fn added(f: &Function, a: &Asked, v: Value) -> Option<u32> {
    match f.def_inst(v)? {
        Inst::Bin(BinOp::Add, x, k) if x == a.index => f.as_iconst(k).map(|k| k as u32).filter(|k| *k <= a.more),
        _ => None,
    }
}

impl Turn<'_> {
    fn stays(&self, b: Block) -> bool {
        self.loops.of[b] == self.l && b != self.loops.loops[self.l].header
    }
    fn is_safe(&self, b: Block, i: InstId) -> bool {
        let a = self.asked.as_ref().unwrap();
        match self.f.insts[i].op {
            Inst::Load(ty, p, off, mem) => {
                let is_outside = |v: Value| home_of(self.f, self.cfg, v).is_some_and(|h| !self.loops.contains(self.l, h));
                !mem.has(Mem::VOLATILE) && self.cfg.dominates(a.next.block, b) && element(self.f, a, p, off, ty).is_some_and(|e| is_outside(e.0))
            }
            op => is_quiet(self.names, self.own, &op),
        }
    }
    fn settles(&mut self, b: Block) -> bool {
        if let Some(is) = self.seen.get(&b) {
            return *is;
        }
        let is = self.stays(b) && self.f.blocks[b].insts.iter().all(|i| self.is_safe(b, *i)) && self.settles_behind(b);
        self.seen.insert(b, is);
        is
    }
    fn settles_behind(&mut self, b: Block) -> bool {
        match self.f.blocks[b].term {
            Term::Jump(t) => self.settles(t.block),
            Term::Br { cond, then, els, .. } if then.block != els.block => {
                if let Some(is_eq) = asks_for_nothing(self.f, cond, self.held) {
                    self.settled.insert(b, Settled::AtNothing { is_then: is_eq });
                    return true;
                }
                let (one, two) = (self.settles(then.block), self.settles(els.block));
                if one != two && self.cfg.dominates(self.asked.as_ref().unwrap().next.block, b) {
                    self.settled.insert(b, Settled::Beside { is_then: two });
                    return true;
                }
                one && two
            }
            _ => false,
        }
    }
    fn reached(&self, first: Block) -> Vec<(Block, Block)> {
        let (mut ways, mut open, mut done) = (vec![], vec![first], vec![]);
        while let Some(b) = open.pop() {
            if done.contains(&b) {
                continue;
            }
            done.push(b);
            let mut next = vec![];
            self.f.successors(b, |t| next.push(t.block));
            match self.settled.get(&b) {
                Some(Settled::AtNothing { .. }) => next.clear(),
                Some(Settled::Beside { is_then }) => {
                    next.remove(if *is_then { 0 } else { 1 });
                }
                None => {}
            }
            for t in next {
                ways.push((b, t));
                open.push(t);
            }
        }
        ways
    }
}

struct Plan {
    asked: Asked,
    full: (Block, Target),
    held: Value,
    is_counted: bool,
    most: u32,
    mark: i64,
    head: Block,
    blocks: Vec<Block>,
    twice: Vec<Block>,
    is_alone: bool,
    before: Block,
    settled: Vec<(Block, Settled)>,
    ways: Vec<(Block, Block)>,
    doubtful: Vec<(Block, bool)>,
}

fn sides_with_doubts(f: &Function, cfg: &Cfg, loops: &Loops, l: LoopId, to: Block, is_asked: impl Fn(Block) -> bool) -> Vec<(Block, bool)> {
    let own_loop = &loops.loops[l];
    let behind = |side: Block| own_loop.blocks.iter().copied().filter(move |b| cfg.dominates(side, *b));
    let may_tell = |side: Block| {
        behind(side).any(|b| {
            let mut is = false;
            f.successors(b, |t| is |= tells(f, t));
            is
        })
    };
    let has_a_loop = |side: Block| behind(side).any(|b| loops.loops[loops.of[b]].header == b);
    let is_own = |t: Target| own_loop.blocks.contains(&t.block) && cfg.preds[t.block].len() == 1;
    let (mut open, mut done, mut all) = (vec![to], vec![], vec![]);
    while let Some(b) = open.pop() {
        if done.contains(&b) {
            continue;
        }
        done.push(b);
        if b != own_loop.header {
            open.extend(cfg.preds[b].iter().copied());
        }
        let Term::Br { then, els, .. } = f.blocks[b].term else { continue };
        if b == to || loops.of[b] != l || then.block == els.block || is_asked(b) {
            continue;
        }
        if let Some((_, is_turned, _)) = sides(f, b) {
            all.push((b, !is_turned));
        } else if is_own(then) && is_own(els) && has_a_loop(then.block) && has_a_loop(els.block) && may_tell(then.block) != may_tell(els.block) {
            all.push((b, may_tell(then.block)));
        }
    }
    all
}

fn changes_nothing_before(names: &[String], own: &[(u32, Ready)], f: &Function, cfg: &Cfg, l: &Loop, to: Block) -> bool {
    let (mut open, mut done) = (vec![to], vec![]);
    while let Some(b) = open.pop() {
        if done.contains(&b) {
            continue;
        }
        done.push(b);
        let is_free = |op: Inst| matches!(op, Inst::Load(.., mem) if !mem.has(Mem::VOLATILE)) || op.is_pure() || is_quiet(names, own, &op);
        if !f.blocks[b].insts.iter().all(|i| is_free(f.insts[*i].op)) {
            return false;
        }
        if b != l.header {
            open.extend(cfg.preds[b].iter().copied());
        }
    }
    true
}

fn stays_counted(f: &Function, cfg: &Cfg, l: &Loop, held: Value, most: u32, room: Target) -> bool {
    let which = f.blocks[l.header].params.iter().position(|p| *p == held).unwrap();
    let is_behind = |b: Block, t: Target| cfg.preds[t.block].len() == 1 && cfg.dominates(t.block, b);
    let is_some = |b: Block| {
        l.blocks.iter().any(|a| {
            let Term::Br { cond, then, els, .. } = f.blocks[*a].term else { return false };
            asks_for_nothing(f, cond, held).is_some_and(|is_eq| then.block != els.block && is_behind(b, if is_eq { els } else { then }))
        })
    };
    let (mut open, mut done) = (vec![], vec![held]);
    let given = |b: Block, which: usize, open: &mut Vec<Value>| {
        for &by in &cfg.preds[b] {
            f.successors(by, |t| {
                if t.block == b {
                    open.push(f.vals[t.args][which]);
                }
            });
        }
    };
    given(l.header, which, &mut open);
    while let Some(v) = open.pop() {
        if done.contains(&v) {
            continue;
        }
        done.push(v);
        if let Def::Param(b, k) = f.values[v].def {
            if b == Function::ENTRY {
                return false;
            }
            given(b, k as usize, &mut open);
            continue;
        }
        let home = home_of(f, cfg, v).unwrap();
        match f.def_inst(v).unwrap() {
            Inst::Iconst(..) if f.as_iconst(v).is_some_and(|k| k as u32 <= most) => {}
            Inst::Select(_, a, b) => open.extend([a, b]),
            Inst::Bin(BinOp::Add, x, k) if x == held && f.as_iconst(k) == Some(1) && is_behind(home, room) => {}
            Inst::Bin(BinOp::Add, x, k) if x == held && f.as_iconst(k).is_some_and(|k| k as i32 == -1) && is_some(home) => {}
            _ => return false,
        }
    }
    true
}

fn plan(names: &[String], own: &[(u32, Ready)], f: &Function, cfg: &Cfg, loops: &Loops, l: LoopId) -> Option<Plan> {
    let own_loop = &loops.loops[l];
    let head = own_loop.header;
    let fulls: Vec<(Block, Target, Value, u32)> = own_loop.blocks.iter().filter(|b| loops.of[**b] == l).filter_map(|b| {
        let (cond, is_turned, next) = sides(f, *b)?;
        let (held, most) = is_full(f, cond, is_turned)?;
        f.blocks[head].params.contains(&held).then_some((*b, next, held, most))
    }).collect();
    let mut is_alone = false;
    let mut twice: Vec<Block> = cfg.rpo.iter().copied().filter(|b| cfg.dominates(head, *b)).collect();
    let size = |b: &Block| f.blocks[*b].insts.len();
    if twice.iter().filter(|b| !own_loop.blocks.contains(b)).map(size).sum::<usize>() > MOST_BEHIND {
        twice.retain(|b| own_loop.blocks.contains(b));
        is_alone = true;
        if !left_with(f, cfg, &twice).iter().all(|v| matches!(f.ty(*v), Type::F32 | Type::I32 | Type::B1)) {
            return None;
        }
    }
    if twice.iter().map(size).sum::<usize>() > MOST_DONE_TWICE {
        return None;
    }
    for &(at, next, held, most) in &fulls {
        for &b in own_loop.blocks.iter().filter(|b| loops.of[**b] == l) {
            let Some(asked) = asked(f, cfg, b) else { continue };
            let Some(home) = home_of(f, cfg, asked.len) else { continue };
            let mut before = cfg.idom[head];
            if loops.contains(l, home) || !cfg.dominates(home, before) {
                continue;
            }
            while let Some(out) = loops.of[before].some()
                && let up = cfg.idom[loops.loops[out].header]
                && cfg.dominates(home, up)
            {
                before = up;
            }
            if !is_some(f, cfg, head, asked.len) {
                continue;
            }
            let first = asked.next.block;
            let mut turn = Turn { names, own, f, cfg, loops, l, held, asked: Some(asked), seen: Default::default(), settled: Default::default() };
            if !turn.settles(first) {
                continue;
            }
            let ways = turn.reached(first);
            let is_reached = |b: Block| b == first || ways.iter().any(|w| w.1 == b);
            let settled: Vec<(Block, Settled)> = own_loop.blocks.iter().filter(|b| is_reached(**b)).filter_map(|b| turn.settled.get(b).map(|s| (*b, *s))).collect();
            let is_beside = settled.iter().any(|(b, s)| {
                let (Settled::Beside { is_then }, Term::Br { then, els, .. }) = (s, f.blocks[*b].term) else { return false };
                let side = if *is_then { then.block } else { els.block };
                cfg.preds[side].len() == 1 && cfg.dominates(side, at)
            });
            let agains: Vec<Block> = settled.iter().filter(|(_, s)| matches!(s, Settled::AtNothing { .. })).map(|(b, _)| *b).collect();
            if !is_beside || agains.is_empty() || !settled.iter().all(|(b, s)| matches!(s, Settled::Beside { .. }) || changes_nothing_before(names, own, f, cfg, own_loop, *b)) {
                continue;
            }
            let taken = turn.asked.take().unwrap();
            let doubtful = if let [to] = agains[..] { sides_with_doubts(f, cfg, loops, l, to, |b| b == taken.at || b == at) } else { vec![] };
            return Some(Plan { asked: taken, full: (at, next), held, is_counted: stays_counted(f, cfg, own_loop, held, most, next), most, mark: (most as u64 + 1).next_power_of_two().trailing_zeros() as i64, head, blocks: own_loop.blocks.clone(), twice, is_alone, before, settled, ways, doubtful });
        }
    }
    None
}

fn at_the_end<T>(f: &mut Function, b: Block, make: impl FnOnce(&mut Builder) -> T) -> T {
    let term = std::mem::replace(&mut f.blocks[b].term, Term::None);
    let made = make(&mut Builder::at(f, b));
    f.blocks[b].term = term;
    made
}

fn read(b: &mut Builder, depth: Slot) -> Value {
    let p = b.ins(Inst::SlotAddr(depth, 0));
    b.load(Type::I32, p, 0)
}

fn keep(b: &mut Builder, v: Value, depth: Slot) {
    let p = b.ins(Inst::SlotAddr(depth, 0));
    b.store(v, p, 0);
}

fn kept_by_all(f: &Function, p: &Plan, from: Block, own: Value) -> Option<usize> {
    let ways: Vec<Block> = p.ways.iter().filter(|w| w.1 == from).map(|w| w.0).collect();
    let given = |f: &Function, by: Block, k: usize| {
        let mut all = vec![];
        f.successors(by, |t| {
            if t.block == from {
                all.push(f.vals[t.args].get(k).copied());
            }
        });
        if let [one] = all[..] { one } else { None }
    };
    (0..f.blocks[from].params.len()).find(|k| !ways.is_empty() && ways.iter().all(|by| given(f, *by, *k) == Some(own)))
}

fn again(f: &mut Function, p: &Plan, slow: Block, depth: Slot, from: Block) -> Block {
    let own = f.add_block();
    f.blocks[own].cold = true;
    let held = p.is_counted.then(|| {
        at_the_end(f, own, |b| {
            let marked = read(b, depth);
            let all = b.iconst(Type::I32, (1 << p.mark) - 1);
            b.bin(BinOp::And, marked, all)
        })
    });
    let args: Vec<Value> = f.blocks[p.head].params.clone().into_iter().map(|own| {
        if own == p.held {
            return held.unwrap_or(own);
        }
        kept_by_all(f, p, from, own).map_or(own, |k| f.blocks[from].params[k])
    }).collect();
    let args = f.vals.extend(args);
    f.blocks[own].term = Term::Jump(Target { block: slow, args });
    own
}

fn left_with(f: &Function, cfg: &Cfg, own: &[Block]) -> Vec<Value> {
    let made: FxHashSet<Value> = own.iter().flat_map(|b| f.blocks[*b].params.iter().copied().chain(f.blocks[*b].insts.iter().flat_map(|i| f.insts[*i].results()))).collect();
    let mut all = vec![];
    let mut see = |v: Value| {
        if made.contains(&v) && !all.contains(&v) {
            all.push(v);
        }
    };
    for b in cfg.rpo.iter().filter(|b| !own.contains(b)) {
        f.blocks[*b].insts.iter().for_each(|i| f.operands(&f.insts[*i].op, &mut see));
        f.term_operands(&f.blocks[*b].term, &mut see);
    }
    all
}

fn leave_through_slots(f: &mut Function, cfg: &Cfg, own: &[Block]) {
    let all: Vec<(Value, Slot)> = left_with(f, cfg, own).into_iter().map(|v| (v, f.slots.push(SlotData { size: 4, align_log2: 2, lent: false }))).collect();
    let put = |b: &mut Builder, v: Value, to: Slot, ty: Type| {
        let v = if ty == Type::B1 { b.cast(CastOp::Zext, Type::I32, v) } else { v };
        keep(b, v, to);
    };
    let of = |v: Value| all.iter().find(|x| x.0 == v).copied();
    for &b in own {
        let insts = f.blocks[b].insts.clone();
        let mut ready: Vec<(Value, Slot)> = f.blocks[b].params.iter().filter_map(|v| of(*v)).collect();
        for i in insts {
            for (v, to) in ready.drain(..) {
                let ty = f.ty(v);
                Builder::before(f, b, i, |b| put(b, v, to, ty));
            }
            ready.extend(f.insts[i].results().filter_map(of));
        }
        for (v, to) in ready {
            let ty = f.ty(v);
            at_the_end(f, b, |b| put(b, v, to, ty));
        }
    }
    let get = |b: &mut Builder, from: Slot, ty: Type| {
        let p = b.ins(Inst::SlotAddr(from, 0));
        if ty == Type::B1 {
            let (x, none) = (b.load(Type::I32, p, 0), b.iconst(Type::I32, 0));
            return b.cmp(Cc::Ne, x, none);
        }
        b.load(ty, p, 0)
    };
    for &b in cfg.rpo.iter().filter(|b| !own.contains(b)) {
        for i in f.blocks[b].insts.clone() {
            let mut used = vec![];
            f.operands(&f.insts[i].op, |v| used.extend(of(v)));
            for (v, from) in used {
                let ty = f.ty(v);
                let now = Builder::before(f, b, i, |b| get(b, from, ty));
                f.map_operands(i, |x| if x == v { now } else { x });
            }
        }
        let mut used = vec![];
        f.term_operands(&f.blocks[b].term, |v| used.extend(of(v)));
        for (v, from) in used {
            let ty = f.ty(v);
            let now = at_the_end(f, b, |b| get(b, from, ty));
            f.map_term_operands(b, |x| if x == v { now } else { x });
        }
    }
}

fn tells_beside(p: &Plan) -> bool {
    let is = |b: Block, beside: bool| p.settled.iter().any(|(x, s)| *x == b && matches!(s, Settled::Beside { .. }) == beside);
    let (mut open, mut done) = (vec![p.asked.next.block], vec![]);
    while let Some(b) = open.pop() {
        if is(b, false) {
            return false;
        }
        if !done.contains(&b) && !is(b, true) {
            open.extend(p.ways.iter().filter(|w| w.0 == b).map(|w| w.1));
        }
        done.push(b);
    }
    true
}

fn carry(f: &mut Function, cfg: &Cfg, p: Plan) {
    if p.is_alone {
        leave_through_slots(f, cfg, &p.twice);
    }
    let mut twice = Cloner::default();
    twice.region(f, &p.twice);
    let slow = twice.block(p.head);
    let depth = f.slots.push(SlotData { size: 4, align_log2: 2, lent: false });
    let lasts = p.settled.iter().filter(|(_, s)| matches!(s, Settled::AtNothing { .. })).map(|(b, _)| (*b, again(f, &p, slow, depth, *b))).collect::<Vec<_>>();
    let doubted: Vec<(Block, bool, Block, Vec<Value>)> = lasts.iter().flat_map(|l| p.doubtful.iter().map(|d| (d.0, d.1, l.0))).map(|(at, is_then, to)| {
        let kept: Vec<(usize, Value)> = f.blocks[p.head].params.iter().filter_map(|own| Some((kept_by_all(f, &p, to, *own)?, *own))).collect();
        let args = (0..f.blocks[to].params.len()).map(|k| {
            let ty = f.ty(f.blocks[to].params[k]);
            kept.iter().find(|x| x.0 == k).map_or_else(|| at_the_end(f, p.before, |b| entries::zero(b, ty)), |x| x.1)
        }).collect();
        (at, is_then, to, args)
    }).collect();
    let Asked { at, next, index, len, more } = p.asked;
    let (most, steps) = at_the_end(f, p.before, |b| {
        let room = b.iconst(Type::I32, more as i64 + 1);
        let some = if more > 0 { b.bin(BinOp::UMax, len, room) } else { len };
        let down = b.iconst(Type::I32, -(more as i64 + 1));
        let most = b.bin(BinOp::Add, some, down);
        let nothing = b.iconst(Type::I32, 0);
        let steps: Vec<Value> = (1..=more).map(|k| {
            let k = b.iconst(Type::I32, k as i64);
            let is = b.cmp(Cc::Ugt, len, k);
            b.ins(Inst::Select(is, k, nothing))
        }).collect();
        (most, steps)
    });
    let last = (more > 0).then(|| at_the_end(f, p.before, |b| {
        let least = b.iconst(Type::I32, more as i64);
        let some = b.bin(BinOp::UMax, len, least);
        let down = b.iconst(Type::I32, -(more as i64));
        b.bin(BinOp::Add, some, down)
    }));
    let is_late = tells_beside(&p);
    let mark = |b: &mut Builder, held: Value, is_bad: Value| {
        let bit = b.cast(CastOp::Zext, Type::I32, is_bad);
        let by = b.iconst(Type::I32, p.mark);
        let bit = b.bin(BinOp::Shl, bit, by);
        let marked = b.bin(BinOp::Or, held, bit);
        keep(b, marked, depth);
    };
    let (within, is_bad) = at_the_end(f, at, |b| {
        let is_past = b.cmp(Cc::Ule, last.unwrap_or(len), index);
        let held = read(b, depth);
        let room = b.iconst(Type::I32, p.most as i64);
        let is_full = b.cmp(Cc::Ule, room, held);
        let is_bad = b.bin(BinOp::Or, is_past, is_full);
        if !is_late {
            mark(b, held, is_bad);
        }
        let first = b.bin(BinOp::UMin, index, most);
        let mut all = vec![first];
        all.extend(steps.iter().map(|s| b.bin(BinOp::Add, first, *s)));
        (all, is_bad)
    });
    let own = Asked { at, next, index, len, more };
    let behind: Vec<Block> = p.twice.iter().copied().filter(|b| cfg.dominates(next.block, *b)).collect();
    for &b in &behind {
        for i in f.blocks[b].insts.clone() {
            if let Inst::Load(ty, from, off, mem) = f.insts[i].op
                && let Some((base, scale, which, disp)) = element(f, &own, from, off, ty)
            {
                let to = Builder::before(f, b, i, |b| {
                    let wide = b.cast(CastOp::Zext, Type::I64, within[which as usize]);
                    b.addr(base, wide, scale, disp)
                });
                f.insts[i].op = Inst::Load(ty, to, 0, mem);
            }
        }
    }
    let ahead = p.twice.iter().filter(|b| !behind.contains(b)).flat_map(|b| &f.blocks[*b].insts).flat_map(|i| f.insts[*i].results());
    let known: Vec<(Value, Value)> = ahead.filter_map(|v| added(f, &own, v).map(|k| (v, within[k as usize]))).collect();
    let now = |v: Value| if v == index { within[0] } else { known.iter().find(|k| k.0 == v).map_or(v, |k| k.1) };
    for &b in &behind {
        for i in f.blocks[b].insts.clone() {
            f.map_operands(i, now);
        }
        f.map_term_operands(b, now);
    }
    f.blocks[at].term = Term::Jump(next);
    f.blocks[p.full.0].term = Term::Jump(p.full.1);
    for b in p.blocks.iter().copied() {
        for i in f.blocks[b].insts.clone() {
            let mut uses = false;
            f.operands(&f.insts[i].op, |v| uses |= v == p.held);
            if uses {
                let held = Builder::before(f, b, i, |b| read(b, depth));
                f.map_operands(i, |v| if v == p.held { held } else { v });
            }
        }
        let mut uses = false;
        f.term_operands(&f.blocks[b].term, |v| uses |= v == p.held);
        if uses {
            let held = at_the_end(f, b, |b| read(b, depth));
            f.map_term_operands(b, |v| if v == p.held { held } else { v });
        }
    }
    for (at, is_then, to, args) in doubted {
        let own = f.add_block();
        f.blocks[own].cold = true;
        at_the_end(f, own, |b| {
            let one = b.iconst(Type::B1, 1);
            mark(b, p.held, one);
        });
        let args = f.vals.extend(args);
        f.blocks[own].term = Term::Jump(Target { block: to, args });
        let Term::Br { then, els, .. } = &mut f.blocks[at].term else { unreachable!() };
        *(if is_then { then } else { els }) = Target { block: own, args: Default::default() };
    }
    let first = f.blocks[p.head].insts.first().copied();
    match first {
        Some(i) => Builder::before(f, p.head, i, |b| keep(b, p.held, depth)),
        None => at_the_end(f, p.head, |b| keep(b, p.held, depth)),
    }
    for (b, s) in p.settled {
        match s {
            Settled::AtNothing { is_then } => {
                let Term::Br { then, els, .. } = f.blocks[b].term else { unreachable!() };
                let (nothing, some) = if is_then { (then, els) } else { (els, then) };
                let which = f.add_block();
                let past = at_the_end(f, b, |b| {
                    let held = read(b, depth);
                    let down = b.iconst(Type::I32, -1);
                    let before = b.bin(BinOp::Add, held, down);
                    let room = b.iconst(Type::I32, p.most as i64);
                    b.cmp(Cc::Ule, room, before)
                });
                let to = |block| Target { block, args: Default::default() };
                f.blocks[b].term = Term::Br { cond: past, then: to(which), els: some, hint: Hint::None };
                let is_nothing = at_the_end(f, which, |b| {
                    let held = read(b, depth);
                    let none = b.iconst(Type::I32, 0);
                    b.cmp(Cc::Eq, held, none)
                });
                let slow = lasts.iter().find(|l| l.0 == b).unwrap().1;
                f.blocks[which].term = Term::Br { cond: is_nothing, then: nothing, els: to(slow), hint: Hint::None };
            }
            Settled::Beside { is_then } => {
                let Term::Br { cond, then, els, hint } = f.blocks[b].term else { unreachable!() };
                let cond = at_the_end(f, b, |b| {
                    if is_then {
                        let one = b.iconst(Type::B1, 1);
                        let is_good = b.bin(BinOp::Xor, is_bad, one);
                        b.bin(BinOp::And, cond, is_good)
                    } else {
                        b.bin(BinOp::Or, cond, is_bad)
                    }
                });
                let (mut then, mut els) = (then, els);
                if is_late {
                    let to = if is_then { &mut els } else { &mut then };
                    let own = f.add_block();
                    f.blocks[own].term = Term::Jump(*to);
                    *to = Target { block: own, args: Default::default() };
                    at_the_end(f, own, |b| mark(b, p.held, is_bad));
                }
                f.blocks[b].term = Term::Br { cond, then, els, hint };
            }
        }
    }
}

pub fn do_doubtful_turns_again(names: &[String], f: &mut Function, own: &[(u32, Ready)]) -> bool {
    let mut done: Vec<Block> = vec![];
    let mut any = false;
    loop {
        let cfg = Cfg::compute(f);
        let loops = Loops::compute(f, &cfg);
        let Some(l) = loops.loops.ids().find(|l| !done.contains(&loops.loops[*l].header)) else { return any };
        done.push(loops.loops[l].header);
        if let Some(p) = plan(names, own, f, &cfg, &loops, l) {
            let before = f.blocks.len();
            let ends: Vec<Block> = if p.is_alone { cfg.rpo.iter().copied().filter(|b| cfg.preds[*b].iter().any(|by| p.blocks.contains(by))).collect() } else { vec![] };
            carry(f, &cfg, p);
            ends::end_for_each_way(f, &ends);
            done.extend(f.blocks.ids().filter(|b| b.0 as usize >= before));
            any = true;
        }
    }
}
