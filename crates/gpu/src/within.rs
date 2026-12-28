use crate::beside::tells;
use dream_base::FxHashMap;
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{BinOp, Block, Builder, Cc, Def, Function, Inst, Slot, Target, Term, Type, Value};

pub fn leaves(f: &Function, op: BinOp, v: Value, out: &mut Vec<Value>) {
    if f.ty(v) == Type::B1 { leaves_of(f, op, v, out) } else { out.push(v) }
}

fn leaves_of(f: &Function, op: BinOp, v: Value, out: &mut Vec<Value>) {
    match f.def_inst(v) {
        Some(Inst::Bin(o, a, b)) if o == op => {
            leaves_of(f, op, a, out);
            leaves_of(f, op, b, out);
        }
        _ => out.push(v),
    }
}

fn is_below_by(f: &Function, cond: Value, holds: bool, v: Value, len: Value) -> bool {
    let mut all = vec![];
    leaves(f, if holds { BinOp::And } else { BinOp::Or }, cond, &mut all);
    let is_within = |i: Value| {
        let mut both = vec![];
        leaves_of(f, BinOp::UMax, i, &mut both);
        i == v || both.contains(&v)
    };
    all.into_iter().any(|c| match f.def_inst(c) {
        Some(Inst::Cmp(Cc::Ult, i, n)) => holds && n == len && is_within(i),
        Some(Inst::Cmp(Cc::Ule, n, i)) => !holds && n == len && is_within(i),
        _ => false,
    })
}

fn is_below(f: &Function, cfg: &Cfg, here: Block, v: Value, len: Value) -> bool {
    if let Some(Inst::Select(_, a, b)) = f.def_inst(v) {
        return is_below(f, cfg, here, a, len) && is_below(f, cfg, here, b, len);
    }
    let mut b = here;
    while b != Function::ENTRY {
        if let [from] = cfg.preds[b][..]
            && let Term::Br { cond, then, els, .. } = f.blocks[from].term
            && then.block != els.block
            && is_below_by(f, cond, then.block == b, v, len)
        {
            return true;
        }
        b = cfg.idom[b];
    }
    false
}

struct Kept {
    is_told: bool,
    puts: Vec<(Block, Value)>,
}

fn kept(f: &Function, cfg: &Cfg) -> (FxHashMap<Value, Slot>, FxHashMap<Slot, Kept>) {
    let mut at: FxHashMap<Value, Slot> = FxHashMap::default();
    let mut slots: FxHashMap<Slot, Kept> = f.slots.ids().map(|s| (s, Kept { is_told: false, puts: vec![] })).collect();
    let mut again = true;
    while again {
        again = false;
        for i in cfg.rpo.iter().flat_map(|b| &f.blocks[*b].insts) {
            let slot = match f.insts[*i].op {
                Inst::SlotAddr(s, o) if o % 4 == 0 => Some(s),
                Inst::Addr { base, index, scale, disp } if disp % 4 == 0 && (index.is_none() || scale % 4 == 0) => at.get(&base).copied(),
                _ => None,
            };
            again |= slot.is_some_and(|s| at.insert(f.insts[*i].first, s).is_none());
        }
    }
    for &b in &cfg.rpo {
        for i in &f.blocks[b].insts {
            let op = f.insts[*i].op;
            let tell = |v: Value, slots: &mut FxHashMap<Slot, Kept>| {
                if let Some(s) = at.get(&v) {
                    slots.get_mut(s).unwrap().is_told = true;
                }
            };
            match op {
                Inst::SlotAddr(s, _) if !at.contains_key(&f.insts[*i].first) => slots.get_mut(&s).unwrap().is_told = true,
                Inst::Load(Type::I32, _, o, _) if o % 4 == 0 => {}
                Inst::Store(v, p, o, _) if o % 4 == 0 && f.ty(v) == Type::I32 => {
                    if let Some(s) = at.get(&p) {
                        slots.get_mut(s).unwrap().puts.push((b, v));
                    }
                }
                Inst::Addr { index, .. } if at.contains_key(&f.insts[*i].first) => tell(index, &mut slots),
                op => f.operands(&op, |v| tell(v, &mut slots)),
            }
        }
        f.term_operands(&f.blocks[b].term, |v| {
            if let Some(s) = at.get(&v) {
                slots.get_mut(s).unwrap().is_told = true;
            }
        });
    }
    (at, slots)
}

pub fn ask_no_more_what_was_asked_before_it_was_kept(f: &mut Function) {
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    let (at, slots) = kept(f, &cfg);
    let mut sure: Vec<(Block, Target)> = vec![];
    for &b in &cfg.rpo {
        let Term::Br { cond, then, els, .. } = f.blocks[b].term else { continue };
        let (index, len, next) = match f.def_inst(cond) {
            Some(Inst::Cmp(Cc::Ule, n, i)) if tells(f, then) => (i, n, els),
            Some(Inst::Cmp(Cc::Ult, i, n)) if tells(f, els) => (i, n, then),
            _ => continue,
        };
        let Some(Inst::Load(Type::I32, p, ..)) = f.def_inst(index) else { continue };
        let Some(own) = at.get(&p).map(|s| &slots[s]) else { continue };
        let is_one = home_of(f, &cfg, len).is_some_and(|h| loops.of[h].is_none());
        if is_one && !own.is_told && !own.puts.is_empty() && own.puts.iter().all(|(b, v)| is_below(f, &cfg, *b, *v, len)) {
            sure.push((b, next));
        }
    }
    for (b, next) in sure {
        f.blocks[b].term = Term::Jump(next);
    }
}

pub fn home_of(f: &Function, cfg: &Cfg, v: Value) -> Option<Block> {
    match f.values[v].def {
        Def::Param(b, _) => Some(b),
        _ => cfg.rpo.iter().copied().find(|b| f.blocks[*b].insts.iter().any(|i| f.insts[*i].results().any(|r| r == v))),
    }
}

pub fn first_and_last(f: &Function, all: &[Value]) -> Option<(Value, Value, u32, Vec<Value>)> {
    all.iter().find_map(|w| {
        let Some(Inst::Cmp(Cc::Ult, most, x)) = f.def_inst(*w) else { return None };
        let more = !(f.as_iconst(most)? as u32);
        all.iter().find_map(|c| {
            let Some(Inst::Cmp(Cc::Ule, n, y)) = f.def_inst(*c) else { return None };
            let Some(Inst::Bin(BinOp::Add, a, k)) = f.def_inst(y) else { return None };
            if a != x || f.ty(x) != Type::I32 || f.as_iconst(k)? as u32 != more || more == 0 {
                return None;
            }
            let said = all.iter().copied().filter(|v| *v == *w || *v == *c || matches!(f.def_inst(*v), Some(Inst::Cmp(Cc::Ule, m, i)) if m == n && i == x));
            Some((x, n, more, said.collect()))
        })
    })
}

pub fn ask_the_first_and_the_last_at_once(f: &mut Function) {
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    let mut lasts: Vec<((Block, Value, u32), Value)> = vec![];
    for &b in &cfg.rpo {
        let Term::Br { cond, .. } = f.blocks[b].term else { continue };
        let mut all = vec![];
        leaves(f, BinOp::Or, cond, &mut all);
        let Some((x, n, more, said)) = first_and_last(f, &all) else { continue };
        let Some(home) = home_of(f, &cfg, n) else { continue };
        let mut l = loops.of[b];
        let mut before = None;
        while l.is_some() && !loops.contains(l, home) {
            before = Some(cfg.idom[loops.loops[l].header]);
            l = loops.loops[l].parent;
        }
        let Some(before) = before else { continue };
        let last = match lasts.iter().find(|o| o.0 == (before, n, more)) {
            Some(o) => o.1,
            None => {
                let term = std::mem::replace(&mut f.blocks[before].term, Term::None);
                let mut to = Builder::at(f, before);
                let (least, down) = (to.iconst(Type::I32, more as i64), to.iconst(Type::I32, -(more as i64)));
                let some = to.bin(BinOp::UMax, n, least);
                let last = to.bin(BinOp::Add, some, down);
                f.blocks[before].term = term;
                lasts.push(((before, n, more), last));
                last
            }
        };
        let Term::Br { then, els, hint, .. } = std::mem::replace(&mut f.blocks[b].term, Term::None) else { unreachable!() };
        let mut to = Builder::at(f, b);
        let at_once = to.cmp(Cc::Ule, last, x);
        let cond = all.iter().filter(|v| !said.contains(v)).fold(at_once, |a, v| to.bin(BinOp::Or, a, *v));
        f.blocks[b].term = Term::Br { cond, then, els, hint };
    }
}
