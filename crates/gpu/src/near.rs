use crate::legal::declared;
use crate::meet::{MEET, is_meeting, root};
use crate::shader::Shader;
use dream_base::{FxHashSet, IndexVec, List};
use dream_opt::loops::edit::{Subst, replace_uses};
use dream_opt::loops::known::Known;
use dream_opt::loops::{canon, unroll};
use dream_ir::cfg::Cfg;
use dream_ir::{BinOp, Block, Builder, Callee, CkOp, FuncDecl, FuncId, Function, Inst, InstId, Mem, Module, Order, RmwOp, Term, Type, Value};

const PREFIX: &str = "gpu.near_";
const HELD: &str = "gpu.near_held";
const LOOK: &str = "gpu.near_look";
const LEAST: &str = "gpu.near_least";
pub const NEAR_MEET: &str = "gpu.near_meet";
const MOST_LANES: i64 = 128;
const LANES_ON_METAL: i64 = 32;
const JOIN: &str = "gpu.join_";
const JOIN_ASKED: &str = "gpu.join_asked";
const JOIN_UNKNOWN: &str = "gpu.join_unknown";
const JOIN_GIVEN: &str = "gpu.join_given";
const JOIN_WORD: &str = "gpu.join_word";
const JOIN_MADE: &str = "gpu.join_made";
const JOIN_TOLD: &str = "gpu.join_told";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Join {
    Add,
    And,
    Or,
    Xor,
    UMin,
    UMax,
    SMin,
    SMax,
}

pub const JOINS: [Join; 8] = [Join::Add, Join::And, Join::Or, Join::Xor, Join::UMin, Join::UMax, Join::SMin, Join::SMax];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Near {
    Lane,
    Many,
    First,
    Index,
    Groups,
    Fold(Join),
    Before,
    Votes,
    Alike,
    Rank,
    Voters,
    Packed,
    Meet,
}

fn named<'a>(m: &'a Module, op: &Inst) -> Option<&'a str> {
    let Inst::Call(Callee::Func(g), _) = op else { return None };
    m.decls[*g].name.strip_prefix(PREFIX)
}

pub fn near(m: &Module, f: &Function, op: &Inst) -> Option<Near> {
    let Inst::Call(_, args) = op else { return None };
    Some(match named(m, op)? {
        "lane" => Near::Lane,
        "many" => Near::Many,
        "first" => Near::First,
        "index" => Near::Index,
        "groups" => Near::Groups,
        "fold" | "whole" => Near::Fold(*JOINS.get(f.as_iconst(f.vals[*args][0])? as usize)?),
        "before" => Near::Before,
        "votes" => Near::Votes,
        "alike" => Near::Alike,
        "rank" => Near::Rank,
        "voters" => Near::Voters,
        "packed" => Near::Packed,
        "meet" => Near::Meet,
        _ => return None,
    })
}

const TELLING: [&str; 6] = ["lane", "many", "first", "index", "groups", "packed"];

pub fn only_tells(decls: &IndexVec<FuncId, FuncDecl>, op: &Inst) -> bool {
    matches!(op, Inst::Call(Callee::Func(g), _) if decls[*g].name.strip_prefix(PREFIX).is_some_and(|n| TELLING.contains(&n)))
}

pub fn reads_again_what_it_writes_out(m: &Module, f: &Function) -> bool {
    let cfg = Cfg::compute(f);
    let own = |p: &Value| root(f, *p).filter(|k| f.sig.params[*k as usize].deref == 0);
    let all: Vec<(Block, usize, &Inst)> = cfg.rpo.iter().flat_map(|b| f.blocks[*b].insts.iter().enumerate().map(|(k, i)| (*b, k, &f.insts[*i].op))).collect();
    all.iter().filter(|(.., op)| is_meeting(&m.decls, op)).any(|(at, place, _)| {
        let is_behind = |b: Block, k: usize| if b == *at { k > *place } else { cfg.dominates(*at, b) };
        let (mut before, mut again) = (FxHashSet::default(), FxHashSet::default());
        let mut writes = false;
        for (b, k, op) in &all {
            match (op, is_behind(*b, *k)) {
                (Inst::Load(_, p, ..), false) => before.extend(own(p)),
                (Inst::Load(_, p, ..), true) => again.extend(own(p)),
                (Inst::Store(_, p, ..), true) => writes |= own(p).is_some(),
                _ => {}
            }
        }
        writes && !before.is_disjoint(&again)
    })
}

pub fn works_together(m: &Module, op: &Inst) -> bool {
    named(m, op).is_some_and(|n| !matches!(n, "lane" | "many" | "first" | "index" | "groups"))
}

pub fn asks(m: &Module, f: &Function) -> bool {
    f.blocks.iter().flat_map(|b| &b.insts).any(|i| named(m, &f.insts[*i].op).is_some())
}

pub fn varies(m: &Module, op: &Inst) -> Option<bool> {
    named(m, op).map(|n| !matches!(n, "many" | "groups" | "whole"))
}

pub fn is_whole(m: &Module, op: &Inst) -> bool {
    named(m, op) == Some("whole")
}

fn words(f: &Function, args: List<Value>) -> Option<(Value, i64, Value)> {
    let [p, n, k] = f.vals[args][..] else { return None };
    Some((p, f.as_iconst(n)? / 4, k))
}

pub fn count_side_by_side(m: &Module, f: &mut Function, lanes_wait: bool) {
    for b in f.blocks.ids().collect::<Vec<_>>() {
        for i in f.blocks[b].insts.clone() {
            let Inst::Call(Callee::Func(g), args) = f.insts[i].op else { continue };
            let name = &m.decls[g].name[..];
            if name == HELD {
                let [p, by, alone] = f.vals[args][..] else { continue };
                if lanes_wait && f.as_iconst(alone).is_some_and(|k| k & 1 != 0) {
                    let mut was = (p, p);
                    Builder::before(f, b, i, |at| {
                        was = (at.load(Type::I32, p, 0), at.iconst(Type::I32, 0));
                        let new = at.bin(BinOp::Add, was.0, by);
                        at.store(new, p, 0);
                    });
                    f.insts[i].op = Inst::Bin(BinOp::Add, was.0, was.1);
                } else {
                    f.insts[i].op = Inst::AtomicRmw(RmwOp::Add, p, by, Order::Relaxed);
                }
            } else if name == LOOK {
                let [p, alone] = f.vals[args][..] else { continue };
                let is_plain = lanes_wait && f.as_iconst(alone).is_some_and(|k| k & 1 != 0);
                f.insts[i].op = if is_plain { Inst::Load(Type::I32, p, 0, Mem::natural(Type::I32)) } else { Inst::AtomicLoad(Type::I32, p, Order::Relaxed) };
            }
        }
    }
}

pub fn meet_once(m: &Module, f: &mut Function) {
    let is = |f: &Function, i: InstId, name: &str| matches!(f.insts[i].op, Inst::Call(Callee::Func(g), _) if m.decls[g].name == name);
    for b in f.blocks.ids().collect::<Vec<_>>() {
        let mut soon = false;
        let mut gone = vec![];
        for &i in f.blocks[b].insts.iter().rev() {
            if soon && is(f, i, NEAR_MEET) {
                gone.push(i);
            }
            soon = is(f, i, MEET) || soon && (is(f, i, NEAR_MEET) || f.insts[i].op.is_pure());
        }
        f.blocks[b].insts.retain(|i| !gone.contains(i));
    }
}

pub fn write_out_joins(m: &mut Module, f: &mut Function) {
    let (given, made) = (JOIN_GIVEN, JOIN_MADE);
    for b in f.blocks.ids().collect::<Vec<_>>() {
        for i in f.blocks[b].insts.clone() {
            let Inst::Call(Callee::Func(g), args) = f.insts[i].op else { continue };
            let name = m.decls[g].name.clone();
            if name == given
                && let Some((p, n, which)) = words(f, args)
            {
                let word = declared(m, JOIN_WORD, &[Type::I32, Type::I32], &[Type::I32], true);
                Builder::before(f, b, i, |at| {
                    for k in 0..n {
                        let own = at.iconst(Type::I32, k);
                        let w = at.call(Callee::Func(word), &[Type::I32], &[which, own])[0];
                        at.store(w, p, k as i32 * 4);
                    }
                });
                f.insts[i].op = Inst::Nop;
            } else if name == made {
                let [asked, p, n] = f.vals[args][..] else { continue };
                let Some(n) = f.as_iconst(n) else { continue };
                let n = if n % 4 == 0 { n / 4 } else { 0 };
                let told = declared(m, &format!("{JOIN_TOLD}{n}"), &vec![Type::I32; n as usize + 1], &[], false);
                Builder::before(f, b, i, |at| {
                    let mut all = vec![asked];
                    all.extend((0..n).map(|k| at.load(Type::I32, p, k as i32 * 4)));
                    at.call(Callee::Func(told), &[], &all);
                });
                f.insts[i].op = Inst::Nop;
            }
        }
        f.blocks[b].insts.retain(|i| f.insts[*i].op != Inst::Nop);
    }
}

fn join_of(m: &Module, f: &Function, words: &[Value]) -> i64 {
    let mut found = None;
    for (k, w) in words.iter().enumerate() {
        let (kind, x, y) = match f.def_inst(*w) {
            Some(Inst::Bin(op, x, y)) => match op {
                BinOp::Add => (1, x, y),
                BinOp::And => (2, x, y),
                BinOp::Or => (3, x, y),
                BinOp::Xor => (4, x, y),
                BinOp::UMin => (5, x, y),
                BinOp::UMax => (6, x, y),
                BinOp::SMin => (7, x, y),
                BinOp::SMax => (8, x, y),
                _ => return 0,
            },
            Some(Inst::Ck(CkOp::UAdd, x, y)) => (9, x, y),
            _ => return 0,
        };
        let is_given = |v: Value, which: i64| {
            let Some(Inst::Call(Callee::Func(g), args)) = f.def_inst(v) else { return false };
            m.decls[g].name == JOIN_WORD && f.as_iconst(f.vals[args][0]) == Some(which) && f.as_iconst(f.vals[args][1]) == Some(k as i64)
        };
        if !(is_given(x, 0) && is_given(y, 1) || is_given(x, 1) && is_given(y, 0)) || found.is_some_and(|old| old != kind) {
            return 0;
        }
        found = Some(kind);
    }
    found.unwrap_or(0)
}

fn reached(f: &Function, without: Option<Value>) -> Vec<bool> {
    let mut seen = vec![false; f.blocks.len()];
    let mut open = vec![Function::ENTRY];
    while let Some(b) = open.pop() {
        if std::mem::replace(&mut seen[b.0 as usize], true) {
            continue;
        }
        match f.blocks[b].term {
            Term::Br { cond, els, .. } if Some(cond) == without => open.push(els.block),
            _ => f.successors(b, |t| open.push(t.block)),
        }
    }
    seen
}

fn is_local(f: &Function, mut p: Value) -> bool {
    while let Some(Inst::Addr { base, .. }) = f.def_inst(p) {
        p = base;
    }
    matches!(f.def_inst(p), Some(Inst::SlotAddr(..)))
}

fn does_nothing_else(m: &Module, f: &Function, all: &[bool], unknown: Value) -> bool {
    let without = reached(f, Some(unknown));
    let mut told: Vec<Value> = vec![];
    let mut sums: Vec<Value> = vec![];
    for (b, block) in f.blocks.iter_enumerated() {
        let is_own = all[b.0 as usize] && !without[b.0 as usize];
        for i in &block.insts {
            let op = &f.insts[*i].op;
            let mut asks = false;
            f.operands(op, |v| asks |= v == unknown);
            if asks {
                return false;
            }
            if !is_own {
                continue;
            }
            match *op {
                Inst::Call(Callee::Func(g), args) if m.decls[g].name.starts_with(JOIN) => {
                    if m.decls[g].name.starts_with(JOIN_TOLD) {
                        told.extend(&f.vals[args][1..]);
                    }
                }
                Inst::Ck(CkOp::UAdd, ..) => sums.push(f.insts[*i].first),
                Inst::Store(_, p, ..) if is_local(f, p) => {}
                Inst::Assume(_) | Inst::Valid(..) => {}
                _ if op.has_effect() => return false,
                _ => {}
            }
        }
        let mut asks = false;
        f.term_operands(&block.term, |v| asks |= v == unknown);
        let is_choice = matches!(block.term, Term::Br { cond, then, els, .. } if cond == unknown && ![then, els].iter().any(|t| f.vals[t.args].contains(&unknown)));
        if asks && !is_choice || is_own && !matches!(block.term, Term::Jump(_) | Term::Br { .. } | Term::Switch { .. }) {
            return false;
        }
    }
    sums.iter().all(|s| told.contains(s))
}

pub fn settle_joins(m: &Module, f: &mut Function) -> bool {
    let all = reached(f, None);
    let mut others: Vec<Value> = vec![];
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Inst::Call(Callee::Func(g), args) = f.insts[*i].op
            && m.decls[g].name == JOIN_UNKNOWN
            && !does_nothing_else(m, f, &all, f.insts[*i].first)
        {
            others.push(f.vals[args][0]);
        }
    }
    let mut kinds: Vec<(Value, i64)> = vec![];
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Inst::Call(Callee::Func(g), args) = f.insts[*i].op
            && m.decls[g].name.starts_with(JOIN_TOLD)
        {
            kinds.push((f.vals[args][0], join_of(m, f, &f.vals[args][1..])));
        }
    }
    let mut asked = false;
    for i in f.blocks.iter().flat_map(|b| &b.insts).copied().collect::<Vec<_>>() {
        let Inst::Call(Callee::Func(g), _) = f.insts[i].op else { continue };
        if m.decls[g].name == JOIN_UNKNOWN {
            f.insts[i].op = Inst::Iconst(Type::B1, 0);
        } else if m.decls[g].name == JOIN_ASKED {
            let own = f.insts[i].first;
            let kind = kinds.iter().find(|k| k.0 == own && !others.contains(&own)).map_or(0, |k| k.1);
            f.insts[i].op = Inst::Iconst(Type::I32, kind);
            asked = true;
        }
    }
    asked
}

pub fn drop_unused(m: &Module, f: &mut Function) -> bool {
    let mut used = vec![false; f.values.len()];
    for b in f.blocks.iter() {
        b.insts.iter().for_each(|i| f.operands(&f.insts[*i].op, |v| used[v.0 as usize] = true));
        f.term_operands(&b.term, |v| used[v.0 as usize] = true);
    }
    let mut dropped = false;
    for b in f.blocks.ids() {
        let mut insts = std::mem::take(&mut f.blocks[b].insts);
        let before = insts.len();
        insts.retain(|i| f.insts[*i].count == 0 || f.insts[*i].results().any(|v| used[v.0 as usize]) || named(m, &f.insts[*i].op).is_none());
        dropped |= insts.len() != before;
        f.blocks[b].insts = insts;
    }
    dropped
}

fn at_the_top<R>(f: &mut Function, add: impl FnOnce(&mut Builder) -> R) -> R {
    let entry = &mut f.blocks[Function::ENTRY];
    let (rest, term) = (std::mem::take(&mut entry.insts), std::mem::replace(&mut entry.term, Term::None));
    let added = add(&mut Builder::at(f, Function::ENTRY));
    f.blocks[Function::ENTRY].insts.extend(rest);
    f.blocks[Function::ENTRY].term = term;
    added
}

pub fn settle_for_metal(m: &Module, f: &mut Function) {
    let mut new = Subst::default();
    let (many, none) = at_the_top(f, |b| (b.iconst(Type::I32, LANES_ON_METAL), b.iconst(Type::I32, 0)));
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        let own = f.insts[*i].first;
        match near(m, f, &f.insts[*i].op) {
            Some(Near::Many) => _ = new.insert(own, many),
            Some(Near::Votes | Near::Alike) => (1..4).for_each(|k| _ = new.insert(Value(own.0 + k), none)),
            _ => {}
        }
    }
    replace_uses(f, f.blocks.ids().collect::<Vec<_>>(), &new);
}

const MOST_TOGETHER: usize = 4096;
pub const LEVELS_TOGETHER: usize = 4;

pub fn ask_once(m: &mut Module, f: &mut Function) -> bool {
    let mut first: Vec<(&str, FuncId, Vec<Value>)> = vec![];
    for b in f.blocks.ids().collect::<Vec<_>>() {
        for i in f.blocks[b].insts.clone() {
            let Inst::Call(Callee::Func(g), _) = f.insts[i].op else { continue };
            let Some(which) = TELLING.into_iter().find(|n| m.decls[g].name.strip_prefix(PREFIX) == Some(n)) else { continue };
            let own = f.insts[i].first;
            match first.iter_mut().find(|x| x.0 == which) {
                Some(x) => x.2.push(own),
                None => first.push((which, g, vec![own])),
            }
        }
    }
    let is_any = !first.is_empty();
    for (which, g, all) in first {
        let gives = if which == "packed" { Type::B1 } else { Type::I32 };
        let one = at_the_top(f, |b| b.call(Callee::Func(g), &[gives], &[])[0]);
        let new: Subst = all.into_iter().map(|v| (v, one)).collect();
        replace_uses(f, f.blocks.ids().collect::<Vec<_>>(), &new);
    }
    is_any
}

pub fn write_out(m: &Module, f: &mut Function) -> bool {
    let touches = |f: &Function, op: &Inst| {
        let (Inst::Load(_, p, ..) | Inst::Store(_, p, ..)) = *op else { return false };
        is_local(f, p) && matches!(f.def_inst(p), Some(Inst::Addr { index, .. }) if index.is_some() && f.as_iconst(index).is_none())
    };
    let wanted = |f: &Function, k: &mut Known| -> Vec<Block> {
        let is_wanted = |b: &Block| f.blocks[*b].insts.iter().any(|i| works_together(m, &f.insts[*i].op) || touches(f, &f.insts[*i].op));
        k.cfg(f).1.loops.iter().filter(|l| l.blocks.iter().any(is_wanted)).map(|l| l.header).collect()
    };
    let mut k = Known::default();
    if wanted(f, &mut k).is_empty() {
        return false;
    }
    let is_turned = canon::run(f, &mut k);
    let all = wanted(f, &mut k);
    unroll::full_with_calls(f, &mut k, |h| all.contains(&h), MOST_TOGETHER) | is_turned
}

pub fn take_least(m: &mut Module) -> i64 {
    let mut least = 0;
    for id in m.bodies.ids().collect::<Vec<_>>() {
        let Some(f) = &mut m.bodies[id] else { continue };
        for b in f.blocks.ids().collect::<Vec<_>>() {
            let mut insts = std::mem::take(&mut f.blocks[b].insts);
            insts.retain(|i| {
                let Inst::Call(Callee::Func(g), args) = f.insts[*i].op else { return true };
                if m.decls[g].name != LEAST {
                    return true;
                }
                least = least.max(f.as_iconst(f.vals[args][0]).unwrap_or(MOST_LANES));
                false
            });
            f.blocks[b].insts = insts;
        }
    }
    least
}

impl Shader<'_> {
    pub fn near(&self, op: &Inst) -> Option<Near> {
        near(self.m, self.f, op)
    }
    pub fn asks_near(&self) -> bool {
        asks(self.m, self.f)
    }
    pub fn asks_how_many_near(&self) -> bool {
        self.f.blocks.iter().flat_map(|b| &b.insts).any(|i| self.near(&self.f.insts[*i].op) == Some(Near::Groups))
    }
}
