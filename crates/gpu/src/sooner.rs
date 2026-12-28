use crate::meet::MEET;
use crate::shader::{Access, Input};
use crate::tree::settle_edges;
use dream_base::{FxHashMap, FxHashSet, Span};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{BinOp, Block, Callee, CastOp, Cc, Def, Function, Hint, Inst, InstId, Mem, Module, Target, Term, Type, Value};

const MOST_LOADS: usize = 8;
const MOST_WORK: usize = 24;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Count {
    pub buffer: u32,
    pub given: u32,
    pub at: u32,
    pub size: u32,
}

struct Top {
    block: Block,
    meet: usize,
}

struct Wait {
    inst: InstId,
    asked: Vec<(Value, bool)>,
}

struct Look<'a> {
    m: &'a Module,
    f: &'a Function,
    cfg: &'a Cfg,
    loops: &'a Loops,
    inputs: &'a [Input],
    counts: &'a [Count],
    home: FxHashMap<InstId, (Block, usize)>,
}

fn meets(m: &Module, op: &Inst) -> bool {
    matches!(op, Inst::Call(Callee::Func(g), _) if m.decls[*g].name == MEET)
}

fn root(f: &Function, mut p: Value) -> Option<u32> {
    while let Some(Inst::Addr { base, .. }) = f.def_inst(p) {
        p = base;
    }
    if let Def::Param(Function::ENTRY, k) = f.values[p].def { Some(k) } else { None }
}

fn number(f: &Function, mut v: Value) -> Value {
    while let Some(Inst::Cast(CastOp::Zext, _, x)) = f.def_inst(v) {
        v = x;
    }
    v
}

fn is_one_more(f: &Function, v: Value, than: Value) -> bool {
    matches!(f.def_inst(v), Some(Inst::Bin(BinOp::Add, x, y)) if x == than && f.as_iconst(y) == Some(1) || y == than && f.as_iconst(x) == Some(1))
}

impl Look<'_> {
    fn is_read_only(&self, k: u32) -> bool {
        matches!(self.inputs.get(k as usize), Some(Input::Buffer { access: Access::Reads, .. }))
    }
    fn reads_a_buffer(&self, op: &Inst) -> bool {
        matches!(*op, Inst::Load(_, p, ..) if root(self.f, p).is_some_and(|k| matches!(self.inputs.get(k as usize), Some(Input::Buffer { .. }))))
    }
    fn stands_at(&self, top: &Top, i: InstId) -> bool {
        self.home.get(&i).is_some_and(|(b, k)| if *b == top.block { *k < top.meet } else { self.cfg.dominates(*b, top.block) })
    }
    fn can_be_made(&self, top: &Top, v: Value, work: &mut usize) -> bool {
        let i = match self.f.values[v].def {
            Def::Param(b, _) => return self.cfg.dominates(b, top.block),
            Def::Inst(i, _) => i,
        };
        if self.stands_at(top, i) {
            return true;
        }
        let op = &self.f.insts[i].op;
        *work += 1;
        let is_given = matches!(*op, Inst::Load(_, p, _, mem) if !mem.has(Mem::VOLATILE) && root(self.f, p).is_some_and(|k| self.inputs.get(k as usize) == Some(&Input::Given)));
        if *work > MOST_WORK || self.f.insts[i].count != 1 || op.may_ub() && !is_given || !op.is_pure() && !is_given {
            return false;
        }
        let mut all = true;
        self.f.operands(op, |x| all = all && self.can_be_made(top, x, work));
        all
    }
    fn rests_on(&self, v: Value, loads: &FxHashSet<InstId>, work: &mut usize) -> bool {
        let Def::Inst(i, _) = self.f.values[v].def else { return false };
        *work += 1;
        if loads.contains(&i) {
            return true;
        }
        let mut any = false;
        if *work <= MOST_WORK {
            self.f.operands(&self.f.insts[i].op, |x| any = any || self.rests_on(x, loads, work));
        }
        any
    }
    fn always_comes(&self, from: Block, to: Block) -> bool {
        let (mut seen, mut next) = (FxHashSet::default(), vec![from]);
        while let Some(b) = next.pop() {
            if b == to || !seen.insert(b) {
                continue;
            }
            let before = next.len();
            self.f.successors(b, |t| next.push(t.block));
            if next.len() == before {
                return false;
            }
        }
        true
    }
    fn asked(&self, top: &Top, b: Block) -> Option<Vec<(Value, bool)>> {
        let mut all = vec![];
        let mut x = b;
        while x != top.block {
            let d = self.cfg.idom[x];
            match self.f.blocks[d].term {
                Term::Br { cond, then, els, .. } if then.block != els.block && self.cfg.preds[x][..] == [d] => all.push((cond, then.block == x)),
                _ if self.always_comes(d, x) => {}
                _ => return None,
            }
            x = d;
        }
        all.reverse();
        let mut parts = vec![];
        while let Some((v, is)) = all.pop() {
            match self.f.def_inst(v) {
                Some(Inst::Bin(BinOp::And, a, b)) if is && self.f.ty(v) == Type::B1 => all.extend([(a, is), (b, is)]),
                Some(Inst::Bin(BinOp::Or, a, b)) if !is && self.f.ty(v) == Type::B1 => all.extend([(a, is), (b, is)]),
                Some(Inst::Bin(BinOp::Xor, a, k)) if self.f.ty(v) == Type::B1 && self.f.as_iconst(k).is_some_and(|k| k & 1 == 1) => all.push((a, !is)),
                _ => parts.push((v, is)),
            }
        }
        parts.reverse();
        Some(parts)
    }
    fn is_count_of(&self, v: Value, buffer: u32) -> bool {
        let Some(Inst::Load(Type::I32, mut p, off, _)) = self.f.def_inst(v) else { return false };
        let mut at = off;
        while let Some(Inst::Addr { base, index, disp, .. }) = self.f.def_inst(p) {
            if index.is_some() {
                return false;
            }
            at += disp;
            p = base;
        }
        matches!(self.f.values[p].def, Def::Param(Function::ENTRY, k) if self.counts.iter().any(|c| c.buffer == buffer && c.given == k && c.at as i32 == at))
    }
    fn is_below(&self, asked: &[(Value, bool)], buffer: u32, is_it: &dyn Fn(Value) -> bool) -> bool {
        asked.iter().any(|(cond, is)| {
            let Some(Inst::Cmp(cc, a, b)) = self.f.def_inst(*cond) else { return false };
            let cc = if *is { cc } else { cc.negate() };
            cc == Cc::Ult && is_it(a) && self.is_count_of(b, buffer) || cc == Cc::Ugt && is_it(b) && self.is_count_of(a, buffer)
        })
    }
    fn lies_inside(&self, i: InstId, asked: &[(Value, bool)]) -> bool {
        let Inst::Load(ty, p, off, _) = self.f.insts[i].op else { return false };
        let Some(Inst::Addr { base, index, scale, disp }) = self.f.def_inst(p) else { return false };
        let Def::Param(Function::ENTRY, k) = self.f.values[base].def else { return false };
        let Some(Input::Buffer { size, .. }) = self.inputs.get(k as usize) else { return false };
        let at = off as i64 + disp as i64;
        if index.is_none() || scale as u32 != *size || at < 0 || at % *size as i64 + ty.bytes() as i64 > *size as i64 {
            return false;
        }
        let index = number(self.f, index);
        let first = self.is_below(asked, k, &|v| v == index);
        match at / *size as i64 {
            0 => first,
            1 => first && self.is_below(asked, k, &|v| is_one_more(self.f, v, index)),
            _ => false,
        }
    }
    fn top_of(&self, b: Block, k: usize) -> Option<Top> {
        let mut way = vec![b];
        while way[way.len() - 1] != Function::ENTRY {
            way.push(self.cfg.idom[way[way.len() - 1]]);
        }
        let block = way.into_iter().rev().find(|x| self.f.blocks[*x].insts.iter().any(|i| meets(self.m, &self.f.insts[*i].op)))?;
        let meet = self.f.blocks[block].insts.iter().position(|i| meets(self.m, &self.f.insts[*i].op)).unwrap();
        (self.loops.of[block].is_none() && (block != b || meet < k)).then_some(Top { block, meet })
    }
    fn has_waited(&self, top: &Top, b: Block, k: usize) -> bool {
        let mut met = false;
        let mut x = b;
        loop {
            let insts = &self.f.blocks[x].insts[..];
            for i in if x == b { &insts[..k] } else { insts }.iter().rev() {
                let op = &self.f.insts[*i].op;
                if met && self.reads_a_buffer(op) {
                    return true;
                }
                met |= meets(self.m, op);
            }
            if x == top.block {
                return false;
            }
            let d = self.cfg.idom[x];
            if met && self.f.blocks.ids().any(|o| o != d && o != x && self.cfg.reachable(o) && self.cfg.dominates(d, o) && !self.cfg.dominates(x, o) && self.f.blocks[o].insts.iter().any(|i| self.reads_a_buffer(&self.f.insts[*i].op))) {
                return true;
            }
            x = d;
        }
    }
    fn waits(&self) -> Option<(Top, Vec<Wait>)> {
        let mut found: Option<(Top, Vec<Wait>)> = None;
        let mut moved = FxHashSet::default();
        for &b in self.cfg.rpo.iter().filter(|b| self.loops.of[**b].is_none() && !self.f.blocks[**b].cold) {
            for (at, &i) in self.f.blocks[b].insts.iter().enumerate() {
                let Inst::Load(ty, p, _, mem) = self.f.insts[i].op else { continue };
                if ty.bytes() != 4 || mem.has(Mem::VOLATILE) || !root(self.f, p).is_some_and(|k| self.is_read_only(k)) {
                    continue;
                }
                let Some(top) = self.top_of(b, at) else { continue };
                let mut work = 0;
                if found.as_ref().is_some_and(|f| f.0.block != top.block || f.1.len() == MOST_LOADS) || !self.has_waited(&top, b, at) || !self.can_be_made(&top, p, &mut work) {
                    continue;
                }
                let Some(asked) = self.asked(&top, b) else { continue };
                let (known, unknown): (Vec<_>, Vec<_>) = asked.into_iter().partition(|(v, _)| self.can_be_made(&top, *v, &mut work));
                if work > MOST_WORK || !unknown.iter().all(|(v, _)| self.rests_on(*v, &moved, &mut 0)) || !unknown.is_empty() && !self.lies_inside(i, &known) {
                    continue;
                }
                moved.insert(i);
                found.get_or_insert((top, vec![])).1.push(Wait { inst: i, asked: known });
            }
        }
        found
    }
}

fn made(f: &mut Function, v: Value, stands: &dyn Fn(InstId) -> bool, now: &mut FxHashMap<Value, Value>, insts: &mut Vec<InstId>) -> Value {
    if let Some(v) = now.get(&v) {
        return *v;
    }
    let Def::Inst(i, _) = f.values[v].def else { return v };
    if stands(i) {
        return v;
    }
    let mut from = vec![];
    f.operands(&f.insts[i].op, |x| from.push(x));
    let to: FxHashMap<Value, Value> = from.into_iter().map(|x| (x, made(f, x, stands, now, insts))).collect();
    let copy = f.make_inst(f.insts[i].op, &[f.ty(v)], f.spans[i]);
    f.map_operands(copy, |x| to.get(&x).copied().unwrap_or(x));
    insts.push(copy);
    let own = f.insts[copy].first;
    now.insert(v, own);
    own
}

fn bit(f: &mut Function, op: Inst, insts: &mut Vec<InstId>) -> Value {
    let i = f.make_inst(op, &[Type::B1], Span::NONE);
    insts.push(i);
    f.insts[i].first
}

fn turned(f: &mut Function, v: Value, insts: &mut Vec<InstId>) -> Value {
    let one = bit(f, Inst::Iconst(Type::B1, 1), insts);
    bit(f, Inst::Bin(BinOp::Xor, v, one), insts)
}

pub fn wait_once(m: &Module, f: &mut Function, inputs: &[Input], counts: &[Count]) {
    if !crate::meet::meets(m, f) {
        return;
    }
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    let home: FxHashMap<InstId, (Block, usize)> = cfg.rpo.iter().flat_map(|b| f.blocks[*b].insts.iter().enumerate().map(|(k, i)| (*i, (*b, k)))).collect();
    let look = Look { m, f, cfg: &cfg, loops: &loops, inputs, counts, home };
    let Some((top, waits)) = look.waits() else { return };
    let standing: FxHashSet<InstId> = look.home.keys().copied().filter(|i| look.stands_at(&top, *i)).collect();
    let stands = |i: InstId| standing.contains(&i);
    let rest = f.add_block();
    f.blocks[rest].insts = f.blocks[top.block].insts.split_off(top.meet);
    f.blocks[rest].term = std::mem::replace(&mut f.blocks[top.block].term, Term::None);
    f.blocks[rest].term_span = f.blocks[top.block].term_span;
    let mut at = top.block;
    let mut now = FxHashMap::default();
    let mut loaded: FxHashMap<Value, Value> = FxHashMap::default();
    let mut k = 0;
    while k < waits.len() {
        let same = waits[k..].iter().take_while(|w| w.asked == waits[k].asked).count();
        let mut insts = vec![];
        let mut all: Option<Value> = None;
        for (v, is) in &waits[k].asked {
            let v = match f.def_inst(*v) {
                Some(Inst::Cmp(cc, a, b)) if !is => {
                    let [a, b] = [a, b].map(|x| made(f, x, &stands, &mut now, &mut insts));
                    bit(f, Inst::Cmp(cc.negate(), a, b), &mut insts)
                }
                _ => {
                    let v = made(f, *v, &stands, &mut now, &mut insts);
                    if *is { v } else { turned(f, v, &mut insts) }
                }
            };
            all = Some(all.map_or(v, |a| bit(f, Inst::Bin(BinOp::And, a, v), &mut insts)));
        }
        let places: Vec<Value> = waits[k..k + same].iter().map(|w| {
            let Inst::Load(_, p, ..) = f.insts[w.inst].op else { unreachable!() };
            made(f, p, &stands, &mut now, &mut insts)
        }).collect();
        let loads: Vec<InstId> = waits[k..k + same].iter().zip(places).map(|(w, p)| {
            let Inst::Load(ty, _, off, mem) = f.insts[w.inst].op else { unreachable!() };
            f.make_inst(Inst::Load(ty, p, off, mem), &[ty], f.spans[w.inst])
        }).collect();
        let values: Vec<Value> = loads.iter().map(|i| f.insts[*i].first).collect();
        let olds: Vec<Value> = waits[k..k + same].iter().map(|w| f.insts[w.inst].first).collect();
        f.blocks[at].insts.extend(insts);
        if let Some(cond) = all {
            let (yes, next) = (f.add_block(), f.add_block());
            let zeros: Vec<Value> = values.iter().map(|v| {
                let ty = f.ty(*v);
                let zero = f.make_inst(if ty.is_float() { Inst::Fconst(ty, 0) } else { Inst::Iconst(ty, 0) }, &[ty], Span::NONE);
                f.blocks[at].insts.push(zero);
                f.insts[zero].first
            }).collect();
            f.blocks[yes].insts = loads;
            let args = f.vals.extend(values.iter().copied());
            f.blocks[yes].term = Term::Jump(Target { block: next, args });
            let none = f.vals.extend(zeros);
            f.blocks[at].term = Term::Br { cond, then: Target { block: yes, args: dream_base::List::EMPTY }, els: Target { block: next, args: none }, hint: Hint::None };
            for (old, v) in olds.iter().zip(&values) {
                let ty = f.ty(*v);
                let p = f.add_param(next, ty);
                loaded.insert(*old, p);
            }
            at = next;
        } else {
            f.blocks[at].insts.extend(loads);
            loaded.extend(olds.into_iter().zip(values));
        }
        k += same;
    }
    f.blocks[at].term = Term::Jump(Target { block: rest, args: dream_base::List::EMPTY });
    let gone: FxHashSet<InstId> = waits.iter().map(|w| w.inst).collect();
    let to = |v: Value| loaded.get(&v).copied().unwrap_or(v);
    for b in f.blocks.ids().collect::<Vec<_>>() {
        f.blocks[b].insts.retain(|i| !gone.contains(i));
        for i in f.blocks[b].insts.clone() {
            f.map_operands(i, to);
        }
        f.map_term_operands(b, to);
    }
    settle_edges(f);
    f.compact();
}
