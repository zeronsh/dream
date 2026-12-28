mod rules;
mod table;

use crate::facts::{Fact, transfer};
use crate::fan::Fans;
use crate::fold;
use crate::pm::{Body, Change, ModCx, Pass};
use crate::tables;
use dream_base::{BitSet, FxHashMap, List, Span};
use dream_ir::cfg::Cfg;
use dream_ir::*;
use std::rc::Rc;
use table::Table;

pub const SIMPLIFY: Pass = Pass { name: "simplify", run: |b| run(b, false) };
pub const SIMPLIFY_LATE: Pass = Pass { name: "simplify-late", run: |b| if divides(&b.f) || masks(&b.f) { run(b, true) } else { Change::None } };

fn masks(f: &Function) -> bool {
    f.insts.iter().any(|i| matches!(i.op, Inst::Cast(CastOp::Sext, _, c) if f.ty(c) == Type::B1))
}

fn divides(f: &Function) -> bool {
    f.blocks.iter().any(|b| b.insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Bin(o, ..) if o.is_div())))
}

fn run(b: &mut Body, late: bool) -> Change {
    let cfg = b.cfg();
    let mut s = Simplifier::new(b.cx, &mut b.f, cfg.clone(), late);
    s.function();
    let (changed, cfg_changed) = (s.changed, s.cfg_changed);
    if cfg_changed {
        b.invalidate(Change::Cfg);
    }
    crate::dce::sweep_with(b, &cfg).max(Change::insts(changed || cfg_changed))
}

pub struct Simplifier<'a> {
    cx: &'a ModCx<'a>,
    pub m: &'a Module,
    pub f: &'a mut Function,
    cfg: Rc<Cfg>,
    fans: Fans,
    repl: Vec<Value>,
    facts: Vec<Fact>,
    uses: Vec<u32>,
    table: Table,
    const_ids: FxHashMap<Box<[u8]>, ConstId>,
    divided: Option<FxHashMap<(Value, u64), u32>>,
    tables: tables::Known,
    truths: Vec<(Block, bool)>,
    relations: FxHashMap<(Value, Value), [(bool, Block); 5]>,
    equals: FxHashMap<Value, (Value, Block)>,
    told: BitSet,
    incoming: Vec<List<Value>>,
    pending: Vec<List<Value>>,
    asked: Vec<(Value, bool)>,
    leaves: Vec<InstId>,
    out: Vec<InstId>,
    cur: Block,
    span: Span,
    depth: u32,
    late: bool,
    changed: bool,
    cfg_changed: bool,
    copies_what_others_change: bool,
}

fn numbers(from: Type, to: Type) -> bool {
    let number = |ty: Type| !ty.is_vector() && !ty.is_ptr() && ty != Type::B1;
    number(from) && number(to)
}

const LONGEST_OF_NUMBERS: u64 = 8;
const EQUAL: usize = 0;
const SIGNED: usize = 1;
const UNSIGNED: usize = 3;

fn relation(cc: Cc, a: Value, b: Value) -> ((Value, Value), usize, bool) {
    let turned = (b.0 < a.0) as usize;
    let pair = if turned == 0 { (a, b) } else { (b, a) };
    let (kind, polarity) = match cc {
        Cc::Eq => (EQUAL, true),
        Cc::Ne => (EQUAL, false),
        Cc::Slt => (SIGNED + turned, true),
        Cc::Sge => (SIGNED + turned, false),
        Cc::Sgt => (SIGNED + 1 - turned, true),
        Cc::Sle => (SIGNED + 1 - turned, false),
        Cc::Ult => (UNSIGNED + turned, true),
        Cc::Uge => (UNSIGNED + turned, false),
        Cc::Ugt => (UNSIGNED + 1 - turned, true),
        Cc::Ule => (UNSIGNED + 1 - turned, false),
    };
    (pair, kind, polarity)
}

enum Flow {
    Next,
    Stop,
}

impl<'a> Simplifier<'a> {
    pub fn new(cx: &'a ModCx<'a>, f: &'a mut Function, cfg: Rc<Cfg>, late: bool) -> Self {
        let n = f.values.len();
        let mut uses = vec![0u32; n];
        for &b in &cfg.rpo {
            for &i in &f.blocks[b].insts {
                f.operands(&f.insts[i].op, |v| uses[v.0 as usize] += 1);
            }
            f.term_operands(&f.blocks[b].term, |v| uses[v.0 as usize] += 1);
        }
        let live = cfg.rpo.iter().map(|b| f.blocks[*b].insts.len() + 1).sum();
        Simplifier {
            cx,
            m: cx.m,
            cfg,
            fans: Fans::default(),
            repl: vec![Value::NONE; n],
            facts: Vec::with_capacity(n + n / 4),
            uses,
            table: Table::new(live),
            const_ids: FxHashMap::default(),
            divided: None,
            tables: Default::default(),
            truths: vec![],
            relations: FxHashMap::default(),
            equals: FxHashMap::default(),
            told: BitSet::default(),
            incoming: vec![],
            pending: vec![],
            asked: vec![],
            leaves: vec![],
            out: vec![],
            cur: Function::ENTRY,
            span: Span::NONE,
            depth: 0,
            late,
            changed: false,
            cfg_changed: false,
            copies_what_others_change: false,
            f,
        }
    }

    fn find(&self, mut v: Value) -> Value {
        while let Some(r) = self.repl[v.0 as usize].some() {
            v = r;
        }
        v
    }
    #[inline]
    fn operand(&self, v: Value) -> Value {
        let v = self.find(v);
        if self.told.contains(v.0 as usize) {
            if let Some(&(k, b)) = self.equals.get(&v) {
                if self.cfg.dominates(b, self.cur) {
                    return k;
                }
            }
        }
        v
    }
    fn replace(&mut self, v: Value, with: Value) {
        if v != with {
            self.repl[v.0 as usize] = with;
            self.uses[with.0 as usize] += self.uses[v.0 as usize];
            self.changed = true;
        }
    }
    pub fn fact(&self, v: Value) -> Fact {
        self.facts[v.0 as usize]
    }
    fn set_fact(&mut self, v: Value, fact: Fact) {
        let i = v.0 as usize;
        if i >= self.facts.len() {
            self.facts.resize(i + 1, Fact::top(Type::I64));
        }
        self.facts[i] = fact;
    }
    fn know_types_of_skipped_values(&mut self) {
        let unknown = Fact::top(Type::I64);
        for (fact, v) in self.facts.iter_mut().zip(&self.f.values.raw) {
            if *fact == unknown {
                *fact = Fact::top(v.ty);
            }
        }
    }

    pub fn function(&mut self) {
        let cfg = self.cfg.clone();
        let mut live = BitSet::new(self.f.blocks.len());
        self.facts.resize(self.f.values.len(), Fact::top(Type::I64));
        for k in 0..self.f.sig.params.len() {
            let (p, v) = (self.f.sig.params[k], self.f.blocks[Function::ENTRY].params[k]);
            if Fact::tracks(p.ty) {
                let mut fact = Fact::top(p.ty);
                if p.ty.is_ptr() {
                    fact.zeros |= fold::mask(p.pointer_align_log2());
                    fact.umin = (p.has(Param::NONNULL) || p.deref > 0) as u64;
                }
                self.set_fact(v, fact.tighten(p.ty));
            }
        }
        for &b in &cfg.rpo {
            self.cur = b;
            if b != Function::ENTRY && !self.enter(b, &live) {
                self.f.blocks[b].insts.clear();
                self.f.blocks[b].term = Term::Unreachable;
                self.cfg_changed = true;
                continue;
            }
            live.insert(b.0 as usize);
            self.block(b);
        }
        let old = std::mem::take(&mut self.f.blocks[Function::ENTRY].insts);
        let mut entry = std::mem::take(&mut self.leaves);
        entry.extend_from_slice(&old);
        self.f.blocks[Function::ENTRY].insts = entry;
        for &b in &cfg.rpo {
            let repl = &self.repl;
            self.f.map_term_operands(b, |mut v| {
                while let Some(r) = repl.get(v.0 as usize).copied().and_then(Value::some) {
                    v = r;
                }
                v
            });
        }
    }

    fn enter(&mut self, b: Block, live: &BitSet) -> bool {
        let (mut incoming, mut pending) = (std::mem::take(&mut self.incoming), std::mem::take(&mut self.pending));
        incoming.clear();
        pending.clear();
        let entered = self.join(b, live, &mut incoming, &mut pending);
        (self.incoming, self.pending) = (incoming, pending);
        if entered {
            self.know_the_way(b);
        }
        entered
    }

    fn join(&mut self, b: Block, live: &BitSet, incoming: &mut Vec<List<Value>>, pending: &mut Vec<List<Value>>) -> bool {
        let cfg = self.cfg.clone();
        let mut open = false;
        let mut last = Block::NONE;
        for &p in &cfg.preds[b] {
            if p == last {
                continue;
            }
            last = p;
            let visited = cfg.order[p] < cfg.order[b];
            if visited && !live.contains(p.0 as usize) {
                continue;
            }
            if !visited {
                open |= !cfg.dominates(b, p);
            }
            let into = if visited { &mut *incoming } else { &mut *pending };
            self.fans.edges(self.f, p, b, |e| into.push(e.target.args));
        }
        if incoming.is_empty() {
            if !open {
                return false;
            }
            self.know_types_of_skipped_values();
        }
        let n = self.f.blocks[b].params.len();
        for k in 0..n {
            let p = self.f.blocks[b].params[k];
            let ty = self.f.ty(p);
            let arg = |s: &Self, l: List<Value>| (k + l.len()).checked_sub(n).map(|j| s.f.vals[l][j]);
            let mut same = Value::NONE;
            let mut agree = true;
            let mut fact = Fact::EMPTY;
            for &l in &*incoming {
                let Some(a) = arg(self, l) else {
                    agree = false;
                    fact = Fact::top(ty);
                    break;
                };
                let a = self.find(a);
                agree &= same.is_none() || same == a;
                same = a;
                if Fact::tracks(ty) {
                    fact = fact.join(&self.fact(a));
                }
            }
            for &l in &*pending {
                let a = arg(self, l);
                agree &= a.is_some_and(|a| a == p || self.find(a) == same);
                fact = Fact::top(ty);
            }
            if agree && !open && same.is_some() && same != p {
                self.replace(p, same);
                continue;
            }
            if Fact::tracks(ty) {
                self.set_fact(p, if open || fact.is_empty() { Fact::top(ty) } else { fact.tighten(ty) });
            }
            if pending.is_empty() && !open {
                for j in 0..k.min(16) {
                    let q = self.f.blocks[b].params[j];
                    let equal = |l: &List<Value>| (j + l.len()).checked_sub(n).is_some_and(|x| self.find(self.f.vals[*l][x]) == self.find(self.f.vals[*l][k + l.len() - n]));
                    if self.repl[q.0 as usize].is_none() && self.f.ty(q) == ty && incoming.iter().all(equal) {
                        self.replace(p, q);
                        break;
                    }
                }
            }
        }
        true
    }

    fn know_the_way(&mut self, b: Block) {
        if let [p] = self.cfg.preds[b] {
            match self.f.blocks[p].term {
                Term::Br { cond, then, els, .. } if then.block != els.block => self.learn(cond, then.block == b),
                Term::Switch { val, .. } => {
                    if let Some(k) = self.fans.only_case(self.f, p, b) {
                        let ty = self.f.ty(val);
                        let c = self.konst(ty, k as u64);
                        self.assume_equal(val, c);
                    }
                }
                _ => {}
            }
        }
    }

    fn assume_equal(&mut self, v: Value, k: Value) {
        self.told.insert(v.0 as usize);
        self.equals.insert(v, (k, self.cur));
    }

    fn learn(&mut self, c: Value, truth: bool) {
        let mut work = std::mem::take(&mut self.asked);
        let mut next = Some((c, truth));
        while let Some((c, truth)) = next.take().or_else(|| work.pop()) {
            if self.truth(c).is_some() {
                continue;
            }
            self.told.insert(c.0 as usize);
            if self.truths.len() <= c.0 as usize {
                self.truths.resize(self.f.values.len(), (Block::NONE, false));
            }
            self.truths[c.0 as usize] = (self.cur, truth);
            match self.def(c) {
                Inst::Un(UnOp::Not, x) => work.push((x, !truth)),
                Inst::Bin(BinOp::And, a, b) if truth => work.extend([(a, true), (b, true)]),
                Inst::Bin(BinOp::Or, a, b) if !truth => work.extend([(a, false), (b, false)]),
                Inst::Cmp(cc, a, b) => {
                    let (pair, kind, polarity) = relation(cc, a, b);
                    let (holds, here) = (polarity == truth, self.cur);
                    let known = self.relations.entry(pair).or_insert([(false, Block::NONE); 5]);
                    known[kind] = (holds, here);
                    if holds && kind == EQUAL {
                        known[SIGNED..].fill((false, here));
                        if self.k(b).is_some() {
                            self.assume_equal(a, b);
                        }
                    } else if holds {
                        known[EQUAL] = (false, here);
                        let first = if kind < UNSIGNED { SIGNED } else { UNSIGNED };
                        known[2 * first + 1 - kind] = (false, here);
                    }
                }
                _ => {}
            }
        }
        self.asked = work;
    }
    fn truth(&self, c: Value) -> Option<bool> {
        if let Some(k) = self.k(c) {
            return Some(k & 1 != 0);
        }
        if !self.told.contains(c.0 as usize) {
            return None;
        }
        self.truths.get(c.0 as usize).filter(|t| t.0.is_some() && self.cfg.dominates(t.0, self.cur)).map(|t| t.1)
    }
    fn known_relation(&self, cc: Cc, a: Value, b: Value) -> Option<bool> {
        if self.relations.is_empty() {
            return None;
        }
        let (pair, kind, polarity) = relation(cc, a, b);
        let (holds, at) = self.relations.get(&pair)?[kind];
        (at.is_some() && self.cfg.dominates(at, self.cur)).then_some(holds == polarity)
    }

    fn block(&mut self, b: Block) {
        let insts = std::mem::take(&mut self.f.blocks[b].insts);
        self.out.reserve(insts.len());
        let mut stopped = false;
        for (pos, &i) in insts.iter().enumerate() {
            if self.f.insts[i].op == Inst::Nop {
                continue;
            }
            self.copies_what_others_change = crate::held::copies_what_others_change(self.f, insts.get(pos + 1));
            self.span = self.f.spans[i];
            if let Flow::Stop = self.visit(i) {
                stopped = true;
                break;
            }
        }
        if stopped {
            self.cfg_changed = true;
        } else {
            self.terminator(b);
            self.fans.note(self.f, b);
        }
        self.changed |= self.out.len() != insts.len() && b != Function::ENTRY;
        let mut insts = insts;
        insts.clear();
        insts.extend_from_slice(&self.out);
        self.f.blocks[b].insts = insts;
        self.out.clear();
    }

    fn loaded_as(&mut self, a: Value, to: Type) -> bool {
        let Def::Inst(i, _) = self.f.values[a].def else { return false };
        if let Inst::AtomicLoad(from, p, order) = self.f.insts[i].op {
            let same = self.uses[a.0 as usize] == 1 && matches!((from, to), (Type::I32, Type::F32) | (Type::I64, Type::F64));
            if same {
                self.f.insts[i].op = Inst::AtomicLoad(to, p, order);
                self.f.values[a].ty = to;
                self.changed = true;
            }
            return same;
        }
        let Inst::Load(from, p, off, mem) = self.f.insts[i].op else { return false };
        if self.uses[a.0 as usize] != 1 || mem.has(Mem::VOLATILE) || !(to.is_float() && numbers(from, to) || from.is_vector() && to.is_int()) {
            return false;
        }
        self.f.insts[i].op = Inst::Load(to, p, off, mem);
        self.f.values[a].ty = to;
        if Fact::tracks(to) {
            self.set_fact(a, Fact::top(to));
        }
        self.changed = true;
        true
    }

    fn keep(&mut self, i: InstId) -> Flow {
        self.out.push(i);
        for r in self.f.insts[i].results() {
            let ty = self.f.ty(r);
            if Fact::tracks(ty) {
                self.set_fact(r, Fact::top(ty));
            }
        }
        Flow::Next
    }
    fn stop(&mut self, t: Term) -> Flow {
        self.f.blocks[self.cur].term = t;
        self.f.blocks[self.cur].term_span = self.span;
        Flow::Stop
    }

    fn visit(&mut self, i: InstId) -> Flow {
        let mut op = self.f.insts[i].op;
        let mut fresh = false;
        let list = visit_direct(&mut op, |v| {
            let new = self.operand(*v);
            fresh |= new != *v;
            *v = new;
        });
        if let Some(l) = list {
            for k in l.range() {
                let (old, new) = (self.f.vals.raw[k], self.operand(self.f.vals.raw[k]));
                self.changed |= old != new;
                self.f.vals.raw[k] = new;
            }
        }
        if fresh {
            self.changed = true;
            self.f.insts[i].op = op;
        }
        let first = self.f.insts[i].first;
        match op {
            Inst::Check(c, code) => match self.truth(c) {
                Some(true) => {
                    self.changed = true;
                    Flow::Next
                }
                Some(false) => self.stop(Term::Trap(code)),
                None => {
                    self.keep(i);
                    self.learn(c, true);
                    Flow::Next
                }
            },
            Inst::Assume(c) => match self.truth(c) {
                Some(true) => {
                    self.changed = true;
                    Flow::Next
                }
                Some(false) => self.stop(Term::Unreachable),
                None => {
                    self.keep(i);
                    self.learn(c, true);
                    Flow::Next
                }
            },
            Inst::Ck(o, a, b) => {
                let (a, b) = if o.wrapping().commutative() { self.ordered(a, b) } else { (a, b) };
                let ty = self.f.ty(a);
                match Fact::overflows(o, ty, &self.fact(a), &self.fact(b)) {
                    Some(false) => {
                        let v = self.bin(o.wrapping(), a, b);
                        self.replace(first, v);
                        Flow::Next
                    }
                    Some(true) => self.stop(Term::Trap(TrapCode::Overflow)),
                    None => {
                        let op = Inst::Ck(o, a, b);
                        if let Some(v) = self.lookup(&op) {
                            self.replace(first, v);
                            return Flow::Next;
                        }
                        self.f.insts[i].op = op;
                        self.place(i, op);
                        Flow::Next
                    }
                }
            }
            Inst::Ovf(o, a, b) => {
                let (a, b) = if o.wrapping().commutative() { self.ordered(a, b) } else { (a, b) };
                let ty = self.f.ty(a);
                if let Some(over) = Fact::overflows(o, ty, &self.fact(a), &self.fact(b)) {
                    let v = self.bin(o.wrapping(), a, b);
                    let flag = self.konst(Type::B1, over as u64);
                    self.replace(first, v);
                    self.replace(Value(first.0 + 1), flag);
                    return Flow::Next;
                }
                self.multi(i, Inst::Ovf(o, a, b))
            }
            Inst::MulWide(signed, a, b) => {
                let (a, b) = self.ordered(a, b);
                let hi = if signed { BinOp::SMulHi } else { BinOp::UMulHi };
                let (fa, fb) = (self.fact(a), self.fact(b));
                let high = Fact::bin(hi, Type::I64, &fa, &fb);
                if high.as_const().is_some() || self.uses[first.0 as usize] == 0 || self.uses[first.0 as usize + 1] == 0 {
                    let (l, h) = (self.bin(BinOp::Mul, a, b), self.bin(hi, a, b));
                    self.replace(first, l);
                    self.replace(Value(first.0 + 1), h);
                    return Flow::Next;
                }
                self.multi(i, Inst::MulWide(signed, a, b))
            }
            Inst::Carry(subtracts, a, b, c) => {
                let (a, b) = if subtracts { (a, b) } else { self.ordered(a, b) };
                let zero = |s: &Self, v: Value| s.fact(v).as_const() == Some(0);
                if zero(self, c) {
                    return self.multi(i, Inst::Ovf(if subtracts { CkOp::USub } else { CkOp::UAdd }, a, b));
                }
                if !subtracts && zero(self, a) && zero(self, b) {
                    let v = self.cast(CastOp::Zext, Type::I64, c);
                    let none = self.konst(Type::B1, 0);
                    self.replace(first, v);
                    self.replace(Value(first.0 + 1), none);
                    return Flow::Next;
                }
                self.multi(i, Inst::Carry(subtracts, a, b, c))
            }
            Inst::Cast(CastOp::Bitcast, to, a) if self.loaded_as(a, to) => {
                self.replace(first, a);
                Flow::Next
            }
            Inst::Load(ty, p, off, mem) if !mem.has(Mem::VOLATILE) => {
                if let Some(v) = self.constant_load(ty, p, off) {
                    self.replace(first, v);
                    return Flow::Next;
                }
                let (p, off) = self.address(p, off);
                self.update(i, Inst::Load(ty, p, off, mem))
            }
            Inst::Load(ty, p, off, mem) => {
                let (p, off) = self.address(p, off);
                self.update(i, Inst::Load(ty, p, off, mem))
            }
            Inst::Store(v, p, off, mem) => {
                let v = match self.def(v) {
                    Inst::Cast(CastOp::Bitcast, to, x) if numbers(self.f.ty(x), to) && !mem.has(Mem::VOLATILE) => x,
                    _ => v,
                };
                let (p, off) = self.address(p, off);
                self.update(i, Inst::Store(v, p, off, mem))
            }
            Inst::MaskLoad(ty, mask, p, off, mem) => {
                let (p, off) = self.address(p, off);
                match self.whole_mask(mask) {
                    Some(true) => self.update(i, Inst::Load(ty, p, off, mem)),
                    Some(false) => {
                        let v = self.konst_bytes(ty, &vec![0; ty.bytes() as usize]);
                        self.replace(first, v);
                        Flow::Next
                    }
                    None => self.update(i, Inst::MaskLoad(ty, mask, p, off, mem)),
                }
            }
            Inst::MaskStore(v, mask, p, off, mem) => {
                let (p, off) = self.address(p, off);
                match self.whole_mask(mask) {
                    Some(true) => self.update(i, Inst::Store(v, p, off, mem)),
                    Some(false) => {
                        self.changed = true;
                        Flow::Next
                    }
                    None => self.update(i, Inst::MaskStore(v, mask, p, off, mem)),
                }
            }
            Inst::MemCopy(d, s, n, _) | Inst::MemMove(d, s, n, _) if d == s || self.k(n) == Some(0) => {
                self.changed = true;
                Flow::Next
            }
            Inst::MemCopy(d, s, n, _) | Inst::MemMove(d, s, n, _) if self.k(n) == Some(1) => {
                let v = self.load(Type::I8, s);
                if self.copies_what_others_change
                    && let Some(Inst::Load(.., m)) = self.out.last().map(|i| &mut self.f.insts[*i].op)
                {
                    m.flags |= Mem::ONCE;
                }
                let (p, off) = self.address(d, 0);
                self.changed = true;
                self.update(i, Inst::Store(v, p, off, Mem::align(1)))
            }
            Inst::MemCopy(d, s, n, _) | Inst::MemMove(d, s, n, _) if self.k(n).is_some_and(|n| n <= LONGEST_OF_NUMBERS) => {
                let Some(parts) = self.known_parts(s, self.k(n).unwrap() as u32) else { return self.keep(i) };
                self.changed = true;
                let [first @ .., (last, end)] = &parts[..] else { unreachable!() };
                for &(v, at) in first {
                    let (p, off) = self.address_beyond(d, at);
                    let store = self.f.make_inst(Inst::Store(v, p, off, Mem::align(1)), &[], self.span);
                    self.keep(store);
                }
                let (p, off) = self.address_beyond(d, *end);
                self.update(i, Inst::Store(*last, p, off, Mem::align(1)))
            }
            Inst::MemSet(_, _, n, _) if self.k(n) == Some(0) => {
                self.changed = true;
                Flow::Next
            }
            Inst::MemEq(a, b, n) => {
                let v = match self.k(n) {
                    _ if a == b => self.konst(Type::B1, 1),
                    Some(0) => self.konst(Type::B1, 1),
                    Some(w @ (1 | 2 | 4 | 8)) => {
                        let ty = Type::int_of_bytes(w as u32);
                        let (x, y) = (self.load(ty, a), self.load(ty, b));
                        self.cmp(Cc::Eq, x, y)
                    }
                    _ => return self.keep(i),
                };
                self.replace(first, v);
                Flow::Next
            }
            Inst::MemCmp(a, b, n) if a == b || self.k(n) == Some(0) => {
                let v = self.konst(Type::I32, 0);
                self.replace(first, v);
                Flow::Next
            }
            Inst::Call(c, l) => {
                let c = self.callee(c);
                self.update(i, Inst::Call(c, l))
            }
            _ if op.is_pure() => {
                let ty = self.f.ty(first);
                let v = self.build(op, ty, Some(i));
                self.replace(first, v);
                Flow::Next
            }
            _ => self.keep(i),
        }
    }

    fn update(&mut self, i: InstId, op: Inst) -> Flow {
        self.changed |= op != self.f.insts[i].op;
        self.f.insts[i].op = op;
        self.keep(i)
    }
    fn multi(&mut self, i: InstId, op: Inst) -> Flow {
        let first = self.f.insts[i].first;
        if let Some(v) = self.lookup(&op) {
            self.replace(first, v);
            self.replace(Value(first.0 + 1), Value(v.0 + 1));
            return Flow::Next;
        }
        self.f.insts[i].op = op;
        self.place(i, op);
        Flow::Next
    }
    fn load(&mut self, ty: Type, p: Value) -> Value {
        let (p, off) = self.address(p, 0);
        let i = self.f.make_inst(Inst::Load(ty, p, off, Mem::align(1)), &[ty], self.span);
        self.track_new(i);
        self.keep(i);
        self.f.insts[i].first
    }

    pub fn callee(&self, c: Callee) -> Callee {
        if let Callee::Indirect(v, s) = c {
            if let Inst::FuncAddr(g) = self.def(v) {
                let (have, want) = (&self.m.decls[g].sig, &self.m.sigs[s]);
                let params = have.params.iter().map(|p| p.ty).eq(want.params.iter().map(|p| p.ty));
                if params && have.rets == want.rets && have.errs == want.errs {
                    return Callee::Func(g);
                }
            }
        }
        c
    }

    fn whole_mask(&self, mask: Value) -> Option<bool> {
        let bytes = match self.def(mask) {
            Inst::Vconst(_, c) => &self.f.consts[c],
            Inst::Splat(_, x) => {
                let n = self.f.ty(mask).scalar_bits();
                return self.k(x).and_then(|k| if k == 0 { Some(false) } else { (k == fold::mask(n)).then_some(true) });
            }
            _ => return None,
        };
        let first = bytes[0];
        (matches!(first, 0 | 0xff) && bytes.iter().all(|b| *b == first)).then_some(first != 0)
    }

    fn address_beyond(&mut self, p: Value, at: u32) -> (Value, i32) {
        let (q, off) = self.address(p, 0);
        off.checked_add(at as i32).map_or((p, at as i32), |off| (q, off))
    }
    fn known_parts(&mut self, p: Value, size: u32) -> Option<Vec<(Value, u32)>> {
        let mut parts = vec![];
        let mut at = 0;
        while at < size {
            let left = size - at;
            let wide = if left.is_power_of_two() { left } else { left.next_power_of_two() / 2 };
            let (from, bytes) = if left == 3 && at > 0 { (at - 1, 4) } else { (at, wide) };
            let (q, off) = self.address_beyond(p, from);
            parts.push((self.constant_load(Type::int_of_bytes(bytes), q, off)?, from));
            at = from + bytes;
        }
        Some(parts)
    }

    fn constant_load(&mut self, ty: Type, p: Value, off: i32) -> Option<Value> {
        let (Inst::GlobalAddr(g, base), n) = (self.def(p), ty.bytes() as u64) else { return None };
        let at = base as i64 + off as i64;
        let global = self.cx.global(g);
        if global.writable || at < 0 || at as u64 + n > global.data.len() as u64 + global.zeroed {
            return None;
        }
        let (at, word) = (at as u64, self.f.pointer().bytes() as u64);
        for &(r, sym, add) in &global.relocs {
            let r = r as u64;
            if r < at + n && at < r + word {
                if r != at || n != word || ty.is_vector() || ty.is_float() {
                    return None;
                }
                let v = match sym {
                    Sym::Func(f) if add == 0 => self.build(Inst::FuncAddr(f), self.f.pointer(), None),
                    Sym::Global(g) if i32::try_from(add).is_ok() => self.build(Inst::GlobalAddr(g, add as i32), self.f.pointer(), None),
                    _ => return None,
                };
                if ty.is_ptr() {
                    return Some(v);
                }
                let v = self.cast(CastOp::PtrToInt, Type::I64, v);
                return Some(if ty == Type::I64 { v } else { self.cast(CastOp::Trunc, ty, v) });
            }
        }
        let bytes: Vec<u8> = (at..at + n).map(|i| global.data.get(i as usize).copied().unwrap_or(0)).collect();
        if ty.is_ptr() && bytes.iter().any(|b| *b != 0) {
            return None;
        }
        Some(self.konst_bytes(ty, &bytes))
    }

    fn terminator(&mut self, b: Block) {
        let list = self.f.blocks[b].term;
        if !self.equals.is_empty() {
            let mut t = std::mem::replace(&mut self.f.blocks[b].term, Term::None);
            let mut vals = std::mem::take(&mut self.f.vals);
            let mut targets = std::mem::take(&mut self.incoming);
            targets.clear();
            match &mut t {
                Term::Jump(t) => targets.push(t.args),
                Term::Br { then, els, .. } => targets.extend([then.args, els.args]),
                Term::Ret(l) | Term::Fail(l) | Term::TailCall(_, l) => targets.push(*l),
                Term::Invoke { args, ok, err, .. } => targets.extend([*args, ok.args, err.args]),
                Term::Switch { cases, default, .. } => {
                    targets.extend(self.f.cases[*cases].iter().map(|c| c.1.args));
                    targets.push(default.args);
                }
                _ => {}
            }
            let mut changed = false;
            for &l in &targets {
                for v in &mut vals[l] {
                    let new = self.operand(*v);
                    changed |= new != *v;
                    *v = new;
                }
            }
            self.incoming = targets;
            self.changed |= changed;
            self.f.vals = vals;
            self.f.blocks[b].term = t;
        }
        match list {
            Term::Jump(t) => {
                for k in 0..t.args.len() {
                    if let Inst::Select(c, x, y) = self.def(self.f.vals[t.args][k])
                        && let Some(way) = self.truth(c)
                    {
                        self.f.vals[t.args][k] = if way { x } else { y };
                        self.changed = true;
                    }
                }
            }
            Term::Br { cond, then, els, hint } => {
                let mut c = self.find(cond);
                let (mut then, mut els, mut hint) = (then, els, hint);
                while let Inst::Un(UnOp::Not, x) = self.def(c) {
                    c = x;
                    std::mem::swap(&mut then, &mut els);
                    hint = match hint {
                        Hint::Likely => Hint::Unlikely,
                        Hint::Unlikely => Hint::Likely,
                        Hint::None => Hint::None,
                    };
                }
                for (way, t) in [(true, then), (false, els)] {
                    for k in 0..t.args.len() {
                        if let Inst::Select(d, x, y) = self.def(self.f.vals[t.args][k])
                            && d == c
                        {
                            self.f.vals[t.args][k] = if way { x } else { y };
                            self.changed = true;
                        }
                    }
                }
                let same = then.block == els.block && {
                    let (x, y) = (&self.f.vals[then.args], &self.f.vals[els.args]);
                    x.iter().zip(y).all(|(x, y)| self.find(*x) == self.find(*y))
                };
                let taken = if same { Some(true) } else { self.truth(c) };
                let new = match taken {
                    Some(t) => Term::Jump(if t { then } else { els }),
                    None => Term::Br { cond: c, then, els, hint },
                };
                if new != list {
                    self.changed = true;
                    self.cfg_changed |= taken.is_some() || then.block != els.block;
                    self.f.blocks[b].term = new;
                }
            }
            Term::Switch { val, cases, default } => {
                let v = self.operand(val);
                let ty = self.f.ty(v);
                let fact = self.fact(v);
                let w = ty.scalar_bits();
                if let Some(k) = self.k(v) {
                    let hit = self.f.cases[cases].iter().find(|c| c.0 as u64 & fold::mask(w) == k).map_or(default, |c| c.1);
                    self.f.blocks[b].term = Term::Jump(hit);
                    self.cfg_changed = true;
                    return;
                }
                let possible = |k: i64| Fact::compare(Cc::Eq, &fact, &Fact::constant(ty, k as u64)) != Some(false);
                let kept: Vec<_> = self.f.cases[cases].iter().copied().filter(|c| possible(c.0) && c.1 != default).collect();
                if kept.is_empty() {
                    self.f.blocks[b].term = Term::Jump(default);
                    self.cfg_changed = true;
                } else if let [(k, t)] = kept[..] {
                    let k = self.konst(ty, k as u64);
                    let cond = self.cmp(Cc::Eq, v, k);
                    self.f.blocks[b].term = Term::Br { cond, then: t, els: default, hint: Hint::None };
                    self.cfg_changed = true;
                } else {
                    let mut cases = cases;
                    if kept.len() != cases.len() {
                        cases = self.f.cases.extend(kept);
                        self.cfg_changed = true;
                    }
                    self.f.blocks[b].term = Term::Switch { val: v, cases, default };
                }
            }
            Term::Invoke { callee, args, ok, err } => {
                let callee = self.resolve_callee(callee);
                self.f.blocks[b].term = Term::Invoke { callee, args, ok, err };
            }
            Term::TailCall(callee, args) => {
                let callee = self.resolve_callee(callee);
                self.f.blocks[b].term = Term::TailCall(callee, args);
            }
            _ => {}
        }
    }
    fn resolve_callee(&mut self, c: Callee) -> Callee {
        let Callee::Indirect(v, s) = c else { return c };
        let c = self.callee(Callee::Indirect(self.find(v), s));
        self.changed |= matches!(c, Callee::Func(_));
        c
    }

    pub fn def(&self, v: Value) -> Inst {
        match self.f.values[v].def {
            Def::Inst(i, _) => self.f.insts[i].op,
            Def::Param(..) => Inst::Nop,
        }
    }
    pub fn points_inside(&self, p: Value, k: i64) -> bool {
        let (mut p, mut k) = (p, k);
        let size = loop {
            match self.def(p) {
                Inst::Addr { base, index: Value::NONE, disp, .. } => (p, k) = (base, k.wrapping_add(disp as i64)),
                Inst::SlotAddr(s, d) => {
                    k = k.wrapping_add(d as i64);
                    break self.f.slots[s].size as u64;
                }
                Inst::GlobalAddr(g, d) => {
                    k = k.wrapping_add(d as i64);
                    break self.m.globals[g].data.len() as u64 + self.m.globals[g].zeroed;
                }
                _ => match self.f.values[p].def {
                    Def::Param(Function::ENTRY, n) => break self.f.sig.params[n as usize].deref as u64,
                    _ => return false,
                },
            }
        };
        k >= 0 && (k as u64) < size
    }
    pub fn single(&self, v: Value) -> bool {
        self.uses[v.0 as usize] <= 1
    }

    fn divided_once(&mut self, x: Value, d: u64) -> bool {
        let mut counts = self.divided.take().unwrap_or_else(|| {
            let mut counts = FxHashMap::default();
            for i in &self.f.insts.raw {
                if let Inst::Bin(BinOp::UDiv | BinOp::URem, x, d) = i.op
                    && self.uses.get(i.first.0 as usize).is_some_and(|n| *n > 0)
                    && let Some(d) = self.k(d)
                {
                    *counts.entry((self.find(x), d)).or_insert(0) += 1;
                }
            }
            counts
        });
        let once = *counts.entry((x, d)).or_insert(1) <= 1;
        self.divided = Some(counts);
        once
    }
    fn lookup(&mut self, op: &Inst) -> Option<Value> {
        self.available(table::hash(op), op)
    }
    fn available(&self, hash: u32, op: &Inst) -> Option<Value> {
        let (i, b) = self.table.get(hash, op, &self.f.insts)?;
        self.cfg.dominates(b, self.cur).then(|| self.f.insts[i].first)
    }
    fn track_new(&mut self, i: InstId) {
        let n = self.f.values.len();
        self.repl.resize(n, Value::NONE);
        self.uses.resize(n, 0);
        self.facts.resize(n, Fact::top(Type::I64));
        let Simplifier { f, uses, .. } = self;
        f.operands(&f.insts[i].op, |v| uses[v.0 as usize] += 1);
        self.changed |= !is_leaf(&self.f.insts[i].op);
    }
    fn enter_table(&mut self, hash: u32, i: InstId, op: Inst) {
        let leaf = is_leaf(&op);
        if leaf {
            self.leaves.push(i);
        } else {
            self.out.push(i);
        }
        self.table.insert(hash, &op, i, if leaf { Function::ENTRY } else { self.cur }, &self.f.insts);
    }
    fn place(&mut self, i: InstId, op: Inst) {
        self.enter_table(table::hash(&op), i, op);
        for r in self.f.insts[i].results() {
            let ty = self.f.ty(r);
            if Fact::tracks(ty) {
                let held = tables::held(self.cx, self.f, &op, &mut self.tables, |v| self.facts[v.0 as usize]);
                let fact = held.unwrap_or_else(|| transfer(self.f, &op, ty, |v| self.facts[v.0 as usize]));
                self.facts[r.0 as usize] = if fact.is_empty() { Fact::top(ty) } else { fact };
            }
        }
    }

    fn build(&mut self, op: Inst, ty: Type, reuse: Option<InstId>) -> Value {
        let op = self.canonical(op);
        self.depth += 1;
        if self.depth < 24 {
            if let Some(v) = self.rules(op, ty) {
                self.depth -= 1;
                return v;
            }
        }
        self.depth -= 1;
        let hash = table::hash(&op);
        if let Some(v) = self.available(hash, &op) {
            return v;
        }
        let mut fact = Fact::top(ty);
        if Fact::tracks(ty) {
            fact = transfer(self.f, &op, ty, |v| self.facts[v.0 as usize]);
            if let (Some(k), false) = (fact.as_const(), ty.is_ptr() || op.is_const()) {
                return self.konst(ty, k);
            }
        }
        let i = match reuse {
            Some(i) => {
                self.changed |= self.f.insts[i].op != op;
                self.f.insts[i].op = op;
                i
            }
            None => {
                let i = self.f.make_inst(op, &[ty], self.span);
                self.track_new(i);
                i
            }
        };
        self.enter_table(hash, i, op);
        let first = self.f.insts[i].first;
        self.facts[first.0 as usize] = if fact.is_empty() { Fact::top(ty) } else { fact };
        first
    }

    fn ordered(&self, a: Value, b: Value) -> (Value, Value) {
        let (ka, kb) = (self.is_constant(a), self.is_constant(b));
        if ka && !kb || ka == kb && b.0 < a.0 { (b, a) } else { (a, b) }
    }
    fn is_constant(&self, v: Value) -> bool {
        self.def(v).is_const()
    }
    fn canonical(&mut self, op: Inst) -> Inst {
        match op {
            Inst::Bin(o, a, b) if o.commutative() => {
                let (a, b) = self.ordered(a, b);
                Inst::Bin(o, a, b)
            }
            Inst::Cmp(cc, a, b) => {
                let swap = match (self.is_constant(a), self.is_constant(b)) {
                    (true, false) => true,
                    (false, true) => false,
                    _ if matches!(cc, Cc::Eq | Cc::Ne) => b.0 < a.0,
                    _ => matches!(cc, Cc::Sgt | Cc::Sge | Cc::Ugt | Cc::Uge),
                };
                if swap { Inst::Cmp(cc.swap(), b, a) } else { op }
            }
            Inst::Vconst(ty, c) => Inst::Vconst(ty, self.intern_bytes(c)),
            Inst::Shuffle(a, b, c) => Inst::Shuffle(a, b, self.intern_bytes(c)),
            _ => op,
        }
    }
    fn intern_bytes(&mut self, c: ConstId) -> ConstId {
        if let Some(&id) = self.const_ids.get(&self.f.consts[c]) {
            return id;
        }
        self.const_ids.insert(self.f.consts[c].clone(), c);
        c
    }

    pub fn k(&self, v: Value) -> Option<u64> {
        match self.def(v) {
            Inst::Iconst(ty, c) => Some(c as u64 & fold::mask(ty.scalar_bits())),
            Inst::Vconst(ty, c) if ty.is_int() => self.splat_bits(ty, c),
            _ => None,
        }
    }
    pub fn kf(&self, v: Value) -> Option<u64> {
        match self.def(v) {
            Inst::Fconst(_, b) => Some(b),
            Inst::Vconst(ty, c) if ty.is_float() => self.splat_bits(ty, c),
            _ => None,
        }
    }
    fn splat_bits(&self, ty: Type, c: ConstId) -> Option<u64> {
        let l = fold::lanes(ty, &self.f.consts[c]);
        l.iter().all(|x| *x == l[0]).then(|| l[0])
    }
    pub fn konst(&mut self, ty: Type, bits: u64) -> Value {
        if ty.is_vector() {
            let bits = bits & fold::mask(ty.scalar_bits());
            let bytes = fold::pack(ty, &vec![bits; ty.lanes() as usize]);
            return self.vconst(ty, bytes);
        }
        let op = fold::number(ty, bits);
        self.build(op, ty, None)
    }
    pub fn vconst(&mut self, ty: Type, bytes: Box<[u8]>) -> Value {
        let c = match self.const_ids.get(&bytes) {
            Some(&c) => c,
            None => self.f.consts.push(bytes),
        };
        self.build(Inst::Vconst(ty, c), ty, None)
    }
    fn konst_bytes(&mut self, ty: Type, bytes: &[u8]) -> Value {
        if ty.is_vector() { self.vconst(ty, bytes.into()) } else { self.konst(ty, fold::lane(ty, bytes, 0)) }
    }
    pub fn bin(&mut self, op: BinOp, a: Value, b: Value) -> Value {
        let ty = self.f.ty(a);
        self.build(Inst::Bin(op, a, b), ty, None)
    }
    pub fn bin_k(&mut self, op: BinOp, a: Value, k: u64) -> Value {
        let k = self.konst(self.f.ty(a), k);
        self.bin(op, a, k)
    }
    pub fn un(&mut self, op: UnOp, a: Value) -> Value {
        let ty = self.f.ty(a);
        self.build(Inst::Un(op, a), ty, None)
    }
    pub fn cast(&mut self, op: CastOp, ty: Type, a: Value) -> Value {
        self.build(Inst::Cast(op, ty, a), ty, None)
    }
    pub fn cmp(&mut self, cc: Cc, a: Value, b: Value) -> Value {
        let op = Inst::Cmp(cc, a, b);
        let ty = self.f.result_types(&op).unwrap().as_slice()[0];
        self.build(op, ty, None)
    }
    pub fn select(&mut self, c: Value, a: Value, b: Value) -> Value {
        let ty = self.f.ty(a);
        self.build(Inst::Select(c, a, b), ty, None)
    }
}

pub fn is_leaf(op: &Inst) -> bool {
    matches!(op, Inst::Iconst(..) | Inst::Fconst(..) | Inst::Vconst(..) | Inst::GlobalAddr(..) | Inst::FuncAddr(_) | Inst::SlotAddr(..) | Inst::ThreadPtr)
}
