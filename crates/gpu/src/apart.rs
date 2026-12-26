use crate::legal::Refusal;
use crate::meet::{ROOM, SKIPS};
use crate::shader::Input;
use crate::walk;
use dream_base::{FxHashMap, FxHashSet, Span};
use dream_ir::{BinOp, Block, Builder, Callee, CastOp, Cc, CkOp, Def, Function, Inst, InstId, Module, RmwOp, Target, Term, TrapCode, Type, Value, visit_direct};
use dream_opt::loops::scev::{Fact, Nest, Scev};

const APART: &str = "gpu.apart";
const PLACE: &str = "gpu.place";
const CLAIM: &str = "gpu.claim";
const EXACT: &str = "gpu.is_exact";
const FILLED: &str = "gpu.is_filled";
const SAME: &str = "gpu.same_for_all";
const THIS_RUN: &str = "gpu.this_run";
const COUNTS_DOWN: &str = "gpu.counts_down";
const BEYOND: &str = "gpu.beyond";
const ALL_WORDS: i128 = 1 << 32;
const MOST_TERMS: usize = 12;
const MOST_DEPTH: u32 = 40;
const MOST_ASKED: usize = 4;
const MOST_CHOICES: usize = 24;
const MOST_PAIRED: usize = 6;
const MOST_BEFORE: usize = 6;
const LARGEST_FACTOR: i128 = 1 << 28;

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
enum By {
    Known(u32),
    Same(Value),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
enum Atom {
    Val(Value),
    Quotient(Value, By),
    Rest(Value, By),
}

#[derive(Clone, PartialEq, Eq, Debug)]
struct Part {
    k: i128,
    same: Vec<Value>,
    atom: Option<Atom>,
}

#[derive(Clone, PartialEq, Eq, Debug, Default)]
struct Form {
    c: i128,
    parts: Vec<Part>,
}

fn small(k: i128) -> i128 {
    k as u32 as i32 as i128
}

impl Form {
    fn known(c: i128) -> Form {
        Form { c, parts: vec![] }
    }
    fn of(atom: Atom) -> Form {
        Form { c: 0, parts: vec![Part { k: 1, same: vec![], atom: Some(atom) }] }
    }
    fn same(v: Value) -> Form {
        Form { c: 0, parts: vec![Part { k: 1, same: vec![v], atom: None }] }
    }
    fn put(&mut self, p: Part) {
        if let Some(x) = self.parts.iter_mut().find(|x| x.same == p.same && x.atom == p.atom) {
            x.k += p.k;
        } else {
            self.parts.push(p);
        }
        self.parts.retain(|x| x.k != 0);
    }
    fn plus(&self, o: &Form, by: i128) -> Form {
        let mut all = self.clone();
        all.c += o.c * by;
        o.parts.iter().for_each(|p| all.put(Part { k: p.k * by, ..p.clone() }));
        all
    }
    fn times(&self, o: &Form) -> Option<Form> {
        let mut all = Form::known(self.c * o.c);
        self.parts.iter().filter(|_| o.c != 0).for_each(|p| all.put(Part { k: p.k * o.c, ..p.clone() }));
        o.parts.iter().filter(|_| self.c != 0).for_each(|p| all.put(Part { k: p.k * self.c, ..p.clone() }));
        for a in &self.parts {
            for b in &o.parts {
                if a.atom.is_some() && b.atom.is_some() {
                    return None;
                }
                let mut same = [&a.same[..], &b.same[..]].concat();
                same.sort();
                all.put(Part { k: a.k.checked_mul(b.k)?, same, atom: a.atom.or(b.atom) });
            }
        }
        (all.parts.len() <= MOST_TERMS).then_some(all)
    }
    fn wrapped(mut self) -> Form {
        self.c = small(self.c);
        self.parts.iter_mut().for_each(|p| p.k = small(p.k));
        self.parts.retain(|p| p.k != 0);
        self
    }
    fn is_same(&self) -> bool {
        self.parts.iter().all(|p| p.atom.is_none())
    }
    fn holds(&self) -> bool {
        self.c >= 0 && self.parts.iter().all(|p| p.k >= 0)
    }
    fn can_be_asked(&self) -> bool {
        self.is_same() && self.c.abs() <= ALL_WORDS * 2 && self.parts.iter().all(|p| p.same.len() <= 2 && p.k.abs() <= LARGEST_FACTOR) && self.can_hold()
    }
    fn can_hold(&self) -> bool {
        let most = |p: &Part| match p.same.len() {
            _ if p.k < 0 => 1,
            1 => ALL_WORDS - 1,
            _ => ALL_WORDS,
        };
        self.c + self.parts.iter().map(|p| p.k * most(p)).sum::<i128>() >= 0
    }
}

#[derive(Clone, Default)]
pub(crate) struct Known {
    all: Vec<Fact>,
    within: Vec<(Value, i128, i128)>,
}

type Need = Vec<Form>;

#[derive(PartialEq)]
struct Asked {
    need: Need,
    behind: Vec<Vec<(Cc, Value, Value)>>,
}

struct Site {
    block: Block,
    call: InstId,
    form: Form,
    facts: Known,
    pinned: Vec<(Atom, i128)>,
}

struct Level {
    site: usize,
    terms: Vec<Part>,
    c: i128,
}

impl Level {
    fn split(&self, top: &(i128, Vec<Value>)) -> (i128, i128) {
        if top.1.is_empty() { (self.c.div_euclid(top.0), self.c.rem_euclid(top.0)) } else { (0, self.c) }
    }
}

pub fn say_what_is_exact(m: &Module, f: &mut Function) {
    let all: Vec<InstId> = f.blocks.iter().flat_map(|b| b.insts.iter().copied()).collect();
    if !all.iter().any(|i| name(m, &f.insts[*i].op) == Some(EXACT)) {
        return;
    }
    let is_exact = is_exact(m, f, &all);
    for i in all {
        if name(m, &f.insts[i].op) == Some(EXACT) {
            f.insts[i].op = Inst::Iconst(Type::B1, is_exact as i64);
        }
    }
}

fn is_exact(m: &Module, f: &Function, all: &[InstId]) -> bool {
    let root = |mut p: Value| {
        while let Some(Inst::Addr { base, .. }) = f.def_inst(p) {
            p = base;
        }
        p
    };
    let is_float = |v: Value| f.ty(v).is_float();
    let mut written = vec![];
    let mut read = vec![];
    for i in all {
        match f.insts[*i].op {
            Inst::Store(_, p, ..) | Inst::AtomicStore(_, p, ..) | Inst::MemSet(p, ..) => written.push(root(p)),
            Inst::MemCopy(to, from, ..) | Inst::MemMove(to, from, ..) => {
                written.push(root(to));
                read.push(root(from));
            }
            Inst::Load(_, p, ..) | Inst::AtomicLoad(_, p, ..) => read.push(root(p)),
            Inst::AtomicRmw(_, p, ..) | Inst::CmpXchg(p, ..) => {
                written.push(root(p));
                read.push(root(p));
            }
            Inst::Bin(_, a, _) | Inst::Un(_, a) | Inst::Cmp(_, a, _) if is_float(a) => return false,
            Inst::Fcmp(..) | Inst::Fma(..) | Inst::MaskLoad(..) | Inst::MaskStore(..) | Inst::MemEq(..) | Inst::MemCmp(..) => return false,
            Inst::Cast(_, ty, a) if ty.is_float() != is_float(a) || is_float(a) => return false,
            _ => {}
        }
    }
    let is_room = |v: Value| f.def_inst(v).is_some_and(|op| name(m, &op) == Some(ROOM) || matches!(op, Inst::SlotAddr(..)));
    let is_input = |v: Value| matches!(f.values[v].def, Def::Param(Function::ENTRY, _));
    read.iter().chain(&written).all(|v| is_room(*v) || is_input(*v)) && !read.iter().any(|v| is_input(*v) && written.contains(v))
}

pub(crate) struct Look<'a> {
    m: &'a Module,
    f: &'a Function,
    inputs: &'a [Input],
    nest: &'a Nest,
    scev: &'a Scev<'a>,
    first: FxHashMap<Value, Value>,
    kept: FxHashMap<(Inst, Vec<Value>), Value>,
    fields: FxHashMap<i64, Value>,
    same: FxHashMap<Value, bool>,
    forms: FxHashMap<Value, (u32, Form)>,
    group: Option<Value>,
    lanes: i128,
}

fn name<'a>(m: &'a Module, op: &Inst) -> Option<&'a str> {
    let Inst::Call(Callee::Func(g), _) = op else { return None };
    Some(&m.decls[*g].name)
}

pub fn forget_what_is_beyond(m: &Module, f: &mut Function) {
    let Function { blocks, insts, .. } = f;
    blocks.iter_mut().for_each(|b| b.insts.retain(|i| name(m, &insts[*i].op) != Some(BEYOND)));
}

pub fn asks(m: &Module, f: &Function) -> bool {
    f.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(name(m, &f.insts[*i].op), Some(APART | PLACE | CLAIM | EXACT | FILLED | SAME | THIS_RUN | COUNTS_DOWN)))
}

fn constant(ty: Type, k: i64) -> Option<i128> {
    match ty {
        Type::I32 => Some(k as u32 as i128),
        Type::I64 => u32::try_from(k).ok().map(i128::from),
        _ => None,
    }
}

fn is_plain(f: &Function, op: &Inst) -> bool {
    let is_number = |v: Value| matches!(f.ty(v), Type::I32 | Type::I64 | Type::B1);
    match *op {
        Inst::Iconst(ty, _) => matches!(ty, Type::I32 | Type::I64 | Type::B1),
        Inst::Bin(BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor | BinOp::UMin | BinOp::UMax | BinOp::SMin | BinOp::SMax, a, _) => is_number(a),
        Inst::Bin(BinOp::Shl | BinOp::LShr | BinOp::AShr, a, b) => is_number(a) && f.as_iconst(b).is_some_and(|k| (0..32).contains(&k)),
        Inst::Bin(BinOp::UDiv | BinOp::URem, a, b) => is_number(a) && f.as_iconst(b).is_none_or(|k| k as u32 != 0),
        Inst::Ck(_, a, _) | Inst::Cmp(_, a, _) | Inst::Select(_, a, _) => is_number(a),
        Inst::Cast(CastOp::Zext | CastOp::Sext | CastOp::Trunc, ty, a) => is_number(a) && matches!(ty, Type::I32 | Type::I64),
        _ => false,
    }
}

impl<'a> Look<'a> {
    pub(crate) fn over(m: &'a Module, f: &'a Function, inputs: &'a [Input], nest: &'a Nest, scev: &'a Scev<'a>) -> Look<'a> {
        Look {
            m,
            f,
            inputs,
            nest,
            scev,
            first: FxHashMap::default(),
            kept: FxHashMap::default(),
            fields: FxHashMap::default(),
            same: FxHashMap::default(),
            forms: FxHashMap::default(),
            group: None,
            lanes: 1,
        }
    }
    pub(crate) fn most_in(&mut self, v: Value, known: &Known) -> Option<i64> {
        self.known_below(v, known, 0).filter(|k| *k > 0 && *k <= ALL_WORDS).map(|k| k as i64 - 1)
    }
    fn input(&self, v: Value) -> Option<Input> {
        match self.f.values[v].def {
            Def::Param(Function::ENTRY, k) => self.inputs.get(k as usize).copied(),
            _ => None,
        }
    }
    fn root(&self, mut p: Value) -> (Value, Option<i64>) {
        let mut at = Some(0);
        while let Some(Inst::Addr { base, index, scale, disp }) = self.f.def_inst(p) {
            let index = if index.is_none() { Some(0) } else { self.f.as_iconst(index) };
            at = at.zip(index).map(|(a, i)| a + i * scale as i64 + disp as i64);
            p = base;
        }
        (p, at)
    }
    fn field(&self, op: &Inst) -> Option<i64> {
        let Inst::Load(Type::I32, p, off, _) = *op else { return None };
        let (root, at) = self.root(p);
        (self.input(root) == Some(Input::Given)).then_some(())?;
        at.map(|a| a + off as i64)
    }
    fn first(&mut self, v: Value) -> Value {
        if let Some(x) = self.first.get(&v) {
            return *x;
        }
        self.first.insert(v, v);
        if let Def::Param(b, _) = self.f.values[v].def
            && b != Function::ENTRY
        {
            let twin = self.steps(v).and_then(|own| {
                let before = self.f.blocks[b].params.iter().copied().take_while(|p| *p != v);
                before.filter(|p| self.f.ty(*p) == self.f.ty(v)).find(|p| self.steps(*p).as_ref() == Some(&own))
            });
            let x = twin.unwrap_or(v);
            self.first.insert(v, x);
            return x;
        }
        let Some(op) = self.f.def_inst(v).filter(|_| matches!(self.f.values[v].def, Def::Inst(_, 0))) else { return v };
        let x = if let Some(at) = self.field(&op) {
            *self.fields.entry(at).or_insert(v)
        } else if is_plain(self.f, &op) {
            let mut args = vec![];
            self.f.operands(&op, |a| args.push(a));
            let args: Vec<Value> = args.into_iter().map(|a| self.first(a)).collect();
            let mut bare = op;
            let mut k = 0;
            _ = visit_direct(&mut bare, |x| {
                k += 1;
                *x = Value(k);
            });
            *self.kept.entry((bare, args)).or_insert(v)
        } else {
            v
        };
        self.first.insert(v, x);
        x
    }
    fn steps(&self, v: Value) -> Option<Vec<(Block, bool, i64)>> {
        let Def::Param(b, k) = self.f.values[v].def else { return None };
        let mut all = vec![];
        for p in self.nest.cfg.preds[b].iter().copied() {
            for (a, _) in self.args_from(p, b, k as usize) {
                all.push(match self.f.def_inst(a) {
                    _ if a == v => (p, true, 0),
                    Some(Inst::Iconst(_, c)) => (p, false, c),
                    Some(Inst::Bin(BinOp::Add, x, y) | Inst::Ck(CkOp::UAdd | CkOp::SAdd, x, y)) if x == v => (p, true, self.f.as_iconst(y)?),
                    _ => return None,
                });
            }
        }
        Some(all)
    }
    fn is_same(&mut self, v: Value) -> bool {
        if let Some(x) = self.same.get(&v) {
            return *x;
        }
        self.same.insert(v, false);
        let is = match self.f.def_inst(v) {
            Some(op) if self.field(&op).is_some() => true,
            Some(op) if is_plain(self.f, &op) => {
                let mut args = vec![];
                self.f.operands(&op, |a| args.push(a));
                args.into_iter().all(|a| self.is_same(a))
            }
            _ => false,
        };
        self.same.insert(v, is);
        is
    }
    fn is_same_place(&mut self, p: Value) -> bool {
        match self.f.def_inst(p) {
            Some(Inst::Addr { base, index, .. }) => (index.is_none() || self.is_same(index)) && self.is_same_place(base),
            Some(Inst::Select(c, a, b)) => self.is_same(c) && self.is_same_place(a) && self.is_same_place(b),
            _ => matches!(self.input(p), Some(Input::Buffer { .. })),
        }
    }
    fn is_met_by_all(&self, b: Block) -> bool {
        let (mut seen, mut next) = (FxHashSet::default(), vec![Function::ENTRY]);
        while let Some(x) = next.pop() {
            let is_beyond = self.f.blocks[x].insts.iter().any(|i| name(self.m, &self.f.insts[*i].op) == Some(BEYOND));
            if x != b && !is_beyond && seen.insert(x) {
                if matches!(self.f.blocks[x].term, Term::Ret(_)) {
                    return false;
                }
                self.f.successors(x, |t| next.push(t.block));
            }
        }
        true
    }
    fn is_this_run(&mut self, index: Value, count: Value) -> bool {
        let is_count = self.f.def_inst(self.bare(count)).is_some_and(|op| self.field(&op) == Some(0));
        self.input(self.bare(index)) == Some(Input::Index) && is_count && !self.inputs.iter().any(|i| matches!(i, Input::Column | Input::Row | Input::Lane))
    }
    fn is_only_counted_down(&self, place: Value) -> bool {
        let f = self.f;
        let (counts, _) = self.root(place);
        let is_other = |p: Value| {
            let (root, _) = self.root(p);
            root != counts && (self.input(root).is_some() || matches!(f.def_inst(root), Some(Inst::SlotAddr(..) | Inst::GlobalAddr(..))) || f.def_inst(root).is_some_and(|op| name(self.m, &op) == Some(ROOM)))
        };
        let steps_down = |op: RmwOp, v: Value| matches!((op, f.as_iconst(v)), (RmwOp::Sub, Some(1)) | (RmwOp::Add, Some(-1)));
        f.blocks.iter().flat_map(|b| &b.insts).all(|i| match f.insts[*i].op {
            Inst::AtomicRmw(op, p, v, _) => steps_down(op, v) || is_other(p),
            ref op @ Inst::Call(..) if name(self.m, op) == Some(COUNTS_DOWN) => true,
            Inst::Load(..) | Inst::AtomicLoad(..) | Inst::MaskLoad(..) | Inst::Addr { .. } => true,
            Inst::MemCopy(p, ..) | Inst::MemMove(p, ..) => is_other(p),
            op if op.has_effect() => {
                let mut is = true;
                f.operands(&op, |v| is = is && (!f.ty(v).is_ptr() || is_other(v)));
                is
            }
            _ => true,
        })
    }
    fn bare(&self, mut v: Value) -> Value {
        while let Some(Inst::Cast(CastOp::Zext, Type::I64, x)) = self.f.def_inst(v) {
            if self.f.ty(x) != Type::I32 {
                break;
            }
            v = x;
        }
        v
    }
    fn by(&mut self, v: Value) -> Option<By> {
        if let Some(k) = self.f.as_iconst(v) {
            return (k as u32 != 0).then_some(By::Known(k as u32));
        }
        self.is_same(v).then(|| By::Same(self.first(v)))
    }
    fn form(&mut self, v: Value, depth: u32) -> Form {
        if let Some((_, form)) = self.forms.get(&v).filter(|(seen_at, _)| *seen_at <= depth) {
            return form.clone();
        }
        let form = self.made_form(v, depth);
        self.forms.insert(v, (depth, form.clone()));
        form
    }
    fn made_form(&mut self, v: Value, depth: u32) -> Form {
        let leaf = |l: &mut Self| {
            let x = l.first(v);
            if l.is_same(v) { Form::same(x) } else { Form::of(Atom::Val(x)) }
        };
        if depth > MOST_DEPTH {
            return leaf(self);
        }
        let Some(op) = self.f.def_inst(v).filter(|_| matches!(self.f.values[v].def, Def::Inst(_, 0))) else { return leaf(self) };
        let next = depth + 1;
        let made = match op {
            Inst::Iconst(_, k) => Some(Form::known(k as i128)),
            Inst::Bin(BinOp::Add, a, b) | Inst::Ck(CkOp::UAdd | CkOp::SAdd, a, b) => Some(self.form(a, next).plus(&self.form(b, next), 1)),
            Inst::Bin(BinOp::Sub, a, b) | Inst::Ck(CkOp::USub | CkOp::SSub, a, b) => Some(self.form(a, next).plus(&self.form(b, next), -1)),
            Inst::Bin(BinOp::Mul, a, b) | Inst::Ck(CkOp::UMul | CkOp::SMul, a, b) => self.factor(a, next).times(&self.factor(b, next)),
            Inst::Bin(BinOp::Shl, a, b) => self.f.as_iconst(b).filter(|k| (0..32).contains(k)).and_then(|k| self.form(a, next).times(&Form::known(1 << k))),
            Inst::Cast(CastOp::Trunc, Type::I32, a) => Some(self.form(a, next)),
            Inst::Cast(CastOp::Zext | CastOp::Sext, Type::I64, a) if self.f.ty(a) == Type::I32 => Some(self.form(a, next)),
            Inst::Bin(BinOp::LShr, a, b) if self.f.ty(v) == Type::I32 && !self.is_same(v) => self.f.as_iconst(b).filter(|k| (1..32).contains(k)).map(|k| Form::of(Atom::Quotient(self.first(a), By::Known(1 << k)))),
            Inst::Bin(BinOp::UDiv, a, b) if self.f.ty(v) == Type::I32 && !self.is_same(v) => self.by(b).map(|by| Form::of(Atom::Quotient(self.first(a), by))),
            Inst::Bin(BinOp::URem, a, b) if self.f.ty(v) == Type::I32 && !self.is_same(v) => self.by(b).map(|by| Form::of(Atom::Rest(self.first(a), by))),
            Inst::Bin(BinOp::And, a, b) if self.f.ty(v) == Type::I32 && !self.is_same(v) => self.f.as_iconst(b).and_then(|k| self.masked(a, k as u32, next)),
            _ => None,
        };
        let Some(made) = made.filter(|m| m.parts.len() <= MOST_TERMS) else { return leaf(self) };
        made.wrapped()
    }
    fn masked(&mut self, v: Value, k: u32, depth: u32) -> Option<Form> {
        if let Some(Inst::Bin(BinOp::Shl, x, by)) = self.f.def_inst(v)
            && let Some(by) = self.f.as_iconst(by).filter(|b| (1..32).contains(b))
        {
            let kept = k >> by;
            let gone = !(u32::MAX >> by);
            let own = if kept | gone == u32::MAX { Some(self.form(x, depth + 1)) } else { self.masked(x, kept, depth + 1).or_else(|| self.masked(x, kept | gone, depth + 1)) };
            return own?.times(&Form::known(1 << by));
        }
        if k != 0 && k != u32::MAX && (k + 1).is_power_of_two() {
            return Some(Form::of(Atom::Rest(self.first(v), By::Known(k + 1))));
        }
        if k != 0 && k != u32::MAX && (!k + 1).is_power_of_two() {
            return Form::of(Atom::Quotient(self.first(v), By::Known(!k + 1))).times(&Form::known(!k as i128 + 1));
        }
        None
    }
    fn factor(&mut self, v: Value, depth: u32) -> Form {
        let made = self.form(v, depth);
        let is_sum = made.parts.len() + (made.c != 0) as usize > 1;
        if is_sum && self.f.ty(v) == Type::I32 && self.is_same(v) { Form::same(self.first(v)) } else { made }
    }
    fn same_form(&mut self, v: Value) -> Option<Form> {
        let v = self.bare(v);
        if let Some(Inst::Iconst(ty, k)) = self.f.def_inst(v) {
            return constant(ty, k).map(Form::known);
        }
        if self.f.ty(v) != Type::I32 || !self.is_same(v) {
            return None;
        }
        let made = self.factor(v, 0);
        (made.is_same() && made.holds()).then_some(made)
    }
    fn is_skipped(&self, p: Block, b: Block) -> bool {
        let skips = |v: Value| self.f.def_inst(v).is_some_and(|op| name(self.m, &op) == Some(SKIPS));
        let mut x = p;
        let mut from = b;
        loop {
            if let Term::Br { cond, then, .. } = self.f.blocks[x].term
                && skips(cond)
            {
                return then.block == from;
            }
            let preds = &self.nest.cfg.preds[x];
            if preds.len() != 1 || !self.f.blocks[x].insts.is_empty() {
                return false;
            }
            (from, x) = (x, preds[0]);
        }
    }
    fn below(&mut self, v: Value, facts: &Known, depth: u32) -> Vec<Form> {
        let v = self.bare(v);
        let mut all = vec![];
        if depth > 6 {
            return all;
        }
        let own = self.first(v);
        for x in &facts.all {
            for (cc, a, b) in [(x.cc, x.a, x.b), (x.cc.swap(), x.b, x.a)] {
                let more = match cc {
                    Cc::Ult => 0,
                    Cc::Ule | Cc::Eq => 1,
                    _ => continue,
                };
                let a = self.bare(a);
                if self.first(a) != own {
                    continue;
                }
                if let Some(b) = self.same_form(b) {
                    all.push(b.plus(&Form::known(more), 1));
                } else if depth < 2 {
                    let most = self.known_below(b, facts, depth + 1);
                    all.extend(most.map(|k| Form::known(k - 1 + more)));
                }
            }
        }
        for (x, _, most) in &facts.within {
            if self.first(*x) == own {
                all.push(Form::known(most + 1));
            }
        }
        if self.group == Some(v) {
            all.push(Form::known(ALL_WORDS / self.lanes));
        }
        match self.f.values[v].def {
            Def::Param(b, k) if b != Function::ENTRY => {
                let preds = self.nest.cfg.preds[b].to_vec();
                let mut most = Some(0);
                for p in preds {
                    if self.is_skipped(p, b) {
                        continue;
                    }
                    for (a, held) in self.args_from(p, b, k as usize) {
                        let mut known = known_at(self.f, self.nest, self.scev, p);
                        if let Some((c, is_true)) = held {
                            self.scev.learn(c, is_true, &mut known.all, 0);
                        }
                        let one = self.known_below(a, &known, depth + 2);
                        most = most.zip(one).map(|(a, b): (i128, i128)| a.max(b));
                    }
                }
                all.extend(most.filter(|k| *k > 0).map(Form::known));
            }
            Def::Inst(..) => match self.f.def_inst(v) {
                Some(Inst::Iconst(ty, k)) => all.extend(constant(ty, k).map(|k| Form::known(k + 1))),
                Some(Inst::Bin(BinOp::And, a, b)) => {
                    for x in [a, b] {
                        all.extend(self.known_below(x, facts, depth + 1).filter(|k| *k < ALL_WORDS).map(Form::known));
                    }
                }
                Some(Inst::Bin(BinOp::UMin, a, b)) => {
                    for x in [a, b] {
                        all.extend(self.below(x, facts, depth + 1));
                    }
                }
                Some(Inst::Bin(BinOp::LShr, _, b)) if self.f.ty(v) == Type::I32 => all.extend(self.f.as_iconst(b).filter(|k| (0..32).contains(k)).map(|k| Form::known(ALL_WORDS >> k))),
                Some(Inst::Bin(BinOp::URem, _, b)) => all.extend(self.same_form(b)),
                Some(Inst::Select(_, a, b)) => {
                    let ends = self.known_below(a, facts, depth + 1).zip(self.known_below(b, facts, depth + 1));
                    all.extend(ends.map(|(a, b)| Form::known(a.max(b))));
                }
                Some(op @ Inst::Call(_, args)) if name(self.m, &op) == Some(PLACE) => all.extend(self.below(self.f.vals[args][1], facts, depth + 1)),
                Some(Inst::Load(ty @ (Type::I8 | Type::I16), ..)) => all.push(Form::known(1 << ty.scalar_bits())),
                Some(Inst::Cast(CastOp::Zext, _, x)) if self.f.ty(x).scalar_bits() < 32 => all.push(Form::known(1 << self.f.ty(x).scalar_bits())),
                _ => {}
            },
            _ => {}
        }
        all.retain(|b| b.holds());
        all
    }
    fn args_from(&self, p: Block, b: Block, k: usize) -> Vec<(Value, Option<(Value, bool)>)> {
        let arg = |t: Target| self.f.vals[t.args][k];
        if let Term::Br { cond, then, els, .. } = self.f.blocks[p].term {
            return [(then, true), (els, false)].into_iter().filter(|t| t.0.block == b).map(|(t, is_true)| (arg(t), Some((cond, is_true)))).collect();
        }
        let mut all = vec![];
        self.f.successors(p, |t| {
            if t.block == b {
                all.push((arg(t), None));
            }
        });
        all
    }
    fn known_below(&mut self, v: Value, facts: &Known, depth: u32) -> Option<i128> {
        self.below(v, facts, depth).iter().filter(|b| b.parts.is_empty()).map(|b| b.c).min()
    }
    fn bounds(&mut self, a: Atom, facts: &Known) -> Vec<Form> {
        let mut all = match a {
            Atom::Val(v) => self.below(v, facts, 0),
            Atom::Rest(x, by) => {
                let mut all = self.below(x, facts, 0);
                all.push(match by {
                    By::Known(k) => Form::known(k as i128),
                    By::Same(v) => self.same_form(v).unwrap_or(Form::same(v)),
                });
                all
            }
            Atom::Quotient(x, by) => {
                let known = self.known_below(x, facts, 0).unwrap_or(ALL_WORDS);
                match by {
                    By::Known(k) => vec![Form::known((known - 1) / k as i128 + 1)],
                    By::Same(_) => vec![Form::known(known)],
                }
            }
        };
        if !matches!(a, Atom::Val(_)) {
            let own = Form::of(a);
            let asked: Vec<Value> = facts.all.iter().flat_map(|x| [x.a, x.b]).chain(facts.within.iter().map(|x| x.0)).map(|v| self.bare(v)).collect();
            if let Some(v) = asked.into_iter().find(|v| self.f.ty(*v) == Type::I32 && self.form(*v, 0) == own) {
                all.extend(self.below(v, facts, 0));
            }
        }
        let known = all.iter().filter(|b| b.parts.is_empty()).map(|b| b.c).min();
        let mut kept: Vec<Form> = known.map(Form::known).into_iter().collect();
        all.retain(|b| !b.parts.is_empty());
        for b in all {
            if !kept.contains(&b) && kept.len() < 4 {
                kept.push(b);
            }
        }
        if kept.is_empty() {
            kept.push(Form::known(ALL_WORDS));
        }
        kept
    }
    fn most(&mut self, p: &Part, facts: &Known) -> Vec<Form> {
        let whole = Form { c: 0, parts: vec![Part { atom: None, ..p.clone() }] };
        let whole = if p.same.is_empty() { Form::known(p.k) } else { whole };
        let Some(atom) = p.atom else { return vec![whole] };
        let mut all: Vec<Form> = self.bounds(atom, facts).into_iter().filter_map(|b| b.plus(&Form::known(-1), 1).times(&whole)).collect();
        if let Atom::Quotient(x, By::Same(by)) = atom
            && let Some(at) = p.same.iter().position(|s| *s == by)
        {
            let mut same = p.same.clone();
            same.remove(at);
            let rest = if same.is_empty() { Form::known(p.k) } else { Form { c: 0, parts: vec![Part { k: p.k, same, atom: None }] } };
            all.splice(0..0, self.below(x, facts, 0).into_iter().filter_map(|b| b.plus(&Form::known(-1), 1).times(&rest)).collect::<Vec<_>>());
        }
        all
    }
    fn fits(&mut self, terms: &[Part], c: i128, below: &Form, facts: &Known, ends: &FxHashMap<Atom, i128>) -> Option<Vec<Need>> {
        let mut choices = vec![below.plus(&Form::known(-1 - c), 1)];
        for p in terms {
            let most = if p.k < 0 { vec![Form::known(-p.k * (ends[&p.atom?] - 1))] } else { self.most(p, facts) };
            choices = choices.iter().flat_map(|left| most.iter().map(|m| left.plus(m, -1))).take(MOST_CHOICES).collect();
        }
        if choices.iter().any(Form::holds) {
            return Some(vec![]);
        }
        any_of(choices).map(|n| vec![n])
    }
    fn is_one_run(&self, a: Atom) -> bool {
        let Atom::Val(v) = a else { return false };
        self.f.def_inst(v).is_some_and(|op| name(self.m, &op) == Some(PLACE))
    }
    fn claim(&self, a: Atom) -> Option<Value> {
        let Atom::Val(v) = a else { return None };
        let Some(Inst::Call(_, args)) = self.f.def_inst(v).filter(|_| self.is_one_run(a)) else { return None };
        let by = self.f.vals[args][0];
        let is_claim = self.f.def_inst(by).is_some_and(|op| name(self.m, &op) == Some(CLAIM));
        (is_claim && self.nest.loops.depth(self.nest.home[by]) == 0).then_some(by)
    }
    fn tests_before(&mut self, facts: &Known) -> Vec<(Cc, Value, Value)> {
        let mut all = vec![];
        for x in &facts.all {
            let is_known = self.f.as_iconst(x.a).is_some() && self.f.as_iconst(x.b).is_some();
            if all.len() < MOST_BEFORE && !is_known && !all.contains(&(x.cc, x.a, x.b)) && self.is_same(x.a) && self.is_same(x.b) {
                all.push((x.cc, x.a, x.b));
            }
        }
        all
    }
    fn needs_of(&mut self, sites: &[(Form, Known)], wanted: &[Atom], ends: &[Atom]) -> Option<Vec<Asked>> {
        let whole = self.told_apart(sites, wanted, ends, 0)?;
        if whole.is_empty() {
            return Some(vec![]);
        }
        let before: Vec<_> = sites.iter().map(|s| self.tests_before(&s.1)).collect();
        let mut each = vec![];
        if sites.len() <= MOST_PAIRED {
            for i in 0..sites.len() {
                for k in i..sites.len() {
                    let (pair, behind) = if i == k { (vec![sites[i].clone()], vec![before[i].clone()]) } else { (vec![sites[i].clone(), sites[k].clone()], vec![before[i].clone(), before[k].clone()]) };
                    let Some(needs) = self.told_apart(&pair, wanted, ends, 0) else {
                        return Some(whole.into_iter().map(|need| Asked { need, behind: vec![] }).collect());
                    };
                    each.extend(needs.into_iter().map(|need| Asked { need, behind: behind.clone() }));
                }
            }
            return Some(each);
        }
        Some(whole.into_iter().map(|need| Asked { need, behind: vec![] }).collect())
    }
    fn told_apart(&mut self, sites: &[(Form, Known)], wanted: &[Atom], ends: &[Atom], depth: u32) -> Option<Vec<Need>> {
        let mut asked = vec![];
        let same: Vec<Part> = sites[0].0.parts.iter().filter(|p| p.atom.is_none()).cloned().collect();
        let alike = |f: &Form| {
            let own: Vec<&Part> = f.parts.iter().filter(|p| p.atom.is_none()).collect();
            own.len() == same.len() && own.iter().all(|p| same.contains(p))
        };
        if !sites.iter().all(|s| alike(&s.0)) {
            return None;
        }
        let falls = sites.iter().flat_map(|s| &s.0.parts).filter(|p| p.atom.is_some()).all(|p| p.k < 0);
        let turned: Vec<(Form, Known)> = if falls { sites.iter().map(|s| (Form::default().plus(&s.0, -1), s.1.clone())).collect() } else { vec![] };
        let sites = if falls { &turned[..] } else { sites };
        let mut ends_of: FxHashMap<Atom, i128> = FxHashMap::default();
        for (form, facts) in sites {
            for a in form.parts.iter().filter(|p| p.k < 0).filter_map(|p| p.atom) {
                let most = self.bounds(a, facts).into_iter().find(|b| b.parts.is_empty() && b.c < ALL_WORDS)?;
                let end = ends_of.entry(a).or_insert(0);
                *end = most.c.max(*end);
            }
        }
        let mut levels = vec![];
        for (k, (form, _)) in sites.iter().enumerate() {
            let mut one = Level { site: k, terms: vec![], c: form.c };
            for p in form.parts.iter().filter(|p| p.atom.is_some()) {
                if p.k > 0 {
                    one.terms.push(p.clone());
                    continue;
                }
                p.same.is_empty().then_some(())?;
                one.c += p.k * (ends_of[&p.atom?] - 1);
                one.terms.push(p.clone());
            }
            levels.push(one);
        }
        let least = levels.iter().map(|l| l.c).min()?;
        for l in &mut levels {
            l.c = small(l.c - least);
            if l.c < 0 {
                return None;
            }
        }
        let mut found: Vec<Atom> = vec![];
        let mut is_first = true;
        loop {
            let mut left: Vec<Atom> = wanted.iter().copied().filter(|a| !found.contains(a)).collect();
            if left.is_empty() {
                return Some(asked);
            }
            let mut tops: Vec<(i128, Vec<Value>)> = levels.iter().flat_map(|l| &l.terms).map(|p| (p.k.abs(), p.same.clone())).collect();
            tops.sort_by(|a, b| (b.1.len(), b.0).cmp(&(a.1.len(), a.0)));
            tops.dedup();
            let mut best: Option<((i128, Vec<Value>), Vec<Need>)> = None;
            for top in tops {
                let step = if top.1.is_empty() { Form::known(top.0) } else { Form { c: 0, parts: vec![Part { k: top.0, same: top.1.clone(), atom: None }] } };
                let mut needs: Vec<Need> = vec![];
                let mut works = true;
                for l in &levels {
                    let facts = &sites[l.site].1;
                    let is_top = |p: &&Part| p.k.abs() == top.0 && p.same == top.1;
                    if l.terms.iter().filter(is_top).count() > 1 {
                        works = false;
                        break;
                    }
                    let rest: Vec<Part> = l.terms.iter().filter(|p| !is_top(p)).cloned().collect();
                    let Some(own) = self.fits(&rest, l.split(&top).1, &step, facts, &ends_of) else {
                        works = false;
                        break;
                    };
                    needs.extend(own);
                    if is_first {
                        let Some(own) = self.fits(&l.terms, l.c, &Form::known(ALL_WORDS), facts, &ends_of) else {
                            works = false;
                            break;
                        };
                        needs.extend(own);
                    }
                }
                if works && best.as_ref().is_none_or(|b| needs.len() < b.1.len()) {
                    best = Some((top, needs));
                }
            }
            let Some((top, needs)) = best else {
                if depth < 3 {
                    for a in found.clone() {
                        let Atom::Quotient(x, by) = a else { continue };
                        if !found.contains(&Atom::Rest(x, by)) {
                            continue;
                        }
                        let inner = self.form(x, 0);
                        let everywhere: Vec<(Form, Known)> = sites.iter().map(|s| (inner.clone(), s.1.clone())).collect();
                        let atoms: Vec<Atom> = inner.parts.iter().filter_map(|p| p.atom).collect();
                        let within: Vec<Atom> = left.iter().copied().filter(|a| atoms.contains(a)).collect();
                        if let Some(more) = self.told_apart(&everywhere, &within, &[], depth + 1) {
                            asked.extend(more);
                            left.retain(|a| !within.contains(a));
                        }
                    }
                }
                for a in left {
                    ends.contains(&a).then_some(())?;
                    for (_, facts) in sites {
                        let needs: Vec<Form> = self.bounds(a, facts).iter().map(|b| Form::known(1).plus(b, -1)).collect();
                        if !needs.iter().any(Form::holds) {
                            asked.push(any_of(needs)?);
                        }
                    }
                }
                return Some(asked);
            };
            asked.extend(needs);
            is_first = false;
            let mut here: Vec<Option<(Atom, bool)>> = vec![];
            let is_level = levels.iter().all(|l| l.split(&top).0 == levels[0].split(&top).0);
            for l in &mut levels {
                l.c = l.split(&top).1;
                let at = l.terms.iter().position(|p| p.k.abs() == top.0 && p.same == top.1);
                here.push(at.map(|k| l.terms.remove(k)).and_then(|p| Some((p.atom?, p.k > 0))));
            }
            let claims: Vec<Option<Value>> = here.iter().map(|a| a.and_then(|a| self.claim(a.0))).collect();
            if is_level && claims[0].is_some() && claims.iter().all(|c| *c == claims[0]) {
                return Some(asked);
            }
            if let Some(Some(first)) = here.first()
                && is_level
                && here.iter().all(|a| a.as_ref() == Some(first))
            {
                found.push(first.0);
            }
        }
    }
}

fn any_of(choices: Vec<Form>) -> Option<Need> {
    let mut all: Vec<Form> = vec![];
    for c in choices.into_iter().filter(|c| c.can_be_asked() && !c.parts.is_empty()) {
        let is_weaker = |a: &Form, b: &Form| a.plus(b, -1).holds();
        if !all.iter().any(|x| is_weaker(x, &c)) {
            all.retain(|x| !is_weaker(&c, x));
            all.push(c);
        }
    }
    all.truncate(MOST_ASKED);
    (!all.is_empty()).then_some(all)
}

struct Said {
    all: FxHashMap<Value, Value>,
    stops: Vec<Value>,
}

impl Said {
    fn say(&mut self, b: &mut Builder, v: Value) -> Value {
        if matches!(b.f.values[v].def, Def::Param(..)) {
            return v;
        }
        if let Some(x) = self.all.get(&v) {
            return *x;
        }
        let mut op = b.f.def_inst(v).unwrap();
        if let Inst::Bin(BinOp::UDiv | BinOp::URem, _, by) = &mut op
            && b.f.as_iconst(*by).is_none()
        {
            let (ty, own) = (b.f.ty(*by), self.say(b, *by));
            let one = b.iconst(ty, 1);
            let none = b.iconst(ty, 0);
            let stops = b.ins(Inst::Cmp(Cc::Eq, own, none));
            self.stops.push(stops);
            *by = b.bin(BinOp::UMax, own, one);
            self.all.insert(*by, *by);
        }
        let mut args = vec![];
        b.f.operands(&op, |a| args.push(a));
        let new: FxHashMap<Value, Value> = args.into_iter().map(|a| (a, self.say(b, a))).collect();
        _ = visit_direct(&mut op, |x| *x = new[x]);
        let x = if let Inst::Ck(own, x, y) = op {
            let (x, stops) = b.ins2(Inst::Ovf(own, x, y));
            self.stops.push(stops);
            x
        } else {
            b.ins(op)
        };
        self.all.insert(v, x);
        x
    }
    fn holds(&mut self, b: &mut Builder, need: &Form) -> Value {
        if let [p] = &need.parts[..]
            && p.k < 0
            && p.same.len() == 1
        {
            let v = self.say(b, p.same[0]);
            let most = b.iconst(Type::I32, (need.c / -p.k).min(ALL_WORDS - 1) as i64);
            return if need.c < 0 { b.iconst(Type::B1, 0) } else { b.ins(Inst::Cmp(Cc::Ule, v, most)) };
        }
        let mut products = vec![];
        let mut sides = [b.iconst(Type::I64, need.c.max(0) as i64), b.iconst(Type::I64, (-need.c).max(0) as i64)];
        for p in &need.parts {
            let mut all: Vec<Value> = vec![];
            for s in &p.same {
                let v = self.say(b, *s);
                all.push(b.cast(CastOp::Zext, Type::I64, v));
            }
            let v = all.into_iter().reduce(|x, y| b.bin(BinOp::Mul, x, y)).unwrap();
            if p.same.len() > 1 {
                let most = b.iconst(Type::I64, ALL_WORDS as i64);
                products.push(b.ins(Inst::Cmp(Cc::Ule, v, most)));
            }
            let k = b.iconst(Type::I64, p.k.abs() as i64);
            let v = b.bin(BinOp::Mul, v, k);
            let side = &mut sides[(p.k < 0) as usize];
            *side = b.bin(BinOp::Add, *side, v);
        }
        let holds = b.ins(Inst::Cmp(Cc::Uge, sides[0], sides[1]));
        products.into_iter().fold(holds, |x, y| b.bin(BinOp::And, x, y))
    }
}

fn ask(b: &mut Builder, asked: &Asked) -> Value {
    let mut said = Said { all: FxHashMap::default(), stops: vec![] };
    let mut any: Vec<Value> = asked.need.iter().map(|n| said.holds(b, n)).collect();
    for tests in &asked.behind {
        for (cc, x, y) in tests {
            let (x, y) = (said.say(b, *x), said.say(b, *y));
            any.push(b.ins(Inst::Cmp(cc.negate(), x, y)));
        }
    }
    let whole = any.into_iter().reduce(|x, y| b.bin(BinOp::Or, x, y)).unwrap();
    if asked.behind.is_empty() {
        let none = b.iconst(Type::B1, 0);
        return said.stops.into_iter().fold(whole, |x, stops| {
            let goes_on = b.ins(Inst::Cmp(Cc::Eq, stops, none));
            b.bin(BinOp::And, x, goes_on)
        });
    }
    said.stops.into_iter().fold(whole, |x, stops| b.bin(BinOp::Or, x, stops))
}

pub fn settle(m: &Module, f: &mut Function, inputs: &[Input]) -> Result<(), Refusal> {
    let nest = Nest::compute(f);
    let mut asked: Vec<(Asked, Span)> = vec![];
    let mut walks = None;
    let mut filled: Vec<(InstId, bool)> = vec![];
    let mut gone: FxHashSet<InstId> = FxHashSet::default();
    {
        let run = |input: Input| f.blocks[Function::ENTRY].params.iter().copied().zip(inputs).find(|x| *x.1 == input).map(|x| x.0);
        let scev = Scev::new(f, &nest);
        let mut l = Look::over(m, f, inputs, &nest, &scev);
        if let Some(lane) = run(Input::Lane) {
            let known = known_at(f, &nest, &scev, Function::ENTRY);
            l.lanes = l.known_below(lane, &known, 0).unwrap_or(1).max(1);
            l.group = run(Input::Group);
            walks = walk::walks(m, f, inputs, l.lanes as u32, APART);
        }
        let run = |input: Input| run(input).map(Atom::Val);
        let mut places: Vec<(Value, i64, Vec<Site>)> = vec![];
        for &b in &nest.cfg.rpo {
            for &i in &f.blocks[b].insts {
                if name(m, &f.insts[i].op) == Some(BEYOND) {
                    gone.insert(i);
                }
                if name(m, &f.insts[i].op) == Some(SAME) {
                    gone.insert(i);
                    let Inst::Call(_, args) = f.insts[i].op else { unreachable!() };
                    if !l.is_met_by_all(b) {
                        return Err(Refusal {
                            message: "each group or run looks only at its own part of `starts`, so every one of them has to come here: not behind a condition, and not after some have returned".to_string(),
                            span: f.spans[i],
                        });
                    }
                    if !f.vals[args].iter().all(|v| if f.ty(*v).is_ptr() { l.is_same_place(*v) } else { l.is_same(*v) }) {
                        return Err(Refusal {
                            message: "each group or run looks only at its own part of `starts`, so all of them have to be given the same one: a buffer, or a part of one that none of them chooses for itself".to_string(),
                            span: f.spans[i],
                        });
                    }
                }
                if let (Some(asked @ (THIS_RUN | COUNTS_DOWN)), Inst::Call(_, args)) = (name(m, &f.insts[i].op), f.insts[i].op) {
                    gone.insert(i);
                    let args = f.vals[args].to_vec();
                    let (holds, wrong) = match asked {
                        THIS_RUN => (l.is_this_run(args[0], args[1]), "every run looks at a part of `starts` that its own `At` tells it: take the seats from the `At` that the kernel is given"),
                        _ => (l.is_same_place(args[0]) && l.is_only_counted_down(args[0]), "the counts that seats are handed out from change only by handing out seats: use them for something else in another kernel"),
                    };
                    if !holds {
                        return Err(Refusal { message: wrong.to_string(), span: f.spans[i] });
                    }
                }
                if name(m, &f.insts[i].op) != Some(APART) {
                    continue;
                }
                gone.insert(i);
                let Inst::Call(_, args) = f.insts[i].op else { unreachable!() };
                let [p, at] = f.vals[args][..] else { unreachable!() };
                let (root, from) = l.root(p);
                let is_whole = matches!(l.input(root), Some(Input::Buffer { .. })) || f.def_inst(root).is_some_and(|op| name(m, &op) == Some(ROOM));
                let Some(from) = from.filter(|_| is_whole) else {
                    return Err(Refusal { message: "writes into one of several `Scatter`, and which of them is chosen while it runs: write into each where it is named".to_string(), span: f.spans[i] });
                };
                let facts = known_at(f, &nest, &scev, b);
                let mut form = l.form(at, 0);
                if form.parts.is_empty() {
                    let of_runs: Vec<Option<Atom>> = [Input::Lane, Input::Group, Input::Index].map(run).into_iter().filter(|a| a.is_some()).collect();
                    let equal = facts.all.iter().filter(|x| x.cc == Cc::Eq && x.b == at).map(|x| l.form(x.a, 0));
                    form = equal.into_iter().find(|e| e.parts.iter().any(|p| of_runs.contains(&p.atom))).unwrap_or(form);
                }
                let mut pinned = vec![];
                for a in [Input::Lane, Input::Group, Input::Index].into_iter().filter_map(run) {
                    let Atom::Val(v) = a else { continue };
                    if let Some(x) = facts.all.iter().find(|x| x.cc == Cc::Eq && l.bare(x.a) == v && f.as_iconst(x.b).is_some()) {
                        pinned.push((a, f.as_iconst(x.b).unwrap() as u32 as i128));
                    } else if let Some(x) = facts.within.iter().find(|x| x.0 == v && x.1 == x.2) {
                        pinned.push((a, x.1));
                    } else if l.known_below(v, &facts, 0) == Some(1) {
                        pinned.push((a, 0));
                    }
                }
                let site = Site { block: b, call: i, form, facts, pinned };
                match places.iter_mut().find(|x| x.0 == root) {
                    Some(x) if x.1 != from => return Err(Refusal { message: "writes into a `Scatter` that begins at different places of one buffer".to_string(), span: f.spans[i] }),
                    Some(x) => x.2.push(site),
                    None => places.push((root, from, vec![site])),
                }
            }
        }
        for i in f.blocks.iter().flat_map(|b| &b.insts).filter(|i| name(m, &f.insts[**i].op) == Some(FILLED)) {
            let Inst::Call(_, args) = f.insts[*i].op else { unreachable!() };
            let [p, count] = f.vals[args][..] else { unreachable!() };
            let own = places.iter().find(|x| x.0 == p && x.1 == 0).map(|x| x.2.iter().map(|s| (s.block, s.call)).collect::<Vec<_>>());
            let is_whole = walks.as_ref().zip(own).zip(f.as_iconst(count)).is_some_and(|((w, own), count)| w.fill(&own, count as u32));
            filled.push((*i, is_whole));
        }
        for (root, _, mut sites) in places {
            let is_shared = l.input(root).is_none();
            let of_runs: Vec<Atom> = if is_shared { run(Input::Lane).into_iter().collect() } else { [Input::Lane, Input::Group, Input::Index].into_iter().filter_map(run).collect() };
            let ends: Vec<Atom> = if is_shared { vec![] } else { run(Input::Group).into_iter().collect() };
            let mut wanted = vec![];
            for a in of_runs {
                let at = |s: &Site| s.pinned.iter().find(|p| p.0 == a).map(|p| p.1);
                let all: Vec<Option<i128>> = sites.iter().map(at).collect();
                if all[0].is_some() && all.iter().all(|x| *x == all[0]) {
                    continue;
                }
                wanted.push(a);
                let step = sites.iter().flat_map(|s| &s.form.parts).find(|p| p.atom == Some(a)).cloned().unwrap_or(Part { k: 1, same: vec![], atom: Some(a) });
                for (s, k) in sites.iter_mut().zip(all) {
                    let Some(k) = k.filter(|_| !s.form.parts.iter().any(|p| p.atom == Some(a))) else { continue };
                    s.form.put(step.clone());
                    if step.same.is_empty() {
                        s.form.c -= step.k * k;
                    } else if k != 0 {
                        s.form.put(Part { k: -step.k * k, same: step.same.clone(), atom: None });
                    }
                }
            }
            let span = f.spans[sites[0].call];
            let forms: Vec<(Form, Known)> = sites.iter().map(|s| (s.form.clone(), s.facts.clone())).collect();
            let shown = l.needs_of(&forms, &wanted, &ends);
            let calls = || sites.iter().map(|s| (s.block, s.call)).collect::<Vec<_>>();
            if is_shared && shown.as_ref().is_none_or(|n| !n.is_empty()) && walks.as_ref().is_some_and(|w| w.tell_lanes_apart(&calls())) {
                continue;
            }
            let Some(needs) = shown else {
                let first = sites.iter().find(|s| l.told_apart(&[(s.form.clone(), s.facts.clone())], &wanted, &ends, 0).is_none()).unwrap_or(&sites[0]);
                let who = if is_shared { "two runs of a group" } else { "two runs" };
                return Err(Refusal {
                    message: format!("{who} could write one place, and which of them is last is not said: the place has to tell the runs apart, as in `out.put(k.run, …)` or `out.put(k.run * 4 + i, …)` with `i < 4`. Where the data choose the place, let the group sort or pack its items and move them (`group.sorted`, `group.packed`), and add to one place through `Atomics` or `group.tally`"),
                    span: f.spans[first.call],
                });
            };
            for n in needs {
                if !asked.iter().any(|a| a.0 == n) {
                    asked.push((n, span));
                }
            }
        }
    }
    f.blocks.iter_mut().for_each(|b| b.insts.retain(|i| !gone.contains(i)));
    filled.into_iter().for_each(|(i, is)| f.insts[i].op = Inst::Iconst(Type::B1, is as i64));
    if let Some(w) = walks {
        w.drop_checks(f);
    }
    let term = std::mem::replace(&mut f.blocks[Function::ENTRY].term, Term::None);
    let mut b = Builder::at(f, Function::ENTRY);
    for (need, span) in asked {
        b.span = span;
        let holds = ask(&mut b, &need);
        b.emit(Inst::Check(holds, TrapCode::Unfit));
    }
    f.blocks[Function::ENTRY].term = term;
    drop_places(m, f);
    Ok(())
}

pub(crate) fn known_at(f: &Function, nest: &Nest, scev: &Scev, b: Block) -> Known {
    let mut known = Known::default();
    scev.facts_at(b, &mut known.all);
    let cfg = &nest.cfg;
    let mut x = b;
    for _ in 0..48 {
        let d = cfg.idom[x];
        if d == x {
            break;
        }
        if let Term::Switch { val, cases, default } = f.blocks[d].term
            && default.block != x
            && f.ty(val) == Type::I32
            && cfg.preds[x].iter().all(|p| *p == d)
        {
            let taken = || f.cases[cases].iter().filter(|c| c.1.block == x).map(|c| c.0 as u32 as i128);
            if let Some((least, most)) = taken().min().zip(taken().max()) {
                known.within.push((val, least, most));
            }
        }
        x = d;
    }
    known
}

fn drop_places(m: &Module, f: &mut Function) {
    for i in f.insts.ids().collect::<Vec<_>>() {
        if name(m, &f.insts[i].op) == Some(PLACE)
            && let Inst::Call(_, args) = f.insts[i].op
        {
            let x = f.vals[args][1];
            f.insts[i].op = Inst::Bin(BinOp::Or, x, x);
        }
        if name(m, &f.insts[i].op) == Some(CLAIM) {
            f.insts[i].op = Inst::Iconst(Type::I32, 0);
        }
    }
}
