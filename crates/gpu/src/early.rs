use crate::needs::Unfit;
use crate::legal::TROUBLE;
use crate::{Ready, sure};
use dream_base::{FxHashMap, FxHashSet, Span};
use dream_ir::cfg::Cfg;
use dream_ir::floats;
use dream_opt::loops::edit::Emit;
use dream_ir::{BinOp, Builder, Callee, CastOp, Cc, Def, FuncAttrs, FuncId, Function, Inst, InstId, Mem, Module, Param, Sig, Term, Type, UnOp, Value, visit_direct};
use std::cmp::Ordering;

const LEAST_SAVED: usize = 2;

fn place(f: &Function, mut p: Value, given: usize) -> Option<i32> {
    let mut at = 0i32;
    loop {
        match f.def_inst(p) {
            Some(Inst::Addr { base, index, disp, .. }) if index.is_none() => {
                at = at.checked_add(disp)?;
                p = base;
            }
            Some(_) => return None,
            None => return matches!(f.values[p].def, Def::Param(Function::ENTRY, k) if k as usize == given).then_some(at),
        }
    }
}

fn is_word(ty: Type) -> bool {
    matches!(ty, Type::B1 | Type::I32 | Type::F32)
}

fn is_told(f: &Function, op: &Inst, given: usize) -> bool {
    match *op {
        Inst::Load(ty, p, ..) => is_word(ty) && place(f, p, given).is_some(),
        Inst::Bin(o, _, y) if o.is_div() => match f.as_iconst(y) {
            Some(k) => k as i32 != 0 && k as i32 != -1,
            None => matches!(o, BinOp::UDiv | BinOp::URem),
        },
        Inst::Cast(CastOp::Exact, ..) => false,
        Inst::Bin(..) | Inst::Un(..) | Inst::Cast(..) | Inst::Cmp(..) | Inst::Fcmp(..) | Inst::Select(..) => true,
        _ => op.is_const(),
    }
}

struct Maker<'a> {
    from: &'a Function,
    given: usize,
    made: FxHashMap<Value, Value>,
}

impl Maker<'_> {
    fn make(&mut self, to: &mut Builder, v: Value) -> Value {
        if let Some(x) = self.made.get(&v) {
            return *x;
        }
        let mut op = self.from.def_inst(v).unwrap();
        if let Inst::Load(ty, p, at, _) = op {
            let at = at + place(self.from, p, self.given).unwrap();
            let block = to.param(0);
            let x = to.load(ty, block, at);
            self.made.insert(v, x);
            return x;
        }
        let mut needs = vec![];
        self.from.operands(&op, |x| needs.push(x));
        needs.iter().for_each(|x| _ = self.make(to, *x));
        _ = visit_direct(&mut op, |x| *x = self.made[x]);
        if let Inst::Bin(o, x, y) = op
            && o.is_div()
            && !matches!(to.f.def_inst(y), Some(Inst::Iconst(..)))
            && !matches!(to.f.def_inst(y), Some(Inst::Bin(BinOp::UMax, _, k)) if to.f.as_iconst(k).is_some_and(|k| k as i32 > 0))
        {
            let one = to.iconst(Type::I32, 1);
            let some = to.ins(Inst::Bin(BinOp::UMax, y, one));
            op = Inst::Bin(o, x, some);
        }
        let x = to.ins(op);
        self.made.insert(v, x);
        x
    }
}

fn cone(f: &Function, v: Value, known: &mut FxHashSet<Value>) -> usize {
    let op = f.def_inst(v).unwrap();
    if op.is_const() || matches!(op, Inst::Load(..)) || !known.insert(v) {
        return 0;
    }
    let mut size = if matches!(op, Inst::Bin(o, ..) if o.is_div()) { 8 } else { 1 };
    f.operands(&op, |x| size += cone(f, x, known));
    size
}

fn asks_for_a_size(f: &Function, v: Value) -> bool {
    match f.def_inst(v) {
        Some(Inst::Fcmp(..)) => true,
        Some(Inst::Bin(BinOp::And | BinOp::Or, x, y)) if f.ty(v) == Type::B1 => asks_for_a_size(f, x) || asks_for_a_size(f, y),
        Some(Inst::Un(UnOp::Not, x)) if f.ty(v) == Type::B1 => asks_for_a_size(f, x),
        _ => false,
    }
}

fn sizes_are_told_by(f: &Function, told: &[Value]) -> FxHashSet<Value> {
    let mut all = FxHashSet::default();
    for &v in told {
        if f.ty(v) == Type::F32 && floats::span(f, v) != floats::Span::ANY {
            all.insert(v);
        }
        if asks_for_a_size(f, v) {
            all.insert(v);
            if let Some(Inst::Fcmp(_, x, y)) = f.def_inst(v) {
                all.extend([x, y].into_iter().filter(|x| matches!(f.def_inst(*x), Some(Inst::Un(UnOp::FAbs | UnOp::FNeg, _)))));
            }
        }
    }
    all
}

pub struct Early {
    pub f: Function,
    pub otherwise: Option<(u32, Ready)>,
}

fn tidy(m: &mut Module) {
    dream_opt::optimize_with(m, &dream_opt::Opts::default(), &[dream_opt::dce::DCE]);
    m.bodies[FuncId(0)].as_mut().unwrap().compact();
}

fn turned_around(f: &mut Function, k: usize) {
    let is_store = |i: &InstId| matches!(f.insts[*i].op, Inst::Store(..));
    let at = f.blocks[Function::ENTRY].insts.iter().enumerate().filter(|(_, i)| is_store(i)).nth(k).unwrap().0;
    let store = f.blocks[Function::ENTRY].insts[at];
    let Inst::Store(x, p, off, m) = f.insts[store].op else { unreachable!() };
    let mut e = Emit::new(f, Span::NONE);
    let one = e.ins(Inst::Iconst(Type::I32, 1));
    let other = e.ins(Inst::Bin(BinOp::Xor, x, one));
    let first = e.out;
    f.insts[store].op = Inst::Store(other, p, off, m);
    f.blocks[Function::ENTRY].insts.splice(at..at, first);
}

impl Ready {
    pub fn done_early(&mut self, given: usize, at: u32, room: usize, narrow: bool, splits: bool) -> Option<Early> {
        let proves = !sure::whole(&self.module, self.function(), Unfit::MayNotRun).words.is_empty();
        let (mut f, now) = done_early(self.module.bodies[FuncId(0)].as_mut().unwrap(), given, at, room, narrow, proves)?;
        let otherwise = now.iter().enumerate().filter(|_| splits).find_map(|(k, v)| {
            let [yes, no] = [true, false].map(|is| self.answered(*v, is));
            let (yes, no) = (yes?, no?);
            if yes.leaves_something() != no.leaves_something() {
                return None;
            }
            match yes.stops().cmp(&no.stops()) {
                Ordering::Less => Some((k, yes, no)),
                Ordering::Equal => None,
                Ordering::Greater => {
                    turned_around(&mut f, k);
                    Some((k, no, yes))
                }
            }
        });
        let otherwise = match otherwise {
            Some((k, yes, no)) => {
                self.module = yes.module;
                Some((at + k as u32 * 4, no))
            }
            None => {
                tidy(&mut self.module);
                None
            }
        };
        Some(Early { f, otherwise })
    }
    fn answered(&self, v: Value, is: bool) -> Option<Ready> {
        let f = self.function();
        let asks = |t: Term| matches!(t, Term::Br { cond, .. } if cond == v);
        if !f.blocks.iter().any(|b| asks(b.term)) {
            return None;
        }
        let mut module = self.module.clone();
        let f = module.bodies[FuncId(0)].as_mut().unwrap();
        for b in f.blocks.iter_mut().filter(|b| asks(b.term)) {
            let Term::Br { then, els, .. } = b.term else { unreachable!() };
            b.term = Term::Jump(if is { then } else { els });
        }
        let Def::Inst(i, _) = f.values[v].def else { unreachable!() };
        f.insts[i].op = Inst::Iconst(Type::B1, is as i64);
        tidy(&mut module);
        Some(Ready { module, troubles: self.troubles.clone(), own: self.own.clone(), counts: self.counts.clone(), is_exact: self.is_exact })
    }
    fn tells(&self, i: InstId) -> bool {
        matches!(self.function().insts[i].op, Inst::Call(Callee::Func(g), _) if self.module.decls[g].name == TROUBLE)
    }
    fn leaves_something(&self) -> bool {
        let f = self.function();
        f.blocks.iter().flat_map(|b| &b.insts).any(|i| f.insts[*i].op.writes_mem() && !self.tells(*i))
    }
    pub fn stops(&self) -> usize {
        self.function().blocks.iter().flat_map(|b| &b.insts).filter(|i| self.tells(**i)).count()
    }
}

pub fn done_early(f: &mut Function, given: usize, at: u32, room: usize, narrow: bool, proves: bool) -> Option<(Function, Vec<Value>)> {
    let cfg = Cfg::compute(f);
    let mut told: FxHashSet<Value> = FxHashSet::default();
    let mut order: Vec<Value> = vec![];
    for b in &cfg.rpo {
        for i in &f.blocks[*b].insts {
            let node = &f.insts[*i];
            let [v] = node.results().collect::<Vec<_>>()[..] else { continue };
            let mut all = is_word(f.ty(v)) && is_told(f, &node.op, given);
            if all && !matches!(node.op, Inst::Load(..)) {
                f.operands(&node.op, |x| all &= told.contains(&x));
            }
            if all {
                told.insert(v);
                order.push(v);
            }
        }
    }
    let kept = if proves { sizes_are_told_by(f, &order) } else { FxHashSet::default() };
    let mut wanted: FxHashSet<Value> = FxHashSet::default();
    for b in cfg.rpo.iter().filter(|b| !f.blocks[**b].cold) {
        for i in &f.blocks[*b].insts {
            let node = &f.insts[*i];
            if !node.results().any(|v| told.contains(&v) && !kept.contains(&v)) {
                f.operands(&node.op, |v| _ = told.contains(&v) && wanted.insert(v));
            }
        }
        f.term_operands(&f.blocks[*b].term, |v| _ = told.contains(&v) && wanted.insert(v));
    }
    let mut best: Vec<(usize, Value)> = order.iter().filter(|v| wanted.contains(v) && !kept.contains(v)).map(|v| (cone(f, *v, &mut FxHashSet::default()), *v)).filter(|x| x.0 >= LEAST_SAVED).collect();
    best.sort_by_key(|x| std::cmp::Reverse(x.0));
    best.truncate(room);
    if best.is_empty() {
        return None;
    }
    let sig = Sig { params: vec![Param::new(if narrow { Type::PTR32 } else { Type::PTR })], ..Sig::default() };
    let mut early = Function { sig, attrs: FuncAttrs { narrow, ..FuncAttrs::default() }, ..Function::default() };
    let mut to = Builder::start(&mut early);
    let mut maker = Maker { from: f, given, made: FxHashMap::default() };
    for (k, (_, v)) in best.iter().enumerate() {
        let x = maker.make(&mut to, *v);
        let x = if f.ty(*v) == Type::B1 { to.cast(CastOp::Zext, Type::I32, x) } else { x };
        let block = to.param(0);
        to.store(x, block, at as i32 + k as i32 * 4);
    }
    to.ret(&[]);
    let block = f.blocks[Function::ENTRY].params[given];
    let kinds: Vec<Type> = best.iter().map(|x| f.ty(x.1)).collect();
    let mut e = Emit::new(f, Span::NONE);
    let mut now: FxHashMap<Value, Value> = FxHashMap::default();
    for ((k, (_, v)), ty) in best.iter().enumerate().zip(kinds) {
        let place = e.ins(Inst::Addr { base: block, index: Value::NONE, scale: 1, disp: at as i32 + k as i32 * 4 });
        let word = e.ins(Inst::Load(Type::I32, place, 0, Mem::natural(Type::I32)));
        let x = match ty {
            Type::B1 => {
                let zero = e.ins(Inst::Iconst(Type::I32, 0));
                e.ins(Inst::Cmp(Cc::Ne, word, zero))
            }
            Type::F32 => e.ins(Inst::Cast(CastOp::Bitcast, ty, word)),
            _ => word,
        };
        now.insert(*v, x);
    }
    let first = e.out;
    for &b in &cfg.rpo {
        for i in f.blocks[b].insts.clone() {
            f.map_operands(i, |v| now.get(&v).copied().unwrap_or(v));
        }
        f.map_term_operands(b, |v| now.get(&v).copied().unwrap_or(v));
    }
    f.blocks[Function::ENTRY].insts.splice(0..0, first);
    let told: Vec<Value> = best.iter().map(|x| now[&x.1]).collect();
    Some((early, told))
}
