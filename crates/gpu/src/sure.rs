use crate::drops::{BAD, DROP};
use crate::grows;
use crate::legal::TROUBLE;
use crate::needs::{Needs, Unfit};
use crate::odd::{self, Users};
use dream_base::{FxHashMap, FxHashSet};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::floats::{self, Span};
use dream_ir::{BinOp, Block, Callee, CastOp, Cc, Def, Fcc, Function, Inst, InstId, Module, Target, Term, Type, UnOp, Value};

pub struct Sure<'a> {
    m: &'a Module,
    cfg: &'a Cfg,
    pub f: &'a Function,
    pub facts: FxHashMap<Value, Span>,
}

fn above(x: f64) -> f64 {
    (x as f32).next_up() as f64
}
fn below(x: f64) -> f64 {
    (x as f32).next_down() as f64
}

impl<'a> Sure<'a> {
    pub fn again(&self) -> Sure<'a> {
        Sure { m: self.m, cfg: self.cfg, f: self.f, facts: self.facts.clone() }
    }
    pub fn of(&self, v: Value, depth: u32) -> Span {
        floats::within(self.f, v, depth, &|v, depth| self.told(v, depth))
    }
    fn told(&self, v: Value, depth: u32) -> Option<Span> {
        if let Some(s) = self.facts.get(&v) {
            return Some(*s);
        }
        if let Def::Param(b, k) = self.f.values[v].def {
            return self.met(b, k as usize, depth);
        }
        let Some(Inst::Call(Callee::Func(g), args)) = self.f.def_inst(v) else { return None };
        let is_most = match &self.m.decls[g].name[..] {
            "gpu.max" => true,
            "gpu.min" => false,
            name if name == crate::chosen::HELD || crate::chosen::SHARES.contains(&name) => return Some(Span { lo: 0.0, hi: 1.0, nan: false }),
            crate::chosen::ROOT_UNDER_ONE if depth > 0 => {
                let x = self.of(self.f.vals[args][0], depth - 1);
                let is_above = x.lo > 0.0;
                return Some(Span { lo: if is_above { 0.0 } else { f64::NEG_INFINITY }, hi: if is_above { above(1.0 / x.lo.sqrt() * 1.000001) } else { f64::INFINITY }, nan: x.nan || x.lo < 0.0 });
            }
            _ => return None,
        };
        if depth == 0 {
            return None;
        }
        let (x, y) = (self.of(self.f.vals[args][0], depth - 1), self.of(self.f.vals[args][1], depth - 1));
        let of = |x: Option<f64>, y: Option<f64>, join: fn(f64, f64) -> f64| match (x, y) {
            (Some(x), Some(y)) => join(x, y),
            (x, y) => x.or(y).unwrap_or(if is_most { f64::NEG_INFINITY } else { f64::INFINITY }),
        };
        let nan = x.nan && y.nan;
        Some(if is_most {
            Span { lo: of((!x.nan).then_some(x.lo), (!y.nan).then_some(y.lo), f64::max), hi: x.hi.max(y.hi), nan }
        } else {
            Span { lo: x.lo.min(y.lo), hi: of((!x.nan).then_some(x.hi), (!y.nan).then_some(y.hi), f64::min), nan }
        })
    }
    fn met(&self, b: Block, k: usize, depth: u32) -> Option<Span> {
        let ways = &self.cfg.preds[b];
        let comes_again = |b: Block| ways.iter().any(|p| self.cfg.dominates(b, *p)) || self.cfg.closes_a_loop_with_several_entries(b);
        if depth == 0 || b == Function::ENTRY || comes_again(b) {
            return None;
        }
        let mut all: Option<Span> = None;
        for p in ways {
            self.f.successors(*p, |t| {
                if t.block == b {
                    let own = self.f.vals[t.args].get(k).map_or(Span::ANY, |v| self.of(*v, depth - 1));
                    all = Some(all.map_or(own, |s| s.join(own)));
                }
            });
        }
        all
    }
    fn answer(&self, cc: Fcc, x: Value, y: Value) -> Option<bool> {
        let (a, b) = (self.of(x, floats::DEPTH), self.of(y, floats::DEPTH));
        let sure = !a.nan && !b.nan;
        let apart = a.hi < b.lo || b.hi < a.lo;
        let known = |yes: bool, no: bool| if yes && sure { Some(true) } else { no.then_some(false) };
        match cc {
            Fcc::Lt => known(a.hi < b.lo, a.lo >= b.hi),
            Fcc::Le => known(a.hi <= b.lo, a.lo > b.hi),
            Fcc::Gt => known(a.lo > b.hi, a.hi <= b.lo),
            Fcc::Ge => known(a.lo >= b.hi, a.hi < b.lo),
            Fcc::Eq => known(a.lo == a.hi && b.lo == b.hi && a.lo == b.lo, apart),
            Fcc::Ne if apart => Some(true),
            Fcc::Ne => (sure && a.lo == a.hi && b.lo == b.hi && a.lo == b.lo).then_some(false),
            Fcc::Ord => sure.then_some(true),
            Fcc::Uno => sure.then_some(false),
        }
    }
    fn size_of(&self, v: Value) -> Option<Value> {
        let Some(Inst::Bin(BinOp::And, a, k)) = self.f.def_inst(v) else { return None };
        match self.f.def_inst(a) {
            Some(Inst::Cast(CastOp::Bitcast, Type::I32, x)) if self.f.ty(x) == Type::F32 && self.f.as_iconst(k) == Some(i32::MAX as i64) => Some(x),
            _ => None,
        }
    }
    fn learn(&mut self, v: Value, s: Span) {
        if self.f.def_inst(v).is_some_and(|op| op.is_const()) {
            return;
        }
        let now = self.of(v, floats::DEPTH).cut(s);
        if now.lo > now.hi {
            return;
        }
        self.facts.insert(v, now);
        match self.f.def_inst(v) {
            Some(Inst::Un(UnOp::FAbs, x)) => self.learn(x, Span { lo: -now.hi, hi: now.hi, nan: now.nan }),
            Some(Inst::Un(UnOp::FNeg, x)) => self.learn(x, Span { lo: -now.hi, hi: -now.lo, nan: now.nan }),
            _ => {}
        }
    }
    fn holds(&mut self, cond: Value, is: bool) {
        self.holds_but(cond, is, &|_| false);
    }
    pub fn holds_but(&mut self, cond: Value, is: bool, is_doubted: &dyn Fn(Value) -> bool) {
        match self.f.def_inst(cond) {
            Some(Inst::Bin(BinOp::And, x, y)) if is => [x, y].into_iter().for_each(|x| self.holds_but(x, is, is_doubted)),
            Some(Inst::Bin(BinOp::Or, x, y)) if !is => [x, y].into_iter().for_each(|x| self.holds_but(x, is, is_doubted)),
            Some(Inst::Un(UnOp::Not, x)) => self.holds_but(x, !is, is_doubted),
            Some(Inst::Cmp(cc, a, b)) => {
                let (v, k, cc) = if self.f.as_iconst(b).is_some() { (a, b, cc) } else { (b, a, cc.swap()) };
                let below = match (cc, is) {
                    (Cc::Ult, true) | (Cc::Uge, false) => 1,
                    (Cc::Ule, true) | (Cc::Ugt, false) => 0,
                    _ => return,
                };
                let most = self.f.as_iconst(k).map_or(-1, |k| k as u32 as i64 - below);
                if (0..=f32::INFINITY.to_bits() as i64).contains(&most)
                    && let Some(x) = self.size_of(v).filter(|x| !is_doubted(*x))
                {
                    let most = f32::from_bits(most as u32) as f64;
                    self.learn(x, Span { lo: -most, hi: most, nan: false });
                }
            }
            Some(Inst::Fcmp(cc, x, y)) if self.f.ty(x) == Type::F32 && !is_doubted(x) && !is_doubted(y) => {
                let (a, b) = (self.of(x, floats::DEPTH), self.of(y, floats::DEPTH));
                let cc = match (is, cc) {
                    (true, cc) => cc,
                    (false, Fcc::Ne) => Fcc::Eq,
                    (false, Fcc::Uno) => Fcc::Ord,
                    (_, Fcc::Lt) => Fcc::Ge,
                    (_, Fcc::Le) => Fcc::Gt,
                    (_, Fcc::Gt) => Fcc::Le,
                    (_, Fcc::Ge) => Fcc::Lt,
                    _ => return,
                };
                let may_be_nan = !is && cc != Fcc::Eq && cc != Fcc::Ord;
                let all = Span { nan: false, ..Span::ANY };
                let (of_x, of_y) = match cc {
                    Fcc::Lt => (Span { hi: below(b.hi), ..all }, Span { lo: above(a.lo), ..all }),
                    Fcc::Le => (Span { hi: b.hi, ..all }, Span { lo: a.lo, ..all }),
                    Fcc::Gt => (Span { lo: above(b.lo), ..all }, Span { hi: below(a.hi), ..all }),
                    Fcc::Ge => (Span { lo: b.lo, ..all }, Span { hi: a.hi, ..all }),
                    Fcc::Eq => (Span { nan: false, ..b }, Span { nan: false, ..a }),
                    Fcc::Ord => (all, all),
                    _ => return,
                };
                if !may_be_nan || !b.nan {
                    self.learn(x, Span { nan: may_be_nan && a.nan, ..of_x });
                }
                if !may_be_nan || !a.nan {
                    self.learn(y, Span { nan: may_be_nan && b.nan, ..of_y });
                }
            }
            _ => {}
        }
    }
}

pub fn walk<'a>(m: &'a Module, f: &'a Function, cfg: &'a Cfg, loops: Option<&Loops>, each: &mut dyn FnMut(&Sure<'a>, Block)) {
    let below = cfg.dom_children();
    let mut past: FxHashMap<Block, grows::Facts> = FxHashMap::default();
    let mut work: Vec<(Block, FxHashMap<Value, Span>)> = vec![(Function::ENTRY, FxHashMap::default())];
    while let Some((b, facts)) = work.pop() {
        let mut s = Sure { m, cfg, f, facts };
        if let [p] = cfg.preds[b][..]
            && let Term::Br { cond, then, els, .. } = f.blocks[p].term
            && then.block != els.block
        {
            s.holds(cond, then.block == b);
        }
        let own = loops.and_then(|all| all.loops.iter().find(|l| l.header == b)).and_then(|l| grows::held(&s, cfg, l));
        let mut told = past.remove(&b).unwrap_or_default();
        if let Some(own) = own {
            told.extend(own.at_head);
            past.extend(own.past);
        }
        told.into_iter().for_each(|(v, now)| s.learn(v, now));
        each(&s, b);
        work.extend(below[b].iter().map(|c| (*c, s.facts.clone())));
    }
}

pub fn answer_what_is_sure(m: &Module, f: &mut Function) {
    let mut found = vec![];
    walk(m, f, &Cfg::compute(f), None, &mut |s, b| {
        for i in &s.f.blocks[b].insts {
            if let Inst::Fcmp(cc, x, y) = s.f.insts[*i].op
                && s.f.ty(x) == Type::F32
                && let Some(is) = s.answer(cc, x, y)
            {
                found.push((*i, is));
            }
        }
    });
    found.into_iter().for_each(|(i, is)| f.insts[i].op = Inst::Iconst(Type::B1, is as i64));
}

#[derive(Default)]
pub struct Whole {
    pub words: FxHashSet<InstId>,
    pub at_most: FxHashSet<InstId>,
    pub numbers: FxHashSet<InstId>,
}

#[derive(Clone, Copy)]
pub struct Fit {
    pub signed: bool,
    pub is_proven: bool,
    pub is_below: bool,
    pub is_number: bool,
}

impl Whole {
    pub fn fit(&self, i: InstId, o: CastOp) -> Fit {
        Fit { signed: o == CastOp::FpToSi, is_proven: self.words.contains(&i), is_below: self.at_most.contains(&i), is_number: self.numbers.contains(&i) }
    }
}

fn asked_at_the_end(m: &Module, f: &Function, t: Target) -> Option<Vec<Value>> {
    let b = &f.blocks[t.block];
    let is_const = |v: &Value| f.def_inst(*v).is_some_and(|op| op.is_const());
    let fails = |op: &Inst| matches!(op, Inst::Call(Callee::Func(g), _) if [TROUBLE, DROP].contains(&&m.decls[*g].name[..]));
    let Term::Ret(l) = b.term else { return None };
    let mut asked = f.vals[t.args].to_vec();
    let mut is_told = false;
    for i in &b.insts {
        let op = &f.insts[*i].op;
        is_told |= fails(op);
        if !op.is_pure() && !fails(op) {
            return None;
        }
        f.operands(op, |v| asked.push(v));
    }
    asked.extend(&f.vals[l]);
    asked.retain(|v| !is_const(v));
    (is_told || asked.is_empty()).then_some(asked)
}

fn may_go_first(m: &Module, op: &Inst) -> bool {
    op.is_pure() || matches!(op, Inst::Load(..)) || matches!(op, Inst::Call(Callee::Func(g), _) if m.decls[*g].attrs.pure_)
}

fn past_the_check(m: &Module, f: &Function, b: Block) -> Option<(Vec<(Value, bool)>, FxHashSet<InstId>)> {
    let block = &f.blocks[b];
    let noted = |i: &InstId| match f.insts[*i].op {
        Inst::Call(Callee::Func(g), args) if m.decls[g].name == BAD => Some((f.vals[args][0], false)),
        _ => None,
    };
    let mut told: Vec<(Value, bool)> = block.insts.iter().filter_map(noted).collect();
    let mut open: Vec<Value> = told.iter().map(|t| t.0).collect();
    if let Term::Br { cond, then, els, .. } = block.term {
        let is = match (asked_at_the_end(m, f, then), asked_at_the_end(m, f, els)) {
            (Some(asked), None) => Some((false, asked)),
            (None, Some(asked)) => Some((true, asked)),
            _ => None,
        };
        if let Some((is, asked)) = is {
            told.push((cond, is));
            open.push(cond);
            open.extend(asked);
        }
    }
    if told.is_empty() {
        return None;
    }
    let from = block.insts.iter().rposition(|i| !may_go_first(m, &f.insts[*i].op) && noted(i).is_none()).map_or(0, |k| k + 1);
    let mut free: FxHashSet<InstId> = block.insts[from..].iter().copied().collect();
    while let Some(v) = open.pop() {
        if let Def::Inst(i, _) = f.values[v].def
            && free.remove(&i)
        {
            f.operands(&f.insts[i].op, |x| open.push(x));
        }
    }
    Some((told, free))
}

pub fn whole(m: &Module, f: &Function, unfit: Unfit) -> Whole {
    let mut found = Whole::default();
    if !f.insts.iter().any(|i| matches!(i.op, Inst::Cast(CastOp::FpToSi | CastOp::FpToUi, ..))) {
        return found;
    }
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    let users = Users::new(f);
    let needs = Needs::new(f, &cfg, unfit);
    walk(m, f, &cfg, Some(&loops), &mut |s, b| {
        let past = past_the_check(m, f, b).map(|(told, free)| {
            let mut later = s.again();
            told.into_iter().for_each(|(cond, is)| later.holds(cond, is));
            (later, free)
        });
        for i in &f.blocks[b].insts {
            let Inst::Cast(o @ (CastOp::FpToSi | CastOp::FpToUi), _, x) = f.insts[*i].op else { continue };
            let s = past.as_ref().filter(|p| p.1.contains(i)).map_or(s, |p| &p.0);
            let signed = o == CastOp::FpToSi;
            let of = Some(s.of(x, floats::DEPTH)).filter(|of| crate::known::is_a_word(*of, signed)).unwrap_or_else(|| needs.of(s, b, *i, x));
            if crate::known::is_a_word(of, signed) {
                found.words.insert(*i);
                continue;
            }
            if of.hi < if signed { 2147483648.0 } else { 4294967296.0 } {
                found.at_most.insert(*i);
            }
            if signed && (!of.nan || odd::is_lost_where_it_is_odd(f, &users, *i, x)) {
                found.numbers.insert(*i);
            }
        }
    });
    found
}

fn least_float(k: u64) -> f32 {
    let x = k as f32;
    if (x as u64) < k { x.next_up() } else { x }
}

pub fn ask_before_the_sum(f: &mut Function) {
    let sum = |f: &Function, r: Value| match f.def_inst(r) {
        Some(Inst::Bin(BinOp::Add, a, k)) if f.ty(r) == Type::I32 => Some((a, f.as_iconst(k)? as i32)),
        _ => None,
    };
    let signed = |f: &Function, both: Value| {
        let Some(Inst::Bin(BinOp::And, x, y)) = f.def_inst(both) else { return None };
        [(x, y), (y, x)].into_iter().find_map(|(x, y)| {
            let (Some(Inst::Bin(BinOp::Xor, a, r)), Some(Inst::Bin(BinOp::Xor, p, q))) = (f.def_inst(x), f.def_inst(y)) else { return None };
            [(a, r), (r, a)].into_iter().find_map(|(a, r)| {
                let (from, k) = sum(f, r)?;
                let is_other = |v: Value, w: Value| v == r && f.as_iconst(w).is_some_and(|x| x as i32 == k);
                (from == a && k > 0 && (is_other(p, q) || is_other(q, p))).then_some((a, k))
            })
        })
    };
    for b in f.blocks.ids() {
        let mut k = 0;
        while let Some(&i) = f.blocks[b].insts.get(k) {
            k += 1;
            let Inst::Cmp(cc, x, y) = f.insts[i].op else { continue };
            let (a, by, is_signed) = match cc {
                Cc::Ult if let Some((a, by)) = sum(f, x).filter(|s| s.0 == y && s.1 != 0) => (a, by as u32 as u64, false),
                Cc::Slt if f.as_iconst(y) == Some(0) && let Some((a, by)) = signed(f, x) => (a, by as u64, true),
                _ => continue,
            };
            let least = (if is_signed { 1u64 << 31 } else { 1 << 32 }) - by;
            let from = match f.def_inst(a) {
                Some(Inst::Cast(CastOp::FpToSi, _, v)) if is_signed => Some(v),
                Some(Inst::Cast(CastOp::FpToUi, _, v)) if !is_signed => Some(v),
                _ => None,
            }.filter(|v| f.ty(*v) == Type::F32);
            let (made, ty) = if from.is_some() { (Inst::Fconst(Type::F32, least_float(least).to_bits() as u64), Type::F32) } else { (Inst::Iconst(Type::I32, (least - 1) as u32 as i32 as i64), Type::I32) };
            let made = f.make_inst(made, &[ty], f.spans[i]);
            let limit = f.insts[made].first;
            f.insts[i].op = match from {
                Some(v) => Inst::Fcmp(Fcc::Ge, v, limit),
                None => Inst::Cmp(if is_signed { Cc::Slt } else { Cc::Ult }, limit, a),
            };
            f.blocks[b].insts.insert(k - 1, made);
            k += 1;
        }
    }
}
