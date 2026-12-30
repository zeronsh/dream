use dream_base::FxHashMap;
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{BinOp, Block, Def, Function, Inst, InstId, Type, Value};

const MOST: usize = 16;
const MOST_PRODUCTS: usize = 4;
const MINUS: u32 = 1 << 31;

struct Part {
    value: Value,
    is_taken_off: bool,
}

struct Homes {
    at: FxHashMap<InstId, Block>,
    loops: Loops,
}

struct Sum<'a> {
    f: &'a Function,
    here: Block,
    home: &'a Homes,
    uses: &'a [u32],
    parts: Vec<Part>,
    fused: usize,
}

fn sum_of(op: Inst) -> Option<(Value, Value, bool)> {
    match op {
        Inst::Bin(BinOp::FAdd, a, b) => Some((a, b, false)),
        Inst::Bin(BinOp::FSub, a, b) => Some((a, b, true)),
        _ => None,
    }
}

impl Sum<'_> {
    fn made_for_this(&self, v: Value) -> Option<Inst> {
        let Def::Inst(i, _) = self.f.values[v].def else { return None };
        (self.uses[v.0 as usize] == 1 && self.home.at.get(&i) == Some(&self.here)).then(|| self.f.insts[i].op)
    }
    fn is_product(&self, v: Value) -> bool {
        let Def::Inst(i, _) = self.f.values[v].def else { return false };
        let is_as_often = |b: Block| self.home.loops.of[b] == self.home.loops.of[self.here];
        self.uses[v.0 as usize] == 1 && matches!(self.f.insts[i].op, Inst::Bin(BinOp::FMul, ..)) && self.home.at.get(&i).is_some_and(|b| is_as_often(*b))
    }
    fn take(&mut self, op: Inst, is_taken_off: bool) {
        let (a, b, is_less) = sum_of(op).unwrap();
        self.fused += (self.is_product(a) || self.is_product(b)) as usize;
        for (v, is_taken_off) in [(a, is_taken_off), (b, is_taken_off != is_less)] {
            match self.made_for_this(v).filter(|op| sum_of(*op).is_some()) {
                Some(op) => self.take(op, is_taken_off),
                None => self.parts.push(Part { value: v, is_taken_off }),
            }
        }
    }
}

fn uses(f: &Function) -> Vec<u32> {
    let mut all = vec![0; f.values.len()];
    for b in f.blocks.ids() {
        for i in &f.blocks[b].insts {
            f.operands(&f.insts[*i].op, |v| all[v.0 as usize] += 1);
        }
        f.term_operands(&f.blocks[b].term, |v| all[v.0 as usize] += 1);
    }
    all
}

fn in_one_row(f: &mut Function, b: Block, home: &Homes, uses: &[u32]) {
    let mut is_inner = vec![];
    for i in f.blocks[b].insts.clone().into_iter().rev() {
        let op = f.insts[i].op;
        let v = f.insts[i].first;
        if sum_of(op).is_none() || f.ty(v) != Type::F32 || is_inner.contains(&i) {
            continue;
        }
        let mut s = Sum { f, here: b, home, uses, parts: vec![], fused: 0 };
        s.take(op, false);
        let (mut open, mut of_this) = (vec![v], vec![]);
        while let Some(v) = open.pop() {
            let Def::Inst(i, _) = f.values[v].def else { continue };
            of_this.push(i);
            let (x, y, _) = sum_of(f.insts[i].op).unwrap();
            open.extend([x, y].into_iter().filter(|v| s.made_for_this(*v).is_some_and(|op| sum_of(op).is_some())));
        }
        is_inner.extend(of_this.iter().copied());
        let (known, parts): (Vec<&Part>, Vec<&Part>) = s.parts.iter().partition(|p| home.loops.of[b].is_none() && matches!(f.def_inst(p.value), Some(Inst::Fconst(..))));
        let (products, others): (Vec<&Part>, Vec<&Part>) = parts.into_iter().partition(|p| s.is_product(p.value));
        let Some(first) = others.iter().position(|p| !p.is_taken_off) else { continue };
        if s.parts.len() > MOST || products.len() > MOST_PRODUCTS || products.len() <= s.fused {
            continue;
        }
        let begins = others[first].value;
        let rest: Vec<(Value, bool)> = others.iter().enumerate().filter(|(k, _)| *k != first).map(|(_, p)| *p).chain(products.iter().copied()).chain(known).map(|p| (p.value, p.is_taken_off)).collect();
        let (last, before) = rest.split_last().unwrap();
        let as_op = |sum: Value, (v, is_less): (Value, bool)| Inst::Bin(if is_less { BinOp::FSub } else { BinOp::FAdd }, sum, v);
        let span = f.spans[i];
        let mut sum = begins;
        let mut made = vec![];
        for p in before {
            let n = f.make_inst(as_op(sum, *p), &[Type::F32], span);
            made.push(n);
            sum = f.insts[n].first;
        }
        f.insts[i].op = as_op(sum, *last);
        let at = f.blocks[b].insts.iter().position(|x| *x == i).unwrap();
        f.blocks[b].insts.splice(at..at, made);
        f.blocks[b].insts.retain(|x| *x == i || !of_this.contains(x));
    }
}

pub fn leave_out_nothing(f: &mut Function) {
    let mut same: FxHashMap<Value, Value> = FxHashMap::default();
    for b in Cfg::compute(f).rpo {
        for i in f.blocks[b].insts.clone() {
            f.map_operands(i, |v| same.get(&v).copied().unwrap_or(v));
            let is_nothing = |v: Value| matches!(f.def_inst(v), Some(Inst::Fconst(Type::F32, bits)) if bits as u32 & !MINUS == 0);
            let v = f.insts[i].first;
            match f.insts[i].op {
                Inst::Bin(BinOp::FMul, x, y) if f.ty(x) == Type::F32 && (is_nothing(x) || is_nothing(y)) => f.insts[i].op = Inst::Fconst(Type::F32, 0),
                Inst::Bin(BinOp::FAdd | BinOp::FSub, x, y) if f.ty(x) == Type::F32 && is_nothing(y) => _ = same.insert(v, x),
                Inst::Bin(BinOp::FAdd, x, y) if f.ty(x) == Type::F32 && is_nothing(x) => _ = same.insert(v, y),
                _ => {}
            }
        }
        f.map_term_operands(b, |v| same.get(&v).copied().unwrap_or(v));
    }
    let gone = |v: Value| same.contains_key(&v);
    let all: Vec<Vec<InstId>> = f.blocks.iter().map(|b| b.insts.iter().copied().filter(|i| !f.insts[*i].results().any(gone)).collect()).collect();
    f.blocks.iter_mut().zip(all).for_each(|(b, left)| b.insts = left);
}

pub fn add_products_to_what_is_there(f: &mut Function) {
    let uses = uses(f);
    let at = f.blocks.ids().flat_map(|b| f.blocks[b].insts.iter().map(move |i| (*i, b))).collect();
    let home = Homes { at, loops: Loops::compute(f, &Cfg::compute(f)) };
    for b in f.blocks.ids().collect::<Vec<_>>() {
        in_one_row(f, b, &home, &uses);
    }
}
