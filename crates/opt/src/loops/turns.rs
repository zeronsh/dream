use super::scev::Nest;
use super::unroll::weight;
use crate::fold;
use dream_base::FxHashMap;
use dream_ir::cfg::LoopId;
use dream_ir::*;

const COLD_SHARE: usize = 2;

#[derive(Clone, Copy, PartialEq)]
enum Known {
    Bits(u64),
    Place(GlobalId, i64),
}
use Known::{Bits, Place};

struct Turns<'a> {
    f: &'a Function,
    m: &'a Module,
    on_a_card: bool,
    values: FxHashMap<Value, Known>,
    reads: bool,
}

fn is_number(ty: Type) -> bool {
    ty.is_int() && !ty.is_vector()
}

pub fn reads_a_table(f: &Function, n: &Nest, m: &Module, l: LoopId, on_a_card: bool) -> bool {
    let is_table = |v: Value| matches!(f.def_inst(v), Some(Inst::GlobalAddr(g, _)) if !m.globals[g].writable);
    let reads = |i: &InstId| {
        let Inst::Load(ty, p, ..) = f.insts[*i].op else { return false };
        (is_number(ty) || on_a_card && ty == Type::F32) && matches!(f.def_inst(p), Some(Inst::Addr { base, .. }) if is_table(base))
    };
    n.loops.loops[l].blocks.iter().any(|b| f.blocks[*b].insts.iter().any(reads))
}

pub fn size_written_out(f: &Function, n: &Nest, m: &Module, l: LoopId, most: usize, on_a_card: bool) -> Option<usize> {
    let shape = n.shape[l].as_ref()?;
    let inside = &n.loops.loops[l].blocks;
    let mut order = inside.to_vec();
    order.sort_unstable_by_key(|b| n.cfg.order[*b]);
    let mut t = Turns { f, m, on_a_card, values: FxHashMap::default(), reads: false };
    let mut entry: Vec<Option<Known>> = vec![];
    f.successors(shape.pre, |to| {
        if to.block == shape.header {
            entry = f.vals[to.args].iter().map(|v| t.outside(*v)).collect();
        }
    });
    let mut total = 0;
    for _ in 0..most {
        let mut ways: FxHashMap<Block, Vec<Option<Known>>> = FxHashMap::default();
        ways.insert(shape.header, std::mem::take(&mut entry));
        let mut again = None;
        for &b in &order {
            let Some(params) = ways.remove(&b) else { continue };
            for (p, k) in f.blocks[b].params.iter().zip(params) {
                t.set(*p, k);
            }
            let is_cold = n.cold.contains(b.0 as usize);
            let mut size = 0;
            for &i in &f.blocks[b].insts {
                if matches!(f.insts[i].op, Inst::Call(..)) && !is_cold && !on_a_card {
                    return None;
                }
                if !t.is_free(i) {
                    size += weight(f, n.claims(f), i);
                }
            }
            total += if is_cold { size / COLD_SHARE } else { size };
            let mut go = |to: &Target| {
                let args = f.vals[to.args].iter().map(|v| t.of(*v));
                let known = if to.block == shape.header { again.get_or_insert_with(Vec::new) } else { ways.entry(to.block).or_default() };
                if known.is_empty() {
                    known.extend(args);
                } else {
                    known.iter_mut().zip(args).filter(|(k, a)| **k != *a).for_each(|(k, _)| *k = None);
                }
            };
            match &f.blocks[b].term {
                Term::Invoke { .. } if !is_cold => return None,
                Term::Br { cond, then, els, .. } => match t.bits(*cond) {
                    Some(c) => go(if c != 0 { then } else { els }),
                    None => {
                        go(then);
                        go(els);
                    }
                },
                Term::Switch { val, cases, default } if t.bits(*val).is_some() => {
                    let by = fold::sext(t.bits(*val)?, f.ty(*val).scalar_bits());
                    go(f.cases[*cases].iter().find(|(k, _)| *k == by).map_or(default, |(_, to)| to));
                }
                _ => f.successors(b, |to| go(&to)),
            }
        }
        match again {
            Some(k) => entry = k,
            None => break,
        }
    }
    t.reads.then_some(total)
}

impl Turns<'_> {
    fn set(&mut self, v: Value, k: Option<Known>) {
        match k {
            Some(k) => self.values.insert(v, k),
            None => self.values.remove(&v),
        };
    }
    fn outside(&self, v: Value) -> Option<Known> {
        match self.f.def_inst(v)? {
            Inst::Iconst(ty, k) => Some(Bits(k as u64 & fold::mask(ty.scalar_bits()))),
            Inst::GlobalAddr(g, at) => Some(Place(g, at as i64)),
            _ => None,
        }
    }
    fn of(&self, v: Value) -> Option<Known> {
        self.values.get(&v).copied().or_else(|| self.outside(v))
    }
    fn bits(&self, v: Value) -> Option<u64> {
        self.of(v).and_then(|k| if let Bits(k) = k { Some(k) } else { None })
    }
    fn is_free(&mut self, i: InstId) -> bool {
        let node = &self.f.insts[i];
        let first = node.first;
        if self.on_a_card && matches!(node.op, Inst::Load(Type::F32, ..)) {
            return self.eval(&node.op).is_some();
        }
        if first.is_none() || !is_number(self.f.ty(first)) && !self.f.ty(first).is_ptr() {
            return false;
        }
        for v in node.results() {
            self.values.remove(&v);
        }
        let known = self.eval(&node.op);
        self.set(first, known);
        if let (Inst::Ck(op, a, b), Some(_)) = (node.op, known)
            && let (Some(a), Some(b)) = (self.bits(a), self.bits(b))
            && fold::overflow(op, self.f.ty(first), a, b).1
        {
            self.values.remove(&first);
        }
        self.values.contains_key(&first) || self.is_other(&node.op)
    }
    fn is_other(&self, op: &Inst) -> bool {
        use BinOp::*;
        match *op {
            Inst::Bin(Add | Or | Xor, a, b) | Inst::Ck(CkOp::SAdd | CkOp::UAdd, a, b) => self.bits(a) == Some(0) || self.bits(b) == Some(0),
            Inst::Bin(Sub | Shl | LShr | AShr, _, b) | Inst::Ck(CkOp::SSub | CkOp::USub, _, b) => self.bits(b) == Some(0),
            Inst::Bin(Mul, a, b) | Inst::Ck(CkOp::SMul | CkOp::UMul, a, b) => self.bits(a) == Some(1) || self.bits(b) == Some(1),
            Inst::Select(c, ..) => self.bits(c).is_some(),
            _ => false,
        }
    }
    fn eval(&mut self, op: &Inst) -> Option<Known> {
        let ty = |v: Value| self.f.ty(v);
        Some(match *op {
            Inst::Iconst(ty, k) => Bits(k as u64 & fold::mask(ty.scalar_bits())),
            Inst::GlobalAddr(g, at) => Place(g, at as i64),
            Inst::Bin(BinOp::Mul | BinOp::And, a, b) if self.bits(a) == Some(0) || self.bits(b) == Some(0) => Bits(0),
            Inst::Bin(op, a, b) => Bits(fold::bin(op, ty(a), self.bits(a)?, self.bits(b)?)?),
            Inst::Ck(op, a, b) => Bits(fold::bin(op.wrapping(), ty(a), self.bits(a)?, self.bits(b)?)?),
            Inst::Un(op, a) => Bits(fold::un(op, ty(a), self.bits(a)?)?),
            Inst::Cast(op, to, a) if !ty(a).is_ptr() && !to.is_ptr() => Bits(fold::cast(op, ty(a), to, self.bits(a)?)?),
            Inst::Cmp(cc, a, b) if is_number(ty(a)) => Bits(fold::cmp(cc, ty(a), self.bits(a)?, self.bits(b)?) as u64),
            Inst::Select(c, a, b) => self.of(if self.bits(c)? != 0 { a } else { b })?,
            Inst::Addr { base, index, scale, disp } => match self.of(base)? {
                Place(g, at) => {
                    let steps = if index.is_none() { 0 } else { self.bits(index)? as i64 };
                    Place(g, at.checked_add(steps.checked_mul(scale as i64)?)?.checked_add(disp as i64)?)
                }
                Bits(_) => return None,
            },
            Inst::Load(ty, p, off, _) if is_number(ty) || self.on_a_card && ty == Type::F32 => {
                let Place(g, at) = self.of(p)? else { return None };
                let (at, n) = (usize::try_from(at.checked_add(off as i64)?).ok()?, ty.bytes() as usize);
                let table = &self.m.globals[g];
                let word = 8;
                if table.writable || at.checked_add(n)? > table.data.len() || table.relocs.iter().any(|r| (r.0 as usize) < at + n && at < r.0 as usize + word) {
                    return None;
                }
                let read = table.data[at..at + n].iter().rev().fold(0, |all, b| all << 8 | *b as u64);
                self.reads = true;
                Bits(read)
            }
            _ => return None,
        })
    }
}
