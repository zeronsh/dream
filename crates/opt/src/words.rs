use crate::edit::rename_all;
use crate::loops::edit::{append, for_targets};
use crate::pm::{Body, Change, Pass};
use dream_base::{BitSet, FxHashMap, Span};
use dream_ir::*;

pub const WIDEN_WORDS: Pass = Pass { name: "widen-words", run: widen };
pub const FORGET_EXACT: Pass = Pass { name: "forget-exact", run: forget };
pub const NARROW_WORDS: Pass = Pass { name: "narrow-words", run: narrow };

fn exact(f: &Function, v: Value) -> Option<Value> {
    match f.def_inst(v) {
        Some(Inst::Cast(CastOp::Exact, _, x)) => Some(x),
        _ => None,
    }
}

fn forget(b: &mut Body) -> Change {
    let mut changed = false;
    for node in b.f.insts.iter_mut() {
        if let Inst::Cast(op @ CastOp::Exact, ..) = &mut node.op {
            *op = CastOp::Trunc;
            changed = true;
        }
    }
    Change::insts(changed)
}

fn incoming(f: &Function, mut each: impl FnMut(Block, Value, Value)) {
    for b in f.blocks.ids() {
        if matches!(f.blocks[b].term, Term::Invoke { .. }) {
            continue;
        }
        f.successors(b, |t| {
            for (p, a) in f.blocks[t.block].params.iter().zip(&f.vals[t.args]) {
                each(b, *p, *a);
            }
        });
    }
}

fn wide_params(f: &Function) -> BitSet {
    let mut barred = BitSet::new(f.values.len());
    f.blocks[Function::ENTRY].params.iter().for_each(|p| _ = barred.insert(p.0 as usize));
    for b in f.blocks.ids() {
        if let Term::Invoke { ok, err, .. } = f.blocks[b].term {
            [ok, err].iter().flat_map(|t| &f.blocks[t.block].params).for_each(|p| _ = barred.insert(p.0 as usize));
        }
    }
    let mut wide = BitSet::new(f.values.len());
    loop {
        let mut grew = false;
        incoming(f, |_, p, a| {
            if f.ty(p) == Type::I32 && !barred.contains(p.0 as usize) && (exact(f, a).is_some() || wide.contains(a.0 as usize)) {
                grew |= wide.insert(p.0 as usize);
            }
        });
        if !grew {
            return wide;
        }
    }
}

fn give(f: &mut Function, b: Block, params: &[Vec<bool>], made: &[(Value, Value)]) {
    for_targets(f, b, |t, vals| {
        let mut args = vals[t.args].to_vec();
        for (a, other) in args.iter_mut().zip(&params[t.block.0 as usize]) {
            if *other {
                *a = made.iter().find(|w| w.0 == *a).expect("every such argument was made").1;
            }
        }
        t.args = vals.extend(args);
    });
}

fn widen(body: &mut Body) -> Change {
    if !body.f.attrs.narrow || !body.f.insts.iter().any(|i| matches!(i.op, Inst::Cast(CastOp::Exact, ..))) {
        return Change::None;
    }
    let wide = wide_params(&body.f);
    if wide.words.iter().all(|w| *w == 0) {
        return Change::None;
    }
    let f = &mut body.f;
    let mut now: Vec<Value> = f.values.ids().collect();
    let mut cuts = vec![];
    for b in f.blocks.ids() {
        for k in 0..f.blocks[b].params.len() {
            let p = f.blocks[b].params[k];
            if wide.contains(p.0 as usize) {
                f.values[p].ty = Type::I64;
                let cut = f.make_inst(Inst::Cast(CastOp::Exact, Type::I32, p), &[Type::I32], Span::NONE);
                now[p.0 as usize] = f.insts[cut].first;
                cuts.push((b, cut));
            }
        }
    }
    let blocks: Vec<Block> = f.blocks.ids().collect();
    rename_all(f, blocks.iter().copied(), &now);
    for (b, cut) in cuts.into_iter().rev() {
        f.blocks[b].insts.insert(0, cut);
    }
    for b in blocks {
        let mut to_widen = vec![];
        f.successors(b, |t| {
            let params = &f.blocks[t.block].params;
            to_widen.extend(params.iter().zip(&f.vals[t.args]).filter(|(p, _)| wide.contains(p.0 as usize)).map(|(_, a)| *a));
        });
        if to_widen.is_empty() {
            continue;
        }
        to_widen.sort_unstable_by_key(|v| v.0);
        to_widen.dedup();
        let widened: Vec<(Value, Value)> = to_widen
            .into_iter()
            .map(|v| {
                let op = match (exact(f, v), f.as_iconst(v)) {
                    (Some(x), _) => return (v, x),
                    (_, Some(k)) => Inst::Iconst(Type::I64, k as u32 as i64),
                    _ => Inst::Cast(CastOp::Zext, Type::I64, v),
                };
                (v, append(f, b, op, Span::NONE))
            })
            .collect();
        let params: Vec<Vec<bool>> = f.blocks.iter().map(|d| d.params.iter().map(|p| wide.contains(p.0 as usize)).collect()).collect();
        give(f, b, &params, &widened);
    }
    Change::Insts
}

fn low_half_suffices(op: &Inst, f: &Function) -> bool {
    use BinOp::*;
    match *op {
        Inst::Bin(Add | Sub | Mul | And | Or | Xor, ..) | Inst::Select(..) => true,
        Inst::Bin(Shl, _, by) => f.as_iconst(by).is_some_and(|by| (0..32).contains(&by)),
        Inst::Cast(CastOp::Zext | CastOp::Sext, _, x) => f.ty(x) != Type::B1,
        _ => false,
    }
}

fn read_by_halves(f: &Function) -> BitSet {
    let mut low = BitSet::new(f.values.len());
    let mut barred: Vec<Value> = f.blocks[Function::ENTRY].params.clone();
    let mut incomes: FxHashMap<Value, Vec<Value>> = FxHashMap::default();
    for b in f.blocks.ids() {
        let of_insts = f.blocks[b].insts.iter().filter(|i| low_half_suffices(&f.insts[**i].op, f)).map(|i| f.insts[*i].first);
        for v in f.blocks[b].params.iter().copied().chain(of_insts) {
            if f.ty(v) == Type::I64 {
                low.insert(v.0 as usize);
            }
        }
        if let Term::Invoke { ok, err, .. } = f.blocks[b].term {
            barred.extend([ok, err].iter().flat_map(|t| &f.blocks[t.block].params));
        }
    }
    barred.iter().for_each(|v| low.remove(v.0 as usize));
    let mut whole: Vec<Value> = vec![];
    for b in f.blocks.ids() {
        for &i in &f.blocks[b].insts {
            let node = &f.insts[i];
            if !matches!(node.op, Inst::Cast(CastOp::Trunc, ..)) && !(node.count == 1 && low.contains(node.first.0 as usize)) {
                f.operands(&node.op, |v| whole.push(v));
            }
        }
        if !matches!(f.blocks[b].term, Term::Jump(_) | Term::Br { .. }) {
            f.term_operands(&f.blocks[b].term, |v| whole.push(v));
        }
    }
    incoming(f, |_, p, a| if low.contains(p.0 as usize) { incomes.entry(p).or_default().push(a) } else { whole.push(a) });
    while let Some(v) = whole.pop() {
        if !low.contains(v.0 as usize) {
            continue;
        }
        low.remove(v.0 as usize);
        match f.def_inst(v) {
            Some(op) => f.operands(&op, |v| whole.push(v)),
            None => whole.extend(incomes.remove(&v).into_iter().flatten()),
        }
    }
    low
}

struct Halves<'a> {
    f: &'a mut Function,
    low: BitSet,
    now: Vec<Value>,
}

impl Halves<'_> {
    fn half(&mut self, v: Value, before: &mut Vec<InstId>) -> Value {
        if self.low.contains(v.0 as usize) || self.f.ty(v) != Type::I64 {
            return v;
        }
        let op = match self.f.as_iconst(v) {
            Some(k) => Inst::Iconst(Type::I32, k as i32 as i64),
            None => Inst::Cast(CastOp::Trunc, Type::I32, v),
        };
        let made = self.f.make_inst(op, &[Type::I32], Span::NONE);
        before.push(made);
        self.now.push(self.f.insts[made].first);
        self.f.insts[made].first
    }
    fn inst(&mut self, i: InstId, before: &mut Vec<InstId>) {
        let node = self.f.insts[i];
        if node.count != 1 {
            return;
        }
        let halved = self.low.contains(node.first.0 as usize);
        match node.op {
            Inst::Cast(CastOp::Trunc, Type::I32, x) if self.low.contains(x.0 as usize) => self.now[node.first.0 as usize] = x,
            Inst::Cast(_, _, x) if halved && self.f.ty(x) == Type::I32 => self.now[node.first.0 as usize] = x,
            Inst::Cast(op, _, x) if halved => self.f.insts[i].op = Inst::Cast(op, Type::I32, x),
            Inst::Bin(op, x, y) if halved => self.f.insts[i].op = Inst::Bin(op, self.half(x, before), self.half(y, before)),
            Inst::Select(c, x, y) if halved => self.f.insts[i].op = Inst::Select(c, self.half(x, before), self.half(y, before)),
            _ => {}
        }
    }
}

fn narrow(body: &mut Body) -> Change {
    if !body.f.attrs.narrow {
        return Change::None;
    }
    let low = read_by_halves(&body.f);
    if low.words.iter().all(|w| *w == 0) {
        return Change::None;
    }
    let f = &mut body.f;
    for v in f.values.ids().filter(|v| low.contains(v.0 as usize)) {
        f.values[v].ty = Type::I32;
    }
    let now = f.values.ids().collect();
    let blocks: Vec<Block> = f.blocks.ids().collect();
    let params: Vec<Vec<bool>> = f.blocks.iter().map(|d| d.params.iter().map(|p| low.contains(p.0 as usize)).collect()).collect();
    let mut h = Halves { f, low, now };
    for &b in &blocks {
        let old = std::mem::take(&mut h.f.blocks[b].insts);
        let mut insts = Vec::with_capacity(old.len());
        for i in old {
            h.inst(i, &mut insts);
            insts.push(i);
        }
        let mut to_halve = vec![];
        h.f.successors(b, |t| {
            let taken = params[t.block.0 as usize].iter().zip(&h.f.vals[t.args]);
            to_halve.extend(taken.filter(|(halved, _)| **halved).map(|(_, a)| *a));
        });
        to_halve.sort_unstable_by_key(|v| v.0);
        to_halve.dedup();
        let halves: Vec<(Value, Value)> = to_halve.into_iter().map(|v| (v, h.half(v, &mut insts))).collect();
        give(h.f, b, &params, &halves);
        h.f.blocks[b].insts = insts;
    }
    let Halves { f, mut now, .. } = h;
    for k in 0..now.len() {
        while now[now[k].0 as usize] != now[k] {
            now[k] = now[now[k].0 as usize];
        }
    }
    rename_all(f, blocks.iter().copied(), &now);
    for b in blocks {
        let block = &mut f.blocks[b];
        block.insts.retain(|i| f.insts[*i].count != 1 || now[f.insts[*i].first.0 as usize] == f.insts[*i].first);
    }
    Change::Insts
}
