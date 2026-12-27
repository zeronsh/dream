use crate::dce::drop_facts;
use crate::edit::rename_all;
use crate::loops::edit::{append, for_targets};
use crate::loops::poly::{Fac, Poly};
use crate::loops::scev::{Fact, Nest, Scev};
use crate::pm::{Body, Change, Pass};
use crate::ranges;
use dream_base::{BitSet, FxHashMap, Span};
use dream_ir::cfg::LoopId;
use dream_ir::*;

pub const WIDEN_WORDS: Pass = Pass { name: "widen-words", run: widen };
pub const FORGET_EXACT: Pass = Pass { name: "forget-exact", run: forget };
pub const NARROW_WORDS: Pass = Pass { name: "narrow-words", run: |b| narrow(b, &BitSet::new(0)) };
pub const SHORTEN_WORDS: Pass = Pass { name: "shorten-words", run: shorten };
pub const COUNT_IN_WORDS: Pass = Pass { name: "count-in-words", run: count_in_words };

pub const ONLY_NARROW: [&str; 4] = [WIDEN_WORDS.name, FORGET_EXACT.name, NARROW_WORDS.name, SHORTEN_WORDS.name];

const WORD: i128 = 1 << 32;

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

fn read_whole(f: &Function) -> BitSet {
    let mut whole = BitSet::new(f.values.len());
    let mut work = vec![];
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        if let op @ (Inst::Cmp(..) | Inst::Bin(BinOp::LShr | BinOp::UDiv | BinOp::URem | BinOp::UMin | BinOp::UMax, ..)) = f.insts[*i].op {
            f.operands(&op, |v| work.push(v));
        }
    }
    while let Some(v) = work.pop() {
        if !whole.insert(v.0 as usize) {
            continue;
        }
        match f.def_inst(v) {
            Some(Inst::Cast(CastOp::Zext, _, x)) => work.push(x),
            Some(Inst::Bin(BinOp::Sub, x, y)) => work.extend([x, y]),
            _ => {}
        }
    }
    whole
}

fn fits_a_word(f: &mut Function, v: Value, limit: &mut Option<Value>) -> Vec<InstId> {
    let mut made = vec![];
    let limit = *limit.get_or_insert_with(|| {
        let i = f.make_inst(Inst::Iconst(Type::I64, WORD as i64), &[Type::I64], Span::NONE);
        made.push(i);
        f.insts[i].first
    });
    let fits = f.make_inst(Inst::Cmp(Cc::Ult, v, limit), &[Type::B1], Span::NONE);
    let known = f.make_inst(Inst::Assume(f.insts[fits].first), &[], Span::NONE);
    made.extend([fits, known]);
    made
}

fn keep_what_fits(f: &mut Function) -> bool {
    let mut compared = vec![];
    let mut known = vec![];
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        match f.insts[*i].op {
            Inst::Cmp(_, x, y) if f.ty(x) == Type::I32 => compared.extend([x, y].into_iter().filter(|v| exact(f, *v).is_some_and(|x| matches!(f.def_inst(x), Some(Inst::Bin(..)))))),
            Inst::Assume(c) => match f.def_inst(c) {
                Some(Inst::Cmp(Cc::Ult, x, limit)) if f.as_iconst(limit) == Some(WORD as i64) => known.push(x),
                _ => {}
            },
            _ => {}
        }
    }
    compared.retain(|v| !known.contains(&exact(f, *v).unwrap()));
    compared.sort_unstable();
    compared.dedup();
    if compared.is_empty() {
        return false;
    }
    for b in f.blocks.ids() {
        let mut limit = None;
        let mut k = 0;
        while let Some(&i) = f.blocks[b].insts.get(k) {
            k += 1;
            if f.insts[i].count == 1 && compared.binary_search(&f.insts[i].first).is_ok() {
                let whole = exact(f, f.insts[i].first).unwrap();
                let made = fits_a_word(f, whole, &mut limit);
                let more = made.len();
                f.blocks[b].insts.splice(k - 1..k - 1, made);
                k += more;
            }
        }
    }
    true
}

fn widen(body: &mut Body) -> Change {
    if !body.f.insts.iter().any(|i| matches!(i.op, Inst::Cast(CastOp::Exact, ..))) {
        return Change::None;
    }
    let kept = keep_what_fits(&mut body.f);
    let wide = wide_params(&body.f);
    if wide.words.iter().all(|w| *w == 0) {
        return Change::insts(kept);
    }
    let f = &mut body.f;
    let whole = read_whole(f);
    let mut now: Vec<Value> = f.values.ids().collect();
    let mut cuts = vec![];
    for b in f.blocks.ids() {
        let mut limit = None;
        for k in 0..f.blocks[b].params.len() {
            let p = f.blocks[b].params[k];
            if wide.contains(p.0 as usize) {
                f.values[p].ty = Type::I64;
                let cut = f.make_inst(Inst::Cast(CastOp::Exact, Type::I32, p), &[Type::I32], Span::NONE);
                now[p.0 as usize] = f.insts[cut].first;
                let mut made = if whole.contains(p.0 as usize) { fits_a_word(f, p, &mut limit) } else { vec![] };
                made.push(cut);
                cuts.push((b, made));
            }
        }
    }
    let blocks: Vec<Block> = f.blocks.ids().collect();
    rename_all(f, blocks.iter().copied(), &now);
    for (b, made) in cuts.into_iter().rev() {
        f.blocks[b].insts.splice(0..0, made);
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

fn low_half_suffices(op: &Inst, f: &Function, below: &BitSet) -> bool {
    use BinOp::*;
    let below = |v: Value| below.contains(v.0 as usize);
    match *op {
        Inst::Bin(UMin | UMax | UDiv | URem, x, y) => below(x) && below(y),
        Inst::Bin(LShr, x, by) => below(x) && f.as_iconst(by).is_some_and(|by| (0..32).contains(&by)),
        Inst::Bin(Add | Sub | Mul | And | Or | Xor, ..) | Inst::Select(..) => true,
        Inst::Bin(Shl, _, by) => f.as_iconst(by).is_some_and(|by| (0..32).contains(&by)),
        Inst::Cast(CastOp::Zext | CastOp::Sext, ..) => true,
        _ => false,
    }
}

fn compares_halves(node: &InstNode, f: &Function, below: &BitSet) -> bool {
    let below = |v: Value| below.contains(v.0 as usize);
    matches!(node.op, Inst::Cmp(_, x, y) if f.ty(x) == Type::I64 && (below(x) && below(y) || below(node.first)))
}

fn read_by_halves(f: &Function, below: &BitSet) -> BitSet {
    let mut low = BitSet::new(f.values.len());
    let mut barred: Vec<Value> = f.blocks[Function::ENTRY].params.clone();
    let mut incomes: FxHashMap<Value, Vec<Value>> = FxHashMap::default();
    for b in f.blocks.ids() {
        let of_insts = f.blocks[b].insts.iter().filter(|i| low_half_suffices(&f.insts[**i].op, f, below)).map(|i| f.insts[*i].first);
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
            match node.op {
                Inst::Cast(CastOp::Trunc, ..) => {}
                Inst::Addr { base, .. } if !below.words.is_empty() => whole.push(base),
                Inst::Cast(CastOp::SiToFp | CastOp::UiToFp, _, x) if below.contains(x.0 as usize) => {}
                _ if compares_halves(node, f, below) => {}
                _ if node.count == 1 && low.contains(node.first.0 as usize) => {}
                op => f.operands(&op, |v| whole.push(v)),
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
    below: &'a BitSet,
    low: BitSet,
    now: Vec<Value>,
}

impl Halves<'_> {
    fn half(&mut self, v: Value, before: &mut Vec<InstId>) -> Value {
        if self.low.contains(v.0 as usize) || self.f.ty(v) != Type::I64 {
            return v;
        }
        let op = match self.f.def_inst(v) {
            Some(Inst::Iconst(_, k)) => Inst::Iconst(Type::I32, k as i32 as i64),
            Some(Inst::Cast(CastOp::Zext | CastOp::Sext, _, x)) if self.f.ty(x) == Type::I32 => return x,
            _ => Inst::Cast(CastOp::Trunc, Type::I32, v),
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
            Inst::Addr { base, index, scale, disp } if self.low.contains(index.0 as usize) => {
                let is_exact = !self.f.attrs.near || self.below.contains(index.0 as usize);
                let made = self.f.make_inst(Inst::Cast(if is_exact { CastOp::Zext } else { CastOp::Sext }, Type::I64, index), &[Type::I64], Span::NONE);
                let index = self.f.insts[made].first;
                self.now.push(index);
                before.push(made);
                self.f.insts[i].op = Inst::Addr { base, index, scale, disp };
            }
            Inst::Cmp(cc, x, y) if self.low.contains(x.0 as usize) || self.low.contains(y.0 as usize) => {
                self.f.insts[i].op = Inst::Cmp(cc.unsigned(), self.half(x, before), self.half(y, before));
            }
            Inst::Cast(CastOp::SiToFp | CastOp::UiToFp, to, x) if self.low.contains(x.0 as usize) => self.f.insts[i].op = Inst::Cast(CastOp::UiToFp, to, x),
            Inst::Cast(CastOp::Trunc, Type::I32, x) if self.low.contains(x.0 as usize) => self.now[node.first.0 as usize] = x,
            Inst::Cast(_, _, x) if halved && self.f.ty(x) == Type::I32 => self.now[node.first.0 as usize] = x,
            Inst::Cast(op, _, x) if halved => self.f.insts[i].op = Inst::Cast(op, Type::I32, x),
            Inst::Bin(op, x, y) if halved => self.f.insts[i].op = Inst::Bin(op, self.half(x, before), self.half(y, before)),
            Inst::Select(c, x, y) if halved => self.f.insts[i].op = Inst::Select(c, self.half(x, before), self.half(y, before)),
            _ => {}
        }
    }
}

fn narrow(body: &mut Body, below: &BitSet) -> Change {
    let low = read_by_halves(&body.f, below);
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
    let mut h = Halves { f, below, low, now };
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

fn shorten(body: &mut Body) -> Change {
    let (tidied, highest) = ranges::run_and_tell_highest(body);
    body.invalidate(tidied);
    let (cfg, loops) = (body.cfg(), body.loops());
    let below = below_a_word(&body.f, &Nest::with(&body.f, cfg, loops, Default::default()), &highest);
    let without_facts = drop_facts(body);
    narrow(body, &below).max(without_facts).max(tidied)
}

fn below_a_word(f: &Function, n: &Nest, highest: &[u64]) -> BitSet {
    let mut below = BitSet::new(f.values.len());
    let mut s = Scev::new(f, n);
    for &b in &n.cfg.rpo {
        let mut known: Option<Vec<Fact>> = None;
        let mut look = |s: &mut Scev, v: Value, known: &mut Option<Vec<Fact>>| {
            if f.ty(v) == Type::I64 && (highest.get(v.0 as usize).is_some_and(|h| (*h as i128) < WORD) || s.range(v, false).1 < WORD || stays_below(s, b, known, &below, v)) {
                below.insert(v.0 as usize);
            }
        };
        f.blocks[b].params.iter().for_each(|p| look(&mut s, *p, &mut known));
        for i in &f.blocks[b].insts {
            let node = &f.insts[*i];
            if node.count == 1 {
                look(&mut s, node.first, &mut known);
            }
            if let Inst::Check(c, _) | Inst::Assume(c) = node.op {
                let known = known.get_or_insert_with(|| s.known_where_starts(b));
                s.learn(c, true, known, 0);
            }
        }
    }
    for l in n.loops.loops.ids() {
        if let Some(c) = ends_within_a_word(&mut s, l) {
            below.insert(c.0 as usize);
        }
        for v in counts_below_a_word(&mut s, l, &below) {
            below.insert(v.0 as usize);
        }
    }
    below
}

fn counts_below_a_word(s: &mut Scev, l: LoopId, below: &BitSet) -> Vec<Value> {
    let f = s.f;
    let Some(shape) = s.n.shape[l].clone() else { return vec![] };
    s.focus(l);
    let mut found = vec![];
    for (at, _) in &shape.exits {
        let Term::Br { cond, then, els, .. } = f.blocks[*at].term else { continue };
        let blocks = &s.n.loops.loops[l].blocks;
        let stays = [then, els].map(|t| blocks.contains(&t.block));
        let (count, end) = match f.def_inst(cond) {
            Some(Inst::Cmp(Cc::Ult, x, y)) if stays == [true, false] => (x, y),
            Some(Inst::Cmp(Cc::Ugt, x, y)) if stays == [true, false] => (y, x),
            Some(Inst::Cmp(Cc::Uge, x, y)) if stays == [false, true] => (x, y),
            Some(Inst::Cmp(Cc::Ule, x, y)) if stays == [false, true] => (y, x),
            _ => continue,
        };
        if f.ty(count) != Type::I64 || !s.n.cfg.dominates(*at, shape.latch) {
            continue;
        }
        let ends = s.poly(end);
        if !s.n.invariant(l, &ends) || most_left(s, l, end, below) >= WORD {
            continue;
        }
        let is_step = |v: Value, p: Value| matches!(f.def_inst(v), Some(Inst::Bin(BinOp::Add, x, k)) if x == p && f.as_iconst(k) == Some(1));
        let params = &f.blocks[shape.header].params;
        let mut nexts = vec![];
        f.successors(shape.latch, |t| {
            if t.block == shape.header {
                nexts = f.vals[t.args].to_vec();
            }
        });
        let mut firsts = vec![];
        f.successors(shape.pre, |t| {
            if t.block == shape.header {
                firsts = f.vals[t.args].to_vec();
            }
        });
        let Some(k) = (0..params.len().min(nexts.len()).min(firsts.len())).find(|k| is_step(nexts[*k], params[*k]) && [params[*k], nexts[*k]].contains(&count)) else { continue };
        if f.as_iconst(firsts[k]).is_some_and(|k| (0..WORD as i64 - 1).contains(&k)) {
            found.extend([params[k], cond]);
            let Def::Inst(i, _) = f.values[nexts[k]].def else { unreachable!() };
            let is_behind = |b: &Block| f.blocks[*b].insts.contains(&i) && b != at && s.n.cfg.dominates(*at, *b);
            if count == nexts[k] || blocks.iter().any(is_behind) {
                found.push(nexts[k]);
            }
        }
    }
    found
}

fn stays_below(s: &mut Scev, b: Block, known: &mut Option<Vec<Fact>>, below: &BitSet, v: Value) -> bool {
    let below = |v: Value| below.contains(v.0 as usize);
    match s.f.def_inst(v) {
        Some(Inst::Bin(BinOp::And | BinOp::UMin, x, y)) => below(x) || below(y),
        Some(Inst::Bin(BinOp::LShr | BinOp::UDiv | BinOp::URem, x, _)) => below(x),
        Some(Inst::Bin(BinOp::Sub, x, y)) => {
            below(x) && known.get_or_insert_with(|| s.known_where_starts(b)).iter().any(|k| matches!(k.cc, Cc::Ult | Cc::Ule | Cc::Eq) && (k.a, k.b) == (y, x) || matches!(k.cc, Cc::Ugt | Cc::Uge) && (k.a, k.b) == (x, y))
        }
        _ => false,
    }
}

fn ends_within_a_word(s: &mut Scev, l: LoopId) -> Option<Value> {
    let shape = s.n.shape[l].clone()?;
    let Term::Br { cond, .. } = s.f.blocks[shape.latch].term else { return None };
    let Some(Inst::Cmp(Cc::Eq | Cc::Ne, x, y)) = s.f.def_inst(cond) else { return None };
    s.focus(l);
    let (px, py) = (s.poly(x), s.poly(y));
    let (next, end) = if s.n.invariant(l, &py) { (px, py) } else { (py, px) };
    let (start, step) = next.split_iter(l)?;
    let step = step.as_const().filter(|d| (1..WORD as i64).contains(d) && d.count_ones() == 1)?;
    let left = end.sub(&start.plus(-step))?;
    let alone = match (left.terms(), left.c) {
        ([m], 0) if m.k == 1 && m.b == Fac::ONE => m.a.value(),
        _ => None,
    };
    let range = s.poly_range(&left, false);
    let most = alone.map_or(range.1, |v| most_left(s, l, v, &BitSet::new(0)));
    let whole = left.divisible(step) || alone.is_some_and(|v| multiple(s.f, v, step));
    let runs = range.0 > 0 || s.prove(l, Cc::Ne, &left, &Poly::konst(0)) || alone.is_some_and(|v| some_left(s, l, v));
    (s.n.invariant(l, &end) && s.n.invariant(l, &start) && whole && runs && most <= WORD).then_some(cond)
}

fn most_left(s: &mut Scev, l: LoopId, v: Value, below: &BitSet) -> i128 {
    let most = |s: &mut Scev, v: Value| {
        let range = s.range(v, false).1;
        if below.contains(v.0 as usize) { range.min(WORD - 1) } else { range }
    };
    let whole = most(s, v);
    match s.f.def_inst(v) {
        Some(Inst::Bin(BinOp::And, x, _)) => whole.min(most_left(s, l, x, below)),
        Some(Inst::Bin(BinOp::Sub, x, y)) => {
            let (from, to) = (s.poly(y), s.poly(x));
            if s.prove(l, Cc::Ule, &from, &to) { whole.min(most(s, x)) } else { whole }
        }
        _ => whole,
    }
}

fn some_left(s: &mut Scev, l: LoopId, v: Value) -> bool {
    let Some(Inst::Bin(BinOp::And, x, k)) = s.f.def_inst(v) else { return false };
    let Some(least) = s.f.as_iconst(k).map(i64::wrapping_neg).filter(|k| *k > 0 && k.count_ones() == 1) else { return false };
    let x = s.poly(x);
    s.prove(l, Cc::Ule, &Poly::konst(least), &x)
}

pub fn multiple(f: &Function, v: Value, of: i64) -> bool {
    match f.def_inst(v) {
        Some(Inst::Bin(BinOp::And, _, k)) => f.as_iconst(k).is_some_and(|k| k % of == 0),
        Some(Inst::Bin(BinOp::Shl, _, k)) => f.as_iconst(k).is_some_and(|k| (0..32).contains(&k) && (1i64 << k) % of == 0),
        Some(Inst::Iconst(_, k)) => k % of == 0,
        _ => false,
    }
}

fn beyond_the_wrap(f: &Function, cc: Cc, c: Value, k: i64, whole: i64) -> Option<i64> {
    let c = f.as_iconst(c)? & (whole - 1);
    let least_wrapped = whole - k;
    let holds = match cc {
        Cc::Ult | Cc::Uge => c <= least_wrapped,
        Cc::Ule | Cc::Ugt | Cc::Eq | Cc::Ne => c < least_wrapped,
        _ => false,
    };
    holds.then_some(c)
}

fn count_in_words(body: &mut Body) -> Change {
    let f = &mut body.f;
    let from_memory = |f: &Function, v: Value| matches!(f.def_inst(v), Some(Inst::Load(..)));
    let mut found: FxHashMap<Value, (Value, i64, i64)> = FxHashMap::default();
    for d in f.blocks.iter() {
        for &i in &d.insts {
            let Inst::Bin(op @ (BinOp::Sub | BinOp::Add), x, k) = f.insts[i].op else { continue };
            let ty = f.ty(x);
            if !matches!(ty, Type::I8 | Type::I16) || !from_memory(f, x) {
                continue;
            }
            let whole = 1i64 << ty.scalar_bits();
            if let Some(k) = f.as_iconst(k).map(|k| if op == BinOp::Sub { k } else { -k } & (whole - 1)).filter(|k| *k != 0) {
                found.insert(f.insts[i].first, (x, k, whole));
            }
        }
    }
    if found.is_empty() {
        return Change::None;
    }
    let mut compared: FxHashMap<Value, u32> = FxHashMap::default();
    for d in f.blocks.iter() {
        for &i in &d.insts {
            if let Inst::Cmp(cc, x, c) = f.insts[i].op
                && let Some(&(_, k, whole)) = found.get(&x)
                && beyond_the_wrap(f, cc, c, k, whole).is_some()
            {
                *compared.entry(x).or_insert(0) += 1;
            }
        }
    }
    found.retain(|v, _| compared.contains_key(v));
    if found.is_empty() {
        return Change::None;
    }
    let mut wide: FxHashMap<Value, Value> = FxHashMap::default();
    let blocks: Vec<Block> = f.blocks.ids().collect();
    for &b in &blocks {
        let mut insts = vec![];
        for i in std::mem::take(&mut f.blocks[b].insts) {
            insts.push(i);
            let r = f.insts[i].first;
            let Some(&(x, k, _)) = found.get(&r).filter(|_| f.insts[i].count == 1) else { continue };
            let span = f.spans[i];
            let mut make = |f: &mut Function, op: Inst| {
                let j = f.make_inst(op, &[Type::I32], span);
                insts.push(j);
                f.insts[j].first
            };
            let whole = make(f, Inst::Cast(CastOp::Zext, Type::I32, x));
            let by = make(f, Inst::Iconst(Type::I32, k));
            let less = make(f, Inst::Bin(BinOp::Sub, whole, by));
            wide.insert(r, less);
        }
        f.blocks[b].insts = insts;
    }
    for &b in &blocks {
        let mut insts = vec![];
        for i in std::mem::take(&mut f.blocks[b].insts) {
            let span = f.spans[i];
            let mut make = |f: &mut Function, op: Inst, ty: Type| {
                let j = f.make_inst(op, &[ty], span);
                insts.push(j);
                f.insts[j].first
            };
            match f.insts[i].op {
                Inst::Cmp(cc, x, c) if let Some(&(_, k, whole)) = found.get(&x) => {
                    if let Some(c) = beyond_the_wrap(f, cc, c, k, whole) {
                        let c = make(f, Inst::Iconst(Type::I32, c), Type::I32);
                        f.insts[i].op = Inst::Cmp(cc, wide[&x], c);
                    }
                }
                Inst::Cast(CastOp::Zext, to @ (Type::I32 | Type::I64), x) if let Some(&(_, _, whole)) = found.get(&x) => {
                    let less = if to == Type::I64 { make(f, Inst::Cast(CastOp::Zext, to, wide[&x]), to) } else { wide[&x] };
                    let mask = make(f, Inst::Iconst(to, whole - 1), to);
                    f.insts[i].op = Inst::Bin(BinOp::And, less, mask);
                }
                _ => {}
            }
            insts.push(i);
        }
        f.blocks[b].insts = insts;
    }
    Change::Insts
}
