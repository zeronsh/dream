use crate::Count;
use crate::beforehand::asked_beforehand;
use crate::places::{Places, Root};
use dream_base::{FxHashMap, FxHashSet};
use dream_ir::cfg::Cfg;
use dream_ir::{BinOp, Block, Builder, Callee, CastOp, Cc, Def, Function, Hint, Inst, InstId, Mem, Module, Target, Term, Type, Value};

#[derive(Clone, Copy)]
struct Test {
    cond: Value,
    bad: bool,
    fail: Block,
    level: u32,
}

#[derive(Clone, Copy)]
enum Item {
    Do(InstId, u32),
    Ask(Test),
}

struct Atoms {
    of: FxHashMap<Value, u64>,
    lengths: u64,
    known: FxHashMap<Atom, u32>,
    linked: Vec<u64>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Atom {
    Memory(Root),
    Own(Value),
}

impl Atoms {
    fn find(f: &Function, places: &Places) -> Atoms {
        let mut atoms = Atoms { of: FxHashMap::default(), lengths: 0, known: FxHashMap::default(), linked: vec![] };
        let given = |k: &u32| f.ty(f.blocks[Function::ENTRY].params[*k as usize]).is_ptr();
        let all: Vec<u32> = (0..f.sig.params.len() as u32).filter(given).collect();
        let is_laid_out = |k: &u32| f.sig.params[*k as usize].deref > 0;
        let some = all.iter().any(is_laid_out);
        for k in all.iter().filter(|k| !some || is_laid_out(k)) {
            atoms.lengths |= atoms.one(Atom::Memory(Root::Param(*k)));
        }
        atoms.link(f, places);
        atoms
    }
    fn of_load(&mut self, f: &Function, places: &Places, p: Value, bytes: u32) -> u64 {
        let near = self.of(f, places, p);
        let is_param = |r: &Root| matches!(r, Root::Param(_));
        if near == 0 || places.of[p].roots.is_empty() || !places.of[p].roots.iter().all(is_param) && !is_sure(f, p, bytes) { u64::MAX } else { near | self.lengths }
    }
    fn link(&mut self, f: &Function, places: &Places) {
        for b in f.blocks.ids() {
            if let Term::Br { cond, .. } = f.blocks[b].term {
                let all = self.of(f, places, cond);
                self.linked.push(all);
            }
            f.successors(b, |t| {
                for (p, a) in f.blocks[t.block].params.iter().zip(&f.vals[t.args]) {
                    let all = self.of(f, places, *p) | self.of(f, places, *a);
                    self.linked.push(all);
                }
            });
        }
        self.linked.retain(|all| all.count_ones() > 1);
        self.linked.sort();
        self.linked.dedup();
    }
    fn one(&mut self, a: Atom) -> u64 {
        let n = self.known.len() as u32;
        1 << (*self.known.entry(a).or_insert(n)).min(63)
    }
    fn of(&mut self, f: &Function, places: &Places, v: Value) -> u64 {
        if let Some(k) = self.of.get(&v) {
            return *k;
        }
        let mut all = 0;
        match f.def_inst(v) {
            _ if f.ty(v).is_ptr() && !matches!(f.def_inst(v), Some(Inst::Addr { .. })) => {}
            Some(op) if op.is_const() => {}
            Some(Inst::Load(_, p, ..)) if !places.of[p].roots.is_empty() => {
                for r in &places.of[p].roots {
                    all |= self.one(Atom::Memory(*r));
                }
            }
            Some(op) if op.is_pure() => {
                let mut from = vec![];
                f.operands(&op, |x| from.push(x));
                for x in from {
                    all |= self.of(f, places, x);
                }
            }
            _ => all = self.one(Atom::Own(v)),
        }
        self.of.insert(v, all);
        all
    }
}

pub struct Apart {
    places: Places,
    atoms: Atoms,
    asked: u64,
}

impl Apart {
    pub fn of(f: &Function, cond: Value) -> Apart {
        let places = Places::find(f);
        let mut atoms = Atoms::find(f, &places);
        let asked = atoms.of(f, &places, cond);
        Apart { places, atoms, asked }
    }
    pub fn is_place_apart(&mut self, f: &Function, p: Value, off: i32, bytes: u32) -> bool {
        if off < 0 {
            return false;
        }
        if is_sure(f, p, off as u32 + bytes) {
            return true;
        }
        let mut near = self.atoms.of_load(f, &self.places, p, off as u32 + bytes);
        while let Some(more) = self.atoms.linked.iter().find(|with| *with & near != 0 && *with & !near != 0) {
            near |= more;
        }
        self.asked != 0 && near & self.asked == 0
    }
}

pub fn twins(f: &mut Function) {
    let cfg = Cfg::compute(f);
    let mut now: FxHashMap<Value, Value> = FxHashMap::default();
    for &b in &cfg.rpo {
        let params = f.blocks[b].params.clone();
        if b == Function::ENTRY || params.len() < 2 {
            continue;
        }
        let mut edges: Vec<Vec<Value>> = vec![];
        for p in &cfg.preds[b] {
            f.successors(*p, |t| {
                if t.block == b {
                    edges.push(f.vals[t.args].iter().map(|v| now.get(v).copied().unwrap_or(*v)).collect());
                }
            });
        }
        for k in 1..params.len() {
            let twin = (0..k).find(|j| {
                let own = [params[*j], params[k]];
                f.ty(own[0]) == f.ty(own[1]) && !now.contains_key(&own[0]) && edges.iter().all(|args| args[*j] == args[k] || own.contains(&args[*j]) && own.contains(&args[k]))
            });
            if let Some(j) = twin {
                now.insert(params[k], params[j]);
            }
        }
    }
    if now.is_empty() {
        return;
    }
    let to = |v: Value| now.get(&v).copied().unwrap_or(v);
    for &b in &cfg.rpo {
        for i in f.blocks[b].insts.clone() {
            f.map_operands(i, to);
        }
        f.map_term_operands(b, to);
    }
}

const CHEAP: usize = 4;

pub fn is_cheap(for_metal: bool) -> impl Fn(&Function, Value, Block) -> bool {
    let most = if for_metal { 3 * CHEAP } else { CHEAP };
    move |f, _, next| f.blocks[next].insts.iter().filter(|i| !f.insts[**i].op.is_const()).count() <= most
}

pub fn either(f: &mut Function, may: impl Fn(&Function, Value, Block) -> bool) {
    let cfg = Cfg::compute(f);
    for &b in cfg.rpo.iter().rev() {
        while let Term::Br { cond, then, els, hint } = f.blocks[b].term {
            let same = |f: &Function, x: Target, y: Target| x.block == y.block && f.vals[x.args] == f.vals[y.args];
            let inner = |f: &Function, t: Target| {
                let d = &f.blocks[t.block];
                let is_own = t.block != b && t.args.is_empty() && d.params.is_empty() && !d.cold && cfg.preds[t.block].len() == 1;
                let is_cheap = d.insts.iter().all(|i| f.insts[*i].op.is_pure() && !f.insts[*i].op.may_ub()) && may(f, cond, t.block);
                if is_own && is_cheap { Some(d.term) } else { None }
            };
            let (next, op, first, then, els) = if let Some(Term::Br { cond: second, then: x, els: y, .. }) = inner(f, els)
                && (same(f, x, then) || same(f, y, then))
            {
                let turned = !same(f, x, then);
                (els.block, BinOp::Or, (second, turned), then, if turned { x } else { y })
            } else if let Some(Term::Br { cond: second, then: x, els: y, .. }) = inner(f, then)
                && (same(f, x, els) || same(f, y, els))
            {
                let turned = same(f, x, els);
                (then.block, BinOp::And, (second, turned), if turned { y } else { x }, els)
            } else {
                break;
            };
            let insts = std::mem::take(&mut f.blocks[next].insts);
            f.blocks[next].term = Term::Unreachable;
            f.blocks[b].insts.extend(insts);
            f.blocks[b].term = Term::None;
            let mut to = Builder::at(f, b);
            let (second, turned) = first;
            let second = if turned {
                let one = to.iconst(Type::B1, 1);
                to.bin(BinOp::Xor, second, one)
            } else {
                second
            };
            let cond = to.bin(op, cond, second);
            f.blocks[b].term = Term::Br { cond, then, els, hint };
        }
    }
}

pub fn sure_way_first(f: &mut Function) {
    let cfg = Cfg::compute(f);
    for &b in &cfg.rpo {
        let Term::Br { cond, then, els, hint } = f.blocks[b].term else { continue };
        let Some(Inst::Bin(BinOp::Or, x, y)) = f.def_inst(cond) else { continue };
        let inner = &f.blocks[then.block];
        let is_own = cfg.preds[then.block].len() == 1 && then.block != b && inner.params.is_empty() && !inner.cold;
        let Term::Br { cond: again, then: sure, els: rest, .. } = inner.term else { continue };
        let is_free = inner.insts.iter().all(|i| f.insts[*i].op.is_pure() && !f.insts[*i].op.may_ub()) && inner.insts.iter().filter(|i| !f.insts[**i].op.is_const()).count() <= CHEAP;
        let Some(other) = [(x, y), (y, x)].into_iter().find(|p| p.0 == again).map(|p| p.1).filter(|_| is_own && is_free) else { continue };
        let insts = std::mem::take(&mut f.blocks[then.block].insts);
        f.blocks[b].insts.extend(insts);
        f.blocks[b].term = Term::Br { cond: again, then: sure, els: Target { block: then.block, args: then.args }, hint };
        f.blocks[then.block].term = Term::Br { cond: other, then: rest, els, hint: Hint::None };
    }
}

fn told(f: &Function, b: Block) -> Option<(Callee, Value)> {
    let mut found = None;
    for i in &f.blocks[b].insts {
        match f.insts[*i].op {
            op if op.is_const() => {}
            Inst::Call(to, args) if found.is_none() && f.insts[*i].count == 0 => found = Some((to, *f.vals[args].first()?)),
            _ => return None,
        }
    }
    found
}

fn is_fail(f: &Function, t: Target) -> bool {
    let b = &f.blocks[t.block];
    b.cold && t.args.is_empty() && b.params.is_empty() && matches!(b.term, Term::Ret(_)) && told(f, t.block).is_some()
}

fn combined(b: &mut Builder, op: BinOp, mut all: Vec<Value>) -> Value {
    while all.len() > 1 {
        all = all.chunks(2).map(|p| if let [x, y] = p { b.bin(op, *x, *y) } else { p[0] }).collect();
    }
    all[0]
}

struct Sum {
    parts: [Value; 2],
    is: Value,
}

fn sum_that_wraps(f: &Function, t: &Test) -> Option<Sum> {
    let Some(Inst::Cmp(Cc::Ult, is, part)) = f.def_inst(t.cond) else { return None };
    let Some(Inst::Bin(BinOp::Add, x, y)) = f.def_inst(is) else { return None };
    (t.bad && f.ty(is) == Type::I32 && f.as_iconst(x).is_none() && f.as_iconst(y).is_none() && (part == x || part == y)).then_some(Sum { parts: [x, y], is })
}

fn index_too_large(f: &Function, t: &Test) -> Option<(Value, Value)> {
    match f.def_inst(t.cond)? {
        Inst::Cmp(Cc::Ult, i, n) if !t.bad && f.ty(i) == Type::I32 => Some((i, n)),
        Inst::Cmp(Cc::Ule, n, i) if t.bad && f.ty(i) == Type::I32 => Some((i, n)),
        _ => None,
    }
}

fn low_zeros(f: &Function, v: Value, depth: u32) -> u32 {
    let Some(depth) = depth.checked_sub(1) else { return 0 };
    let of = |v: Value| low_zeros(f, v, depth);
    let zeros = match f.def_inst(v) {
        Some(Inst::Iconst(_, k)) => (k as u32).trailing_zeros(),
        Some(Inst::Bin(BinOp::Shl, a, b)) => f.as_iconst(b).filter(|k| (0..32).contains(k)).map_or(0, |k| of(a) + k as u32),
        Some(Inst::Bin(BinOp::Mul, a, b)) => of(a) + of(b),
        Some(Inst::Bin(BinOp::And, a, b)) => of(a).max(of(b)),
        Some(Inst::Bin(BinOp::Add | BinOp::Sub | BinOp::Or | BinOp::Xor | BinOp::UMin | BinOp::UMax, a, b)) => of(a).min(of(b)),
        Some(Inst::Select(_, a, b)) => of(a).min(of(b)),
        _ => 0,
    };
    zeros.min(32)
}

fn furthest(f: &Function, all: Vec<Value>) -> Vec<Value> {
    let parts = |v: Value| match f.def_inst(v) {
        Some(Inst::Bin(BinOp::Add | BinOp::Or, a, b)) if let Some(k) = f.as_iconst(b).map(|k| k as u32) && k.checked_ilog2().is_none_or(|top| top < low_zeros(f, a, 6)) => (a, k),
        _ => (v, 0),
    };
    let mut kept: Vec<(Value, u32, Value)> = vec![];
    for v in all {
        let (base, k) = parts(v);
        match kept.iter_mut().find(|x| x.0 == base) {
            Some(x) if x.1 >= k => {}
            Some(x) => *x = (base, k, v),
            None => kept.push((base, k, v)),
        }
    }
    kept.into_iter().map(|x| x.2).collect()
}

fn any(f: &mut Function, at: Block, tests: &[Test]) -> Value {
    let mut sums: Vec<Sum> = vec![];
    let mut bounds: Vec<(Value, Vec<Value>)> = vec![];
    let mut rest: Vec<Test> = vec![];
    for t in tests {
        if let Some(s) = sum_that_wraps(f, t) {
            if sums.iter().all(|o| o.is != s.is) {
                sums.push(s);
            }
        } else if let Some((i, n)) = index_too_large(f, t) {
            match bounds.iter_mut().find(|b| b.0 == n) {
                Some((_, all)) if all.contains(&i) => {}
                Some((_, all)) => all.push(i),
                None => bounds.push((n, vec![i])),
            }
        } else if rest.iter().all(|o| (o.cond, o.bad) != (t.cond, t.bad)) {
            rest.push(*t);
        }
    }
    let mut b = Builder::at(f, at);
    let mut all: Vec<Value> = vec![];
    for t in rest {
        all.push(if t.bad {
            t.cond
        } else {
            let one = b.iconst(Type::B1, 1);
            b.bin(BinOp::Xor, t.cond, one)
        });
    }
    let mut largest: FxHashMap<Vec<Value>, Value> = FxHashMap::default();
    while !sums.is_empty() {
        let times = |v: Value| sums.iter().filter(|s| s.parts.contains(&v)).count();
        let shared = sums.iter().flat_map(|s| s.parts).fold(sums[0].parts[0], |best, v| if times(v) > times(best) { v } else { best });
        let (own, others): (Vec<Sum>, Vec<Sum>) = sums.into_iter().partition(|s| s.parts.contains(&shared));
        sums = others;
        if let [s] = &own[..] {
            all.push(b.cmp(Cc::Ult, s.is, s.parts[0]));
            continue;
        }
        let parts: Vec<Value> = own.iter().map(|s| if s.parts[0] == shared { s.parts[1] } else { s.parts[0] }).collect();
        let most = *largest.entry(parts).or_insert_with_key(|p| combined(&mut b, BinOp::UMax, p.clone()));
        let sum = b.bin(BinOp::Add, most, shared);
        all.push(b.cmp(Cc::Ult, sum, most));
        for (_, indices) in &mut bounds {
            if own.iter().all(|s| indices.contains(&s.is)) {
                indices.retain(|i| own.iter().all(|s| s.is != *i));
                indices.push(sum);
            }
        }
    }
    for (n, indices) in bounds {
        let indices = furthest(b.f, indices);
        let most = combined(&mut b, BinOp::UMax, indices);
        all.push(b.cmp(Cc::Ule, n, most));
    }
    combined(&mut b, BinOp::Or, all)
}

fn tell(f: &mut Function, at: Block, tests: &[Test]) {
    let numbers: Vec<(Callee, i64)> = tests.iter().map(|t| told(f, t.fail).map(|(to, k)| (to, f.as_iconst(k).unwrap())).unwrap()).collect();
    let rets = f.sig.rets.clone();
    let mut b = Builder::at(f, at);
    let mut which = b.iconst(Type::I32, numbers[numbers.len() - 1].1);
    for (t, (_, k)) in tests.iter().zip(&numbers).rev().skip(1) {
        let k = b.iconst(Type::I32, *k);
        let (yes, no) = if t.bad { (k, which) } else { (which, k) };
        which = b.ins(Inst::Select(t.cond, yes, no));
    }
    b.call(numbers[0].0, &[], &[which]);
    let nothing: Vec<Value> = rets.iter().map(|ty| if *ty == Type::F32 { b.f32(0.0) } else { b.iconst(*ty, 0) }).collect();
    b.ret(&nothing);
}

fn chain(f: &Function, cfg: &Cfg, first: Block) -> (Vec<Item>, Vec<Block>) {
    let (mut items, mut blocks) = (vec![], vec![first]);
    let mut b = first;
    loop {
        items.extend(f.blocks[b].insts.iter().map(|i| Item::Do(*i, 0)));
        let Term::Br { cond, then, els, .. } = f.blocks[b].term else { break };
        let follows = |t: Target| t.args.is_empty() && f.blocks[t.block].params.is_empty() && cfg.preds[t.block].len() == 1 && t.block != first && !is_fail(f, t);
        let (fail, next, bad) = if is_fail(f, then) && follows(els) {
            (then.block, els.block, true)
        } else if is_fail(f, els) && follows(then) {
            (els.block, then.block, false)
        } else {
            break;
        };
        items.push(Item::Ask(Test { cond, bad, fail, level: 0 }));
        blocks.push(next);
        b = next;
    }
    (items, blocks)
}

fn most_of(f: &Function, v: Value, depth: u32) -> Option<u64> {
    let of = |x: Value| most_of(f, x, depth.checked_sub(1)?);
    let known = |x: Value| f.as_iconst(x).map(|k| k as u64 & u64::MAX >> (64 - f.ty(x).scalar_bits()));
    match f.def_inst(v)? {
        Inst::Iconst(..) => known(v),
        Inst::Cast(CastOp::Zext, _, x) => of(x),
        Inst::Bin(BinOp::And, a, b) => known(b).or_else(|| known(a)),
        Inst::Bin(BinOp::UMin, a, b) => [of(a), of(b)].into_iter().flatten().min(),
        Inst::Bin(BinOp::URem, _, b) => known(b)?.checked_sub(1),
        Inst::Bin(BinOp::Add, a, b) => of(a)?.checked_add(of(b)?).filter(|k| k >> f.ty(v).scalar_bits().min(63) == 0),
        Inst::Select(_, a, b) => Some(of(a)?.max(of(b)?)),
        _ => None,
    }
}

fn is_sure(f: &Function, mut p: Value, bytes: u32) -> bool {
    let mut end = bytes as u64;
    loop {
        match f.values[p].def {
            Def::Param(Function::ENTRY, k) => return end <= f.sig.params[k as usize].deref as u64,
            Def::Param(..) => return false,
            Def::Inst(..) => {}
        }
        if let Some(Inst::SlotAddr(s, o)) = f.def_inst(p) {
            return o >= 0 && end + o as u64 <= f.slots[s].size as u64;
        }
        let Some(Inst::Addr { base, index, scale, disp }) = f.def_inst(p) else { return false };
        let step = if index == Value::NONE { Some(0) } else { most_of(f, index, 6).and_then(|k| k.checked_mul(scale as u64)) };
        let Some(all) = step.and_then(|k| k.checked_add(end)).and_then(|k| k.checked_add_signed(disp as i64)).filter(|k| disp >= 0 && *k < 1 << 31) else { return false };
        (p, end) = (base, all);
    }
}

fn is_given(f: &Function, p: Value) -> bool {
    base_of(f, p).is_none()
}

fn base_of(f: &Function, mut p: Value) -> Option<Inst> {
    while let Some(Inst::Addr { base, .. }) = f.def_inst(p) {
        p = base;
    }
    f.def_inst(p)
}

pub fn near_loads_are_sure(f: &mut Function) {
    for i in f.insts.ids().collect::<Vec<_>>() {
        if let Inst::Load(ty, p, at, mut m) = f.insts[i].op
            && !m.has(Mem::DEREF)
            && at >= 0
            && !matches!(base_of(f, p), Some(Inst::SlotAddr(..)))
            && is_sure(f, p, at as u32 + ty.bytes())
        {
            m.flags |= Mem::DEREF;
            f.insts[i].op = Inst::Load(ty, p, at, m);
        }
    }
}

pub fn together(m: &Module, f: &mut Function, counts: &[Count]) {
    let cfg = Cfg::compute(f);
    let is_kept = |b: Block| !matches!(f.blocks[b].term, Term::Br { then, els, .. } if is_fail(f, then) || is_fail(f, els));
    let sure = asked_beforehand(f, &cfg, counts, &is_kept);
    let places = Places::find(f);
    let mut atoms = Atoms::find(f, &places);
    let mut taken = vec![false; f.blocks.len()];
    let tells = |op: &Inst| matches!(op, Inst::Call(Callee::Func(g), _) if !m.decls[*g].attrs.pure_) || !matches!(op, Inst::Call(..)) && op.has_effect();
    for &b in &cfg.rpo {
        if taken[b.0 as usize] || f.blocks[b].cold {
            continue;
        }
        let (items, blocks) = chain(f, &cfg, b);
        blocks.iter().for_each(|b| taken[b.0 as usize] = true);
        if blocks.len() < 3 {
            continue;
        }
        let end = f.blocks[*blocks.last().unwrap()].term;
        let end_span = f.blocks[*blocks.last().unwrap()].term_span;
        for b in &blocks {
            f.blocks[*b].insts.clear();
            f.blocks[*b].term = Term::None;
        }
        let mut free = blocks[1..].iter().copied().collect::<std::collections::VecDeque<_>>();
        let mut at = b;
        let mut part = vec![];
        for (k, item) in items.iter().enumerate() {
            part.push(*item);
            let is_told = matches!(item, Item::Do(i, _) if tells(&f.insts[*i].op));
            if is_told || k + 1 == items.len() {
                at = joined(f, &places, &mut atoms, &sure, std::mem::take(&mut part), is_told, at, &mut free);
            }
        }
        f.blocks[at].term = end;
        f.blocks[at].term_span = end_span;
        free.into_iter().for_each(|b| f.blocks[b].term = Term::Unreachable);
    }
}

fn joined(f: &mut Function, places: &Places, atoms: &mut Atoms, sure: &FxHashSet<InstId>, mut items: Vec<Item>, is_told: bool, mut at: Block, free: &mut std::collections::VecDeque<Block>) -> Block {
    let mut levels: FxHashMap<Value, u32> = FxHashMap::default();
    let mut asked: Vec<(u64, u32)> = vec![];
    let mut most = 0;
    let last = items.len() - 1;
    let mut divided: Vec<InstId> = vec![];
    for (n, item) in items.iter_mut().enumerate() {
        match item {
            Item::Do(i, level) => {
                let node = f.insts[*i];
                let mut from = vec![];
                f.operands(&node.op, |v| from.push(v));
                *level = from.iter().filter_map(|v| levels.get(v)).copied().max().unwrap_or(0);
                let known_divisor = matches!(node.op, Inst::Bin(o, _, k) if o.is_div() && f.as_iconst(k).is_some_and(|k| k as i32 != 0 && k as i32 != -1));
                if n == last && is_told {
                    *level = asked.iter().map(|a| a.1 + 1).max().unwrap_or(0).max(most);
                } else if node.op.may_ub() && !known_divisor && !sure.contains(i) && !matches!(node.op, Inst::Load(ty, p, at, _) if at >= 0 && is_given(f, p) && is_sure(f, p, at as u32 + ty.bytes())) {
                    let mut near = match node.op {
                        Inst::Load(ty, p, at, _) => atoms.of_load(f, places, p, at.max(0) as u32 + ty.bytes()),
                        _ => from.iter().fold(0, |all, v| all | atoms.of(f, places, *v)),
                    };
                    if near == 0 {
                        near = u64::MAX;
                    }
                    while let Some(more) = atoms.linked.iter().chain(asked.iter().map(|a| &a.0)).find(|with| *with & near != 0 && *with & !near != 0) {
                        near |= more;
                    }
                    let after = asked.iter().filter(|a| a.0 & near != 0 || a.0 == 0).map(|a| a.1 + 1).max().unwrap_or(0);
                    if after > *level {
                        if matches!(node.op, Inst::Bin(BinOp::UDiv | BinOp::URem, ..)) {
                            divided.push(*i);
                        } else {
                            *level = after;
                        }
                    }
                }
                most = most.max(*level);
                for v in node.results() {
                    levels.insert(v, *level);
                }
            }
            Item::Ask(t) => {
                t.level = levels.get(&t.cond).copied().unwrap_or(0);
                most = most.max(t.level);
                asked.push((atoms.of(f, places, t.cond), t.level));
            }
        }
    }
    let mut least: FxHashMap<Value, Value> = FxHashMap::default();
    for i in divided {
        let Inst::Bin(o, a, b) = f.insts[i].op else { unreachable!() };
        let level = levels.get(&b).copied().unwrap_or(0);
        let k = match least.get(&b) {
            Some(k) => *k,
            None => {
                let one = f.make_inst(Inst::Iconst(Type::I32, 1), &[Type::I32], f.spans[i]);
                let most = f.make_inst(Inst::Bin(BinOp::UMax, b, f.insts[one].first), &[Type::I32], f.spans[i]);
                let here = items.iter().position(|x| matches!(x, Item::Do(x, _) if *x == i)).unwrap();
                items.splice(here..here, [Item::Do(one, level), Item::Do(most, level)]);
                f.insts[most].first
            }
        };
        least.insert(b, k);
        f.insts[i].op = Inst::Bin(o, a, k);
    }
    for level in 0..=most {
        for x in &items {
            if let Item::Do(i, l) = x
                && *l == level
            {
                f.blocks[at].insts.push(*i);
            }
        }
        let group: Vec<(usize, Test)> = items.iter().enumerate().filter_map(|(k, x)| if let Item::Ask(t) = x && t.level == level { Some((k, *t)) } else { None }).collect();
        let Some(&(until, end)) = group.last() else { continue };
        let earlier = items[..until].iter().any(|x| matches!(x, Item::Ask(t) if t.level >= level));
        let next = free.pop_front().unwrap_or_else(|| f.add_block());
        let (cond, bad, fail) = if !earlier {
            (end.cond, end.bad, end.fail)
        } else {
            let fail = first_that_fails(f, &items[..=until], level);
            let tests: Vec<Test> = group.iter().map(|g| g.1).collect();
            let bad = any(f, at, &tests);
            (bad, true, fail)
        };
        let (no, yes) = (Target { block: fail, args: Default::default() }, Target { block: next, args: Default::default() });
        f.blocks[at].term = if bad { Term::Br { cond, then: no, els: yes, hint: Hint::None } } else { Term::Br { cond, then: yes, els: no, hint: Hint::None } };
        at = next;
    }
    at
}

fn first_that_fails(f: &mut Function, items: &[Item], level: u32) -> Block {
    let mut needed: Vec<Value> = items.iter().filter_map(|x| if let Item::Ask(t) = x && t.level > level { Some(t.cond) } else { None }).collect();
    let mut again = vec![false; items.len()];
    for (k, x) in items.iter().enumerate().rev() {
        if let Item::Do(i, l) = x
            && *l > level
            && f.insts[*i].results().any(|v| needed.contains(&v))
        {
            again[k] = true;
            f.operands(&f.insts[*i].op, |v| needed.push(v));
        }
    }
    let cold = |f: &mut Function| {
        let b = f.add_block();
        f.blocks[b].cold = true;
        b
    };
    let first = cold(f);
    let mut at = first;
    let mut now: FxHashMap<Value, Value> = FxHashMap::default();
    let mut tests: Vec<Test> = vec![];
    for (k, x) in items.iter().enumerate() {
        match x {
            Item::Do(i, _) if again[k] => {
                let node = f.insts[*i];
                if node.op.may_ub() && !tests.is_empty() {
                    let (told, next) = (cold(f), cold(f));
                    tell(f, told, &tests);
                    let bad = any(f, at, &tests);
                    Builder::at(f, at).br(bad, told, &[], next, &[]);
                    tests.clear();
                    at = next;
                }
                let tys: Vec<Type> = node.results().map(|v| f.ty(v)).collect();
                let mut op = node.op;
                if let Inst::Call(_, args) = &mut op {
                    let own = f.vals[*args].to_vec();
                    *args = f.vals.extend(own);
                }
                let new = f.make_inst(op, &tys, f.spans[*i]);
                f.map_operands(new, |v| now.get(&v).copied().unwrap_or(v));
                f.blocks[at].insts.push(new);
                for (a, b) in node.results().zip(f.insts[new].results()) {
                    now.insert(a, b);
                }
            }
            Item::Ask(t) if t.level >= level => tests.push(Test { cond: now.get(&t.cond).copied().unwrap_or(t.cond), ..*t }),
            _ => {}
        }
    }
    tell(f, at, &tests);
    first
}

#[cfg(test)]
mod tests {
    use dream_interp::rng::Rng;
    use dream_ir::{BinOp, Builder, FuncAttrs, Function, Inst, Param, Sig, Type, Value};

    fn number(f: &Function, v: Value, given: &[u32]) -> u32 {
        let of = |v: Value| number(f, v, given);
        match f.def_inst(v) {
            None => given[f.blocks[Function::ENTRY].params.iter().position(|p| *p == v).unwrap()],
            Some(Inst::Iconst(_, k)) => k as u32,
            Some(Inst::Select(c, a, b)) => of(if of(c) & 1 != 0 { a } else { b }),
            Some(Inst::Bin(o, a, b)) => {
                let (a, b) = (of(a), of(b));
                match o {
                    BinOp::Add => a.wrapping_add(b),
                    BinOp::Sub => a.wrapping_sub(b),
                    BinOp::Mul => a.wrapping_mul(b),
                    BinOp::And => a & b,
                    BinOp::Or => a | b,
                    BinOp::Xor => a ^ b,
                    BinOp::UMin => a.min(b),
                    BinOp::UMax => a.max(b),
                    BinOp::Shl => a << (b & 31),
                    _ => unreachable!(),
                }
            }
            _ => unreachable!(),
        }
    }

    #[test]
    fn the_furthest_of_a_row_is_the_largest_of_it() {
        let mut fewer = 0;
        for seed in 0..20000 {
            let mut r = Rng::new(seed);
            let sig = Sig { params: vec![Param::new(Type::I32), Param::new(Type::I32), Param::new(Type::B1)], ..Sig::default() };
            let mut f = Function { sig, attrs: FuncAttrs::default(), ..Function::default() };
            let mut b = Builder::start(&mut f);
            let given = b.f.blocks[Function::ENTRY].params.clone();
            let mut all = given[..2].to_vec();
            for _ in 0..r.range(1, 7) {
                let k = r.pick(&[1u32, 2, 4, 6, 8, 12, 16, 48, 1 << 20, 1 << 31, u32::MAX << 2, u32::MAX << 4]);
                let near = b.iconst(Type::I32, k as i32 as i64);
                let by = b.iconst(Type::I32, r.range(1, 6) as i64);
                let (x, y) = (r.pick(&all), r.pick(&all));
                let made = match r.below(6) {
                    0 | 1 => b.bin(BinOp::Shl, x, by),
                    2 => b.bin(r.pick(&[BinOp::Mul, BinOp::And]), x, near),
                    3 => b.ins(Inst::Select(given[2], x, y)),
                    4 => b.bin(r.pick(&[BinOp::Add, BinOp::Sub, BinOp::Or, BinOp::Xor]), x, near),
                    _ => b.bin(r.pick(&[BinOp::Add, BinOp::Sub, BinOp::Or, BinOp::Xor, BinOp::UMin, BinOp::UMax, BinOp::Mul, BinOp::And]), x, y),
                };
                all.push(made);
            }
            let base = [all[all.len() - 1], r.pick(&all)];
            let own = r.chance(30).then_some(base[0]);
            let row: Vec<Value> = (0..r.range(2, 6))
                .map(|_| {
                    let k = b.iconst(Type::I32, ([4, 18, 40][r.below(3)] * r.below(64) / 64) as i64);
                    b.bin(if r.chance(80) { BinOp::Add } else { BinOp::Or }, base[r.below(10) / 9], k)
                })
                .chain(own)
                .collect();
            b.ret(&[]);
            let kept = super::furthest(&f, row.clone());
            fewer += (kept.len() < row.len()) as u32;
            for n in 0..40 {
                let near = |r: &mut Rng| if n % 2 == 0 { r.next() as u32 } else { (r.below(40) as u32).wrapping_sub(20).rotate_right(r.below(8) as u32) };
                let given = [near(&mut r), near(&mut r), n / 2 % 2];
                let most = |all: &[Value]| all.iter().map(|v| number(&f, *v, &given)).max().unwrap();
                assert_eq!(most(&row), most(&kept), "{seed}: {given:?}");
            }
        }
        assert!(fewer > 5000, "{fewer}");
    }
}
