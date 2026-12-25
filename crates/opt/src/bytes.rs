use crate::pm::{Body, Change, Pass};
use dream_base::{FxHashMap, FxHashSet};
use dream_ir::*;

pub const JOIN_LOADS: Pass = Pass { name: "join-loads", run };

const BUDGET: u32 = 64;

#[derive(Clone, Copy, PartialEq)]
enum Byte {
    Zero,
    Of(InstId, u32),
}

#[derive(Clone, Copy, PartialEq)]
pub struct Place {
    base: Value,
    index: Value,
    scale: u32,
    at: i64,
}

impl Place {
    pub fn at(self) -> i64 {
        self.at
    }
    pub fn base(self) -> Value {
        self.base
    }
    pub fn index(self) -> Value {
        self.index
    }
    pub fn address(self) -> Option<Inst> {
        Some(Inst::Addr { base: self.base, index: self.index, scale: self.scale.max(1), disp: i32::try_from(self.at).ok()? })
    }
    pub fn beyond(self, by: i64) -> Place {
        Place { at: self.at.wrapping_add(by), ..self }
    }
}

struct Joined {
    load: Inst,
    ty: Type,
    swapped: bool,
}

pub fn loads_parts(f: &Function) -> bool {
    let narrow = |i: &&InstId| matches!(f.insts[**i].op, Inst::Load(Type::I8 | Type::I16 | Type::I32, ..));
    let puts_together = |i: &InstId| matches!(f.insts[*i].op, Inst::Bin(BinOp::Or | BinOp::Xor | BinOp::Add, a, _) if is_joined(f.ty(a)));
    let moves_bytes = |i: &InstId| match f.insts[*i].op {
        Inst::Bin(BinOp::Shl, _, c) => f.as_iconst(c).is_some_and(|k| k % 8 == 0),
        Inst::Bin(BinOp::And, _, c) => f.as_iconst(c).is_some_and(|m| m.to_le_bytes().iter().any(|b| *b == 0xff)),
        Inst::Un(UnOp::Bswap, _) => true,
        _ => false,
    };
    f.blocks.iter().any(|b| b.insts.iter().filter(narrow).nth(1).is_some() && b.insts.iter().any(puts_together)) && f.blocks.iter().any(|b| b.insts.iter().any(moves_bytes))
}

fn is_joined(ty: Type) -> bool {
    matches!(ty, Type::I16 | Type::I32 | Type::I64)
}

fn run(body: &mut Body) -> Change {
    if !loads_parts(&body.f) {
        return Change::None;
    }
    let cfg = body.cfg();
    let f = &mut body.f;
    let mut uses = vec![0u32; f.values.len()];
    for &b in &cfg.rpo {
        for i in &f.blocks[b].insts {
            f.operands(&f.insts[*i].op, |v| uses[v.0 as usize] += 1);
        }
        f.term_operands(&f.blocks[b].term, |v| uses[v.0 as usize] += 1);
    }
    let mut changed = false;
    for &b in &cfg.rpo {
        changed |= block(f, b, &uses);
    }
    Change::insts(changed)
}

fn block(f: &mut Function, b: Block, uses: &[u32]) -> bool {
    let insts = f.blocks[b].insts.clone();
    let mut version = 0;
    let mut loads: FxHashMap<InstId, u32> = FxHashMap::default();
    let mut roots: Vec<(usize, u32)> = vec![];
    for (at, i) in insts.iter().enumerate() {
        match f.insts[*i].op {
            Inst::Load(ty, .., m) if ty.is_int() && !ty.is_vector() && ty != Type::B1 && !m.has(Mem::VOLATILE | Mem::NONTEMPORAL | Mem::AHEAD) => _ = loads.insert(*i, version),
            Inst::Bin(BinOp::Or | BinOp::Xor | BinOp::Add, a, _) if is_joined(f.ty(a)) => roots.push((at, version)),
            op => version += (op.writes_mem() || op.has_effect() && !matches!(op, Inst::Check(..) | Inst::Ck(..) | Inst::Assume(_) | Inst::Valid(..) | Inst::Prefetch(_))) as u32,
        }
    }
    if loads.len() < 2 {
        return false;
    }
    let mut absorbed: FxHashSet<InstId> = FxHashSet::default();
    let mut found: Vec<(usize, Joined)> = vec![];
    for (at, version) in roots.into_iter().rev() {
        if absorbed.contains(&insts[at]) {
            continue;
        }
        let mut t = Tracer { f, loads: &loads, version, budget: BUDGET, passed: vec![] };
        let root = f.insts[insts[at]].first;
        let joined = t.value(root).and_then(|bytes| join(f, uses, &bytes[..f.ty(root).bytes() as usize]));
        let only_here = |i: &InstId| *i == insts[at] || uses[f.insts[*i].first.0 as usize] == 1;
        if let Some(j) = joined.filter(|j| !matches!(j.load, Inst::Load(.., m) if m.has(Mem::ONCE)) || t.passed.iter().all(only_here)) {
            absorbed.extend(t.passed);
            found.push((at, j));
        }
    }
    let changed = !found.is_empty();
    for (at, j) in found {
        let i = insts[at];
        let (span, ty) = (f.spans[i], f.ty(f.insts[i].first));
        let mut steps = vec![j.load];
        if j.swapped {
            steps.push(Inst::Un(UnOp::Bswap, Value::NONE));
        }
        if j.ty != ty {
            steps.push(Inst::Cast(CastOp::Zext, ty, Value::NONE));
        }
        let last = steps.pop().unwrap();
        let mut made = vec![];
        let mut value = Value::NONE;
        let given = |op: Inst, v: Value| match op {
            Inst::Un(o, _) => Inst::Un(o, v),
            Inst::Cast(o, t, _) => Inst::Cast(o, t, v),
            op => op,
        };
        for op in steps {
            let k = f.make_inst(given(op, value), &[j.ty], span);
            value = f.insts[k].first;
            made.push(k);
        }
        f.insts[i].op = given(last, value);
        f.blocks[b].insts.splice(at..at, made);
    }
    changed
}

struct Tracer<'a> {
    f: &'a Function,
    loads: &'a FxHashMap<InstId, u32>,
    version: u32,
    budget: u32,
    passed: Vec<InstId>,
}

impl Tracer<'_> {
    fn value(&mut self, v: Value) -> Option<[Byte; 8]> {
        self.budget = self.budget.checked_sub(1)?;
        let f = self.f;
        let Def::Inst(i, _) = f.values[v].def else { return None };
        let size = f.ty(v).bytes() as usize;
        let whole = |c: Value| f.as_iconst(c).filter(|k| (0..size as i64 * 8).contains(k) && k % 8 == 0).map(|k| k as usize / 8);
        let from = |b: [Byte; 8], source: &dyn Fn(usize) -> Option<usize>| std::array::from_fn(|k| if k < size { source(k).filter(|s| *s < 8).map_or(Byte::Zero, |s| b[s]) } else { Byte::Zero });
        let bytes = match f.insts[i].op {
            Inst::Bin(BinOp::Or | BinOp::Xor | BinOp::Add, a, b) => {
                let (x, y) = (self.value(a)?, self.value(b)?);
                if x.iter().zip(&y).any(|(p, q)| *p != Byte::Zero && *q != Byte::Zero) {
                    return None;
                }
                std::array::from_fn(|k| if x[k] == Byte::Zero { y[k] } else { x[k] })
            }
            Inst::Bin(BinOp::Shl, a, c) => {
                let s = whole(c)?;
                from(self.value(a)?, &|k| k.checked_sub(s))
            }
            Inst::Bin(BinOp::LShr, a, c) => {
                let s = whole(c)?;
                from(self.value(a)?, &|k| Some(k + s))
            }
            Inst::Bin(BinOp::And, a, c) => {
                let m = f.as_iconst(c)? as u64;
                if (0..size).any(|k| !matches!(m >> (k * 8) & 0xff, 0 | 0xff)) {
                    return None;
                }
                from(self.value(a)?, &|k| (m >> (k * 8) & 0xff != 0).then_some(k))
            }
            Inst::Cast(CastOp::Zext, _, a) if f.ty(a) != Type::B1 => self.value(a)?,
            Inst::Cast(CastOp::Trunc, _, a) if f.ty(v) != Type::B1 => from(self.value(a)?, &Some),
            Inst::Un(UnOp::Bswap, a) => from(self.value(a)?, &|k| Some(size - 1 - k)),
            Inst::Load(..) if self.loads.get(&i) == Some(&self.version) => std::array::from_fn(|k| if k < size { Byte::Of(i, k as u32) } else { Byte::Zero }),
            _ => return None,
        };
        self.passed.push(i);
        Some(bytes)
    }
}

pub fn place(f: &Function, mut p: Value, off: i32) -> Place {
    let mut at = off as i64;
    let (mut index, mut scale) = (Value::NONE, 0);
    while let Some(Inst::Addr { base, index: i, scale: s, disp }) = f.def_inst(p) {
        if i.is_some() {
            if index.is_some() {
                break;
            }
            (index, scale) = (i, s);
            while let Some(Inst::Bin(BinOp::Add, x, c)) = f.def_inst(index) {
                let Some(c) = f.as_iconst(c) else { break };
                at = at.wrapping_add(c.wrapping_mul(scale as i64));
                index = x;
            }
        }
        at = at.wrapping_add(disp as i64);
        p = base;
    }
    Place { base: p, index, scale, at: f.wrapped(at) }
}

fn join(f: &Function, uses: &[u32], bytes: &[Byte]) -> Option<Joined> {
    let filled = bytes.iter().position(|b| *b == Byte::Zero).unwrap_or(bytes.len());
    if !matches!(filled, 2 | 4 | 8) || bytes[filled..].iter().any(|b| *b != Byte::Zero) {
        return None;
    }
    let mut flags = !Mem::ONCE;
    let mut alias = None;
    let mut places = vec![];
    let mut several = false;
    for b in &bytes[..filled] {
        let Byte::Of(i, k) = *b else { return None };
        let Inst::Load(_, p, off, m) = f.insts[i].op else { return None };
        if uses[f.insts[i].first.0 as usize] != 1 {
            return None;
        }
        let here = place(f, p, off).beyond(k as i64);
        places.push((here, i, k));
        several |= i != places[0].1;
        flags = Mem::claims_of_both(flags, m.flags);
        let class = m.alias;
        alias = Some(alias.map_or(class, |a| if a == class { a } else { AliasId::NONE }));
    }
    let first = places[0].0;
    let runs = |step: i64| places.iter().enumerate().all(|(n, p)| p.0 == first.beyond(step * n as i64));
    let swapped = match (runs(1), runs(-1)) {
        (true, _) => false,
        (_, true) => true,
        _ => return None,
    };
    if !several {
        return None;
    }
    let (_, lowest, k) = places[if swapped { filled - 1 } else { 0 }];
    let Inst::Load(_, p, off, m) = f.insts[lowest].op else { return None };
    let align_log2 = if k == 0 { m.align_log2 } else { m.align_log2.min(k.trailing_zeros() as u8) };
    let ty = Type::int_of_bytes(filled as u32);
    let mem = Mem { align_log2, flags, alias: alias.unwrap() };
    Some(Joined { load: Inst::Load(ty, p, off.checked_add(k as i32)?, mem), ty, swapped })
}
