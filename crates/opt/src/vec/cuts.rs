use super::r#gen::Gen;
use super::plan::Plan;
use super::widen::{Parts, splat_bytes};
use dream_ir::*;

const DEPTH: u32 = 12;
const MOST_NODES: u32 = 24;
const BLOCK: usize = 16;
const AT_ONCE: u32 = 4;
pub const FEWEST_LANES: u32 = BLOCK as u32;
pub const LARGEST_TABLE: usize = 8 * BLOCK;

#[derive(Clone, Debug)]
pub enum Cut {
    Known(u8),
    Outer(Value, u32),
    Byte(Value),
    Shift(Box<Cut>, i32, u8),
    Bin(BinOp, Box<Cut>, Box<Cut>),
}

#[derive(Clone, Debug)]
pub struct Table {
    pub index: Value,
    pub bytes: Vec<u8>,
    pub is_whole: bool,
}

impl Cut {
    fn and(self, mask: u8) -> Cut {
        match self {
            c if mask == 255 => c,
            _ if mask == 0 => Cut::Known(0),
            Cut::Known(k) => Cut::Known(k & mask),
            Cut::Shift(x, by, m) if m & mask == m => Cut::Shift(x, by, m),
            Cut::Shift(x, by, m) => if m & mask == 0 { Cut::Known(0) } else { Cut::Shift(x, by, m & mask) },
            Cut::Bin(o @ (BinOp::Or | BinOp::Xor), a, b) => Cut::bin(o, a.and(mask), b.and(mask)),
            c => Cut::Bin(BinOp::And, Box::new(c), Box::new(Cut::Known(mask))),
        }
    }
    fn bin(o: BinOp, a: Cut, b: Cut) -> Cut {
        match (o, a, b) {
            (BinOp::And, x, Cut::Known(k)) | (BinOp::And, Cut::Known(k), x) => x.and(k),
            (_, x, Cut::Known(0)) | (_, Cut::Known(0), x) => x,
            (_, a, b) => Cut::Bin(o, Box::new(a), Box::new(b)),
        }
    }
    fn shifted(self, by: i32) -> Cut {
        let mask = if by < 0 { 255u8.checked_shr(-by as u32) } else { 255u8.checked_shl(by as u32) }.unwrap_or(0);
        match self {
            c if by == 0 => c,
            _ if mask == 0 => Cut::Known(0),
            Cut::Known(k) => Cut::Known(if by < 0 { k >> -by } else { k << by }),
            c => Cut::Shift(Box::new(c), by, mask),
        }
    }
    fn nodes(&self) -> u32 {
        match self {
            Cut::Shift(x, ..) => 1 + x.nodes(),
            Cut::Bin(_, a, b) => 1 + a.nodes() + b.nodes(),
            _ => 0,
        }
    }
    pub fn operations(&self) -> f64 {
        match self {
            Cut::Shift(x, ..) => 2.0 + x.operations(),
            Cut::Bin(_, a, b) => 1.0 + a.operations() + b.operations(),
            _ => 0.0,
        }
    }
    pub fn leaves(&self, out: &mut Vec<Value>) {
        match self {
            Cut::Byte(v) => out.push(*v),
            Cut::Shift(x, ..) => x.leaves(out),
            Cut::Bin(_, a, b) => {
                a.leaves(out);
                b.leaves(out);
            }
            _ => {}
        }
    }
}

pub fn low_byte(f: &Function, inside: &dyn Fn(Value) -> bool, v: Value) -> Option<Cut> {
    if f.ty(v).scalar_bits() <= 8 {
        return None;
    }
    cut(f, inside, v, 0, DEPTH).filter(|c| c.nodes() <= MOST_NODES)
}

fn cut(f: &Function, inside: &dyn Fn(Value) -> bool, v: Value, from: u32, depth: u32) -> Option<Cut> {
    let ty = f.ty(v);
    let bits = ty.scalar_bits();
    if ty.is_vector() || !ty.is_int() || bits < 8 || depth == 0 {
        return None;
    }
    if from >= bits {
        return Some(Cut::Known(0));
    }
    let own = 255u8 >> 8u32.saturating_sub(bits - from);
    if let Some(k) = f.as_iconst(v) {
        return Some(Cut::Known((k as u64 >> from) as u8 & own));
    }
    if !inside(v) {
        return Some(Cut::Outer(v, from));
    }
    if bits == 8 {
        return Some(Cut::Byte(v).shifted(-(from as i32)));
    }
    let of = |x: Value, from: u32| cut(f, inside, x, from, depth - 1);
    Some(match f.def_inst(v)? {
        Inst::Cast(CastOp::Zext, _, x) => of(x, from)?,
        Inst::Cast(CastOp::Trunc, _, x) => of(x, from)?.and(own),
        Inst::Bin(o @ (BinOp::And | BinOp::Or | BinOp::Xor), a, b) => Cut::bin(o, of(a, from)?, of(b, from)?),
        Inst::Bin(BinOp::Shl, x, k) => {
            let k = f.as_iconst(k).filter(|k| (0..bits as i64).contains(k))? as u32;
            if from >= k { of(x, from - k)?.and(own) } else { of(x, 0)?.shifted((k - from) as i32).and(own) }
        }
        Inst::Bin(BinOp::LShr, x, k) => of(x, from + f.as_iconst(k).filter(|k| (0..bits as i64).contains(k))? as u32)?,
        _ => return None,
    })
}

impl Plan {
    pub fn table_blocks(&self, i: InstId) -> u32 {
        self.tables[&i].bytes.len().div_ceil(BLOCK) as u32
    }
    pub fn table_steps(&self, i: InstId) -> (u32, u32) {
        let blocks = self.table_blocks(i);
        if self.tables[&i].is_whole { (blocks.div_ceil(AT_ONCE), 2 * (blocks.div_ceil(AT_ONCE) - 1)) } else { (blocks, 2 * (blocks - 1)) }
    }
}

fn build(g: &mut Gen, c: &Cut) -> Parts {
    let (count, lanes) = g.split(1);
    let ty = Type::I8.vec(lanes);
    let whole = |x: Value| vec![x; count as usize];
    match c {
        Cut::Known(k) => whole(g.splat_const(Type::I8, lanes, *k as i64)),
        Cut::Outer(v, from) => {
            let low = g.hoisted(|g| {
                g.emit(|e| {
                    let x = if *from == 0 { *v } else { e.bini(BinOp::LShr, *v, *from as i64) };
                    if e.f.ty(x) == Type::I8 { x } else { e.cast(CastOp::Trunc, Type::I8, x) }
                })
            });
            whole(g.splat(low, lanes))
        }
        Cut::Byte(v) => g.vec(*v),
        Cut::Shift(x, by, mask) => {
            let x = build(g, x);
            let pairs = Type::I16.vec(lanes / 2);
            let k = g.splat_const(Type::I16, lanes / 2, by.unsigned_abs() as i64);
            let mask = g.splat_const(Type::I8, lanes, *mask as i64);
            x.into_iter()
                .map(|x| {
                    let x = g.ins(Inst::Cast(CastOp::Bitcast, pairs, x));
                    let x = g.ins(Inst::Bin(if *by < 0 { BinOp::LShr } else { BinOp::Shl }, x, k));
                    let x = g.ins(Inst::Cast(CastOp::Bitcast, ty, x));
                    g.ins(Inst::Bin(BinOp::And, x, mask))
                })
                .collect()
        }
        Cut::Bin(o, a, b) => {
            let (x, y) = (build(g, a), build(g, b));
            x.into_iter().zip(y).map(|(x, y)| g.ins(Inst::Bin(*o, x, y))).collect()
        }
    }
}

pub(super) fn bytes(g: &mut Gen, v: Value) -> Parts {
    if let Some(c) = g.p.cuts.get(&v) {
        return build(g, c);
    }
    let x = match g.p.slim_lane(Type::I8, v) {
        Some(lane) => super::slim::vector(g, v, lane),
        None => g.vec(v),
    };
    g.resize_int(x, Type::I8, false)
}

pub(super) fn looked_up(g: &mut Gen, t: &Table) -> Parts {
    let (_, lanes) = g.split(1);
    let ty = Type::I8.vec(lanes);
    let block = |q: usize, k: usize| t.bytes.get(q * BLOCK + k).copied().unwrap_or(0);
    let blocks = t.bytes.len().div_ceil(BLOCK);
    if t.is_whole && blocks > 1 {
        return looked_up_whole(g, t);
    }
    let tables: Vec<Value> = (0..blocks)
        .map(|q| {
            let own: Vec<u8> = (0..BLOCK).map(|k| block(q, k) ^ if q == 0 { 0 } else { block(q - 1, k) }).collect();
            let all = own.iter().copied().cycle().take(lanes as usize).collect();
            g.hoisted(|g| g.emit(|e| e.vconst(ty, all)))
        })
        .collect();
    let next = g.hoisted(|g| g.emit(|e| e.vconst(ty, splat_bytes(Type::I8, lanes, -(BLOCK as i64)))));
    bytes(g, t.index)
        .into_iter()
        .map(|mut at| {
            let mut found = g.ins(Inst::ShuffleBytes(tables[0], at));
            for table in &tables[1..] {
                at = g.ins(Inst::Bin(BinOp::Add, at, next));
                let x = g.ins(Inst::ShuffleBytes(*table, at));
                found = g.ins(Inst::Bin(BinOp::Xor, found, x));
            }
            found
        })
        .collect()
}

fn looked_up_whole(g: &mut Gen, t: &Table) -> Parts {
    const PAST: i64 = 0x70;
    let (_, lanes) = g.split(1);
    let ty = Type::I8.vec(lanes);
    let every = |g: &mut Gen, b: i64| g.hoisted(|g| g.emit(|e| e.vconst(ty, splat_bytes(Type::I8, lanes, b))));
    let past = every(g, PAST);
    let tables: Vec<(Value, Value)> = t
        .bytes
        .chunks(BLOCK)
        .enumerate()
        .map(|(q, block)| {
            let all = (0..lanes as usize).map(|k| block.get(k % BLOCK).copied().unwrap_or(0)).collect();
            (g.hoisted(|g| g.emit(|e| e.vconst(ty, all))), every(g, -((q * BLOCK) as i64)))
        })
        .collect();
    let part = |g: &mut Gen, at: Value, q: usize| {
        let at = if q == 0 { at } else { g.ins(Inst::Bin(BinOp::Add, at, tables[q].1)) };
        let at = g.ins(Inst::Bin(BinOp::UAddSat, at, past));
        g.ins(Inst::ShuffleBytes(tables[q].0, at))
    };
    bytes(g, t.index)
        .into_iter()
        .map(|at| {
            let mut found = part(g, at, 0);
            for q in 1..tables.len() {
                let x = part(g, at, q);
                found = g.ins(Inst::Bin(BinOp::Or, found, x));
            }
            found
        })
        .collect()
}
