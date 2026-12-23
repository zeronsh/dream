use crate::pm::{Body, Change, Pass};
use dream_base::FxHashMap;
use dream_ir::*;

pub const BIT_ORDERS: Pass = Pass { name: "bit-orders", run };

const ZERO: u8 = u8::MAX;
const FEWEST: usize = 5;

#[derive(Clone, Copy)]
struct Order {
    root: Value,
    from: [u8; 64],
}

impl Order {
    fn of(root: Value, bits: u32) -> Order {
        Order { root, from: std::array::from_fn(|k| if (k as u32) < bits { k as u8 } else { ZERO }) }
    }
    fn moved(self, bits: u32, source: impl Fn(u32) -> Option<u32>) -> Order {
        Order { root: self.root, from: std::array::from_fn(|k| if (k as u32) < bits { source(k as u32).map_or(ZERO, |s| self.from[s as usize]) } else { ZERO }) }
    }
    fn is(&self, bits: u32, source: impl Fn(u32) -> u32) -> bool {
        (0..bits).all(|k| self.from[k as usize] as u32 == source(k))
    }
}

pub fn moves_bits(f: &Function) -> bool {
    let moves = |op: &Inst| matches!(op, Inst::Bin(BinOp::Or | BinOp::And | BinOp::Shl | BinOp::LShr, ..));
    f.blocks.iter().flat_map(|b| &b.insts).filter(|i| moves(&f.insts[**i].op)).nth(FEWEST - 1).is_some()
}

fn run(body: &mut Body) -> Change {
    if !moves_bits(&body.f) {
        return Change::None;
    }
    let cfg = body.cfg();
    let f = &mut body.f;
    let mut orders: FxHashMap<Value, Order> = FxHashMap::default();
    let mut changed = false;
    for &b in &cfg.rpo {
        for k in 0..f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[k];
            let node = f.insts[i];
            if node.count != 1 || !matches!(f.ty(node.first), Type::I16 | Type::I32 | Type::I64) {
                continue;
            }
            let Some(order) = order(f, &orders, &node.op) else { continue };
            orders.insert(node.first, order);
            let bits = f.ty(node.first).scalar_bits();
            if f.ty(order.root) != f.ty(node.first) || !matches!(node.op, Inst::Bin(BinOp::Or | BinOp::Xor | BinOp::Add | BinOp::Rotl | BinOp::Rotr, ..)) {
                continue;
            }
            let op = if order.is(bits, |k| bits - 1 - k) {
                UnOp::Bitrev
            } else if order.is(bits, |k| bits - 8 - (k & !7) + (k & 7)) {
                UnOp::Bswap
            } else {
                continue;
            };
            f.insts[i].op = Inst::Un(op, order.root);
            changed = true;
        }
    }
    if changed { Change::Insts } else { Change::None }
}

fn order(f: &Function, orders: &FxHashMap<Value, Order>, op: &Inst) -> Option<Order> {
    let known = |v: Value| orders.get(&v).copied().unwrap_or_else(|| Order::of(v, f.ty(v).scalar_bits()));
    match *op {
        Inst::Bin(op, a, c) => {
            let bits = f.ty(a).scalar_bits();
            let shift = || f.as_iconst(c).filter(|k| (0..bits as i64).contains(k)).map(|k| k as u32);
            match op {
                BinOp::Shl => shift().map(|s| known(a).moved(bits, |k| k.checked_sub(s))),
                BinOp::LShr => shift().map(|s| known(a).moved(bits, |k| Some(k + s).filter(|k| *k < bits))),
                BinOp::Rotl => shift().map(|s| known(a).moved(bits, |k| Some((k + bits - s) % bits))),
                BinOp::Rotr => shift().map(|s| known(a).moved(bits, |k| Some((k + s) % bits))),
                BinOp::And => f.as_iconst(c).map(|m| known(a).moved(bits, |k| (m >> k & 1 != 0).then_some(k))),
                BinOp::Or | BinOp::Xor | BinOp::Add => {
                    let (x, y) = (known(a), known(c));
                    let apart = x.root == y.root && x.from.iter().zip(&y.from).all(|(p, q)| *p == ZERO || *q == ZERO);
                    apart.then(|| Order { root: x.root, from: std::array::from_fn(|k| x.from[k].min(y.from[k])) })
                }
                _ => None,
            }
        }
        Inst::Un(UnOp::Bswap, a) => {
            let bits = f.ty(a).scalar_bits();
            Some(known(a).moved(bits, |k| Some(bits - 8 - (k & !7) + (k & 7))))
        }
        Inst::Un(UnOp::Bitrev, a) => {
            let bits = f.ty(a).scalar_bits();
            Some(known(a).moved(bits, |k| Some(bits - 1 - k)))
        }
        _ => None,
    }
}
