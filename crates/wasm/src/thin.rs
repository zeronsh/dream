use crate::code::{Num, Op, Var};
use crate::op::i32_add;
use crate::structure::Finished;
use dream_base::Span;
use std::collections::HashMap;

const SIZE_OF_AN_ADDRESS: usize = 3;
const SHORTEST_CONSTANT: usize = 3;

pub fn thin(out: &mut Finished, vectors: &[[u8; 16]], params: usize, locals: &mut Vec<Num>, small: bool) {
    fold_addresses(out);
    leave_out_zeros(out, vectors, params, locals.len());
    for num in [Num::F64, Num::F32, Num::V128] {
        let is_it = |op: &Op| is_zero(op, vectors) && num_of(op) == Some(num);
        if out.ops.iter().any(is_it) {
            let zero = Op::Get(another(locals, params, num));
            out.ops.iter_mut().filter(|op| is_it(op)).for_each(|op| *op = zero);
        }
    }
    if small {
        keep_constants(out, params, locals);
    }
}

fn fold_addresses(out: &mut Finished) {
    let is_sum = |ops: &[Op]| matches!(*ops, [Op::Global(_, o), Op::I32(k), Op::Plain(op)] if k >= 0 && op == i32_add && o.checked_add(k).is_some());
    if !out.ops.windows(3).any(is_sum) {
        return;
    }
    let before = std::mem::take(out);
    let mut k = 0;
    while k < before.ops.len() {
        if let Some(&[Op::Global(g, o), Op::I32(by), _]) = before.ops.get(k..k + 3).filter(|ops| is_sum(ops)) {
            out.push(Op::Global(g, o + by), before.spans[k]);
            k += 3;
        } else {
            out.push(before.ops[k], before.spans[k]);
            k += 1;
        }
    }
}

fn another(locals: &mut Vec<Num>, params: usize, num: Num) -> Var {
    locals.push(num);
    Var((params + locals.len()) as u32 - 1)
}

fn num_of(op: &Op) -> Option<Num> {
    Some(match op {
        Op::I32(_) | Op::Global(..) => Num::I32,
        Op::I64(_) => Num::I64,
        Op::F32(_) => Num::F32,
        Op::F64(_) => Num::F64,
        Op::V128(_) => Num::V128,
        _ => return None,
    })
}

fn is_zero(op: &Op, vectors: &[[u8; 16]]) -> bool {
    match *op {
        Op::I32(x) => x == 0,
        Op::I64(x) => x == 0,
        Op::F32(x) => x == 0,
        Op::F64(x) => x == 0,
        Op::V128(n) => vectors[n as usize] == [0; 16],
        _ => false,
    }
}

fn leave_out_zeros(out: &mut Finished, vectors: &[[u8; 16]], params: usize, locals: usize) {
    let mut written = vec![false; params + locals];
    written[..params].fill(true);
    let mut open: Vec<bool> = vec![];
    let mut loops = 0;
    let mut stack: Vec<usize> = vec![];
    let mut gone = vec![false; out.ops.len()];
    for (k, op) in out.ops.iter().enumerate() {
        match op {
            Op::Set(v) => {
                let from = stack.pop();
                let seen = std::mem::replace(&mut written[v.0 as usize], true);
                if let Some(from) = from
                    && !seen
                    && loops == 0
                    && is_zero(&out.ops[from], vectors)
                {
                    written[v.0 as usize] = false;
                    gone[from] = true;
                    gone[k] = true;
                }
            }
            Op::I32(_) | Op::I64(_) | Op::F32(_) | Op::F64(_) | Op::V128(_) | Op::Global(..) | Op::Get(_) => stack.push(k),
            Op::At(_) => {}
            _ => {
                stack.clear();
                match op {
                    Op::Tee(v) => written[v.0 as usize] = true,
                    Op::Block(_) | Op::If => open.push(false),
                    Op::Loop(_) => {
                        open.push(true);
                        loops += 1;
                    }
                    Op::End => loops -= open.pop().unwrap_or(false) as u32,
                    _ => {}
                }
            }
        }
    }
    if gone.contains(&true) {
        let before = std::mem::take(out);
        for (k, _) in gone.iter().enumerate().filter(|g| !g.1) {
            out.push(before.ops[k], before.spans[k]);
        }
    }
}

fn length(op: &Op) -> usize {
    let digits = |v: i64| (64 - (v ^ v >> 63).leading_zeros()) as usize / 7 + 1;
    match *op {
        Op::I32(x) => 1 + digits(x as i64),
        Op::I64(x) => 1 + digits(x),
        Op::F32(_) => 5,
        Op::F64(_) => 9,
        Op::Global(..) => SIZE_OF_AN_ADDRESS,
        _ => 0,
    }
}

fn keep_constants(out: &mut Finished, params: usize, locals: &mut Vec<Num>) {
    let key = |op: &Op| match *op {
        Op::I32(x) => (0, x as i64 as u64, 0),
        Op::I64(x) => (1, x as u64, 0),
        Op::F32(x) => (2, x as u64, 0),
        Op::F64(x) => (3, x, 0),
        Op::Global(g, o) => (4, g.0 as u64, o),
        _ => unreachable!(),
    };
    let mut seen: HashMap<(u8, u64, i32), (Op, usize)> = HashMap::new();
    let mut order = vec![];
    for op in &out.ops {
        if length(op) >= SHORTEST_CONSTANT {
            let entry = seen.entry(key(op)).or_insert_with(|| {
                order.push(key(op));
                (*op, 0)
            });
            entry.1 += 1;
        }
    }
    let mut head = Finished::default();
    let mut held = HashMap::new();
    for k in order {
        let (op, count) = seen[&k];
        let get = if params + locals.len() < 128 { 2 } else { 3 };
        let (whole, one) = (length(&op), length(&op) - get);
        if count * one > whole + get + 1 {
            let v = another(locals, params, num_of(&op).unwrap());
            head.push(op, Span::NONE);
            head.push(Op::Set(v), Span::NONE);
            held.insert(k, Op::Get(v));
        }
    }
    if held.is_empty() {
        return;
    }
    for op in &mut out.ops {
        if length(op) >= SHORTEST_CONSTANT && let Some(get) = held.get(&key(op)) {
            *op = *get;
        }
    }
    head.extend(out, 0..out.ops.len());
    *out = head;
}
