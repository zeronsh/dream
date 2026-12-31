use dream_base::half;
use dream_ir::{BinOp, Block, Builder, Callee, CastOp, Cc, Fcc, FuncId, Function, Inst, Module, Type, UnOp, Value};
use dream_opt::edit::rename_all;
use dream_opt::{Opts, dce, optimize_with};

pub const TO_WIDE: &str = "gpu.half_wide";
pub const TO_HALF: &str = "gpu.half_near";

const SIGN: i64 = 0x8000;
const DEEPEST: u32 = 8;
const MOST_TURNS: usize = 8;

fn cut(at: &mut Builder, v: Value, op: BinOp, k: i64) -> Value {
    let k = at.iconst(Type::I32, k as i32 as i64);
    at.bin(op, v, k)
}

fn below(at: &mut Builder, v: Value, end: i64, x: Value, y: Value) -> Value {
    let end = at.iconst(Type::I32, end);
    let is_below = at.ins(Inst::Cmp(Cc::Ult, v, end));
    at.ins(Inst::Select(is_below, x, y))
}

fn moved(at: &mut Builder, bits: Value, by: f32, op: BinOp) -> Value {
    let (x, by) = (at.cast(CastOp::Bitcast, Type::F32, bits), at.ins(Inst::Fconst(Type::F32, by.to_bits() as u64)));
    let r = at.bin(op, x, by);
    at.cast(CastOp::Bitcast, Type::I32, r)
}

fn wide(at: &mut Builder, half: Value) -> Value {
    let bits = at.cast(CastOp::Zext, Type::I32, half);
    let rest = cut(at, bits, BinOp::And, SIGN - 1);
    let rest = cut(at, rest, BinOp::Shl, 13);
    let small = cut(at, rest, BinOp::Or, 0x3880_0000);
    let small = moved(at, small, f32::from_bits(0x3880_0000), BinOp::FSub);
    let usual = cut(at, rest, BinOp::Add, 0x3800_0000);
    let endless = cut(at, usual, BinOp::Add, 0x3800_0000);
    let quiet = cut(at, endless, BinOp::Or, 0x0040_0000);
    let endless = below(at, rest, 0x0f80_0001, endless, quiet);
    let size = below(at, rest, 0x0f80_0000, usual, endless);
    let size = below(at, rest, 0x0080_0000, small, size);
    let sign = cut(at, bits, BinOp::And, SIGN);
    let sign = cut(at, sign, BinOp::Shl, 16);
    at.bin(BinOp::Or, size, sign)
}

fn near(at: &mut Builder, x: Value) -> Value {
    let bits = at.cast(CastOp::Bitcast, Type::I32, x);
    let size = cut(at, bits, BinOp::And, 0x7fff_ffff);
    let small = moved(at, size, 0.5, BinOp::FAdd);
    let small = cut(at, small, BinOp::Sub, 0x3f00_0000);
    let above = cut(at, size, BinOp::LShr, 13);
    let odd = cut(at, above, BinOp::And, 1);
    let up = cut(at, size, BinOp::Add, 0x0fff);
    let usual = at.bin(BinOp::Add, up, odd);
    let usual = cut(at, usual, BinOp::LShr, 13);
    let usual = cut(at, usual, BinOp::Sub, 0x1c000);
    let quiet = cut(at, above, BinOp::And, 0x3ff);
    let quiet = cut(at, quiet, BinOp::Or, 0x7e00);
    let endless = at.iconst(Type::I32, 0x7c00);
    let endless = below(at, size, 0x7f80_0001, endless, quiet);
    let half = below(at, size, 0x4780_0000, usual, endless);
    let half = below(at, size, 0x3880_0000, small, half);
    let sign = cut(at, bits, BinOp::LShr, 16);
    let sign = cut(at, sign, BinOp::And, SIGN);
    at.bin(BinOp::Or, half, sign)
}

fn write_out_in(m: &Module, f: &mut Function) {
    for b in f.blocks.ids().collect::<Vec<_>>() {
        for i in f.blocks[b].insts.clone() {
            let Inst::Call(Callee::Func(g), args) = f.insts[i].op else { continue };
            let is_wide = match m.decls[g].name.as_str() {
                TO_WIDE => true,
                TO_HALF => false,
                _ => continue,
            };
            let x = f.vals[args][0];
            let mut made = Value::NONE;
            Builder::before(f, b, i, |at| made = if is_wide { wide(at, x) } else { near(at, x) });
            f.insts[i].op = if is_wide { Inst::Cast(CastOp::Bitcast, Type::F32, made) } else { Inst::Cast(CastOp::Trunc, Type::I16, made) };
        }
    }
}

pub fn write_out(m: &mut Module) {
    if m.find(TO_WIDE).or(m.find(TO_HALF)).is_none() {
        return;
    }
    for id in m.bodies.ids().collect::<Vec<_>>() {
        if let Some(mut f) = m.bodies[id].take() {
            write_out_in(m, &mut f);
            m.bodies[id] = Some(f);
        }
    }
}

pub fn stay(m: &mut Module) {
    for d in m.decls.iter_mut().filter(|d| [TO_WIDE, TO_HALF].contains(&&*d.name)) {
        d.attrs.pure_ = true;
    }
}

fn called(m: &Module, f: &Function, v: Value, name: &str) -> Option<Value> {
    match f.def_inst(v)? {
        Inst::Call(Callee::Func(g), args) if m.decls[g].name == name => Some(f.vals[args][0]),
        _ => None,
    }
}
pub fn chosen_of_two<'a>(m: &'a Module, f: &Function, v: Value) -> Option<(&'a str, Value, Value)> {
    let Some(Inst::Call(Callee::Func(g), args)) = f.def_inst(v) else { return None };
    let name = m.decls[g].name.strip_prefix("gpu.").filter(|n| matches!(*n, "min" | "max"))?;
    Some((name, f.vals[args][0], f.vals[args][1]))
}
fn half_of(bits: u64) -> Option<u16> {
    let x = f32::from_bits(bits as u32) as f64;
    let near = half::from_f64(x);
    (half::to_f64(near) == x).then_some(near)
}
pub fn is_half(m: &Module, f: &Function, v: Value, depth: u32) -> bool {
    let is = |x: Value| depth < DEEPEST && is_half(m, f, x, depth + 1);
    match f.def_inst(v) {
        Some(Inst::Fconst(Type::F32, k)) => half_of(k).is_some(),
        Some(Inst::Bin(BinOp::FMin | BinOp::FMax, a, b)) => is(a) && is(b),
        Some(Inst::Un(UnOp::FNeg | UnOp::FAbs | UnOp::FFloor | UnOp::FCeil | UnOp::FTrunc | UnOp::FRound, a)) => is(a),
        Some(Inst::Call(..)) => called(m, f, v, TO_WIDE).is_some() || called(m, f, v, crate::chosen::HELD).is_some_and(is) || chosen_of_two(m, f, v).is_some_and(|(_, a, b)| is(a) && is(b)),
        _ => false,
    }
}

fn bits_of(m: &Module, f: &Function, bits: Value, v: Value) -> bool {
    called(m, f, v, TO_WIDE) == Some(bits) || matches!((f.def_inst(v), f.as_iconst(bits)), (Some(Inst::Fconst(_, k)), Some(b)) if half_of(k) == Some(b as u16))
}

fn least_or_most(m: &Module, f: &Function, op: Inst) -> Option<(BinOp, Value, Value)> {
    let Inst::Select(c, p, q) = op else { return None };
    let Some(Inst::Fcmp(cc, x, y)) = f.def_inst(c) else { return None };
    let (less, more) = match cc {
        Fcc::Lt => (x, y),
        Fcc::Gt => (y, x),
        _ => return None,
    };
    let fits = |a: Value, b: Value| bits_of(m, f, p, a) && bits_of(m, f, q, b);
    if fits(less, more) { Some((BinOp::FMin, less, more)) } else { fits(more, less).then_some((BinOp::FMax, more, less)) }
}

fn step(m: &Module, to_half: Option<FuncId>, f: &mut Function) -> bool {
    let mut now: Vec<Value> = f.values.ids().collect();
    let (mut is_changed, mut is_renamed) = (false, false);
    for b in f.blocks.ids().collect::<Vec<Block>>() {
        for i in f.blocks[b].insts.clone() {
            let node = f.insts[i];
            if node.count != 1 {
                continue;
            }
            let v = node.first;
            if let Some(bits) = called(m, f, v, TO_WIDE) {
                if let Some(k) = f.as_iconst(bits) {
                    f.insts[i].op = Inst::Fconst(Type::F32, (half::to_f64(k as u16) as f32).to_bits() as u64);
                    is_changed = true;
                } else if let Some(x) = called(m, f, bits, TO_HALF).filter(|x| is_half(m, f, *x, 0)) {
                    now[v.0 as usize] = x;
                    is_renamed = true;
                }
            } else if let Some(x) = called(m, f, v, TO_HALF) {
                if let Some(Inst::Fconst(_, k)) = f.def_inst(x) {
                    let bits = half::from_f64(f32::from_bits(k as u32) as f64);
                    f.insts[i].op = Inst::Iconst(f.ty(v), if f.ty(v) == Type::I16 { bits as i16 as i64 } else { bits as i64 });
                    is_changed = true;
                } else if let Some(bits) = called(m, f, x, TO_WIDE) {
                    now[v.0 as usize] = bits;
                    is_renamed = true;
                }
            } else if let Some((op, x, y)) = least_or_most(m, f, node.op).filter(|_| f.ty(v) == Type::I16)
                && let Some(g) = to_half
            {
                let made = Builder::before(f, b, i, |at| at.bin(op, x, y));
                let args = f.vals.extend([made]);
                f.insts[i].op = Inst::Call(Callee::Func(g), args);
                is_changed = true;
            }
        }
    }
    if is_renamed {
        for k in 0..now.len() {
            let mut to = now[k];
            while (to.0 as usize) < now.len() && now[to.0 as usize] != to {
                to = now[to.0 as usize];
            }
            now[k] = to;
        }
        now.extend((now.len()..f.values.len()).map(|k| Value(k as u32)));
        rename_all(f, f.blocks.ids().collect::<Vec<_>>(), &now);
    }
    is_changed || is_renamed
}

pub fn leave_out_conversions(m: &mut Module) {
    let to_half = m.find(TO_HALF);
    if to_half.or(m.find(TO_WIDE)).is_none() {
        return;
    }
    for id in m.bodies.ids().collect::<Vec<_>>() {
        if let Some(mut f) = m.bodies[id].take() {
            for _ in 0..MOST_TURNS {
                if !step(m, to_half, &mut f) {
                    break;
                }
            }
            m.bodies[id] = Some(f);
        }
    }
    optimize_with(m, &Opts::default(), &[dce::DCE]);
}
