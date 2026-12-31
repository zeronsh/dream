use dream_ir::{BinOp, Builder, Callee, CastOp, Cc, Function, Inst, Module, Type, Value};

pub const TO_WIDE: &str = "gpu.half_wide";
pub const TO_HALF: &str = "gpu.half_near";

const SIGN: i64 = 0x8000;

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
