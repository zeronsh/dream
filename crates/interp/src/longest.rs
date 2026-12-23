use crate::fuzz::{Case, MEM_ALIGN};
use crate::rng::Rng;
use dream_ir::build::Builder;
use dream_ir::*;

const MOST: usize = 900;
const BESIDE: usize = 64 + MOST * 8;
const MEMORY: usize = BESIDE + MOST * 8;
const TYPES: [Type; 6] = [Type::I8, Type::I16, Type::I32, Type::I32, Type::I64, Type::F32];
const ORDERS: [Cc; 8] = [Cc::Slt, Cc::Sle, Cc::Sgt, Cc::Sge, Cc::Ult, Cc::Ule, Cc::Ugt, Cc::Uge];

pub fn generate(seed: u64) -> Case {
    let mut r = Rng::new(seed ^ 0x6c6f_6e67);
    let ty = r.pick(&TYPES);
    let bytes = ty.bytes() as usize;
    let count = if r.chance(80) { r.range(200, MOST) } else { r.range(1, 300) };
    let mut mem: Vec<u8> = (0..MEMORY).map(|_| r.below(256) as u8).collect();
    let spread = r.pick(&[3u64, 100, 1 << 40]);
    for (k, c) in mem[64..64 + count * bytes].chunks_mut(bytes).enumerate() {
        let v = match spread {
            1099511627776 => r.next(),
            _ => r.next() % spread + if r.chance(1) { k as u64 } else { 0 },
        };
        let v = if ty == Type::F32 { ((v % 1000) as f32 - 300.0).to_bits() as u64 } else { v };
        c.copy_from_slice(&v.to_le_bytes()[..bytes]);
    }
    let mut m = Module::default();
    let pointer = |r: &mut Rng| {
        let mut p = Param::new(Type::PTR);
        p.flags = Param::NONNULL | if r.chance(50) { Param::READONLY } else { 0 };
        p
    };
    let params = vec![pointer(&mut r), pointer(&mut r), Param::new(Type::I64), Param::new(ty)];
    let mut f = Function { sig: Sig { params, rets: vec![], errs: None, conv: Conv::Dream }, ..Function::default() };
    let rets = kernel(&mut Builder::start(&mut f), &mut r, ty);
    f.sig.rets = rets.clone();
    let id = m.declare("kernel", f.sig.clone(), FuncAttrs { inline: Inline::Never, ..FuncAttrs::default() });
    f.attrs = m.decls[id].attrs;
    m.define(id, f);

    let mut p = Param::new(Type::PTR);
    p.flags = Param::NONNULL;
    p.deref = MEMORY as u32;
    p.align_log2 = MEM_ALIGN.trailing_zeros() as u8;
    let mut f = Function { sig: Sig { params: vec![p], rets: vec![], errs: None, conv: Conv::Dream }, ..Function::default() };
    let mut b = Builder::start(&mut f);
    let at = b.param(0);
    let start = r.below(120) as i64 - 20;
    let args = [b.addr(at, Value::NONE, 1, 64), b.addr(at, Value::NONE, 1, BESIDE as i32), b.i64(count as i64), if ty == Type::F32 { b.f32(start as f32) } else { b.iconst(ty, start) }];
    for (k, v) in b.call(Callee::Func(id), &rets, &args).into_iter().enumerate() {
        b.store(v, at, k as i32 * 8);
    }
    b.ret(&[]);
    let entry = m.declare("main", f.sig.clone(), FuncAttrs { export: true, inline: Inline::Never, ..FuncAttrs::default() });
    f.attrs = m.decls[entry].attrs;
    m.define(entry, f);
    Case { module: m, entry, mem }
}

fn kernel(b: &mut Builder, r: &mut Rng, ty: Type) -> Vec<Type> {
    let (from, beside, n, start) = (b.param(0), b.param(1), b.param(2), b.param(3));
    let (zero, one) = (b.i64(0), b.i64(1));
    let (body, done) = (b.block(), b.block());
    let down = r.chance(25);
    let by_place = r.chance(25);
    let extra = r.chance(35);
    let narrow = r.chance(30);
    let place = if narrow && !by_place { Type::I32 } else { Type::I64 };
    let mut tys = vec![Type::I64, place];
    if !by_place {
        tys.push(ty);
    }
    if extra {
        tys.push(Type::I16);
    }
    let first = if down { b.bin(BinOp::Sub, n, one) } else { zero };
    let mut init = vec![first, b.iconst(place, 0)];
    if !by_place {
        init.push(start);
    }
    if extra {
        init.push(b.iconst(Type::I16, 7));
    }
    let ps: Vec<Value> = tys.iter().map(|t| b.f.add_param(body, *t)).collect();
    let outs: Vec<Value> = tys.iter().map(|t| b.f.add_param(done, *t)).collect();
    b.jump(body, &init);
    b.switch_to(body);
    let i = ps[0];
    let p = b.addr(from, i, ty.bytes(), 0);
    let mut key = b.load(ty, p, 0);
    let mut held = if by_place {
        let p = b.addr(from, ps[1], ty.bytes(), 0);
        b.load(ty, p, 0)
    } else {
        ps[2]
    };
    if by_place && ty != Type::F32 && r.chance(40) {
        let k = b.iconst(ty, 5);
        key = b.bin(BinOp::Xor, key, k);
        held = b.bin(BinOp::Xor, held, k);
    }
    let swapped = r.chance(30);
    let (x, y) = if swapped { (held, key) } else { (key, held) };
    let better = if ty == Type::F32 {
        let cc = r.pick(&[Fcc::Lt, Fcc::Le, Fcc::Gt, Fcc::Ge]);
        b.ins(Inst::Fcmp(cc, x, y))
    } else {
        let cc = r.pick(&ORDERS);
        b.cmp(cc, x, y)
    };
    let here = match r.below(3) {
        0 if place == Type::I64 && !by_place => b.bin(BinOp::Add, i, one),
        _ if place == Type::I32 => b.cast(CastOp::Trunc, Type::I32, i),
        _ => i,
    };
    let mut news = vec![here];
    if !by_place {
        news.push(key);
    }
    if extra {
        let p = b.addr(beside, i, 2, 0);
        news.push(b.load(Type::I16, p, 0));
    }
    let kept: Vec<Value> = if r.chance(50) {
        let (renew, meet) = (b.block(), b.block());
        let xs: Vec<Value> = tys[1..].iter().map(|t| b.f.add_param(meet, *t)).collect();
        b.br(better, renew, &[], meet, &ps[1..]);
        b.switch_to(renew);
        b.jump(meet, &news);
        b.switch_to(meet);
        xs
    } else {
        news.iter().zip(&ps[1..]).map(|(new, old)| b.ins(Inst::Select(better, *new, *old))).collect()
    };
    let next = b.bin(if down { BinOp::Sub } else { BinOp::Add }, i, one);
    let more = if down { b.cmp(Cc::Ne, i, zero) } else { b.cmp(Cc::Ult, next, n) };
    let all: Vec<Value> = [next].into_iter().chain(kept).collect();
    b.br(more, body, &all, done, &all);
    b.switch_to(done);
    b.ret(&outs);
    tys
}
