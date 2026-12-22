use crate::fuzz::{Case, MEM_ALIGN};
use crate::rng::Rng;
use dream_ir::build::Builder;
use dream_ir::*;

const MEMORY: usize = 1024;
const TABLE: usize = 384;
const MOST: usize = 40;
const TYPES: [Type; 4] = [Type::I8, Type::I16, Type::I32, Type::I64];

pub fn generate(seed: u64) -> Case {
    let mut r = Rng::new(seed ^ 0x7365_6e74);
    let ty = r.pick(&TYPES);
    let bytes = ty.bytes() as usize;
    let count = r.range(1, MOST);
    let first = MEMORY - count * bytes;
    let mut mem: Vec<u8> = (0..MEMORY).map(|_| r.below(256) as u8).collect();
    for c in mem[first..].chunks_mut(bytes) {
        let v = 1 + r.below(100) as u64;
        c.copy_from_slice(&v.to_le_bytes()[..bytes]);
    }
    let low = r.chance(50);
    let end = if low { 0u64 } else { u64::MAX };
    mem[MEMORY - bytes..].copy_from_slice(&end.to_le_bytes()[..bytes]);

    let mut m = Module::default();
    let mut params = vec![];
    for k in 0..3 {
        let mut p = Param::new(Type::PTR);
        p.flags = Param::NONNULL | if r.chance(70) { Param::NOALIAS } else { 0 } | if k != 1 && r.chance(50) { Param::READONLY } else { 0 };
        params.push(p);
    }
    params.push(Param::new(Type::I64));
    let mut f = Function { sig: Sig { params, rets: vec![Type::I64], errs: None, conv: Conv::Dream }, ..Function::default() };
    kernel(&mut Builder::start(&mut f), &mut r, ty, low);
    let sig = f.sig.clone();
    let inline = if r.chance(50) { Inline::Never } else { Inline::Always };
    let id = m.declare("kernel", sig, FuncAttrs { inline, ..FuncAttrs::default() });
    f.attrs = m.decls[id].attrs;
    m.define(id, f);

    let mut p = Param::new(Type::PTR);
    p.flags = Param::NONNULL;
    p.deref = MEMORY as u32;
    p.align_log2 = MEM_ALIGN.trailing_zeros() as u8;
    let mut f = Function { sig: Sig { params: vec![p], rets: vec![], errs: None, conv: Conv::Dream }, ..Function::default() };
    let mut b = Builder::start(&mut f);
    let mem_at = b.param(0);
    let mut args: Vec<Value> = [first, 0, TABLE].iter().map(|a| b.addr(mem_at, Value::NONE, 1, *a as i32)).collect();
    let turns = r.pick(&[count as i64, 625, 1 << 20, i64::MAX]);
    args.push(b.i64(turns));
    let out = b.call(Callee::Func(id), &[Type::I64], &args);
    b.store(out[0], mem_at, TABLE as i32 - 8);
    b.ret(&[]);
    let sig = f.sig.clone();
    let entry = m.declare("main", sig, FuncAttrs { export: true, inline: Inline::Never, ..FuncAttrs::default() });
    f.attrs = m.decls[entry].attrs;
    m.define(entry, f);
    Case { module: m, entry, mem }
}

fn kernel(b: &mut Builder, r: &mut Rng, ty: Type, low: bool) {
    let (from, to, table, n) = (b.param(0), b.param(1), b.param(2), b.param(3));
    let (zero, one) = (b.i64(0), b.i64(1));
    let (head, body, done) = (b.block(), b.block(), b.block());
    let (i, sum) = (b.f.add_param(head, Type::I64), b.f.add_param(head, Type::I64));
    let out = b.f.add_param(done, Type::I64);
    b.jump(head, &[zero, zero]);
    b.switch_to(head);
    let at = b.addr(from, i, ty.bytes(), 0);
    let v = b.load(ty, at, 0);
    let wide = if ty == Type::I64 { v } else { b.cast(CastOp::Zext, Type::I64, v) };
    let to_ty = r.pick(&TYPES);
    let narrowed = |b: &mut Builder, x: Value| if to_ty == Type::I64 { x } else { b.cast(CastOp::Trunc, to_ty, x) };
    let early = r.chance(30);
    let store = |b: &mut Builder, x: Value| {
        let x = narrowed(b, x);
        let p = b.addr(to, i, to_ty.bytes(), 0);
        b.store(x, p, 0);
    };
    if early {
        store(b, wide);
    }
    let goes_on = match (low, r.chance(50)) {
        (true, true) => {
            let none = b.iconst(ty, 0);
            b.cmp(Cc::Ne, v, none)
        }
        (true, false) => b.cmp(Cc::Ne, wide, zero),
        (false, _) => {
            let limit = b.i64(101);
            b.cmp(Cc::Ult, wide, limit)
        }
    };
    if r.chance(60) {
        b.emit(Inst::Check(goes_on, TrapCode::Bounds));
        b.jump(body, &[]);
    } else {
        let left = if r.chance(50) { i } else { sum };
        b.br(goes_on, body, &[], done, &[left]);
    }
    b.switch_to(body);
    let mut x = wide;
    if r.chance(50) {
        let most = b.i64(31);
        let k = b.bin(BinOp::And, wide, most);
        let p = b.addr(table, k, 4, 0);
        let y = b.load(Type::I32, p, 0);
        x = b.cast(CastOp::Sext, Type::I64, y);
    }
    if r.chance(50) {
        x = b.bin(r.pick(&[BinOp::Add, BinOp::Xor, BinOp::Mul]), x, i);
    }
    if !early || r.chance(30) {
        store(b, x);
    }
    let sum = if r.chance(50) { b.bin(BinOp::Add, sum, x) } else { sum };
    let next = b.bin(BinOp::Add, i, one);
    let more = b.cmp(Cc::Ult, next, n);
    b.br(more, head, &[next, sum], done, &[sum]);
    b.switch_to(done);
    b.ret(&[out]);
}
