#![cfg(any(all(target_arch = "x86_64", target_os = "linux"), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"), feature = "arm")))]

mod common;
use common::{agree, valid};
use dream_interp::rng::Rng;
use dream_ir::verify;
use dream_ir::*;

const SCALARS: [Type; 7] = [Type::B1, Type::I8, Type::I16, Type::I32, Type::I64, Type::F32, Type::F64];
const RESULTS: i32 = 256;

fn types() -> Vec<Type> {
    let mut v: Vec<Type> = SCALARS.into();
    for s in SCALARS {
        for lanes in [2, 4, 8, 16, 32] {
            if s.vec(lanes).bytes() <= 32 {
                v.push(s.vec(lanes));
            }
        }
    }
    v
}

#[derive(Clone, Copy, PartialEq)]
enum Fill {
    Any,
    Mask,
    Divisor,
    Zero,
}

fn bytes(r: &mut Rng, ty: Type, fill: Fill) -> Vec<u8> {
    let s = ty.scalar();
    let same = r.chance(20).then(|| lane(r, s, fill));
    (0..ty.lanes()).flat_map(|_| same.unwrap_or_else(|| lane(r, s, fill)).to_le_bytes()[..s.scalar_bytes() as usize].to_vec()).collect()
}
fn lane(r: &mut Rng, s: Type, fill: Fill) -> u64 {
    match fill {
        Fill::Mask if s != Type::B1 => (r.below(2) as u64).wrapping_neg(),
        _ if s.is_float() => r.float_bits(s == Type::F32),
        Fill::Zero => 0,
        Fill::Divisor => r.int(s.scalar_bits()).max(1),
        _ => r.int(s.scalar_bits()),
    }
}

struct Probe<'t> {
    operands: &'t [(Type, Fill)],
    make: &'t dyn Fn(&mut Function, &[Value]) -> Option<Inst>,
}

fn probe(r: &mut Rng, p: &Probe, prove: bool) -> Option<bool> {
    let mut m = Module::default();
    let sig = Sig { params: vec![Param::new(Type::PTR)], rets: vec![Type::I64], errs: None, conv: Conv::Dream };
    let main = m.declare("main", sig.clone(), FuncAttrs::default());
    let mut f = Function { sig, ..Default::default() };
    let mut b = Builder::start(&mut f);
    let mem = b.param(0);
    let mut data = vec![0u8; 1024];
    let mut args = vec![];
    for (k, &(ty, fill)) in p.operands.iter().enumerate() {
        let v = bytes(r, ty, fill);
        if r.chance(25) {
            args.push(constant(&mut b, ty, &v));
        } else {
            data[k * 32..][..v.len()].copy_from_slice(&v);
            args.push(b.load(ty, mem, k as i32 * 32));
        }
    }
    if p.operands.len() > 1 && p.operands[0] == p.operands[1] && r.chance(10) {
        args[1] = args[0];
    }
    let Some(op) = (p.make)(b.f, &args) else { return None };
    let id = b.emit(op);
    let results: Vec<Value> = b.f.insts[id].results().collect();
    for (k, v) in results.iter().enumerate() {
        b.store(*v, mem, RESULTS + k as i32 * 32);
    }
    if r.chance(50) {
        for (k, v) in args.iter().enumerate() {
            b.store(*v, mem, RESULTS + 64 + k as i32 * 32);
        }
    }
    let zero = b.i64(0);
    b.ret(&[zero]);
    m.define(main, f);
    if verify::module(&m).is_err() {
        return None;
    }
    if prove {
        valid(&m);
    }
    Some(agree(m, main, data).is_ok())
}
fn constant(b: &mut Builder, ty: Type, v: &[u8]) -> Value {
    if ty.is_vector() {
        return b.vconst(ty, v);
    }
    let mut w = [0; 8];
    w[..v.len()].copy_from_slice(v);
    let bits = u64::from_le_bytes(w);
    if ty.is_float() { b.ins(Inst::Fconst(ty, bits)) } else { b.iconst(ty, (bits as i64) << (64 - ty.bytes() * 8) >> (64 - ty.bytes() * 8)) }
}
fn check(name: &str, at_least: usize, probes: impl Fn(&mut dyn FnMut(&Probe))) {
    let mut accepted = 0;
    let mut r = Rng::new(name.len() as u64 * 77 + at_least as u64);
    probes(&mut |p| {
        if probe(&mut r, p, true).is_some() {
            accepted += 1;
            let defined = (0..24).filter(|_| probe(&mut r, p, false) == Some(true)).count();
            assert!(defined >= 8, "{name}: form {accepted} is mostly undefined");
        }
    });
    assert!(accepted >= at_least, "{name}: only {accepted} forms were tested");
}

#[test]
fn binary() {
    check("binary", 673, |go| {
        for &op in BinOp::ALL {
            for ty in types() {
                let fill = if op.is_div() { Fill::Divisor } else { Fill::Any };
                let first = if matches!(op, BinOp::SDiv | BinOp::SRem) && ty.scalar() == Type::B1 { Fill::Zero } else { Fill::Any };
                go(&Probe { operands: &[(ty, first), (ty, fill)], make: &|_, v| Some(Inst::Bin(op, v[0], v[1])) });
            }
        }
    });
}
#[test]
fn unary() {
    check("unary", 265, |go| {
        for &op in UnOp::ALL {
            for ty in types() {
                go(&Probe { operands: &[(ty, if op == UnOp::MoveMask { Fill::Mask } else { Fill::Any })], make: &|_, v| Some(Inst::Un(op, v[0])) });
            }
        }
    });
}
#[test]
fn casts() {
    check("casts", 250, |go| {
        for &op in CastOp::ALL {
            for from in types() {
                for to in types() {
                    go(&Probe { operands: &[(from, Fill::Any)], make: &|_, v| Some(Inst::Cast(op, to, v[0])) });
                }
            }
        }
    });
}
#[test]
fn compares() {
    check("compares", 296, |go| {
        for ty in types() {
            for &cc in Cc::ALL {
                go(&Probe { operands: &[(ty, Fill::Any), (ty, Fill::Any)], make: &|_, v| Some(Inst::Cmp(cc, v[0], v[1])) });
            }
            for &cc in Fcc::ALL {
                go(&Probe { operands: &[(ty, Fill::Any), (ty, Fill::Any)], make: &|_, v| Some(Inst::Fcmp(cc, v[0], v[1])) });
            }
        }
    });
}
#[test]
fn selects() {
    check("selects", 60, |go| {
        for ty in types() {
            for mask in types() {
                go(&Probe { operands: &[(ty, Fill::Any), (ty, Fill::Any), (mask, Fill::Mask)], make: &|_, v| Some(Inst::Select(v[2], v[0], v[1])) });
            }
        }
    });
}
#[test]
fn scalar_arithmetic() {
    check("scalar arithmetic", 57, |go| {
        for ty in types() {
            let two = [(ty, Fill::Any), (ty, Fill::Any)];
            for &op in CkOp::ALL {
                go(&Probe { operands: &two, make: &|_, v| Some(Inst::Ck(op, v[0], v[1])) });
                go(&Probe { operands: &two, make: &|_, v| Some(Inst::Ovf(op, v[0], v[1])) });
            }
            for signed in [false, true] {
                go(&Probe { operands: &two, make: &|_, v| Some(Inst::MulWide(signed, v[0], v[1])) });
            }
            go(&Probe { operands: &[(ty, Fill::Any); 3], make: &|_, v| Some(Inst::Fma(v[0], v[1], v[2])) });
        }
    });
}
#[test]
fn products_with_constants_at_their_limits() {
    for ty in [Type::I8, Type::I16, Type::I32, Type::I64] {
        let most = u64::MAX >> (64 - ty.bytes() * 8);
        for k in [2, 3, 5, 7, 8, 10, 24, 40, 100, 127, 128, 255, 1 << 15, 65535, 1 << 31, 0xffff_ffff, 1 << 63, u64::MAX] {
            let k = k & most;
            if k < 2 {
                continue;
            }
            for (op, near) in [(CkOp::UMul, most / k), (CkOp::SMul, (most >> 1) / k), (CkOp::SMul, most - (most >> 1) / k)] {
                for x in [0, 1, near.wrapping_sub(1), near, near.wrapping_add(1), near.wrapping_add(2), most] {
                    for asks in [false, true] {
                        let mut m = Module::default();
                        let sig = Sig { params: vec![Param::new(Type::PTR)], rets: vec![Type::I64], errs: None, conv: Conv::Dream };
                        let main = m.declare("main", sig.clone(), FuncAttrs::default());
                        let mut f = Function { sig, ..Default::default() };
                        let mut b = Builder::start(&mut f);
                        let mem = b.param(0);
                        let v = b.load(ty, mem, 0);
                        let c = constant(&mut b, ty, &k.to_le_bytes());
                        let id = b.emit(if asks { Inst::Ovf(op, v, c) } else { Inst::Ck(op, v, c) });
                        let results: Vec<Value> = b.f.insts[id].results().collect();
                        for (i, r) in results.iter().enumerate() {
                            b.store(*r, mem, RESULTS + i as i32 * 32);
                        }
                        b.store(v, mem, RESULTS + 64);
                        let zero = b.i64(0);
                        b.ret(&[zero]);
                        m.define(main, f);
                        verify::module(&m).unwrap();
                        let mut data = vec![0; 1024];
                        data[..8].copy_from_slice(&x.to_le_bytes());
                        let _ = agree(m, main, data);
                    }
                }
            }
        }
    }
}
#[test]
fn lanes() {
    check("lanes", 500, |go| {
        for ty in types().into_iter().filter(|t| t.is_vector()) {
            go(&Probe { operands: &[(ty.scalar(), Fill::Any)], make: &|_, v| Some(Inst::Splat(ty, v[0])) });
            for l in 0..ty.lanes() as u8 {
                go(&Probe { operands: &[(ty, Fill::Any)], make: &|_, v| Some(Inst::Extract(v[0], l)) });
                go(&Probe { operands: &[(ty, Fill::Any), (ty.scalar(), Fill::Any)], make: &|_, v| Some(Inst::Insert(v[0], v[1], l)) });
            }
            for &op in RedOp::ALL {
                go(&Probe { operands: &[(ty, Fill::Any)], make: &|_, v| Some(Inst::Reduce(op, v[0])) });
            }
            go(&Probe { operands: &[(ty, Fill::Any), (ty, Fill::Any)], make: &|_, v| Some(Inst::ShuffleBytes(v[0], v[1])) });
        }
    });
}
#[test]
fn digests() {
    if !dream_interp::fuzz::machine_digests() {
        return;
    }
    let words = Type::I32.vec(4);
    check("digests", if cfg!(target_arch = "aarch64") { 6 } else { 30 }, |go| {
        for ty in types() {
            for &op in DigestOp::ALL.iter().filter(|op| dream_interp::fuzz::machine_knows(**op, ty)) {
                go(&Probe { operands: &[(ty, Fill::Any), (ty, Fill::Any)], make: &|_, v| Some(Inst::Digest(op, v[0], v[1])) });
                go(&Probe { operands: &[(ty, Fill::Any)], make: &|_, v| Some(Inst::Digest(op, v[0], v[0])) });
            }
        }
        if !dream_interp::fuzz::machine_knows(DigestOp::ShaMsg1, words) {
            return;
        }
        go(&Probe { operands: &[(words, Fill::Any); 3], make: &|_, v| Some(Inst::ShaRounds(v[0], v[1], v[2])) });
        go(&Probe { operands: &[(words, Fill::Any); 2], make: &|_, v| Some(Inst::ShaRounds(v[1], v[0], v[1])) });
    });
}
#[test]
fn shuffles() {
    check("shuffles", 500, |go| {
        let mut r = Rng::new(9);
        for ty in types().into_iter().filter(|t| t.is_vector()) {
            for lanes in [2, 4, 8, 16, 32] {
                if ty.scalar().vec(lanes).bytes() > 32 {
                    continue;
                }
                for kind in 0..12 {
                    let n = ty.lanes() as usize;
                    let start = r.below(2 * n);
                    let mask: Vec<u8> = (0..lanes as usize)
                        .map(|i| match kind {
                            0 => i % n,
                            1 => n - 1 - i % n,
                            2 => (i / 2 + i % 2 * n) % (2 * n),
                            3 => (start + i) % (2 * n),
                            4 | 5 => r.below(n),
                            6 => n + r.below(n),
                            7 => start,
                            _ => r.below(2 * n),
                        } as u8)
                        .collect();
                    go(&Probe {
                        operands: &[(ty, Fill::Any), (ty, Fill::Any)],
                        make: &|f, v| Some(Inst::Shuffle(v[0], v[1], f.consts.push(mask.clone().into()))),
                    });
                }
            }
        }
    });
}

fn memory_program(op: u8, size: i64, dynamic: bool, near: i32) -> (Module, FuncId) {
    let mut m = Module::default();
    let sig = Sig { params: vec![Param::new(Type::PTR)], rets: vec![Type::I64], errs: None, conv: Conv::Dream };
    let main = m.declare("main", sig.clone(), FuncAttrs::default());
    let mut f = Function { sig, ..Default::default() };
    let mut b = Builder::start(&mut f);
    let mem = b.param(0);
    let n = if dynamic { b.load(Type::I64, mem, 1016) } else { b.i64(size) };
    let keep = b.load(Type::I64, mem, 1008);
    let x = b.addr(mem, Value::NONE, 1, 33);
    let y = b.addr(mem, Value::NONE, 1, if op == 1 { 33 + near } else { 513 });
    let mut result = keep;
    match op {
        0 => drop(b.emit(Inst::MemCopy(x, y, n, 0))),
        1 => drop(b.emit(Inst::MemMove(x, y, n, 0))),
        2 => {
            let c = b.load(Type::I8, mem, 1000);
            b.emit(Inst::MemSet(x, c, n, 0));
        }
        3 | 4 => {
            let c = b.iconst(Type::I8, if op == 3 { 0 } else { -91 });
            b.emit(Inst::MemSet(x, c, n, 0));
        }
        5 => {
            let e = b.ins(Inst::MemEq(x, y, n));
            let e = b.cast(CastOp::Zext, Type::I64, e);
            result = b.bin(BinOp::Add, result, e);
        }
        _ => {
            let e = b.ins(Inst::MemCmp(x, y, n));
            let zero = b.iconst(Type::I32, 0);
            let less = b.cmp(Cc::Slt, e, zero);
            let more = b.cmp(Cc::Sgt, e, zero);
            let less = b.cast(CastOp::Zext, Type::I64, less);
            let more = b.cast(CastOp::Sext, Type::I64, more);
            let e = b.bin(BinOp::Xor, less, more);
            result = b.bin(BinOp::Add, result, e);
        }
    }
    b.store(keep, mem, 992);
    b.ret(&[result]);
    m.define(main, f);
    verify::module(&m).unwrap();
    (m, main)
}
#[test]
fn memory_blocks() {
    let mut r = Rng::new(5);
    let sizes = (0..=140).chain([159, 160, 161, 191, 192, 193, 255, 256, 257, 300, 383, 384, 400, 441]);
    for size in sizes {
        for op in 0..7 {
            for dynamic in [false, true] {
                for near in if op == 1 { [-33, -8, 1, 16, 40].as_slice() } else { &[0] } {
                    let (m, main) = memory_program(op, size, dynamic, *near);
                    if size % 7 == 0 && size < 100 {
                        valid(&m);
                    }
                    for differ in 0..4 {
                        let mut data: Vec<u8> = (0..1024).map(|_| r.next() as u8).collect();
                        if op >= 5 {
                            data.copy_within(33..481, 513);
                            if differ > 0 && size > 0 {
                                let at = if differ == 1 { size as usize - 1 } else { r.below(size as usize) };
                                data[513 + at] = r.next() as u8;
                            }
                            data[513 + size as usize] ^= 1;
                        }
                        data[1016..].copy_from_slice(&size.to_le_bytes());
                        agree(m.clone(), main, data).unwrap();
                    }
                }
            }
        }
    }
}

#[test]
fn long_fills() {
    const LONG: usize = 1 << 20;
    let mut r = Rng::new(6);
    for size in [LONG - 1, LONG, LONG + 1, LONG + 4099] {
        for op in 2..5 {
            for dynamic in [false, true] {
                let (m, main) = memory_program(op, size as i64, dynamic, 0);
                let mut data: Vec<u8> = (0..LONG + 8192).map(|i| (i * 31) as u8 ^ (i >> 8) as u8).collect();
                data[..1024].fill_with(|| r.next() as u8);
                data[1016..1024].copy_from_slice(&size.to_le_bytes());
                agree(m, main, data).unwrap();
            }
        }
    }
}
