#![cfg(any(all(target_arch = "x86_64", target_os = "freebsd"), all(any(target_arch = "x86_64", target_arch = "riscv64"), target_os = "linux"), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))))]

mod common;
#[path = "../../dream/tests/common/skipped.rs"]
mod told;
use common::{agree, agree_on_all, valid};
use dream_interp::rng::Rng;
use dream_ir::verify;
use dream_ir::*;

const SCALARS: [Type; 7] = [Type::B1, Type::I8, Type::I16, Type::I32, Type::I64, Type::F32, Type::F64];
const RESULTS: i32 = 256;

fn types() -> Vec<Type> {
    let mut v: Vec<Type> = SCALARS.into();
    for s in SCALARS {
        for lanes in [2, 4, 8, 16, 32, 64] {
            if s.vec(lanes).bytes() <= 64 {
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
    let size = ty.bytes() as usize;
    if size >= 16 && s != Type::B1 && fill == Fill::Any && r.chance(25) {
        let part: Vec<u8> = (0..1 << r.below(6)).map(|_| if s.is_float() { r.below(0x7f) } else { r.below(256) } as u8).collect();
        return part.iter().copied().cycle().take(size).collect();
    }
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

type Program = (Module, FuncId, Vec<Vec<u8>>);

#[derive(Default)]
struct Together {
    programs: Vec<Program>,
    agreed: usize,
}
impl Together {
    fn add(&mut self, m: Module, main: FuncId, memories: Vec<Vec<u8>>) {
        self.programs.push((m, main, memories));
        if self.programs.len() == 32 {
            self.agreed += agree_on_all(std::mem::take(&mut self.programs));
        }
    }
    fn agreed(self) -> usize {
        self.agreed + agree_on_all(self.programs)
    }
}

fn probe(r: &mut Rng, p: &Probe) -> Option<Program> {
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
            data[k * 64..][..v.len()].copy_from_slice(&v);
            args.push(b.ins(Inst::Load(ty, mem, k as i32 * 64, Mem::align(ty.bytes().min(32)))));
        }
    }
    if p.operands.len() > 1 && p.operands[0] == p.operands[1] && r.chance(10) {
        args[1] = args[0];
    }
    let Some(op) = (p.make)(b.f, &args) else { return None };
    let id = b.emit(op);
    let results: Vec<Value> = b.f.insts[id].results().collect();
    for (k, v) in results.iter().enumerate() {
        b.emit(Inst::Store(*v, mem, RESULTS + k as i32 * 64, Mem::align(b.f.ty(*v).bytes().min(32))));
    }
    if r.chance(50) {
        for (k, v) in args.iter().enumerate() {
            b.emit(Inst::Store(*v, mem, RESULTS + 128 + k as i32 * 64, Mem::align(b.f.ty(*v).bytes().min(32))));
        }
    }
    let zero = b.i64(0);
    b.ret(&[zero]);
    m.define(main, f);
    if verify::module(&m).is_err() {
        return None;
    }
    Some((m, main, vec![data]))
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
    let first = std::env::var("FUZZ_FIRST").map_or(0, |s| s.parse::<u64>().unwrap());
    let mut r = Rng::new((name.len() as u64 * 77 + at_least as u64).wrapping_add(first << 20));
    probes(&mut |p| {
        if let Some(program) = probe(&mut r, p) {
            valid(&program.0);
            accepted += 1;
            agree_on_all(vec![program]);
            let defined = agree_on_all((0..24).filter_map(|_| probe(&mut r, p)).collect());
            assert!(defined >= 8 || first > 0, "{name}: form {accepted} is mostly undefined, {defined}: {}", probe(&mut r, p).unwrap().0);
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
fn only_the_low_bits_of_an_amount_say_what_a_shift_leaves() {
    let (mut together, mut all) = (Together::default(), 0);
    for from in [Type::I16, Type::I32, Type::I64] {
        for to in [Type::I8, Type::I16, Type::I32].into_iter().filter(|t| t.bytes() < from.bytes()) {
            for by in [0, 7, 8, 24, 31, 40, 48, 56, 63, 72, 120, -1, -8, -56, i64::MIN, i64::MIN + 56, i64::MAX] {
                let by = by << (64 - from.scalar_bits()) >> (64 - from.scalar_bits());
                for x in [-1i64, 0x7654_3210_fedc_ba98, 1 << 63] {
                    let mut m = Module::default();
                    let sig = Sig { params: vec![Param::new(Type::PTR)], rets: vec![Type::I64], errs: None, conv: Conv::Dream };
                    let main = m.declare("main", sig.clone(), FuncAttrs::default());
                    let mut f = Function { sig, ..Default::default() };
                    let mut b = Builder::start(&mut f);
                    let mem = b.param(0);
                    let v = b.load(from, mem, 0);
                    let by = b.iconst(from, by);
                    let v = b.bin(BinOp::LShr, v, by);
                    let v = b.cast(CastOp::Trunc, to, v);
                    let v = b.cast(CastOp::Zext, Type::I64, v);
                    b.ret(&[v]);
                    m.define(main, f);
                    valid(&m);
                    together.add(m, main, vec![x.to_le_bytes().to_vec()]);
                    all += 1;
                }
            }
        }
    }
    assert_eq!(together.agreed(), all);
}
#[test]
fn a_checked_word_is_whole_when_it_is_extended() {
    let (mut together, mut all) = (Together::default(), 0);
    let ends = [0u64, 1, 2, 0x7fff_ffff, 0x8000_0000, 0xffff_fffe, 0xffff_ffff, 0xdead_beef_0000_0000, 0xdead_beef_0000_0001, 0xdead_beef_ffff_ffff, 0xdead_beef_8000_0000];
    for op in [CkOp::SAdd, CkOp::UAdd, CkOp::SSub, CkOp::USub, CkOp::SMul, CkOp::UMul] {
        for known in [None, Some(0), Some(1), Some(2), Some(3), Some(8), Some(-1)] {
            for (x, y) in ends.iter().flat_map(|x| ends.iter().map(move |y| (*x, *y))) {
                let mut m = Module::default();
                let sig = Sig { params: vec![Param::new(Type::PTR)], rets: vec![Type::I64], errs: None, conv: Conv::Dream };
                let main = m.declare("main", sig.clone(), FuncAttrs::default());
                let mut f = Function { sig, ..Default::default() };
                let mut b = Builder::start(&mut f);
                let mem = b.param(0);
                let [v, w] = [0, 8].map(|at| b.load(Type::I64, mem, at));
                b.store(v, mem, RESULTS);
                b.store(w, mem, RESULTS + 8);
                let v = b.cast(CastOp::Trunc, Type::I32, v);
                let w = if let Some(k) = known { b.iconst(Type::I32, k) } else { b.cast(CastOp::Trunc, Type::I32, w) };
                let id = b.emit(Inst::Ovf(op, v, w));
                let results: Vec<Value> = b.f.insts[id].results().collect();
                b.store(results[1], mem, RESULTS + 16);
                let whole = b.cast(CastOp::Zext, Type::I64, results[0]);
                b.ret(&[whole]);
                m.define(main, f);
                valid(&m);
                let mut data = vec![0; 1024];
                data[..8].copy_from_slice(&x.to_le_bytes());
                data[8..16].copy_from_slice(&y.to_le_bytes());
                together.add(m, main, vec![data]);
                all += 1;
            }
        }
    }
    assert_eq!(together.agreed(), all);
}
#[test]
fn products_with_constants_at_their_limits() {
    let mut together = Together::default();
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
                        together.add(m, main, vec![data]);
                    }
                }
            }
        }
    }
    together.agreed();
}
#[test]
fn places_far_away() {
    const TO: i32 = 64;
    let mut together = Together::default();
    let mut programs = 0;
    let scales = [1, 2, 3, 8, 12, 16, 17, 1 << 12, 1 << 20, (1 << 20) + 1, 1 << 27, 1 << 28, (1 << 28) + 1, 1 << 29, (1 << 29) + 1, 1 << 30, (1 << 30) + 4, i32::MAX as u32, 1 << 31, (1 << 31) + 1, u32::MAX];
    for (at, scale) in scales.into_iter().enumerate() {
        for by in [None, Some(0), Some(1), Some(2), Some(3), Some(4), Some(5), Some(16), Some(31), Some(33), Some(63)] {
            for wide in [None, Some(CastOp::Zext), Some(CastOp::Sext)] {
                for (more, disp) in [(0, 0), (0, 24), (1, 0), (-3, -4096)] {
                    let mut m = Module::default();
                    let sig = Sig { params: vec![Param::new(Type::PTR)], rets: vec![Type::I64], errs: None, conv: Conv::Dream };
                    let main = m.declare("main", sig.clone(), FuncAttrs::default());
                    let mut f = Function { sig, ..Default::default() };
                    let mut b = Builder::start(&mut f);
                    let mem = b.param(0);
                    let mut index = match wide {
                        None => b.load(Type::I64, mem, 0),
                        Some(o) => {
                            let x = b.load(Type::I32, mem, 0);
                            b.ins(Inst::Cast(o, Type::I64, x))
                        }
                    };
                    if more != 0 {
                        let k = b.i64(more);
                        index = b.ins(Inst::Bin(BinOp::Add, index, k));
                    }
                    if let Some(by) = by {
                        let k = b.i64(by);
                        index = b.ins(Inst::Bin(BinOp::Shl, index, k));
                    }
                    let far = b.load(Type::I64, mem, 16);
                    let start = b.addr(mem, far, 1, TO - disp);
                    let p = b.addr(start, index, scale, disp);
                    let found = b.load(Type::I64, p, 0);
                    b.store(found, mem, RESULTS);
                    b.store(found, p, 8);
                    let zero = b.i64(0);
                    b.ret(&[zero]);
                    m.define(main, f);
                    verify::module(&m).unwrap();
                    let memories = [1u64, 3, 0x8000_0001, 0x1_0000_0003, u64::MAX].map(|x| {
                        let read = match wide {
                            None => x,
                            Some(CastOp::Zext) => x as u32 as u64,
                            Some(_) => x as i32 as u64,
                        };
                        let index = read.wrapping_add(more as u64) << by.unwrap_or(0);
                        let mut data = vec![0; 1024];
                        data[..8].copy_from_slice(&x.to_le_bytes());
                        data[16..24].copy_from_slice(&index.wrapping_mul(scale as u64).wrapping_neg().to_le_bytes());
                        data[TO as usize..][..8].copy_from_slice(&(at as u64 + 7).to_le_bytes());
                        data
                    });
                    programs += memories.len();
                    together.add(m, main, memories.into());
                }
            }
        }
    }
    assert_eq!(together.agreed(), programs, "not every program is defined");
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
        return told::skipped("digests", "this processor has no instructions for them");
    }
    check("digests", 20, |go| {
        for ty in types() {
            for &op in DigestOp::ALL.iter().filter(|op| dream_interp::fuzz::machine_knows(**op, ty)) {
                let fill = if op == DigestOp::PackLanes { Fill::Mask } else { Fill::Any };
                go(&Probe { operands: &[(ty, Fill::Any), (op.second(ty), fill)], make: &|_, v| Some(Inst::Digest(op, v[0], v[1])) });
                go(&Probe { operands: &[(ty, fill)], make: &|_, v| Some(Inst::Digest(op, v[0], v[0])) });
            }
        }
        for &op in dream_interp::fuzz::machine_hashes() {
            let words = op.words();
            go(&Probe { operands: &[(words, Fill::Any); 3], make: &|_, v| Some(Inst::Sha(op, v[0], v[1], v[2])) });
            go(&Probe { operands: &[(words, Fill::Any); 2], make: &|_, v| Some(Inst::Sha(op, v[1], v[0], v[1])) });
        }
    });
}
#[test]
fn digests_among_more_values_than_registers() {
    if !dream_interp::fuzz::machine_digests() {
        return told::skipped("digests", "this processor has no instructions for them");
    }
    let ty = Type::I64.vec(4);
    for &op in DigestOp::ALL.iter().filter(|op| dream_interp::fuzz::machine_knows(**op, ty)) {
        patterns("digests_among_more_values_than_registers", 30, ty, 22, &|b, v, r| {
            let mut all = v.to_vec();
            for _ in 0..30 {
                let (x, y) = (r.pick(&all), r.pick(&all));
                let y = if op == DigestOp::PackLanes { b.cmp(Cc::Slt, y, x) } else { y };
                let made = b.ins(Inst::Digest(op, x, y));
                let k = r.below(all.len());
                all[k] = made;
            }
            all[1..].iter().fold(all[0], |sum, x| b.ins(Inst::Bin(BinOp::Xor, sum, *x)))
        });
    }
}
#[test]
fn shuffles() {
    check("shuffles", 500, |go| {
        let mut r = Rng::new(9);
        for ty in types().into_iter().filter(|t| t.is_vector()) {
            for lanes in [2, 4, 8, 16, 32, 64] {
                if ty.scalar().vec(lanes).bytes() > if ty.scalar() == Type::B1 { 32 } else { 64 } {
                    continue;
                }
                for kind in 0..13 {
                    let n = ty.lanes() as usize;
                    let start = r.below(2 * n);
                    let per = n.min(16 / ty.scalar_bytes() as usize);
                    let mask: Vec<u8> = (0..lanes as usize)
                        .map(|i| match kind {
                            0 => i % n,
                            1 => n - 1 - i % n,
                            2 => (i / 2 + i % 2 * n) % (2 * n),
                            3 => (start + i) % (2 * n),
                            4 | 5 => r.below(n),
                            6 => n + r.below(n),
                            7 => start,
                            8 => start / per * per + i % per,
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
    let x = b.addr(mem, Value::NONE, 1, if op == 1 { 103 } else { 33 });
    let y = b.addr(mem, Value::NONE, 1, if op == 1 { 103 + near } else { 513 });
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
        7 => {
            let e = b.ins(Inst::MemEq(x, y, n));
            let (other, join) = (b.block(), b.block());
            result = b.f.add_param(join, Type::I64);
            b.br(e, join, &[keep], other, &[]);
            b.switch_to(other);
            let e = b.un(UnOp::Not, keep);
            b.jump(join, &[e]);
            b.switch_to(join);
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
    let (mut together, mut all) = (Together::default(), 0);
    let sizes = (0..=140).chain([159, 160, 161, 191, 192, 193, 255, 256, 257, 300, 383, 384, 400, 441]);
    for size in sizes {
        for op in 0..8 {
            for dynamic in [false, true] {
                for near in if op == 1 { [-70, -33, -8, 1, 16, 40, 65].as_slice() } else { &[0] } {
                    let (m, main) = memory_program(op, size, dynamic, *near);
                    if size % 7 == 0 && size < 100 {
                        valid(&m);
                    }
                    let memories = (0..4).map(|differ| {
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
                        data
                    });
                    let memories = memories.collect();
                    together.add(m, main, memories);
                    all += 4;
                }
            }
        }
    }
    assert_eq!(together.agreed(), all);
}

#[test]
fn long_fills() {
    const LONG: usize = 1 << 20;
    let mut r = Rng::new(6);
    for size in [1 << 14, (1 << 15) - 1, 1 << 15, (1 << 15) + 77, LONG - 1, LONG, LONG + 1, LONG + 4099] {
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

fn patterns(name: &str, at_least: usize, ty: Type, count: usize, make: &dyn Fn(&mut Builder, &[Value], &mut Rng) -> Value) {
    let mut r = Rng::new(name.len() as u64 * 131 + at_least as u64);
    let mut together = Together::default();
    for _ in 0..at_least {
        let mut m = Module::default();
        let sig = Sig { params: vec![Param::new(Type::PTR)], rets: vec![Type::I64], errs: None, conv: Conv::Dream };
        let main = m.declare("main", sig.clone(), FuncAttrs::default());
        let mut f = Function { sig, ..Default::default() };
        let mut b = Builder::start(&mut f);
        let mem = b.param(0);
        let mut data = vec![0u8; 1024];
        let operands: Vec<Value> = (0..count)
            .map(|k| {
                let v = bytes(&mut r, ty, Fill::Any);
                data[k * 32..][..v.len()].copy_from_slice(&v);
                b.load(ty, mem, k as i32 * 32)
            })
            .collect();
        let v = make(&mut b, &operands, &mut r);
        b.store(v, mem, RESULTS);
        let zero = b.i64(0);
        b.ret(&[zero]);
        m.define(main, f);
        verify::module(&m).unwrap_or_else(|e| panic!("{name}: {e}"));
        let memories = (0..12).map(|_| {
            let _ = r.chance(50).then(|| (0..count).for_each(|k| data[k * 32..][..ty.bytes() as usize].copy_from_slice(&bytes(&mut r, ty, Fill::Any))));
            data.clone()
        });
        let memories = memories.collect();
        together.add(m, main, memories);
    }
    let agreed = together.agreed();
    assert!(agreed > at_least * 6, "{name}: {agreed}");
}
fn integers(bytes: u32) -> Vec<Type> {
    [Type::I8, Type::I16, Type::I32, Type::I64].into_iter().map(|s| s.vec(bytes / s.bytes())).filter(|t| t.is_vector()).collect()
}
fn every_lane(b: &mut Builder, ty: Type, k: u64) -> Value {
    let size = ty.scalar_bytes() as usize;
    b.vconst(ty, &k.to_le_bytes()[..size].repeat(ty.lanes() as usize))
}

#[test]
fn slides_beside_zeros() {
    for (one, lanes) in [(Type::I8, 16u32), (Type::I8, 32), (Type::I16, 16), (Type::I32, 8), (Type::I64, 4)] {
        let ty = one.vec(lanes);
        for start in 0..2 * lanes {
            patterns("slides beside zeros", 6, ty, 1, &|b, v, r| {
                let zero = every_lane(b, ty, 0);
                let mut mask: Vec<u8> = (0..lanes).map(|i| ((start + i) % (2 * lanes)) as u8).collect();
                if r.chance(30) {
                    mask[r.below(lanes as usize)] = r.below(2 * lanes as usize) as u8;
                }
                let c = b.f.consts.push(mask.into());
                let (x, y) = if r.chance(50) { (v[0], zero) } else { (zero, v[0]) };
                b.ins(Inst::Shuffle(x, y, c))
            });
        }
    }
}

#[test]
fn tables_of_blocks() {
    let half = Type::I8.vec(32);
    let picks = |b: &mut Builder, x: Value, y: Value, from: Vec<u8>| {
        let c = b.f.consts.push(from.into());
        b.ins(Inst::Shuffle(x, y, c))
    };
    for (w, sides, size) in [16u32, 32, 64].into_iter().flat_map(|w| [1, 2].into_iter().flat_map(move |s| [1u32, 2, 4, 8].map(|e| (w, s, e)))) {
        patterns("tables of blocks", 40, half, 6, &|b, v, r| {
            let t = Type::I8.vec(w);
            let whole = |b: &mut Builder, k: usize| picks(b, v[k], v[k + 1], (0..w as u8).collect());
            let sources = [whole(b, 0), whole(b, if r.chance(20) { 0 } else { 2 })];
            let (x, all) = (whole(b, 4), sides * w);
            let at = if size == 1 {
                let (op, k) = r.pick(&[(BinOp::And, all as u64 - 1), (BinOp::And, 2 * all as u64 - 1), (BinOp::UMin, all as u64), (BinOp::LShr, 1), (BinOp::Or, 0)]);
                let k = every_lane(b, t, k);
                b.bin(op, x, k)
            } else {
                let lanes = Type::I8.vec(w / size);
                let x = picks(b, x, x, (0..lanes.lanes() as u8).collect());
                let (op, k) = r.pick(&[(BinOp::UMin, all / size), (BinOp::And, all / size - 1), (BinOp::And, 2 * all / size - 1), (BinOp::Or, 0)]);
                let k = every_lane(b, lanes, k as u64);
                let x = b.bin(op, x, k);
                let each = picks(b, x, x, (0..w).map(|k| (k / size) as u8).collect());
                let by = every_lane(b, t, size.trailing_zeros() as u64);
                let first = b.bin(BinOp::Shl, each, by);
                let inside: Vec<u8> = (0..w).map(|k| (k % size) as u8).collect();
                let inside = b.vconst(t, &inside);
                b.bin(BinOp::Add, first, inside)
            };
            let wrong = (r.below(12), r.below(all as usize / 16) as u32);
            let mut found: Option<Value> = None;
            for k in 0..all / 16 {
                let is = |n: usize| wrong == (n, k);
                let source = sources[(k * 16 / w) as usize ^ is(0) as usize];
                let block = if is(1) { 0 } else { k % (w / 16) } * 16;
                let table = if w == 16 { source } else { picks(b, source, source, (0..w).map(|i| (block + i % 16) as u8).collect()) };
                let before = every_lane(b, t, if is(2) { 1 } else { (k as u64 * 16).wrapping_neg() });
                let past = every_lane(b, t, if is(3) { 0x71 } else { 0x70 });
                let at = if k == 0 && !is(2) { at } else { b.bin(BinOp::Add, at, before) };
                let at = b.bin(BinOp::UAddSat, at, past);
                let part = b.ins(Inst::ShuffleBytes(table, at));
                found = Some(found.map_or(part, |x| if r.chance(50) { b.bin(BinOp::Or, x, part) } else { b.bin(BinOp::Or, part, x) }));
            }
            let found = found.unwrap();
            if w < 64 {
                return found;
            }
            let (low, high) = (picks(b, found, found, (0..32).collect()), picks(b, found, found, (32..64).rev().collect()));
            b.bin(BinOp::Xor, low, high)
        });
    }
}
#[test]
fn differences_that_stop_at_zero() {
    for ty in integers(16).into_iter().chain(integers(8)).chain(integers(32)) {
        patterns("differences", 60, ty, 2, &|b, v, r| {
            let cc = Cc::ALL[r.below(Cc::ALL.len())];
            let (x, y) = if r.chance(50) { (v[0], v[1]) } else { (v[1], v[0]) };
            let c = b.cmp(cc, v[0], v[1]);
            let d = b.bin(BinOp::Sub, x, y);
            let zero = every_lane(b, ty, 0);
            let (p, q) = if r.chance(50) { (d, zero) } else { (zero, d) };
            b.ins(Inst::Select(c, p, q))
        });
    }
}
#[test]
fn sums_of_products_of_halves() {
    for lanes in [4u8, 8, 16] {
        patterns("sums of products", 40, Type::I16.vec(lanes as u32), 2, &|b, v, r| {
            let (x, y) = if r.chance(20) { (v[0], v[0]) } else { (v[0], v[1]) };
            let high = if r.chance(80) { BinOp::SMulHi } else { BinOp::UMulHi };
            let (low, high) = (b.bin(BinOp::Mul, x, y), b.bin(high, x, y));
            let odd = if r.chance(80) { [0, 1] } else { [1, 1] };
            let [p, q] = odd.map(|odd| {
                let mask = (0..lanes / 2).flat_map(|j| [2 * j + odd, lanes + 2 * j + odd]).collect();
                let mask = b.f.consts.push(mask);
                let both = b.ins(Inst::Shuffle(low, high, mask));
                b.cast(CastOp::Bitcast, Type::I32.vec(lanes as u32 / 2), both)
            });
            b.bin(BinOp::Add, p, q)
        });
    }
}
#[test]
fn one_more_while_a_condition_holds() {
    for ty in [Type::I8, Type::I16, Type::I32, Type::I64] {
        patterns("one more", 80, ty, 3, &|b, v, r| {
            let c = b.cmp(Cc::ALL[r.below(Cc::ALL.len())], v[0], v[1]);
            let c = if r.chance(20) { b.un(UnOp::Not, c) } else { c };
            let k = b.iconst(ty, [1, -1, 2, 0][r.below(4)]);
            let from = if r.chance(70) { v[2] } else { b.bin(BinOp::Mul, v[2], v[0]) };
            let more = b.bin([BinOp::Add, BinOp::Sub][r.below(2)], from, k);
            let (x, y) = if r.chance(50) { (more, from) } else { (from, more) };
            let x = b.ins(Inst::Select(c, x, y));
            if ty == Type::I64 { x } else { b.cast(CastOp::Zext, Type::I64, x) }
        });
    }
}
#[test]
fn numbers_kept_while_a_condition_holds() {
    for ty in [Type::I8, Type::I16, Type::I32, Type::I64] {
        patterns("kept numbers", 60, ty, 3, &|b, v, r| {
            let c = match r.below(4) {
                0 => b.iconst(Type::B1, r.below(2) as i64),
                _ => b.cmp(Cc::ALL[r.below(Cc::ALL.len())], v[0], v[1]),
            };
            let c = if r.chance(30) { b.un(UnOp::Not, c) } else { c };
            let all = b.cast(CastOp::Sext, ty, c);
            let (p, q) = if r.chance(50) { (all, v[2]) } else { (v[2], all) };
            b.bin(BinOp::And, p, q)
        });
    }
}
#[test]
fn distances() {
    for ty in integers(16).into_iter().chain(integers(8)) {
        patterns("distances", 60, ty, 3, &|b, v, r| {
            let (most, least) = if r.chance(50) { (BinOp::UMax, BinOp::UMin) } else { (BinOp::SMax, BinOp::SMin) };
            let least = if r.chance(80) { least } else { BinOp::UMin };
            let (p, q) = if r.chance(50) { (v[0], v[1]) } else { (v[1], v[0]) };
            let more = b.bin(most, v[0], v[1]);
            let less = b.bin(least, p, if r.chance(80) { q } else { v[2] });
            if r.chance(80) { b.bin(BinOp::Sub, more, less) } else { b.bin(BinOp::Sub, less, more) }
        });
    }
}
#[test]
fn products_of_lower_halves() {
    let ty = Type::I64.vec(2);
    patterns("lower halves", 500, ty, 3, &|b, v, r| {
        let mut side = |b: &mut Builder, v: Value| match r.below(7) {
            0 | 1 => {
                let k = every_lane(b, ty, [0xffff_ffff, 0xffff_fffe, 0x1_0000_0000, 0x1_ffff_ffff][r.below(4)]);
                b.bin(BinOp::And, v, k)
            }
            2 | 3 => {
                let k = every_lane(b, ty, [31, 32, 33, 63][r.below(4)]);
                b.bin(if r.chance(80) { BinOp::LShr } else { BinOp::AShr }, v, k)
            }
            4 | 5 => {
                let words = b.cast(CastOp::Bitcast, Type::I32.vec(4), v);
                let first = 2 * r.below(2) as u8;
                let half = b.f.consts.push(vec![first, first + 1].into());
                let half = b.ins(Inst::Shuffle(words, words, half));
                b.cast(if r.chance(80) { CastOp::Zext } else { CastOp::Sext }, ty, half)
            }
            _ => every_lane(b, ty, [0xffff_ffff, 1 << 32, 12345][r.below(3)]),
        };
        let (x, y) = (side(b, v[0]), side(b, v[1]));
        let product = b.bin(BinOp::Mul, x, y);
        match r.below(4) {
            0 => b.bin(BinOp::Add, v[2], product),
            1 => b.bin(BinOp::Sub, v[2], product),
            2 => b.bin(BinOp::Xor, x, product),
            _ => product,
        }
    });
}
#[test]
fn sizes_of_widened_lanes() {
    for ty in integers(16).into_iter().filter(|t| t.scalar() != Type::I64) {
        patterns("sizes", 100, ty, 2, &|b, v, r| {
            let lanes = ty.lanes() as u8;
            let wide = [Type::I16, Type::I32, Type::I64].into_iter().find(|t| t.bytes() == 2 * ty.scalar_bytes()).unwrap().vec(lanes as u32 / 2);
            let mut sum = every_lane(b, wide, r.next());
            for half in 0..2 {
                let from = r.below(2) as u8 * lanes / 2 + if r.chance(10) { 1 } else { 0 };
                let m = b.f.consts.push((0..lanes / 2).map(|k| (from + k) % lanes + if half == 1 && r.chance(3) { lanes } else { 0 }).collect::<Vec<u8>>().into());
                let part = b.ins(Inst::Shuffle(v[0], v[1], m));
                let part = b.cast(if r.chance(90) { CastOp::Sext } else { CastOp::Zext }, wide, part);
                let size = b.un(UnOp::Abs, part);
                sum = b.bin(BinOp::Add, sum, size);
            }
            sum
        });
    }
}
#[test]
fn shifts_into_narrow_lanes() {
    for ty in integers(16).into_iter().filter(|t| t.scalar() != Type::I8) {
        let bits = ty.scalar_bits();
        patterns("narrow lanes", 200, ty, 2, &|b, v, r| {
            let lanes = ty.lanes();
            let narrow = [Type::I8, Type::I16, Type::I32].into_iter().find(|t| 2 * t.bytes() == ty.scalar_bytes()).unwrap().vec(lanes);
            let shift = 1 + r.below(bits as usize - 1) as u32;
            let (same, whole) = (r.chance(80), r.chance(50));
            let mut part = |b: &mut Builder, v: Value| {
                let shift = if same { shift } else { 1 + r.below(bits as usize - 1) as u32 };
                let half = every_lane(b, ty, 1u64 << (shift - r.below(2).min(shift as usize) as u32));
                let v = if r.chance(60) { b.bin(BinOp::Add, v, half) } else { v };
                let k = every_lane(b, ty, shift as u64);
                let v = b.bin(if r.chance(50) { BinOp::LShr } else { BinOp::AShr }, v, k);
                if whole { b.cast(CastOp::Bitcast, narrow.scalar().vec(2 * lanes), v) } else { b.cast(CastOp::Trunc, narrow, v) }
            };
            let (x, y) = (part(b, v[0]), part(b, v[1]));
            let step = 1 + whole as u8;
            let all = b.f.consts.push((0..2 * lanes as u8).map(|k| k * step).collect::<Vec<u8>>().into());
            b.ins(Inst::Shuffle(x, y, all))
        });
    }
}
#[test]
fn moves_of_moved_lanes() {
    let types: Vec<Type> = integers(16).into_iter().chain([Type::F32.vec(4), Type::F64.vec(2)]).collect();
    let start = Type::I8.vec(16);
    patterns("moved lanes", 4000, start, 3, &|b, v, r| {
        let mut all = v.to_vec();
        for _ in 0..2 + r.below(6) {
            let ty = types[r.below(types.len())];
            let pick = |b: &mut Builder, r: &mut Rng| {
                let v = all[all.len() - 1 - r.below(all.len().min(4))];
                if b.f.ty(v) == ty { v } else { b.cast(CastOp::Bitcast, ty, v) }
            };
            let (x, y) = (pick(b, r), pick(b, r));
            let n = ty.lanes() as usize;
            let kind = r.below(9);
            let start = r.below(2 * n);
            let next = if kind == 8 && !ty.is_float() {
                let k = every_lane(b, ty, 8 * r.below(ty.scalar_bytes() as usize) as u64 + if r.chance(10) { 1 } else { 0 });
                b.bin([BinOp::Shl, BinOp::LShr, BinOp::AShr][r.below(3)], x, k)
            } else {
                let mask: Vec<u8> = (0..n)
                    .map(|i| match kind {
                        0 => 2 * i,
                        1 => 2 * i + 1,
                        2 => i / 2 + i % 2 * n,
                        3 => n / 2 + i / 2 + i % 2 * n,
                        4 => (start + i) % (2 * n),
                        5 => i,
                        6 => (i & !1) + i % 2 * n,
                        _ => r.below(2 * n),
                    } as u8)
                    .collect();
                let mask = b.f.consts.push(mask.into());
                b.ins(Inst::Shuffle(x, y, mask))
            };
            all.push(next);
        }
        let last = *all.last().unwrap();
        if b.f.ty(last) == start { last } else { b.cast(CastOp::Bitcast, start, last) }
    });
}

fn counting_program(r: &mut Rng) -> (Module, FuncId, Vec<u8>) {
    let mut m = Module::default();
    let sig = Sig { params: vec![Param::new(Type::PTR)], rets: vec![Type::I64], errs: None, conv: Conv::Dream };
    let main = m.declare("main", sig.clone(), FuncAttrs::default());
    let mut f = Function { sig, ..Default::default() };
    let mut b = Builder::start(&mut f);
    let mem = b.param(0);
    let step = [1i64, 2, 4, -1, -3][r.below(5)];
    let rounds = 1 + r.below(12) as i64;
    let first = r.below(20) as i64 + if step < 0 { 90 } else { 0 };
    let mut data: Vec<u8> = (0..1024).map(|_| r.next() as u8).collect();
    data[..8].copy_from_slice(&(first + step * rounds).to_le_bytes());
    data[8..16].copy_from_slice(&first.to_le_bytes());
    let known = |b: &mut Builder, r: &mut Rng, k: i64, at: i32| if r.chance(30) { b.i64(k) } else { b.load(Type::I64, mem, at) };
    let mut end = known(&mut b, r, first + step * rounds, 0);
    let mut start = known(&mut b, r, first, 8);
    let mut total = b.i64(7);
    for _ in 0..1 + r.below(3) {
        let (body, after) = (b.block(), b.block());
        b.jump(body, &[total, start]);
        let (sum, counter) = (b.f.add_param(body, Type::I64), b.f.add_param(body, Type::I64));
        b.switch_to(body);
        let mut now = sum;
        for _ in 0..1 + r.below(3) {
            let scale = [1, 2, 4][r.below(3)];
            let base = b.addr(mem, Value::NONE, 1, 256);
            let base = if r.chance(50) { mem } else { base };
            let p = b.addr(base, counter, scale, 128 * r.below(2) as i32);
            let v = b.load(Type::I8, p, r.below(9) as i32);
            let v = b.cast(CastOp::Zext, Type::I64, v);
            now = b.bin(BinOp::Add, now, v);
            if r.chance(30) {
                let q = b.addr(mem, counter, scale, 520);
                let low = b.cast(CastOp::Trunc, Type::I8, now);
                b.store(low, q, 0);
            }
        }
        if r.chance(15) {
            now = b.bin(BinOp::Xor, now, counter);
        }
        let by = b.i64(step);
        let next = b.bin(BinOp::Add, counter, by);
        if r.chance(10) {
            now = b.bin(BinOp::Add, now, next);
        }
        let (x, y) = if r.chance(50) { (next, end) } else { (end, next) };
        let hands = r.chance(50);
        let left = if hands { b.f.add_param(after, Type::I64) } else { next };
        let out = if hands { vec![next] } else { vec![] };
        if r.chance(50) {
            let again = b.cmp(Cc::Ne, x, y);
            b.br(again, body, &[now, next], after, &out);
        } else {
            let done = b.cmp(Cc::Eq, x, y);
            b.br(done, after, &out, body, &[now, next]);
        }
        b.switch_to(after);
        total = b.bin(BinOp::Add, now, left);
        start = left;
        let more = b.i64(step * (1 + r.below(6) as i64));
        end = b.bin(BinOp::Add, if r.chance(50) { left } else { next }, more);
    }
    b.ret(&[total]);
    m.define(main, f);
    verify::module(&m).unwrap();
    (m, main, data)
}
#[test]
fn counters_that_only_find_places() {
    let mut r = Rng::new(77);
    let mut together = Together::default();
    for _ in 0..3000 {
        let (m, main, data) = counting_program(&mut r);
        together.add(m, main, vec![data]);
    }
    let agreed = together.agreed();
    assert!(agreed > 2000, "{agreed}");
}

#[test]
fn lanes_that_come_from_memory_and_go_there() {
    let mut r = Rng::new(131);
    let mut together = Together::default();
    for turn in 0..600 {
        let mut m = Module::default();
        let sig = Sig { params: vec![Param::new(Type::PTR)], rets: vec![Type::I64], errs: None, conv: Conv::Dream };
        let main = m.declare("main", sig.clone(), FuncAttrs::default());
        let mut f = Function { sig, ..Default::default() };
        let mut b = Builder::start(&mut f);
        let mem = b.param(0);
        let lane = [Type::I32, Type::F32, Type::I64, Type::F64, Type::I16][turn % 5];
        let ty = lane.vec(16 / lane.bytes());
        let zero = b.i64(0);
        let (body, after) = (b.block(), b.block());
        b.jump(body, &[zero]);
        let at = b.f.add_param(body, Type::I64);
        b.switch_to(body);
        let load = |b: &mut Builder, r: &mut Rng| {
            let p = b.addr(mem, at, 1, r.below(8) as i32 * lane.bytes() as i32);
            b.load(lane, p, 0)
        };
        let first = load(&mut b, &mut r);
        let mut v = if r.chance(90) { b.ins(Inst::Splat(ty, first)) } else { b.vconst(ty, &[0; 16]) };
        let mut order: Vec<u8> = (0..ty.lanes() as u8).collect();
        for k in (1..order.len()).rev() {
            order.swap(k, r.below(k + 1));
        }
        order.truncate(if r.chance(80) { order.len() - 1 } else { order.len() });
        if r.chance(15) {
            order.push(order[0]);
        }
        for k in order {
            let x = load(&mut b, &mut r);
            v = b.ins(Inst::Insert(v, x, k));
            if r.chance(5) {
                b.store(x, mem, RESULTS + 512);
            }
        }
        let to = b.addr(mem, at, 1, RESULTS);
        b.store(v, to, 0);
        if r.chance(10) {
            b.store(v, mem, RESULTS + 256);
        }
        let step = b.i64(16);
        let place = b.bin(BinOp::Add, at, step);
        let end = b.i64(64);
        let more = b.cmp(Cc::Ne, place, end);
        b.br(more, body, &[place], after, &[]);
        b.switch_to(after);
        b.ret(&[zero]);
        m.define(main, f);
        verify::module(&m).unwrap_or_else(|e| panic!("{e}"));
        together.add(m, main, vec![(0..1024).map(|_| r.below(256) as u8).collect()]);
    }
    let agreed = together.agreed();
    assert!(agreed == 600, "{agreed}");
}
#[test]
fn arrays_that_are_walked_at_several_places() {
    let mut together = Together::default();
    let mut r = Rng::new(177);
    for turn in 0..900 {
        let mut m = Module::default();
        let sig = Sig { params: vec![Param::new(Type::PTR)], rets: vec![Type::I64], errs: None, conv: Conv::Dream };
        let main = m.declare("main", sig.clone(), FuncAttrs::default());
        let mut f = Function { sig, ..Default::default() };
        let mut b = Builder::start(&mut f);
        let mem = b.param(0);
        let ty = [Type::I8, Type::I16, Type::I32, Type::I64, Type::F32, Type::F64, Type::I8.vec(16), Type::F32.vec(4), Type::I32.vec(2)][turn % 9];
        let size = ty.bytes() as i32;
        let arrays = 1 + r.below(3);
        let per_round = 1 + r.below(4) as i32;
        let rounds = 1 + r.below(5) as i64;
        let scale = if r.chance(50) { size as u32 } else { 1 };
        let step = (per_round * size) as i64 / scale as i64;
        let begins = if r.chance(30) { step * r.below(3) as i64 } else { 0 };
        let (zero, first) = (b.i64(0), b.i64(begins));
        let (body, after) = (b.block(), b.block());
        b.jump(body, &[first, zero]);
        let at = b.f.add_param(body, Type::I64);
        let sum = b.f.add_param(body, Type::I64);
        b.switch_to(body);
        let bases: Vec<Value> = (0..arrays).map(|k| b.addr(mem, Value::NONE, 1, 128 + 512 * k as i32)).collect();
        let walked: Vec<Value> = bases.iter().map(|base| b.addr(*base, at, scale, 0)).collect();
        let mut got = vec![];
        let mut order: Vec<i32> = (0..per_round).collect();
        if r.chance(30) {
            order.reverse();
        }
        for k in &order {
            for p in &walked {
                let off = (k + if r.chance(10) { r.below(5) as i32 - 2 } else { 0 }) * size;
                if r.chance(60) || got.is_empty() {
                    got.push(b.load(ty, *p, off));
                } else {
                    let v = got[r.below(got.len())];
                    b.store(v, *p, off);
                }
            }
        }
        let last = *got.last().unwrap();
        let to = b.addr(mem, at, scale, 128 + 512 * 3);
        b.store(last, to, 0);
        let place = if r.chance(20) { b.cast(CastOp::PtrToInt, Type::I64, walked[0]) } else { at };
        let from = b.cast(CastOp::PtrToInt, Type::I64, mem);
        let place = if place == at { at } else { b.bin(BinOp::Sub, place, from) };
        let sum = b.bin(BinOp::Add, sum, place);
        let by = b.i64(step);
        let next = b.bin(BinOp::Add, at, by);
        let end = b.i64(begins + step * rounds);
        let more = b.cmp(Cc::Ne, next, end);
        b.br(more, body, &[next, sum], after, &[]);
        b.switch_to(after);
        let whole = if r.chance(50) { b.bin(BinOp::Add, sum, next) } else { sum };
        b.ret(&[whole]);
        m.define(main, f);
        verify::module(&m).unwrap_or_else(|e| panic!("{e}"));
        together.add(m, main, vec![(0..4096).map(|_| r.below(256) as u8).collect()]);
    }
    assert_eq!(together.agreed(), 900);
}
#[test]
fn sums_of_widened_lanes() {
    let mut r = Rng::new(78);
    let mut together = Together::default();
    for turn in 0..1500 {
        let mut m = Module::default();
        let sig = Sig { params: vec![Param::new(Type::PTR)], rets: vec![Type::I64], errs: None, conv: Conv::Dream };
        let main = m.declare("main", sig.clone(), FuncAttrs::default());
        let mut f = Function { sig, ..Default::default() };
        let mut b = Builder::start(&mut f);
        let mem = b.param(0);
        let from = [Type::I8, Type::I16, Type::I32][turn % 3].vec(16 >> (turn % 3));
        let to = if turn % 3 == 2 || r.chance(50) { Type::I64.vec(2) } else { Type::I32.vec(4) };
        let signed = r.chance(40);
        let pieces = (from.lanes() / to.lanes()) as usize;
        let sources = 1 + r.below(2);
        let zero = b.i64(0);
        let mut all: Vec<Value> = (0..pieces * sources).map(|k| if r.chance(70) { every_lane(&mut b, to, 0) } else { b.load(to, mem, 512 + 16 * (k as i32 % 8)) }).collect();
        all.push(zero);
        let (body, after) = (b.block(), b.block());
        b.jump(body, &all);
        let sums: Vec<Value> = (0..pieces * sources).map(|_| b.f.add_param(body, to)).collect();
        let at = b.f.add_param(body, Type::I64);
        b.switch_to(body);
        let (mut next, mut order) = (vec![Value::NONE; sums.len()], (0..sums.len()).collect::<Vec<_>>());
        if r.chance(30) {
            order.reverse();
        }
        for source in 0..sources {
            let p = b.addr(mem, at, 1, 128 * source as i32);
            let v = b.load(from, p, 0);
            let mut parts = vec![v];
            while b.f.ty(parts[0]) != to {
                parts = parts
                    .into_iter()
                    .flat_map(|v| {
                        let ty = b.f.ty(v);
                        let (half, lane) = (ty.lanes() / 2, [Type::I16, Type::I32, Type::I64][ty.scalar_bytes().ilog2() as usize]);
                        [0, half].map(|first| {
                            let first = if r.chance(1) { 1 } else { first };
                            let m = b.f.consts.push((0..half).map(|k| (first + k) as u8).collect::<Vec<u8>>().into());
                            let part = b.ins(Inst::Shuffle(v, v, m));
                            let odd = r.chance(1);
                            b.cast(if signed != odd { CastOp::Sext } else { CastOp::Zext }, lane.vec(half), part)
                        })
                    })
                    .collect();
            }
            for (k, v) in parts.into_iter().enumerate() {
                let to = order[source * pieces + k];
                let sum = sums[to];
                next[to] = if r.chance(50) { b.bin(BinOp::Add, sum, v) } else { b.bin(BinOp::Add, v, sum) };
            }
        }
        let step = b.i64(16);
        let place = b.bin(BinOp::Add, at, step);
        let end = b.i64(16 * (1 + r.below(8)) as i64);
        let more = b.cmp(Cc::Ne, place, end);
        let mut args = next.clone();
        args.push(place);
        b.br(more, body, &args, after, &[]);
        b.switch_to(after);
        let mut left = next.clone();
        if r.chance(10) {
            left.push(next[0]);
        }
        let total = |b: &mut Builder, some: &[Value]| {
            let v = some[1..].iter().fold(some[0], |x, y| b.bin(BinOp::Add, x, *y));
            let v = b.ins(Inst::Reduce(RedOp::Add, v));
            if b.f.ty(v) == Type::I64 { v } else { b.cast(CastOp::Zext, Type::I64, v) }
        };
        let apart = r.below(left.len());
        let result = if r.chance(80) {
            total(&mut b, &left)
        } else {
            let first = total(&mut b, &left[..apart + 1]);
            if apart + 1 < left.len() {
                let rest = total(&mut b, &left[apart + 1..]);
                b.bin(BinOp::Xor, first, rest)
            } else {
                first
            }
        };
        if r.chance(10) {
            b.store(next[0], mem, 768);
        }
        b.ret(&[result]);
        m.define(main, f);
        verify::module(&m).unwrap();
        let data: Vec<u8> = (0..1024).map(|_| r.next() as u8).collect();
        together.add(m, main, vec![data]);
    }
    let agreed = together.agreed();
    assert!(agreed > 1400, "{agreed}");
}

#[test]
fn places_in_rows() {
    let mut r = Rng::new(79);
    let mut together = Together::default();
    for _ in 0..1500 {
        let mut m = Module::default();
        let sig = Sig { params: vec![Param::new(Type::PTR)], rets: vec![Type::I64], errs: None, conv: Conv::Dream };
        let main = m.declare("main", sig.clone(), FuncAttrs::default());
        let mut f = Function { sig, ..Default::default() };
        let mut b = Builder::start(&mut f);
        let mem = b.param(0);
        let (zero, one) = (b.i64(0), b.i64(1));
        let depth = 1 + r.below(3);
        let mut places = vec![b.load(Type::I64, mem, 0), zero];
        let mut sum = zero;
        let mut open: Vec<(Block, Value, Block)> = vec![];
        for _ in 0..depth {
            let (body, after) = (b.block(), b.block());
            b.jump(body, &[zero, sum]);
            let i = b.f.add_param(body, Type::I64);
            sum = b.f.add_param(body, Type::I64);
            b.switch_to(body);
            open.push((body, i, after));
            let row = b.i64([1, 5, 8, 16][r.below(4)]);
            places.push(i);
            let row = b.bin(BinOp::Mul, i, row);
            places.push(row);
        }
        for left in (0..depth).rev() {
            let inside = 2 + 2 * (left + 1);
            for _ in 0..1 + r.below(4) {
                let (x, y) = (places[r.below(inside)], places[r.below(inside)]);
                let index = b.bin(BinOp::Add, x, y);
                let scale = [1, 2, 4][r.below(3)];
                let base = if r.chance(70) { mem } else { b.addr(mem, places[r.below(inside)], 1, 8) };
                let p = b.addr(base, index, scale, 8 + r.below(9) as i32);
                let v = b.load(Type::I8, p, r.below(3) as i32);
                let v = b.cast(CastOp::Zext, Type::I64, v);
                sum = b.bin(BinOp::Add, sum, v);
                if r.chance(20) {
                    sum = b.bin(BinOp::Xor, sum, index);
                }
                if r.chance(20) {
                    let low = b.cast(CastOp::Trunc, Type::I8, sum);
                    let q = b.addr(mem, index, scale, 500);
                    b.store(low, q, 0);
                }
            }
            let (body, i, after) = open.pop().unwrap();
            let next = b.bin(BinOp::Add, i, one);
            let end = b.i64(1 + r.below(5) as i64);
            let more = b.cmp(if r.chance(50) { Cc::Ne } else { Cc::Ult }, next, end);
            b.br(more, body, &[next, sum], after, &[]);
            b.switch_to(after);
        }
        b.ret(&[sum]);
        m.define(main, f);
        verify::module(&m).unwrap();
        let mut data: Vec<u8> = (0..1024).map(|_| r.next() as u8).collect();
        data[..8].copy_from_slice(&(r.below(40) as u64).to_le_bytes());
        together.add(m, main, vec![data]);
    }
    let agreed = together.agreed();
    assert!(agreed > 1200, "{agreed}");
}

#[test]
fn constants_that_look_like_system_calls() {
    for call in ["010000d4", "011000d4"] {
        let text = format!(
            "func @main(v0: ptr) -> i64 export {{
b0:
  v1 = load.i64x2 v0
  v2 = vconst.i64x2 x08082056{call}{call}7f0040ff
  v3 = xor v1, v2
  v4 = extract v3, 0
  v5 = extract v3, 1
  v6 = xor v4, v5
  ret v6
}}
"
        );
        let m = parse::parse_module(&text).unwrap();
        let main = m.find("main").unwrap();
        agree(m, main, vec![7; 1024]).unwrap();
    }
}

#[test]
fn masks_put_together_and_counted() {
    for lanes in [2, 4, 8, 16] {
        for ty in integers(8 * lanes).into_iter().chain(integers(16)).filter(|t| t.lanes() == lanes && t.bytes() <= 16) {
            patterns("masks", 40, ty, 4, &|b, v, r| {
                let sorted = r.chance(50);
                let mut masks: Vec<Value> = v
                    .iter()
                    .map(|&x| {
                        let x = if sorted { b.cmp([Cc::Slt, Cc::Ne, Cc::Uge][r.below(3)], x, v[r.below(4)]) } else { x };
                        b.un(UnOp::MoveMask, x)
                    })
                    .collect();
                let wide = lanes * 4 > 32;
                if wide {
                    masks.iter_mut().for_each(|m| *m = b.cast(CastOp::Zext, Type::I64, *m));
                }
                let ty = if wide { Type::I64 } else { Type::I32 };
                let used = [2, 4][r.below(2)];
                let shuffled = r.chance(10);
                let mut all = masks[0];
                for (k, m) in masks.iter().enumerate().take(used).skip(1) {
                    let by = b.iconst(ty, (lanes as usize * if shuffled { r.below(4) } else { k }) as i64);
                    let m = b.bin(BinOp::Shl, *m, by);
                    all = b.bin(BinOp::Or, all, m);
                }
                let count = b.un(UnOp::MoveMask, v[3]);
                let count = if r.chance(50) { b.cast(CastOp::Zext, Type::I64, count) } else { count };
                let count = b.un(UnOp::Popcnt, count);
                let count = if b.f.ty(count) == Type::I32 { b.cast(CastOp::Zext, Type::I64, count) } else { count };
                let all = if wide { all } else { b.cast(CastOp::Zext, Type::I64, all) };
                let k = b.i64(8);
                let count = b.bin(BinOp::Mul, count, k);
                b.bin(BinOp::Add, all, count)
            });
        }
    }
}

#[test]
fn masks_of_which_some_lanes_count() {
    let mut looked = 0;
    for seed in 0..600 {
        let r = &mut Rng::new(seed);
        let (one, lanes) = [("i8", 16u32), ("i8", 8), ("i16", 8), ("i32", 4), ("i64", 2), ("f32", 4)][r.below(6)];
        let every = (1i64 << lanes) - 1;
        let set = |r: &mut Rng| [every, every >> 2, r.below(1 << lanes.min(15)) as i64 & every, 1, every & !1][r.below(5)];
        let mut body = String::new();
        let mut n = 40;
        let mut known: Vec<u32> = vec![];
        for k in 0..3 {
            let how = if one == "f32" { "fcmp.olt" } else { ["cmp.eq", "cmp.slt", "cmp.ne"][r.below(3)] };
            body += &format!("  v{} = {how} v{}, v{}\n  v{} = movemask v{}\n", n, 10 + k, 10 + (k + 1) % 3, n + 1, n);
            known.push(n + 1);
            n += 2;
        }
        for _ in 0..r.below(5) {
            let x = known[r.below(known.len())];
            let y = known[r.below(known.len())];
            match r.below(6) {
                0 | 1 => body += &format!("  v{} = iconst.i32 {}\n  v{} = and v{x}, v{}\n", n, set(r), n + 2, n),
                2 => body += &format!("  v{} = not v{x}\n  v{} = iconst.i32 {}\n  v{} = and v{}, v{}\n", n, n + 1, set(r), n + 2, n, n + 1),
                k => body += &format!("  v{} = {} v{x}, v{y}\n", n + 2, ["and", "or", "xor"][k - 3]),
            }
            known.push(n + 2);
            n += 3;
        }
        let (last, other) = (known[known.len() - 1], known[r.below(known.len())]);
        body += &format!("  v{} = iconst.i32 {}\n  v{} = cmp.{} v{other}, v{}\n  v30 = zext.i64 v{}\n", n, if r.chance(50) { set(r) } else { 0 }, n + 1, ["eq", "ne"][r.below(2)], n, n + 1);
        let counts = if r.chance(10) { format!("  v29 = zext.i64 v{last}\n  v31 = add v30, v29\n") } else { "  v31 = or v30, v30\n".into() };
        let text = format!(
            "func @f(v0: ptr) -> i64 export {{
b0:
  v10 = load.{one}x{lanes} v0 + 0 align 8
  v11 = load.{one}x{lanes} v0 + 16 align 8
  v12 = load.{one}x{lanes} v0 + 32 align 8
  v13 = iconst.i32 0
  v14 = iconst.i32 1
  v15 = iconst.i64 37
{body}{counts}  jump b1(v{last}, v31)
b1(v16: i32, v17: i64):
  v18 = cmp.ne v16, v13
  br v18, b2, b3
b2:
  v19 = ctz v16
  v20 = zext.i64 v19
  v21 = mul v17, v15
  v22 = add v21, v20
  v23 = sub v16, v14
  v24 = and v16, v23
  jump b1(v24, v22)
b3:
  ret v17
}}
"
        );
        let m = parse::parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        valid(&m);
        for _ in 0..3 {
            let mem: Vec<u8> = (0..96).map(|k| if one == "f32" { [0, 0, 128, 63 + r.below(2) as u8][k % 4] } else { [0, 1, 255][r.below(3)] }).collect();
            looked += agree(m.clone(), FuncId(0), mem).is_ok() as usize;
        }
    }
    assert!(looked > 1700, "{looked}");
}

#[test]
fn quotients_of_integers() {
    for (from, to) in [(Type::I32.vec(4), Type::F32.vec(4)), (Type::I16.vec(4), Type::F32.vec(4)), (Type::I8.vec(4), Type::F32.vec(4)), (Type::I32.vec(2), Type::F64.vec(2)), (Type::I64.vec(2), Type::F64.vec(2)), (Type::I64.vec(4), Type::F32.vec(4))] {
        patterns("quotients", 60, from, 1, &|b, v, r| {
            let x = b.cast([CastOp::SiToFp, CastOp::UiToFp][r.below(2)], to, v[0]);
            let k = 1 - r.below(40) as i32;
            let mut k = if to.scalar() == Type::F64 { 2f64.powi(2 * k).to_le_bytes().to_vec() } else { 2f32.powi(k).to_le_bytes().to_vec() };
            if r.chance(20) {
                let last = k.len() - 1;
                k[r.below(last)..].iter_mut().take(1).for_each(|b| *b ^= 128);
            }
            let k = b.vconst(to, &k.repeat(to.lanes() as usize));
            b.bin(BinOp::FMul, x, k)
        });
    }
}

#[test]
fn rows_of_three_are_taken_apart() {
    for ty in [Type::I8, Type::I16, Type::I32, Type::F32, Type::I64].map(|s| s.vec(16 / s.bytes())) {
        patterns("thirds", 120, Type::I8.vec(32), 8, &|b, _, r| {
            let mem = b.param(0);
            let lanes = ty.lanes() as usize;
            let group = (1usize..).take_while(|g| g * 3 <= lanes || *g == 1).filter(|g| g.is_power_of_two()).nth(r.below(3)).unwrap_or(1);
            let groups = 1 + r.below(2);
            let mut sum = b.i64(0);
            for k in 0..groups as i32 {
                let at = k * 48 + r.below(3) as i32 * 8;
                let near = r.chance(80);
                let mut from: Vec<Value> = (0..3).map(|j| b.ins(Inst::Load(ty, mem, at + 16 * j + if near || j < 2 { 0 } else { 4 }, Mem::align(1)))).collect();
                if r.chance(10) {
                    from.swap(0, 2);
                }
                if r.chance(20) {
                    b.ins(Inst::Store(from[r.below(3)], mem, 100, Mem::align(1)));
                }
                let mut parts = vec![];
                for which in 0..3 {
                    let which = if r.chance(95) { which } else { r.below(3) };
                    let place = |j: usize| (3 * (j / group) + which) * group + j % group;
                    let first = (0..lanes).map(|j| if place(j) < 2 * lanes { place(j) as u8 } else { r.below(2 * lanes) as u8 }).collect::<Vec<u8>>();
                    let last = (0..lanes).map(|j| if place(j) % (3 * lanes) < 2 * lanes { j as u8 } else { (place(j) % (3 * lanes) - lanes) as u8 }).collect::<Vec<u8>>();
                    let (first, last) = (b.f.consts.push(first.into()), b.f.consts.push(last.into()));
                    let part = b.ins(Inst::Shuffle(from[0], from[1], first));
                    parts.push(b.ins(Inst::Shuffle(part, from[2], last)));
                    if r.chance(10) {
                        b.ins(Inst::Store(part, mem, 60, Mem::align(1)));
                    }
                }
                if r.chance(15) {
                    parts.push(from[r.below(3)]);
                }
                for (k, p) in parts.into_iter().enumerate() {
                    let whole = b.cast(CastOp::Bitcast, Type::I64.vec(2), p);
                    for lane in 0..2 {
                        let v = b.ins(Inst::Extract(whole, lane));
                        let m = b.i64((k as i64 * 2 + lane as i64) * 2 + 3);
                        let v = b.bin(BinOp::Mul, v, m);
                        sum = b.bin(BinOp::Add, sum, v);
                    }
                }
            }
            sum
        });
    }
}

#[test]
fn comparisons_of_whole_vectors() {
    let mut r = Rng::new(3);
    for (one, lanes) in [(Type::I8, 16), (Type::I16, 8), (Type::I32, 4), (Type::I64, 2), (Type::I8, 32), (Type::I16, 16), (Type::I32, 8), (Type::I64, 4)] {
        let ty = one.vec(lanes);
        let mut body = String::from("b0:\n");
        let mut n = 10;
        for each in ["eq", "ne"] {
            for other in ["v2", "v4"] {
                for value in ["or", "and"] {
                    for bits in [0i64, (1 << lanes) - 1, 1 << lanes, -1] {
                        for whole in ["eq", "ne"] {
                            let bits = bits as i32;
                            body += &format!("  v{} = {value} v1, v3\n  v{n} = cmp.{each} v{}, {other}\n  v{} = movemask v{n}\n  v{} = iconst.i32 {bits}\n  v{} = cmp.{whole} v{}, v{}\n  v{} = zext.i64 v{}\n", n + 5, n + 5, n + 1, n + 2, n + 3, n + 1, n + 2, n + 4, n + 3);
                            body += &format!("  store v{}, v0 + {} align 8\n", n + 4, 96 + (n - 10) / 6 * 8);
                            n += 6;
                        }
                    }
                }
            }
        }
        let zero = one.scalar_bytes();
        let text = format!("func @f(v0: ptr) -> i64 export {{\n{}  v6 = iconst.i64 0\n  ret v6\n}}\n", body.replacen("b0:\n", &format!("b0:\n  v1 = load.{ty} v0 + 0 align 8\n  v2 = load.{ty} v0 + 32 align 8\n  v3 = load.{ty} v0 + 64 align 8\n  v7 = iconst.i{} 0\n  v4 = splat.{ty} v7\n", zero * 8), 1));
        let m = dream_ir::parse::parse_module(&text).unwrap();
        valid(&m);
        let size = ty.bytes() as usize;
        for turn in 0..16 {
            let mut mem = vec![0u8; 96 + 64 * 8];
            mem[..96].iter_mut().for_each(|b| *b = r.next() as u8);
            if turn % 2 == 0 {
                mem.copy_within(..32, 32);
            }
            match turn / 2 % 4 {
                0 => {}
                1 => mem[..size].fill(0),
                2 => mem[64..96].fill(0),
                _ => mem[..96].fill(0),
            }
            if turn >= 8 {
                mem[turn % size] ^= 1;
            }
            agree(m.clone(), FuncId(0), mem).unwrap();
        }
    }
}

#[test]
fn products_of_the_low_halves_of_lanes() {
    let mut r = Rng::new(4);
    for lanes in [2, 4] {
        let text = format!("func @f(v0: ptr) -> i64 export {{
b0:
  v1 = load.i64x{lanes} v0 + 0 align 8
  v2 = load.i64x{lanes} v0 + 32 align 8
  v3 = iconst.i64 32
  v4 = splat.i64x{lanes} v3
  v5 = shl v1, v4
  v6 = ashr v5, v4
  v7 = shl v2, v4
  v8 = ashr v7, v4
  v9 = mul v6, v8
  store v9, v0 + 64 align 8
  v10 = iconst.i64 4294967295
  v11 = splat.i64x{lanes} v10
  v12 = and v2, v11
  v13 = mul v6, v12
  store v13, v0 + 96 align 8
  v14 = and v1, v11
  v15 = mul v14, v12
  store v15, v0 + 128 align 8
  v16 = iconst.i64 0
  ret v16
}}
");
        let m = dream_ir::parse::parse_module(&text).unwrap();
        for _ in 0..20 {
            let mut mem = vec![0u8; 160];
            mem[..64].iter_mut().for_each(|b| *b = r.next() as u8);
            agree(m.clone(), FuncId(0), mem).unwrap();
        }
    }
}

#[test]
fn rows_of_three_are_joined() {
    for ty in [Type::I8, Type::I16, Type::I32, Type::F32, Type::I64].map(|s| s.vec(16 / s.bytes())) {
        patterns("joined thirds", 120, Type::I8.vec(32), 8, &|b, _, r| {
            let mem = b.param(0);
            let lanes = ty.lanes() as usize;
            let group = [1, 2, 4, 8].into_iter().take_while(|g| *g < lanes).nth(r.below(3)).unwrap_or(1);
            for k in 0..1 + r.below(2) as i32 {
                let at = k * 48 + r.below(3) as i32 * 8;
                let mut from: Vec<Value> = (0..3).map(|_| b.ins(Inst::Load(ty, mem, r.below(100) as i32, Mem::align(1)))).collect();
                if r.chance(30) {
                    let mixed = b.f.consts.push((0..lanes).map(|_| r.below(2 * lanes) as u8).collect::<Vec<u8>>().into());
                    from[1] = b.ins(Inst::Shuffle(from[0], from[2], mixed));
                }
                if r.chance(10) {
                    from[2] = from[r.below(2)];
                }
                let wrong = if r.chance(20) { r.below(3 * lanes) } else { usize::MAX };
                let mut parts: Vec<(i32, Value)> = vec![];
                for part in 0..3 {
                    let place = |j: usize| {
                        let e = part * lanes + j;
                        let (which, lane) = (e / group % 3, e / group / 3 * group + e % group);
                        (which, if e == wrong { (lane + 1) % lanes } else { lane })
                    };
                    let first = (0..lanes).map(|j| if place(j).0 < 2 { (place(j).0 * lanes + place(j).1) as u8 } else { r.below(2 * lanes) as u8 }).collect::<Vec<u8>>();
                    let last = (0..lanes).map(|j| if place(j).0 < 2 { j as u8 } else { (lanes + place(j).1) as u8 }).collect::<Vec<u8>>();
                    let (first, last) = (b.f.consts.push(first.into()), b.f.consts.push(last.into()));
                    let two = b.ins(Inst::Shuffle(from[0], from[1], first));
                    let mut all = b.ins(Inst::Shuffle(two, from[2], last));
                    if r.chance(30) {
                        all = b.cast(CastOp::Bitcast, Type::I64.vec(2), all);
                    }
                    if r.chance(5) {
                        b.ins(Inst::Store(all, mem, r.below(100) as i32, Mem::align(1)));
                    }
                    parts.push((at + 16 * part as i32 + if r.chance(3) { 4 } else { 0 }, all));
                }
                if r.chance(50) {
                    parts.swap(0, r.below(3));
                }
                for (at, v) in parts {
                    b.ins(Inst::Store(v, mem, at, Mem::align(1)));
                    if r.chance(8) {
                        let v = b.ins(Inst::Load(Type::I64, mem, r.below(100) as i32, Mem::align(1)));
                        b.ins(Inst::Store(v, mem, r.below(100) as i32, Mem::align(1)));
                    }
                }
            }
            let mut sum = b.i64(0);
            for k in 0..14 {
                let v = b.ins(Inst::Load(Type::I64, mem, 8 * k, Mem::align(1)));
                let m = b.i64(k as i64 * 2 + 3);
                let v = b.bin(BinOp::Mul, v, m);
                sum = b.bin(BinOp::Add, sum, v);
            }
            sum
        });
    }
}
