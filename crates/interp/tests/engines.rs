use dream_interp::*;
use dream_ir::{BinOp, ByMask, Cc, Def, Inst, Module, Param, Sig, Type, Value, parse::parse_module, verify};
use std::cell::RefCell;
use std::rc::Rc;

fn load(name: &str) -> Module {
    let path = format!("{}/tests/ir/{name}.ir", env!("CARGO_MANIFEST_DIR"));
    let m = parse_module(&std::fs::read_to_string(path).unwrap()).unwrap();
    verify::module(&m).unwrap();
    m
}
fn both(m: &Module, args: &[Val]) -> Outcome {
    let f = m.find("main").unwrap();
    let a = Machine::new(m).call(f, args);
    let b = Vm::new(m).call(f, args);
    assert_eq!(a, b);
    a
}

#[test]
fn sample_programs() {
    let r = |n: &str, k: i64| both(&load(n), &[Val::i64(k)]).returned().unwrap()[0].as_i64();
    assert_eq!(r("fib", 1), 75025);
    assert_eq!(r("sieve", 1), 1028);
    assert_eq!(r("sum", 3), 0);
    r("mix", 1000);
    assert_eq!(r("fibers", 5), 205);
}

#[test]
fn truth_vectors() {
    let program = |result: &str, ty: &str| parse_module(&format!("func @main(v0: i64, v1: i64) -> {ty} {{\nb0:\n v2 = splat.i64x2 v0\n v3 = splat.i64x2 v1\n v4 = bitcast.i8x16 v2\n v5 = bitcast.i8x16 v3\n v6 = trunc.b1x16 v4\n v7 = trunc.b1x16 v5\n v8 = {result} v6, v7\n ret v8\n}}")).unwrap();
    let compares = Cc::ALL.iter().map(|cc| ("cmp.eq", "i8x16", Inst::Cmp(*cc, Value(6), Value(7))));
    let operations = BinOp::ALL.iter().map(|op| ("xor", "b1x16", Inst::Bin(*op, Value(6), Value(7))));
    let mut checked = 0;
    for (shape, ty, inst) in compares.chain(operations) {
        let mut m = program(shape, ty);
        let f = m.bodies.raw[0].as_mut().unwrap();
        let Def::Inst(at, _) = f.values[Value(8)].def else { unreachable!() };
        f.insts[at].op = inst;
        if verify::module(&m).is_ok() {
            both(&m, &[Val::i64(0x0100_0100_0101_0000), Val::i64(0x0001_0100_0100_0001)]);
            checked += 1;
        }
    }
    assert!(checked > Cc::ALL.len());
}

#[test]
fn wide_values_that_move_by_less_than_their_size() {
    let lanes = |k: usize| (0..64).map(|i| format!("{:02x}", i * 3 + k)).collect::<String>();
    for (pad, zero) in [("i32", "iconst.i32 0"), ("i8x16", "vconst.i8x16 x00000000000000000000000000000000"), ("i64x4", "vconst.i64x4 x0000000000000000000000000000000000000000000000000000000000000000")] {
        for (before, after) in [("", "v5, "), ("v5, ", "")] {
            let params = |lead: &str, first: usize| format!("{}v{}: i16x32, v{}: i16x32", if lead.is_empty() { String::new() } else { format!("v{}: {pad}, ", first + 2) }, first, first + 1);
            let text = format!(
                "func @main(v0: i64) -> i64 {{\nb0:\n  v1 = vconst.i16x32 x{}\n  v2 = vconst.i16x32 x{}\n  v5 = {zero}\n  jump b1({before}v1, v2)\nb1({}):\n  jump b2({after}v11, v12)\nb2({}):\n  v30 = bitcast.i64x8 v21\n  v31 = bitcast.i64x8 v22\n  v32 = reduce.add v30\n  v33 = reduce.xor v31\n  v34 = add v32, v33\n  ret v34\n}}",
                lanes(0),
                lanes(1),
                params(before, 11),
                params(after, 21)
            );
            let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
            verify::module(&m).unwrap();
            both(&m, &[Val::i64(0)]);
        }
    }
}

#[test]
fn results_that_change_places_with_a_vector() {
    for spare in 0..6 {
        let constants: String = (0..spare).map(|k| format!("  v{} = load.i64 v1 + {} align 8\n", 20 + k, 8 * k)).collect();
        let sum: String = (0..spare).map(|k| format!("  store v{}, v1 + {} align 8\n", 20 + k, 8 * k)).collect();
        let text = format!(
            "func @g(v0: i64) -> i64, i64, i64, i64 fails () noinline {{\nb0:\n  v1 = iconst.i64 1\n  v2 = add v0, v1\n  v3 = add v2, v1\n  v4 = add v3, v1\n  ret v1, v2, v3, v4\n}}\nfunc @main(v0: i64) -> i64 {{\n  slot s0 64 align 8\nb0:\n  v1 = slotaddr s0+0\n  v2 = iconst.i8 0\n  v3 = iconst.i64 64\n  memset v1, v2, v3 align 8\n  v4 = vconst.i64x2 x03000000000000000300000000000000\n  jump b1(v4)\nb1(v5: i64x2):\n{constants}{sum}  invoke @g(v0) ok b2(v5) err b3\nb2(v6: i64, v7: i64, v8: i64, v9: i64, v10: i64x2):\n  v11 = iconst.i64 10\n  v12 = mul v6, v11\n  v13 = add v12, v7\n  v14 = mul v13, v11\n  v15 = add v14, v8\n  v16 = mul v15, v11\n  v17 = add v16, v9\n  v18 = reduce.add v10\n  v19 = mul v17, v18\n  ret v19\nb3 cold:\n  ret v0\n}}"
        );
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&m).unwrap();
        assert_eq!(both(&m, &[Val::i64(3)]), Outcome::Returned(vec![Val::i64(1456 * 6)]));
    }
}

#[test]
fn deep_recursion_traps() {
    let m = parse_module("func @main(v0: i64) -> i64 {\nb0:\n v1 = call @main(v0)\n ret v1\n}").unwrap();
    assert!(matches!(both(&m, &[Val::i64(1)]), Outcome::Trapped(dream_ir::TrapCode::StackOverflow, _)));
}

#[test]
fn fuel_stops_loops() {
    let m = parse_module("func @main() {\nb0:\n jump b1\nb1:\n jump b1\n}").unwrap();
    let f = m.find("main").unwrap();
    let limits = Limits { fuel: 10_000, ..Limits::default() };
    assert_eq!(Vm::with(&m, limits, Box::new(NoHost)).call(f, &[]), Outcome::OutOfFuel);
}

#[test]
fn trap_positions() {
    let mut m = parse_module("func @main(v0: i64) -> i64 {\nb0:\n v1 = add v0, v0\n v2 = ck.sadd v1, v1\n v3 = iconst.i64 9\n v4 = cmp.ult v2, v3\n check.bounds v4\n ret v2\n}").unwrap();
    for (i, s) in m.bodies.raw[0].as_mut().unwrap().spans.iter_mut().enumerate() {
        *s = dream_base::Span::new(i as u32 * 10, i as u32 * 10 + 5);
    }
    assert!(matches!(both(&m, &[Val::i64(1 << 61)]), Outcome::Trapped(dream_ir::TrapCode::Overflow, s) if s.lo == 10));
    assert!(matches!(both(&m, &[Val::i64(3)]), Outcome::Trapped(dream_ir::TrapCode::Bounds, s) if s.lo == 40));
}

struct Recorder(Rc<RefCell<Vec<u8>>>);
impl Host for Recorder {
    fn syscall(&mut self, mem: &mut dyn HostMem, args: &[i64]) -> Res<i64> {
        match args[0] {
            1 => {
                self.0.borrow_mut().extend(mem.read(args[2] as u64, args[3] as u64)?);
                Ok(args[3])
            }
            9 => Ok(mem.alloc(args[2] as u64, 4096)? as i64),
            11 => mem.free(args[1] as u64).map(|_| 0),
            n => Err(Stop::Unsupported(format!("syscall {n}"))),
        }
    }
    fn call(&mut self, _: &mut dyn HostMem, _: dream_ir::FuncId, name: &str, args: &[Val]) -> Res<Result<Vec<Val>, Vec<Val>>> {
        assert_eq!(name, "twice");
        Ok(if args[0].as_i64() < 0 { Err(vec![Val::i32(-1)]) } else { Ok(vec![Val::i64(args[0].as_i64() * 2)]) })
    }
}

#[test]
fn a_function_that_grows_may_give_the_old_buffer_back() {
    let m = load("moved");
    let run = |name: &str| {
        let f = m.find(name).unwrap();
        let recorder = || Box::new(Recorder(Rc::default()));
        [Machine::with(&m, Limits::default(), recorder()).unwrap().call(f, &[]), Vm::with(&m, Limits::default(), recorder()).call(f, &[])]
    };
    assert!(run("kept").iter().all(|o| *o == Outcome::Returned(vec![Val::i64(7)])));
    assert!(run("late").iter().all(|o| matches!(o, Outcome::UndefinedBehaviour(_))));
}

#[test]
fn hosts() {
    let m = load("host");
    let f = m.find("main").unwrap();
    for n in [20, -3] {
        let logs = [0; 2].map(|_| Rc::new(RefCell::new(vec![])));
        let a = Machine::with(&m, Limits::default(), Box::new(Recorder(logs[0].clone()))).unwrap().call(f, &[Val::i64(n)]);
        let b = Vm::with(&m, Limits::default(), Box::new(Recorder(logs[1].clone()))).call(f, &[Val::i64(n)]);
        assert_eq!(a, b);
        assert_eq!(a, Outcome::Returned(vec![Val::i64(if n < 0 { -1 } else { 40 })]));
        assert_eq!(*logs[0].borrow(), b"hihi");
        assert_eq!(*logs[1].borrow(), b"hihi");
    }
    assert!(matches!(both(&m, &[Val::i64(1)]), Outcome::Unsupported(_)));
}

const FILL: &str = "  slot s0 192 align 64\nb0:\n  v10 = slotaddr s0+0\n  v11 = iconst.i64 -7046029254386353131\n  v12 = iconst.i64 0\n  jump b1(v12, v0)\nb1(v13: i64, v14: i64):\n  v15 = addr v10 + v13 * 8 + 0\n  store v14, v15 + 0 align 8\n  v16 = add v14, v11\n  v17 = iconst.i64 29\n  v18 = lshr v16, v17\n  v19 = xor v16, v18\n  v20 = iconst.i64 1\n  v21 = add v13, v20\n  v22 = iconst.i64 24\n  v23 = cmp.ult v21, v22\n  br v23, b1(v21, v19), b2\nb2:\n";

fn on_wide(body: &str) -> Module {
    let text = format!("func @main(v0: i64) -> i64 {{\n{FILL}{body}  jump b3(v12, v12)\nb3(v90: i64, v91: i64):\n  v92 = addr v10 + v90 * 8 + 0\n  v93 = load.i64 v92 + 0 align 8\n  v94 = iconst.i64 31\n  v95 = mul v91, v94\n  v96 = xor v95, v93\n  v97 = add v90, v20\n  v98 = cmp.ult v97, v22\n  br v98, b3(v97, v96), b4\nb4:\n  ret v96\n}}\n");
    let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    verify::module(&m).unwrap();
    m
}

fn halved(m: &Module, keep: &dyn Fn(Type, ByMask) -> bool) -> Module {
    let mut h = m.clone();
    let f = h.bodies.raw[0].as_mut().unwrap();
    *f = f.halved(true, keep);
    f.compact();
    verify::module(&h).unwrap();
    let f = h.bodies.raw[0].as_ref().unwrap();
    assert!(f.values.iter().all(|v| v.ty.bytes() <= 32), "{h}");
    assert!(!f.insts.iter().any(|n| matches!(n.op, Inst::MaskLoad(ty, ..) if !keep(ty, ByMask::Load))), "{h}");
    h
}

fn in_parts_of_16(m: &Module) -> Module {
    let mut h = m.clone();
    for f in h.bodies.iter_mut().flatten() {
        *f = f.halved(true, &|_, _| false).halved_to(16, true, &|_, _| false);
        f.compact();
    }
    let types = |tys: &[Type]| -> Vec<Type> { tys.iter().flat_map(|t| if t.bytes() > 16 { vec![t.scalar().vec(t.lanes() / 2); 2] } else { vec![*t] }).collect() };
    for sig in h.decls.iter_mut().map(|d| &mut d.sig).chain(h.sigs.iter_mut()) {
        let params: Vec<Type> = sig.params.iter().map(|p| p.ty).collect();
        *sig = Sig { params: types(&params).into_iter().map(Param::new).collect(), rets: types(&sig.rets), errs: sig.errs.as_deref().map(types), conv: dream_ir::Conv::Dream };
    }
    verify::module(&h).unwrap_or_else(|e| panic!("{e}\n{h}"));
    assert!(h.bodies.iter().flatten().all(|f| f.values.iter().all(|v| v.ty.bytes() <= 16)), "{h}");
    h
}

fn without_vectors(m: &Module) -> Module {
    let mut h = m.clone();
    h.without_vectors();
    verify::module(&h).unwrap_or_else(|e| panic!("{e}\n{h}"));
    assert!(h.bodies.iter().flatten().all(|f| f.values.iter().all(|v| !v.ty.is_vector())), "{h}");
    h
}

#[test]
fn signatures_split_into_halves() {
    let text = "sig 0 (i64, i64x4) -> i64x4, i64
func @turn(v0: i32x8, v1: i64, v2: i16x16) -> i64, i16x16, i32x8 fails i32x8, i64 {
b0:
  v3 = iconst.i64 0
  v4 = cmp.slt v1, v3
  v5 = bitcast.i32x8 v2
  v6 = xor v5, v0
  br v4, b1, b2
b1:
  fail v6, v1
b2:
  v7 = bitcast.i16x16 v6
  v8 = add v1, v1
  ret v8, v7, v0
}
func @plain(v0: i64x4, v1: i64) -> i64x4, i64 {
b0:
  v2 = add v0, v0
  v3 = iconst.i64 5
  v4 = mul v1, v3
  ret v2, v4
}
func @again(v0: i64, v1: i64x4) -> i64x4, i64 {
b0:
  v2 = xor v1, v1
  v3 = cmp.eq v1, v2
  v4 = select v3, v2, v1
  tailcall @plain(v4, v0)
}
func @main(v0: i64) -> i64 {
b0:
  v1 = trunc.i32 v0
  v2 = splat.i32x8 v1
  v3 = vconst.i16x16 x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f
  invoke @turn(v2, v0, v3) ok b1(v2) err b2
b1(v4: i64, v5: i16x16, v6: i32x8, v7: i32x8):
  v8 = add v6, v7
  v9 = bitcast.i64x4 v5
  v10 = funcaddr @again
  v11, v12 = call v10:sig0(v4, v9)
  v13 = bitcast.i64x4 v8
  v14 = xor v11, v13
  v15 = reduce.add v14
  v16 = add v15, v12
  ret v16
b2(v17: i32x8, v18: i64):
  v19 = bitcast.i64x4 v17
  v20 = reduce.xor v19
  v21 = sub v20, v18
  ret v21
}
";
    let m = parse_module(text).unwrap();
    verify::module(&m).unwrap();
    for h in [in_parts_of_16(&m), without_vectors(&m)] {
        for n in [0, 3, i64::MAX, -1, -123456789] {
            let want = both(&m, &[Val::i64(n)]);
            assert!(matches!(want, Outcome::Returned(_)));
            assert_eq!(want, both(&h, &[Val::i64(n)]), "{h}");
        }
    }
}

#[test]
fn wide_vectors_split_into_halves() {
    let mut bodies = vec![];
    let ints = [("i8x64", "i8x32", 64), ("i16x32", "i16x16", 32), ("i32x16", "i32x8", 16), ("i64x8", "i64x4", 8)];
    for (ty, narrow, n) in ints {
        let start = format!("  v30 = load.{ty} v10 + 0 align 64\n  v31 = load.{ty} v10 + 64 align 64\n");
        for op in ["add", "sub", "mul", "and", "xor", "umin", "smax", "saddsat", "usubsat", "andnot", "umulhi", "shl", "rotl"] {
            bodies.push(format!("{start}  v32 = {op} v30, v31\n  store v32, v10 + 128 align 64\n"));
        }
        for op in ["neg", "popcnt", "clz"] {
            bodies.push(format!("{start}  v32 = {op} v30\n  store v32, v10 + 128 align 64\n"));
        }
        for cc in ["eq", "slt", "uge", "ult", "ugt"] {
            bodies.push(format!("{start}  v32 = cmp.{cc} v30, v31\n  v33 = select v32, v30, v31\n  store v33, v10 + 128 align 64\n  v34 = maskload.{ty} v32, v10 + 32 align 8\n  maskstore v34, v32, v10 + 72 align 8\n  v35 = movemask v32\n  store v35, v10 + 0 align 4\n"));
        }
        for op in ["add", "xor", "umax", "smin", "mul"] {
            bodies.push(format!("{start}  v32 = reduce.{op} v30\n  store v32, v10 + 128 align 8\n"));
        }
        let lanes = |f: &dyn Fn(u32) -> u32, m: u32| (0..m).map(|k| format!("{:02x}", f(k))).collect::<String>();
        for (m, to) in [(n, ty), (n / 2, narrow)] {
            for f in [&|k: u32| (k * 7 + 3) % (2 * n), &|k: u32| k + n / 2, &|k: u32| (k * 5) % n, &|k: u32| n - 1 - k % n] as [&dyn Fn(u32) -> u32; 4] {
                bodies.push(format!("{start}  v32 = shuffle v30, v31, x{}\n  store v32, v10 + 128 align 32\n", lanes(f, m)));
            }
            let _ = to;
        }
        bodies.push(format!("  v30 = load.{narrow} v10 + 0 align 32\n  v31 = load.{narrow} v10 + 64 align 32\n  v32 = shuffle v30, v31, x{}\n  store v32, v10 + 128 align 64\n", lanes(&|k| (k * 11 + 1) % n, n)));
        let last = n - 1;
        bodies.push(format!("{start}  v32 = extract v30, {last}\n  v33 = insert v31, v32, 1\n  v34 = extract v33, 0\n  v35 = insert v33, v34, {last}\n  v36 = splat.{ty} v32\n  store v35, v10 + 128 align 64\n  store v36, v10 + 0 align 64\n  v37 = cmp.eq v32, v34\n  v38 = select v37, v30, v36\n  jump b5(v38, v37, v35)\nb5(v39: {ty}, v40: b1, v41: {ty}):\n  v42 = sub v39, v41\n  store v42, v10 + 64 align 64\n"));
    }
    for (from, to, op) in [("i8x16", "i32x16", "sext"), ("i16x16", "i32x16", "zext"), ("i32x16", "i16x16", "trunc"), ("i64x8", "i8x8", "trunc"), ("i32x8", "f64x8", "sitofp"), ("i32x16", "f32x16", "sitofp"), ("i64x8", "i8x64", "bitcast"), ("i16x32", "i32x16", "bitcast")] {
        bodies.push(format!("  v30 = load.{from} v10 + 0 align 8\n  v31 = {op}.{to} v30\n  store v31, v10 + 128 align 8\n"));
    }
    bodies.push("  v30 = load.i8x64 v10 + 0 align 64\n  v31 = load.i8x64 v10 + 64 align 64\n  v32 = shufbytes v30, v31\n  store v32, v10 + 128 align 64\n".into());
    bodies.push("  v30 = load.i32x16 v10 + 0 align 64\n  v31 = sitofp.f32x16 v30\n  v32 = fma v31, v31, v31\n  v33 = fcmp.olt v31, v32\n  v34 = select v33, v31, v32\n  v35 = fsqrt v34\n  v36 = reduce.fadd v35\n  store v36, v10 + 128 align 4\n  store v35, v10 + 64 align 64\n".into());
    for (ty, op) in [("i64x4", "clmullow"), ("i64x4", "clmulhigh"), ("i8x32", "aesenc"), ("i8x32", "aesdeclast")] {
        bodies.push(format!("  v30 = load.{ty} v10 + 0 align 32\n  v31 = load.{ty} v10 + 64 align 32\n  v32 = digest.{op} v30, v31\n  store v32, v10 + 128 align 32\n"));
    }
    let far = i32::MAX - 15;
    bodies.push(format!("  v30 = iconst.i64 {}\n  v31 = addr v10 + v30 * 1 + 0\n  v32 = load.i32x16 v31 + {far} align 1\n  v33 = load.i32x16 v10 + 64 align 64\n  v34 = cmp.slt v32, v33\n  v35 = maskload.i32x16 v34, v31 + {far} align 1\n  v36 = add v35, v33\n  store v36, v31 + {far} align 1\n  maskstore v32, v34, v31 + {far} align 1\n", 128 - far));
    for body in &bodies {
        let m = on_wide(body);
        let quarters = in_parts_of_16(&m);
        for seed in [1, -77] {
            assert_eq!(both(&m, &[Val::i64(seed)]), both(&quarters, &[Val::i64(seed)]), "{m}\n{quarters}");
        }
        if !body.contains("digest.") {
            let scalar = without_vectors(&m);
            for seed in [1, -77] {
                assert_eq!(both(&m, &[Val::i64(seed)]), both(&scalar, &[Val::i64(seed)]), "{m}\n{scalar}");
            }
        }
        for keep in [&|_, _| false, &|ty: Type, _| ty.scalar_bytes() >= 4, &|ty: Type, by| ty.scalar_bytes() >= 4 && by == ByMask::Load] as [&dyn Fn(Type, ByMask) -> bool; 3] {
            let h = halved(&m, keep);
            for seed in [1, -77] {
                let want = both(&m, &[Val::i64(seed)]);
                assert!(matches!(want, Outcome::Returned(_)), "{want:?}\n{m}");
                assert_eq!(want, both(&h, &[Val::i64(seed)]), "{m}\n{h}");
            }
        }
    }
}

#[test]
fn a_pure_function_whose_results_need_memory_is_not_pure_without_vectors() {
    let program = |ty: &str| {
        let text = format!("func @two(v0: i64) -> {ty}, {ty} noinline pure {{\nb0:\n v1 = trunc.i32 v0\n v2 = splat.{ty} v1\n v3 = add v2, v2\n ret v2, v3\n}}\nfunc @main(v0: i64) -> i32, i32 export {{\nb0:\n v1, v2 = call @two(v0)\n v3 = iconst.i64 5\n v4, v5 = call @two(v3)\n v6 = extract v2, 3\n v7 = extract v5, 3\n ret v6, v7\n}}\n");
        let m = parse_module(&text).unwrap();
        verify::module(&m).unwrap();
        m
    };
    for (ty, stays_pure) in [("i32x4", true), ("i32x8", false)] {
        let m = program(ty);
        let scalar = without_vectors(&m);
        let two = scalar.find("two").unwrap();
        let attrs = [scalar.decls[two].attrs, scalar.bodies[two].as_ref().unwrap().attrs];
        assert_eq!(attrs.map(|a| a.pure_), [stays_pure; 2], "{scalar}");
        assert_eq!(both(&m, &[Val::i64(3)]), both(&scalar, &[Val::i64(3)]), "{scalar}");
    }
}
