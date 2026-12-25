mod common;
use common::{LEVEL, agree, assembled, backends, can_run};
use dream_cpu::Cpu;
use dream_interp::diff::{Campaign, check_natives_after};
use dream_interp::fuzz::Case;
use dream_interp::rng::Rng;
use dream_ir::{BinOp, Builder, CastOp, Conv, FuncAttrs, Function, Inst, Module, Param, Sig, Type, Value};
use dream_opt::{Opts, optimize};

fn relaxed() -> &'static Cpu {
    LEVEL.get_or_init(|| Cpu::named("wasm-relaxed").unwrap())
}

fn shuffled(b: &mut Builder, x: Value, y: Value, lanes: Vec<u8>) -> Value {
    let lanes = b.f.consts.push(lanes.into());
    b.ins(Inst::Shuffle(x, y, lanes))
}

fn halves(b: &mut Builder, v: Value, how: CastOp, order: [u8; 2]) -> [Value; 2] {
    order.map(|from| {
        let half = shuffled(b, v, v, (from..from + 8).collect());
        b.cast(how, Type::I16.vec(8), half)
    })
}

fn sum_of_pairs(b: &mut Builder, x: Value, y: Value) -> Value {
    let (low, high) = (b.bin(BinOp::Mul, x, y), b.bin(BinOp::SMulHi, x, y));
    let [even, odd] = [0u8, 1].map(|odd| {
        let both = shuffled(b, low, high, (0..4).flat_map(|j| [2 * j + odd, 8 + 2 * j + odd]).collect());
        b.cast(CastOp::Bitcast, Type::I32.vec(4), both)
    });
    b.bin(BinOp::Add, even, odd)
}

#[test]
fn sums_of_products_of_bytes() {
    const JOINED: &[u8] = &[0xfd, 0x93, 0x02];
    relaxed();
    let mut r = Rng::new(7);
    let (mut joined, mut others) = (0, 0);
    for _ in 0..400 {
        let mut m = Module::default();
        let sig = Sig { params: vec![Param::new(Type::PTR)], rets: vec![Type::I64], errs: None, conv: Conv::Dream };
        let main = m.declare("main", sig.clone(), FuncAttrs::default());
        let mut f = Function { sig, ..Function::default() };
        let mut b = Builder::start(&mut f);
        let mem = b.param(0);
        let [x, y] = [0, 16].map(|at| b.load(Type::I8.vec(16), mem, at));
        let before = b.load(Type::I32.vec(4), mem, 32);
        let most = [127, 127, 127, 1, 255, 128][r.below(6)];
        let most = b.vconst(Type::I8.vec(16), &[most; 16]);
        let y = b.bin(BinOp::And, y, most);
        let mut how = || if r.chance(75) { CastOp::Sext } else { CastOp::Zext };
        let (of_x, of_y) = (how(), how());
        let order = if r.chance(80) { [0, 8] } else { [0, 4] };
        let (x, y) = (halves(&mut b, x, of_x, [0, 8]), halves(&mut b, y, of_y, order));
        let [low, high] = [0, 1].map(|k| if r.chance(50) { sum_of_pairs(&mut b, x[k], y[k]) } else { sum_of_pairs(&mut b, y[k], x[k]) });
        let lanes = if r.chance(85) { [[0, 2, 4, 6], [1, 3, 5, 7]] } else { [[0, 1, 2, 3], [4, 5, 6, 7]] };
        let [p, q] = lanes.map(|lanes| shuffled(&mut b, low, high, lanes.to_vec()));
        let (p, q) = if r.chance(50) { (p, q) } else { (q, p) };
        let (one, other) = if r.chance(50) { (before, q) } else { (q, before) };
        let one = b.bin(BinOp::Add, p, one);
        let sum = b.bin(BinOp::Add, one, other);
        b.store(sum, mem, 64);
        let zero = b.i64(0);
        b.ret(&[zero]);
        m.define(main, f);
        let is_joined = assembled(&m, main, 128).unwrap().windows(3).any(|w| w == JOINED);
        *if is_joined { &mut joined } else { &mut others } += 1;
        for _ in 0..4 {
            let data = (0..128).map(|_| if r.chance(30) { [0x80, 0x7f, 0xff, 0][r.below(4)] } else { r.below(256) as u8 }).collect();
            agree(m.clone(), main, data).unwrap();
        }
    }
    assert!(joined > 60 && others > 60, "{joined} joined, {others} not");
}

#[test]
fn optimized_programs_with_relaxed_vectors() {
    let cpu = relaxed();
    let better = |m: &mut Module| _ = optimize(m, &Opts { cpu, ..Opts::default() });
    let agrees = |c: &Case| if can_run(c) { check_natives_after(c, &better, backends()) } else { Ok(()) };
    let setting = |name: &str, default: u64| std::env::var(name).map_or(default, |s| s.parse().unwrap());
    let (first, count) = (setting("FUZZ_FIRST", 0), setting("FUZZ_COUNT", 400));
    for all in [Campaign::new, Campaign::kernels, Campaign::edges, Campaign::native, Campaign::tangles] {
        all(first, count).expect_clean(&agrees);
        all(first, count).narrow().expect_clean(&agrees);
    }
}
