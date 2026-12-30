use dream_gpu::{add_products_to_what_is_there, ask_once_for_a_sum, leave_out_nothing, work_out_where_it_is_told};
use dream_interp::diff::run;
use dream_interp::val::Limits;
use dream_interp::rng::Rng;
use dream_ir::{BinOp, FuncId, Function, Inst, Module, Value, parse};

const GIVEN: usize = 8;
const ROUNDS: u64 = 3000;

fn read(body: &str) -> Module {
    let mut text = String::from("func @f(v0: ptr) {\nb0:\n");
    for k in 0..GIVEN {
        text += &format!("  v{} = load.f32 v0 + {} align 4\n", k + 1, k * 4);
    }
    text += body;
    text += "}\n";
    parse::parse_module(&text).unwrap_or_else(|e| panic!("{e:?}\n{text}"))
}

fn real(op: &Inst) -> Option<(BinOp, Value, Value)> {
    match op {
        Inst::Bin(o @ (BinOp::FAdd | BinOp::FSub | BinOp::FMul), a, b) => Some((*o, *a, *b)),
        _ => None,
    }
}

fn takes(f: &Function) -> usize {
    let mut uses = vec![0; f.values.len()];
    let all: Vec<Inst> = f.blocks.iter().flat_map(|b| &b.insts).map(|i| f.insts[*i].op).collect();
    all.iter().for_each(|op| f.operands(op, |v| uses[v.0 as usize] += 1));
    let is_product = |v: Value| uses[v.0 as usize] == 1 && matches!(f.def_inst(v), Some(Inst::Bin(BinOp::FMul, ..)));
    all.iter().filter_map(real).map(|(o, a, b)| (o == BinOp::FMul || !is_product(a) && !is_product(b)) as usize).sum()
}

fn changed(m: &Module) -> Module {
    let mut now = m.clone();
    let f = now.bodies[FuncId(0)].as_mut().unwrap();
    leave_out_nothing(f);
    add_products_to_what_is_there(f);
    now
}

fn costs(body: &str) -> [usize; 2] {
    let m = read(body);
    [&m, &changed(&m)].map(|m| takes(m.bodies[FuncId(0)].as_ref().unwrap()))
}

#[test]
fn products_are_added_to_what_is_there_one_after_another() {
    let own = "  v10 = fmul v1, v2\n  v11 = fmul v3, v4\n  v12 = fadd v10, v11\n";
    let given = "  store v13, v0 + 0 align 4\n  ret\n";
    assert_eq!(costs(&format!("{own}  v13 = fadd v5, v12\n{given}")), [3, 2]);
    assert_eq!(costs(&format!("{own}  v13 = fsub v5, v12\n{given}")), [3, 2]);
    assert_eq!(costs(&format!("{own}  v13 = fadd v12, v5\n  store v12, v0 + 4 align 4\n{given}")), [3, 3]);
    let nothing = "  v9 = fconst.f32 0x0\n  v14 = fmul v6, v9\n";
    assert_eq!(costs(&format!("{own}{nothing}  v15 = fmul v14, v7\n  v16 = fadd v15, v12\n  v13 = fsub v16, v14\n{given}")), [5, 2]);
    assert_eq!(costs(&format!("{own}  v14 = fmul v6, v7\n  v13 = fadd v12, v14\n{given}")), [3, 3]);
    let one = "  v9 = fconst.f32 0x3f800000\n";
    assert_eq!(costs(&format!("{own}{one}  v13 = fadd v12, v9\n{given}")), [3, 3]);
    let turns = "  v15 = iconst.i32 1\n  jump b1(v15)\nb1(v16: i32):\n";
    let again = "  store v13, v0 + 0 align 4\n  v17 = load.i32 v0 + 4 align 4\n  v18 = cmp.ult v17, v16\n  br v18, b1(v17), b2\nb2:\n  ret\n";
    assert_eq!(costs(&format!("{one}{turns}{own}  v13 = fadd v12, v9\n{again}")), [3, 2]);
}

#[test]
fn a_longer_sum_keeps_its_order_since_each_step_of_a_row_rounds_what_is_there() {
    let sum = |count: usize| {
        let mut body = String::from("  v20 = fmul v1, v2\n");
        for k in 1..count {
            body += &format!("  v{} = fmul v{}, v{}\n  v{} = fadd v{}, v{}\n", 20 + k * 2, k % 6 + 1, k % 7 + 2, 21 + k * 2, if k == 1 { 20 } else { 19 + k * 2 }, 20 + k * 2);
        }
        body + &format!("  v60 = fadd v8, v{}\n  store v60, v0 + 0 align 4\n  ret\n", 19 + count * 2)
    };
    for (count, takes) in [(2, [3, 2]), (3, [4, 3]), (4, [5, 4]), (5, [6, 6]), (8, [9, 9])] {
        assert_eq!(costs(&sum(count)), takes, "{count} products");
    }
}

#[test]
fn random_sums_keep_what_they_say_and_never_take_more() {
    let mut fewer = 0;
    for seed in 0..ROUNDS {
        let mut r = Rng::new(seed ^ 0x5a77_0001);
        let mut body = String::from("  v10 = fconst.f32 0x0\n  v11 = fconst.f32 0x80000000\n");
        let mut open: Vec<usize> = vec![1, 2, 3];
        let mut next = 20;
        for _ in 0..r.range(6, 30) {
            let is_product = open.len() < 3 || r.chance(45);
            let mut pick = |r: &mut Rng| {
                let k = r.below(open.len());
                if r.chance(6) { r.pick(&[10, 11]) } else if is_product { r.range(1, GIVEN) } else if r.chance(92) && open.len() > 1 { open.swap_remove(k) } else { open[k] }
            };
            let (a, b) = (pick(&mut r), pick(&mut r));
            body += &format!("  v{next} = {} v{a}, v{b}\n", if is_product { "fmul" } else { r.pick(&["fadd", "fadd", "fsub"]) });
            open.push(next);
            next += 1;
            if r.chance(5) {
                body += &format!("  jump b{next}\nb{next}:\n");
            }
        }
        for (k, v) in open.iter().rev().take(GIVEN).enumerate() {
            body += &format!("  store v{v}, v0 + {} align 4\n", k * 4);
        }
        body += "  ret\n";
        let m = read(&body);
        let now = changed(&m);
        let mem: Vec<u8> = (0..GIVEN).flat_map(|_| (r.below(15) as f32 - 7.0).to_le_bytes()).collect();
        let [was, is] = [&m, &now].map(|m| run(m, FuncId(0), &mem, Limits::default()));
        let numbers = |mem: &[u8]| mem.chunks(4).map(|w| f32::from_le_bytes(w.try_into().unwrap())).collect::<Vec<_>>();
        assert_eq!(numbers(&was.mem), numbers(&is.mem), "seed {seed}\n{m}\n{now}");
        let [was, is] = [&m, &now].map(|m| takes(m.bodies[FuncId(0)].as_ref().unwrap()));
        assert!(is <= was, "seed {seed}: {was} {is}\n{m}\n{now}");
        fewer += (is < was) as u64;
    }
    assert!(fewer * 10 > ROUNDS, "{fewer} of {ROUNDS} take less");
}

fn asks(f: &Function) -> usize {
    f.blocks[Function::ENTRY].insts.iter().filter(|i| matches!(f.insts[**i].op, Inst::Cmp(..))).count()
}

#[test]
fn a_sum_is_asked_once_and_compared_only_where_that_is_not_enough() {
    let (mut past, mut close) = (0, 0);
    for seed in 0..ROUNDS {
        let mut r = Rng::new(seed ^ 0x5a77_0002);
        let count = r.range(4, 12);
        let is_seen = r.chance(20);
        let mut text = String::from("func @f(v0: ptr) {\nb0:\n");
        for k in 0..count {
            text += &format!("  v{} = load.i32 v0 + {} align 4\n", k + 1, k * 4 + 16);
        }
        let (mut sum, mut asked) = (1, vec![]);
        for k in 1..count {
            let (s, c) = (20 + k, 40 + k);
            let (a, b) = if r.chance(50) { (sum, k + 1) } else { (k + 1, sum) };
            let than = if r.chance(70) { sum } else { k + 1 };
            text += &format!("  v{s} = add v{a}, v{b}\n  v{c} = {}\n", if r.chance(70) { format!("cmp.ult v{s}, v{than}") } else { format!("cmp.ugt v{than}, v{s}") });
            (sum, asked) = (s, [asked, vec![c]].concat());
        }
        let first = asked.clone();
        if r.chance(30) {
            text += "  v80 = iconst.i32 7\n  v81 = cmp.eq v2, v80\n";
            asked.push(81);
        }
        let mut next = 82;
        while asked.len() > 1 {
            let (a, b) = (asked.remove(r.below(asked.len())), asked.remove(r.below(asked.len())));
            text += &format!("  v{next} = or v{a}, v{b}\n");
            asked.push(next);
            next += 1;
        }
        text += &format!("  br v{}, b1, b2\nb1 cold:\n  v150 = iconst.i32 99\n", asked[0]);
        let mut told = 150;
        for (k, c) in first.iter().enumerate().rev() {
            text += &format!("  v{} = iconst.i32 {}\n  v{} = select v{c}, v{}, v{told}\n", 160 + k, k + 1, 180 + k, 160 + k);
            told = 180 + k;
        }
        text += &format!("  store v{told}, v0 + 4 align 4\n  ret\nb2:\n");
        if is_seen {
            let c = r.pick(&first);
            text += &format!("  v200 = iconst.i32 1\n  v201 = iconst.i32 2\n  v202 = select v{c}, v200, v201\n  store v202, v0 + 8 align 4\n");
        }
        text += &format!("  store v{sum}, v0 + 0 align 4\n  ret\n}}\n");
        let m = parse::parse_module(&text).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
        let most = r.pick(&[u32::MAX, u32::MAX / 2, u32::MAX / count as u32 + 1, 1 << 28, 9]);
        let given: Vec<u32> = (0..count).map(|_| r.below(most as usize) as u32 + r.chance(50) as u32).collect();
        let whole: u64 = given.iter().map(|x| *x as u64).sum();
        past += (whole > u32::MAX as u64) as u64;
        close += (whole > 1 << 28 && whole <= u32::MAX as u64) as u64;
        let mem: Vec<u8> = [0; 4].iter().chain(&given).flat_map(|x| x.to_le_bytes()).collect();
        for stays_at_the_end in [false, true] {
            let mut now = m.clone();
            let f = now.bodies[FuncId(0)].as_mut().unwrap();
            ask_once_for_a_sum(f, stays_at_the_end);
            work_out_where_it_is_told(f);
            if !is_seen {
                assert!(asks(f) <= 2, "seed {seed}: more than one question\n{m}\n{now}");
            }
            let [was, is] = [&m, &now].map(|m| run(m, FuncId(0), &mem, Limits::default()));
            assert_eq!(was.mem, is.mem, "seed {seed}\n{m}\n{now}");
        }
    }
    assert!(past * 10 > ROUNDS && close * 10 > ROUNDS, "{past} past the end, {close} close to it, of {ROUNDS}");
}
