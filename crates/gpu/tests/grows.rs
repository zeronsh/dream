mod common;
use common::{Engine, Way, elements_fill_words, has_card, run_on};
use dream_gpu::{Code, Target, Vulkan};
use dream_interp::diff::check_native;
use dream_interp::fuzz::Case;
use dream_ir::parse::parse_module;
use dream_ir::{CastOp, FuncId, Function, Inst, Module};
use std::fmt::Write;

struct Dice(u64);

impl Dice {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut x = self.0;
        x = (x ^ x >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x = (x ^ x >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ x >> 31
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn pick<T: Copy>(&mut self, all: &[T]) -> T {
        all[self.below(all.len() as u64) as usize]
    }
}

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

fn read(text: &str) -> Module {
    let mut m = parse_module(text).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
    elements_fill_words(&mut m, FuncId(0), true);
    m
}

fn casts(f: &Function, cold: bool) -> usize {
    let is_cast = |i: &&dream_ir::InstId| matches!(f.insts[**i].op, Inst::Cast(CastOp::FpToSi | CastOp::FpToUi, ..));
    f.blocks.iter().filter(|b| b.cold == cold).flat_map(|b| &b.insts).filter(is_cast).count()
}

fn is_asked_before(m: &Module) -> bool {
    let ready = common::prepared(m, FuncId(0), &Target::Vulkan(Vulkan::default()), Way::Optimized).unwrap().ready;
    casts(ready.function(), true) > 0 && casts(ready.function(), false) > 0
}

fn agrees_for(text: &str, m: &Module, all: &[[f32; 4]], engines: &[Engine]) {
    for given in all {
        let mut mem: Vec<u8> = given.iter().flat_map(|x| x.to_le_bytes()).collect();
        mem.resize(256, 3);
        let case = Case { module: m.clone(), entry: FuncId(0), mem };
        for which in engines.iter().copied().filter(|e| has_card(*e)) {
            check_native(&case, &|m, f, mem| run_on(which, m, f, mem, Way::Optimized)).unwrap_or_else(|e| panic!("{which:?} {given:?}: {e}\n{text}"));
        }
    }
}

fn edges() -> Vec<f32> {
    let mut all = vec![0.0, -0.0, 0.5, 1.0, 77.25, f32::NAN, f32::INFINITY, f32::MAX, f32::MIN_POSITIVE];
    for k in 10..34 {
        let x = (1u64 << k) as f32;
        all.extend([x.next_down(), x, x.next_up()]);
    }
    all.iter().flat_map(|x| [*x, -*x]).collect()
}

const OCTAVES: &str = "func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.f32 v0 + 0 align 4
  v2 = load.f32 v0 + 4 align 4
  v3 = iconst.i32 0
  v4 = iconst.i32 1
  v5 = iconst.i32 TURNS
  v6 = fconst.f32 0x3f8ccccd
  v7 = fconst.f32 0x3f000000
  v8 = iconst.i32 31
  jump b1(v3, v3, v1, v2)
b1(v10: i32, v11: i32, v12: f32, v13: f32):
  v14 = ffloor v12
  v15 = ffloor v13
  v16 = CAST.i32 v14
  v17 = CAST.i32 v15
  v18 = mul v11, v8
  v19 = xor v18, v16
  v20 = mul v19, v8
  v21 = add v20, v17
  v22 = fmul v12, v6
  v23 = fmul v13, v7
  v24 = fadd v22, v23
  v25 = fmul v13, v6
  v26 = fmul v12, v7
  v27 = fsub v25, v26
  v28 = add v10, v4
  v29 = cmp.ult v28, v5
  br v29, b1(v28, v21, v24, v27), b2
b2:
  v30 = zext.i64 v21
  ret v30
}
";

fn octaves(turns: u32, cast: &str) -> String {
    OCTAVES.replace("TURNS", &turns.to_string()).replace("CAST", cast)
}

#[test]
fn whether_every_turn_fits_is_asked_once_before_the_loop() {
    for turns in [2, 9, 16, 20] {
        let text = octaves(turns, "fptosi");
        let m = read(&text);
        assert!(turns < 16 || is_asked_before(&m), "{turns} turns");
        if turns >= 16 {
            const CONVERT_F_TO_S: u32 = 110;
            let Code::Words(made) = common::written(&text, &Target::Vulkan(Vulkan::default()), Way::Optimized) else { unreachable!() };
            assert_eq!(common::orders(&made).filter(|o| *o == CONVERT_F_TO_S).count(), 4, "{turns} turns");
        }
        let edges = edges();
        let all: Vec<[f32; 4]> = edges.iter().map(|x| [*x, 1.5, 0.0, 0.0]).chain(edges.iter().map(|x| [-2.0, *x, 0.0, 0.0])).chain(edges.iter().map(|x| [*x, *x, 0.0, 0.0])).collect();
        agrees_for(&text, &m, &all, &[Engine::Strict]);
        agrees_for(&text, &m, &all[..edges.len()], &[Engine::Vulkan, Engine::Direct]);
    }
}

#[test]
fn what_lanes_do_together_is_not_done_in_two_copies() {
    for (declared, call) in [("gpu.near_fold(i32, i32) -> i32", "v31 = call @gpu.near_fold(v4, v19)"), ("gpu.dfdx(f32) -> f32", "v31 = call @gpu.dfdx(v12)"), ("gpu.trunk(i32) -> i32", "v31 = call @gpu.trunk(v19)")] {
        let used = if declared.contains("f32") { "bitcast.i32 v31" } else { "xor v31, v3" };
        let text = octaves(16, "fptosi").replace("  v21 = add v20, v17\n", &format!("  {call}\n  v32 = {used}\n  v33 = add v20, v32\n  v21 = add v33, v17\n"));
        let m = parse_module(&format!("declare @{declared} pure\n{text}")).unwrap();
        let entry = m.find("main").unwrap();
        let ready = common::prepared(&m, entry, &Target::Vulkan(Vulkan::default()), Way::Optimized).unwrap().ready;
        assert_eq!(casts(ready.function(), true) > 0, declared.contains("trunk"), "{declared}");
    }
}

#[test]
fn a_loop_that_is_left_nobody_knows_when_is_only_asked_for_where_its_values_stay() {
    for (by, more, is) in [(0.5f32, 100.0f32, true), (1.0, 0.0, true), (-1.0, 0.0, true), (1.5, 0.0, false), (1.0, 1.0, false)] {
        let text = format!(
            "func @main(v0: ptr) -> i64 export {{
b0:
  v1 = load.f32 v0 + 0 align 4
  v2 = load.i32 v0 + 4 align 4
  v3 = iconst.i32 0
  v4 = iconst.i32 1
  v5 = fconst.f32 0x{:x}
  v6 = fconst.f32 0x{:x}
  v7 = iconst.i32 63
  v8 = and v2, v7
  jump b1(v3, v3, v1)
b1(v10: i32, v11: i32, v12: f32):
  v13 = fptosi.i32 v12
  v14 = fadd v12, v6
  v15 = fptosi.i32 v14
  v16 = xor v13, v15
  v17 = add v11, v16
  v18 = fmul v12, v5
  v19 = fadd v18, v6
  v20 = add v10, v4
  v21 = cmp.ult v20, v8
  br v21, b1(v20, v17, v19), b2
b2:
  v22 = zext.i64 v17
  ret v22
}}
",
            by.to_bits(),
            more.to_bits()
        );
        let m = read(&text);
        assert_eq!(is_asked_before(&m), is, "times {by} and {more} more");
        let all: Vec<[f32; 4]> = edges().iter().map(|x| [*x, f32::from_bits(41), 0.0, 0.0]).collect();
        agrees_for(&text, &m, &all, &[Engine::Strict]);
    }
}

#[test]
fn the_last_turn_counts_too() {
    for (step, first, last) in [("mul v10, v4", 1, 8), ("mul v10, v4", 3, 24), ("add v10, v4", 0, 6), ("add v10, v4", 2, 8), ("lshr v10, v3", 8, 1)] {
        for by in [3.0f32, 40.0, -500.0] {
            let text = format!(
                "func @main(v0: ptr) -> i64 export {{
b0:
  v1 = load.f32 v0 + 0 align 4
  v2 = iconst.i32 {first}
  v3 = iconst.i32 1
  v4 = iconst.i32 2
  v5 = iconst.i32 {last}
  v6 = fconst.f32 0x{:x}
  v7 = iconst.i32 31
  jump b1(v2, v3, v1)
b1(v10: i32, v11: i32, v12: f32):
  v13 = fptosi.i32 v12
  store v13, v0 + 64 align 4
  v14 = ffloor v12
  v15 = fptosi.i32 v14
  v16 = mul v11, v7
  v17 = xor v16, v13
  v18 = mul v17, v7
  v19 = xor v18, v15
  v20 = fmul v12, v6
  v21 = {step}
  v22 = cmp.ne v21, v5
  br v22, b1(v21, v19, v20), b2
b2:
  v23 = zext.i64 v19
  ret v23
}}
",
                by.to_bits()
            );
            let m = read(&text);
            let mut all = edges();
            all.extend((0..24).map(|k| 2147483648.0 / by / by * (k as f32 / 8.0)));
            let all: Vec<[f32; 4]> = all.into_iter().map(|x| [x, 0.0, 0.0, 0.0]).collect();
            agrees_for(&text, &m, &all, &[Engine::Strict]);
            assert!(is_asked_before(&m) || by == -500.0, "{step} {by}");
        }
    }
}

fn a_loop(d: &mut Dice) -> String {
    let many = 1 + d.below(3) as usize;
    let turns = 1 + d.below(9) as i64;
    let step = d.pick(&[1i64, 1, 1, 2, 3, -1, -1, -2]);
    let doubles = d.below(4) == 0;
    let start = if doubles { d.pick(&[1i64, 3, 5]) } else { d.pick(&[0i64, 0, 1, 5, 40, -3]) };
    let is_top = d.below(2) == 0;
    let mut s = String::from("func @main(v0: ptr) -> i64 export {\nb0:\n");
    let mut n = 1;
    let mut made = |s: &mut String, op: String| -> String {
        writeln!(s, "  v{n} = {op}").unwrap();
        n += 1;
        format!("v{}", n - 1)
    };
    let given: Vec<String> = (0..4).map(|k| made(&mut s, format!("load.f32 v0 + {} align 4", k * 4))).collect();
    let real = |x: f32| format!("fconst.f32 0x{:x}", x.to_bits());
    let numbers: Vec<String> = [0.5f32, 1.5, 9.0, -1.25, 0.25, 3.0, -40.0, 100.0, 1e6].iter().map(|x| made(&mut s, real(*x))).collect();
    let fixed: Vec<String> = [start, if doubles { 2 } else { step }, if doubles { start << turns } else { start + step * turns }, 31, 0].iter().map(|k| made(&mut s, format!("iconst.i32 {k}"))).collect();
    let floats: Vec<String> = (0..many).map(|k| format!("v{}", 900 + k)).collect();
    let first: Vec<&str> = (0..many).map(|k| if d.below(8) == 0 { &numbers[7][..] } else { &given[k][..] }).collect();
    writeln!(s, "  jump b1({}, {}, {})", fixed[0], fixed[4], first.join(", ")).unwrap();
    writeln!(s, "b1(v990: i32, v991: i32, {}):", floats.iter().map(|v| format!("{v}: f32")).collect::<Vec<_>>().join(", ")).unwrap();
    let cc = if d.below(3) == 0 { "ne" } else if step > 0 || doubles { d.pick(&["slt", "ne"]) } else { d.pick(&["sgt", "ne"]) };
    if is_top {
        let c = made(&mut s, format!("cmp.{cc} v990, {}", fixed[2]));
        writeln!(s, "  br {c}, b2, b5\nb2:").unwrap();
    }
    let mut all = floats.clone();
    let mut sum = "v991".to_string();
    let grow = |s: &mut String, d: &mut Dice, all: &mut Vec<String>, made: &mut dyn FnMut(&mut String, String) -> String| {
        let x = all[d.below(all.len() as u64) as usize].clone();
        let y = all[d.below(all.len() as u64) as usize].clone();
        let k = numbers[d.below(numbers.len() as u64) as usize].clone();
        let op = match d.below(14) {
            0..=3 => format!("fmul {x}, {k}"),
            4 | 5 => format!("fadd {x}, {y}"),
            6 => format!("fsub {x}, {y}"),
            7 => format!("fadd {x}, {k}"),
            8 | 9 => format!("ffloor {x}"),
            10 => format!("fabs {x}"),
            11 => format!("fneg {x}"),
            12 => format!("fmul {x}, {}", numbers[0]),
            _ => format!("fadd {x}, {}", given[3]),
        };
        let v = made(s, op);
        all.push(v);
    };
    let cast = |s: &mut String, d: &mut Dice, all: &[String], sum: &str, made: &mut dyn FnMut(&mut String, String) -> String| {
        let x = &all[d.below(all.len() as u64) as usize];
        let v = made(s, format!("{}.i32 {x}", d.pick(&["fptosi", "fptosi", "fptosi", "fptoui"])));
        let t = made(s, format!("mul {sum}, {}", fixed[3]));
        made(s, format!("xor {t}, {v}"))
    };
    for _ in 0..1 + d.below(5) {
        grow(&mut s, d, &mut all, &mut made);
        if d.below(2) == 0 {
            sum = cast(&mut s, d, &all, &sum, &mut made);
        }
    }
    sum = cast(&mut s, d, &all, &sum, &mut made);
    if d.below(2) == 0 {
        let x = all[d.below(all.len() as u64) as usize].clone();
        let c = made(&mut s, format!("{} {x}, {}", d.pick(&["fcmp.olt", "fcmp.ogt", "fcmp.ole", "fcmp.une"]), numbers[7]));
        writeln!(s, "  br {c}, b3, b4({x}, {sum})\nb3:").unwrap();
        let mut own = all.clone();
        grow(&mut s, d, &mut own, &mut made);
        let later = cast(&mut s, d, &own, &sum, &mut made);
        if d.below(2) == 0 {
            writeln!(s, "  store {later}, v0 + 64 align 4").unwrap();
        }
        writeln!(s, "  jump b4({}, {later})\nb4(v992: f32, v993: i32):", own.last().unwrap()).unwrap();
        all.push("v992".into());
        all.push("v992".into());
        sum = cast(&mut s, d, &all, "v993", &mut made);
    }
    let next = made(&mut s, format!("{} v990, {}", if doubles { "mul" } else { "add" }, fixed[1]));
    let back: Vec<String> = (0..many).map(|_| all[d.below(all.len() as u64) as usize].clone()).collect();
    let back = format!("b1({next}, {sum}, {})", back.join(", "));
    if is_top {
        writeln!(s, "  jump {back}\nb5:").unwrap();
        sum = "v991".into();
    } else {
        let c = made(&mut s, format!("cmp.{cc} {next}, {}", fixed[2]));
        writeln!(s, "  br {c}, {back}, b5\nb5:").unwrap();
    }
    let r = made(&mut s, format!("zext.i64 {sum}"));
    writeln!(s, "  ret {r}\n}}").unwrap();
    s
}

fn given(d: &mut Dice, edges: &[f32]) -> [f32; 4] {
    let mut one = || match d.below(4) {
        0 => d.pick(edges),
        1 => (d.next() as i32 as f32) * d.pick(&[1.0, 1e-3, 1e-2, 0.25]),
        _ => (d.below(4000) as f32 - 2000.0) * d.pick(&[1.0, 0.125, 1000.0]),
    };
    [one(), one(), one(), one()]
}

fn loops_agree(engines: &[Engine], many: u64) {
    let edges = edges();
    let first = setting("FUZZ_FIRST", 0);
    let many = setting("FUZZ_COUNT", many);
    let mut asked = 0;
    for seed in first..first + many {
        let mut d = Dice(seed);
        let text = a_loop(&mut d);
        let m = read(&text);
        asked += is_asked_before(&m) as u64;
        let all: Vec<[f32; 4]> = (0..12).map(|_| given(&mut d, &edges)).collect();
        agrees_for(&format!("seed {seed}\n{text}"), &m, &all, engines);
    }
    println!("{asked} of {many} loops are asked for before they begin");
    assert!(asked * 100 >= many * 15, "only {asked} of {many} loops are asked for before they begin");
}

#[test]
fn random_loops_that_grow_leave_nothing_open() {
    loops_agree(&[Engine::Strict], 1500);
}
#[test]
fn random_loops_that_grow_run_on_a_card() {
    loops_agree(&[Engine::Vulkan, Engine::Direct], 150);
}

fn blended(sink: &str) -> String {
    format!(
        "func @main(v0: ptr) -> i64 export {{
b0:
  v40 = load.i32 v0 + 8 align 4
  v41 = iconst.i32 1
  v42 = and v40, v41
  v43 = zext.i64 v42
  v44 = addr v0 + v43 * 4
  v1 = load.f32 v44 + 0 align 4
  v2 = load.f32 v0 + 4 align 4
  v3 = ffloor v1
  v4 = fsub v1, v3
  v5 = fptosi.i32 v3
  v6 = iconst.i32 31
  v7 = mul v5, v6
  v8 = iconst.i32 1
  v9 = and v7, v8
  v10 = iconst.i32 0
  v11 = cmp.eq v9, v10
  v12 = fneg v4
  v13 = select v11, v4, v12
  v14 = sitofp.f32 v7
  v15 = fmul v14, v4
  v16 = fadd v13, v15
{sink}  v30 = addr v0 + 80
  store v16, v30 + 0 align 4
  v31 = zext.i64 v40
  ret v31
}}
"
    )
}

#[test]
fn whether_it_is_a_number_is_not_asked_where_the_result_is_none_anyway() {
    const U_LESS_EQUAL: u32 = 178;
    let sinks = [
        ("", false),
        ("  v20 = addr v0 + 64\n  store v7, v20 + 0 align 4\n", true),
        ("  v20 = fadd v14, v2\n  v21 = addr v0 + 64\n  store v20, v21 + 0 align 4\n", true),
        ("  v19 = fcmp.olt v15, v2\n  v20 = select v19, v8, v10\n  v21 = addr v0 + 64\n  store v20, v21 + 0 align 4\n", false),
        ("  v19 = fcmp.olt v14, v4\n  v20 = select v19, v8, v10\n  v21 = addr v0 + 64\n  store v20, v21 + 0 align 4\n", true),
        ("  v20 = select v11, v4, v2\n  v21 = addr v0 + 64\n  store v20, v21 + 0 align 4\n", true),
        ("  v20 = addr v0 + 128\n  v21 = zext.i64 v9\n  v22 = addr v20 + v21 * 4\n  v23 = load.i32 v22 + 0 align 4\n  v24 = addr v0 + 64\n  store v23, v24 + 0 align 4\n", true),
    ];
    for (sink, is_asked) in sinks {
        let text = blended(sink);
        let m = read(&text);
        let Code::Words(made) = common::written(&text, &Target::Vulkan(Vulkan::default()), Way::Optimized) else { unreachable!() };
        assert_eq!(common::orders(&made).filter(|o| *o == U_LESS_EQUAL).count(), is_asked as usize, "{text}");
        let all: Vec<[f32; 4]> = edges().iter().flat_map(|x| [[*x, 3.0, 0.0, 0.0], [*x, -0.5, 0.0, 0.0]]).collect();
        agrees_for(&text, &m, &all, &[Engine::Strict, Engine::Vulkan]);
        if sink.is_empty() {
            agrees_for(&text, &m, &all, &[Engine::Chrome]);
        }
    }
}
