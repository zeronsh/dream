#![cfg(any(all(target_arch = "x86_64", target_os = "linux"), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))))]

mod common;
use common::{agree, valid};
use dream_codegen::{Ctx, expand};
use dream_cpu::{Arch, Cpu};
use dream_interp::diff::Campaign;
use dream_interp::fuzz::{Config, generate};
use dream_interp::rng::Rng;
use dream_ir::parse::parse_module;
use dream_ir::{Type, verify};
use dream_obj::Target;
use std::fmt::Write;

const SHAPES: [(&str, u32); 5] = [("i8x16", 16), ("i16x8", 8), ("i32x4", 4), ("i64x2", 2), ("i8x16", 16)];

struct Text {
    text: String,
    next: usize,
    block: usize,
}
impl Text {
    fn put(&mut self, op: String) -> usize {
        self.next += 1;
        writeln!(self.text, "  v{} = {op}", self.next - 1).unwrap();
        self.next - 1
    }
    fn number(&mut self, k: i64) -> usize {
        self.put(format!("iconst.i32 {k}"))
    }
    fn fresh(&mut self) -> usize {
        self.next += 1;
        self.next - 1
    }
    fn add(&mut self, sum: usize, v: usize) -> usize {
        let three = self.number(3);
        let sum = self.put(format!("mul v{sum}, v{three}"));
        self.put(format!("add v{sum}, v{v}"))
    }
}

fn mask(r: &mut Rng, t: &mut Text, lanes: u32, ty: &str) -> usize {
    let a = t.put(format!("load.{ty} v0 + {} align 1", 16 * r.below(16)));
    let truth = match r.below(3) {
        0 => a,
        _ => {
            let b = t.put(format!("load.{ty} v0 + {} align 1", 16 * r.below(16)));
            t.put(format!("cmp.{} v{a}, v{b}", ["eq", "ult", "sle"][r.below(3)]))
        }
    };
    let all = (1i64 << lanes) - 1;
    let mut m = t.put(format!("movemask v{truth}"));
    for _ in 0..r.below(4) {
        m = match r.below(5) {
            0 | 1 | 2 => {
                let k = t.number([all >> 1, all & !1, all & 0x5555, all & 0x0ff0, 1, all, all << 1, -1][r.below(8)]);
                t.put(if r.below(2) == 0 { format!("and v{m}, v{k}") } else { format!("and v{k}, v{m}") })
            }
            3 => {
                let k = t.number(all);
                let other = t.put(format!("not v{m}"));
                t.put(format!("and v{other}, v{k}"))
            }
            _ => {
                let one = t.number(-1);
                let less = t.put(format!("add v{m}, v{one}"));
                t.put(format!("and v{m}, v{less}"))
            }
        };
    }
    m
}

fn web(r: &mut Rng) -> String {
    let mut t = Text { text: "func @main(v0: ptr) -> i64 export {\nb0:\n".into(), next: 1, block: 0 };
    let mut sum = t.number(1);
    for _ in 0..1 + r.below(4) {
        let (ty, lanes) = SHAPES[r.below(5)];
        let m = mask(r, &mut t, lanes, ty);
        let zero = t.number(if r.below(8) == 0 { (1 << lanes) - 1 } else { 0 });
        let (a, b, c) = (t.block + 1, t.block + 2, t.block + 3);
        t.block += 3;
        match r.below(6) {
            0 => {
                let any = t.put(format!("cmp.ne v{m}, v{zero}"));
                let any = t.put(format!("zext.i32 v{any}"));
                sum = t.add(sum, any);
            }
            1 => {
                let first = t.put(format!("ctz v{m}"));
                sum = t.add(sum, first);
            }
            2 => {
                let any = t.put(format!("cmp.eq v{m}, v{zero}"));
                let out = t.fresh();
                writeln!(t.text, "  br v{any}, b{c}(v{sum}), b{a}\nb{a}:").unwrap();
                let odd = t.put(format!("load.i8 v0 + {} align 1", r.below(256)));
                let odd = t.put(format!("zext.i32 v{odd}"));
                let one = t.number(100);
                let low = t.put(format!("cmp.ult v{odd}, v{one}"));
                let more = t.add(sum, odd);
                writeln!(t.text, "  br v{low}, b{b}, b{c}(v{more})\nb{b}:").unwrap();
                let first = t.put(format!("ctz v{m}"));
                let more = t.add(sum, first);
                writeln!(t.text, "  jump b{c}(v{more})\nb{c}(v{out}: i32):").unwrap();
                sum = out;
            }
            3 => {
                let (at, had, out) = (t.fresh(), t.fresh(), t.fresh());
                let none = t.number(0);
                let any = t.put(format!("cmp.ne v{m}, v{none}"));
                writeln!(t.text, "  br v{any}, b{a}(v{m}, v{sum}), b{c}(v{sum})\nb{a}(v{at}: i32, v{had}: i32):").unwrap();
                let first = t.put(format!("ctz v{at}"));
                let more = t.add(had, first);
                let one = t.number(-1);
                let less = t.put(format!("add v{at}, v{one}"));
                let left = t.put(format!("and v{at}, v{less}"));
                let left = if r.below(3) == 0 {
                    let k = t.number((1 << lanes) - 1 >> r.below(3));
                    t.put(format!("and v{left}, v{k}"))
                } else {
                    left
                };
                let any = t.put(format!("cmp.ne v{left}, v{none}"));
                writeln!(t.text, "  br v{any}, b{a}(v{left}, v{more}), b{c}(v{more})\nb{c}(v{out}: i32):").unwrap();
                sum = out;
            }
            4 => {
                let other = mask(r, &mut t, lanes, ty);
                let any = t.put(format!("cmp.ne v{m}, v{zero}"));
                let (one, out) = (t.fresh(), t.fresh());
                writeln!(t.text, "  br v{any}, b{b}(v{m}), b{b}(v{other})\nb{b}(v{one}: i32):").unwrap();
                let any = t.put(format!("cmp.ne v{one}, v{zero}"));
                writeln!(t.text, "  br v{any}, b{a}, b{c}(v{sum})\nb{a}:").unwrap();
                let first = t.put(format!("ctz v{one}"));
                let more = t.add(sum, first);
                writeln!(t.text, "  jump b{c}(v{more})\nb{c}(v{out}: i32):").unwrap();
                sum = out;
            }
            _ => sum = t.add(sum, m),
        }
    }
    let whole = t.put(format!("zext.i64 v{sum}"));
    t.text + &format!("  ret v{whole}\n}}\n")
}

#[test]
fn masks_of_lanes_mean_what_their_bits_say() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(400);
    for seed in 0..count {
        let r = &mut Rng::new(seed);
        let text = web(r);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        dream_ir::verify::module(&m).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        if seed % 16 == 0 {
            valid(&m);
        }
        for _ in 0..3 {
            let few = r.below(3);
            let mem: Vec<u8> = (0..1024).map(|_| if few == 0 { [0, 0xff, 0x80][r.below(3)] } else if r.below(4) == 0 { 0xff } else { few as u8 }).collect();
            agree(m.clone(), m.find("main").unwrap(), mem).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        }
    }
}

#[test]
fn bytes_that_are_shifted_beside_chosen_lanes_keep_their_upper_half() {
    for op in ["ashr", "lshr", "shl", "rotl", "rotr", "smulhi", "umulhi", "umax", "saddsat"] {
        let text = format!(
            "func @main(v0: ptr) -> i64 export {{
b0:
  v1 = iconst.i64 0
  v2 = iconst.i64 32
  v3 = vconst.i32x8 x0000000001000000020000000300000004000000050000000600000007000000
  v4 = vconst.i32x8 x0800000008000000080000000800000008000000080000000800000008000000
  v5 = vconst.i32x8 x1000000010000000100000001000000010000000100000001000000010000000
  v6 = vconst.i32x8 x1800000018000000180000001800000018000000180000001800000018000000
  v7 = vconst.i32x8 x2000000020000000200000002000000020000000200000002000000020000000
  v8 = vconst.f32x8 x0000000000000000000000000000000000000000000000000000000000000000
  v9 = iconst.i64 128
  v10 = fconst.f32 0x3f800000
  v11 = splat.f32x8 v10
  jump b1(v3, v1)
b1(v12: i32x8, v13: i64):
  v14 = add v12, v4
  v15 = add v12, v5
  v16 = add v12, v6
  v17 = add v12, v7
  v18 = sitofp.f32x8 v16
  v19 = addr v0 + v13 * 4 + 0
  v20 = load.f32x8 v19 + 256 align 1
  v21 = fcmp.ole v18, v8
  v22 = select v21, v18, v20
  v23 = fcmp.une v22, v11
  v24 = trunc.i8x8 v23
  v25 = bitcast.i16x16 v12
  v26 = bitcast.i16x16 v14
  v27 = bitcast.i16x16 v15
  v28 = bitcast.i16x16 v16
  v29 = shuffle v25, v26, x00020406080a0c0e10121416181a1c1e
  v30 = shuffle v27, v28, x00020406080a0c0e10121416181a1c1e
  v31 = bitcast.i8x32 v29
  v32 = bitcast.i8x32 v30
  v33 = shuffle v31, v32, x00020406080a0c0e10121416181a1c1e20222426282a2c2e30323436383a3c3e
  v34 = addr v0 + v13 * 1 + 0
  v35 = load.i8x32 v34 + 0 align 1
  v36 = {op} v33, v35
  store v36, v34 + 768 align 1
  store v24, v34 + 1024 align 1
  v37 = add v13, v2
  v38 = cmp.ne v9, v37
  br v38, b1(v17, v37), b2
b2:
  ret v1
}}
"
        );
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        let mem = (0..2048u32).map(|k| (k.wrapping_mul(2_654_435_761) >> 13) as u8).collect();
        agree(m.clone(), m.find("main").unwrap(), mem).unwrap_or_else(|e| panic!("{op}: {e}"));
    }
}

#[test]
fn numbers_of_two_kinds_become_whole_each_with_a_limit_of_its_own() {
    let text = "func @main(v0: ptr) -> i64 {
b0:
  v1 = load.f64x4 v0 + 0 align 8
  v2 = load.f32x4 v0 + 32 align 4
  v3 = load.f64x4 v0 + 48 align 8
  v4 = load.f32x4 v0 + 80 align 4
  v5 = fptosi.i32x4 v1
  v6 = fptosi.i32x4 v2
  v7 = fptosi.i32x4 v3
  v8 = fptosi.i32x4 v4
  store v5, v0 + 128 align 4
  store v6, v0 + 144 align 4
  store v7, v0 + 160 align 4
  store v8, v0 + 176 align 4
  v9 = iconst.i64 0
  ret v9
}
";
    let m = parse_module(text).unwrap();
    let f = m.bodies.iter().flatten().next().unwrap();
    let mut made = 0;
    for cpu in Cpu::all(Arch::X64) {
        let e = expand(f, &Ctx { cpu, ..Ctx::default() });
        made += e.is_some() as u32;
        e.iter().for_each(|e| verify::function(&m, e).unwrap_or_else(|why| panic!("{}: {why}", cpu.name)));
    }
    assert!(made > 2, "{made}");
}

#[test]
fn what_is_prepared_for_a_machine_is_a_sound_program() {
    let in_halves = |t: &Type| t.bytes() > 16;
    let mut changed = [0; 2];
    for seed in 0..1200 {
        let (k, arch, target) = [(0, Arch::X64, Target::X64_LINUX), (1, Arch::Rv64, Target::RV64_LINUX)][seed as usize % 2];
        let mut m = if seed % 3 == 0 { generate(seed, &Config { digests: false, stacks: false, ..Config::native(seed) }) } else { Campaign::kernels(seed, 1).case(seed) }.module;
        if m.decls.iter().any(|d| d.sig.rets.iter().chain(d.sig.errs.iter().flatten()).any(in_halves) || d.sig.params.iter().any(|p| in_halves(&p.ty))) {
            continue;
        }
        let all: Vec<&Cpu> = Cpu::all(arch).collect();
        let cpu = all[seed as usize / 2 % all.len()];
        if seed % 4 != 0 {
            dream_opt::optimize(&mut m, &dream_opt::Opts { cpu, ..dream_opt::Opts::default() });
        }
        for f in m.bodies.iter().flatten() {
            let Some(e) = expand(f, &Ctx { cpu, target, ..Ctx::default() }) else { continue };
            if e.values.iter().any(|v| v.ty.bytes() > Type::MAX_BYTES) {
                continue;
            }
            verify::function(&m, &e).unwrap_or_else(|why| panic!("seed {seed} for {}: {why}", cpu.name));
            changed[k] += 1;
        }
    }
    assert!(changed.iter().all(|n| *n > 100), "{changed:?}");
}

#[test]
fn programs_that_reach_what_random_ones_do_not() {
    let one = |text: &str| {
        let m = parse_module(text).unwrap();
        let main = m.find("main").unwrap();
        for seed in 0..4 {
            agree(m.clone(), main, (0..1024u64).map(|i| ((i + 3) * (seed * 2 + 0x9d) >> 3) as u8).collect()).unwrap();
        }
    };
    let all = move || include_str!("reaching.ir").split("\n===\n").for_each(one);
    std::thread::Builder::new().stack_size(1 << 26).spawn(all).unwrap().join().unwrap();
}

#[test]
fn lanes_are_shifted_by_one_amount_of_any_size() {
    for (scalar, bits) in [("i16", 16), ("i32", 32), ("i64", 64)] {
        for lanes in [128 / bits, 256 / bits] {
            for op in ["shl", "lshr", "ashr"] {
                for cut in ["", "  v6 = iconst.SCALAR MOST\n  v5 = and v4, v6\n", "  v6 = iconst.SCALAR BITS\n  v5 = and v4, v6\n", "  v6 = iconst.SCALAR -1\n  v5 = and v4, v6\n"] {
                    let text = format!(
                        "func @main(v0: ptr) -> i64 export {{
b0:
  v1 = iconst.i64 0
  v2 = iconst.i64 32
  v3 = iconst.i64 512
  v4 = load.SCALAR v0 + 1000 align 1
{cut}  v7 = splat.VECTOR {}
  v8 = splat.VECTOR v4
  jump b1(v1)
b1(v9: i64):
  v10 = addr v0 + v9 * 1 + 0
  v11 = load.VECTOR v10 + 0 align 1
  v12 = {op} v11, v7
  v13 = {op} v12, v8
  v14 = {op} v7, v8
  v15 = xor v12, v13
  v16 = add v15, v14
  store v16, v10 + 512 align 1
  v17 = add v9, v2
  v18 = cmp.ult v17, v3
  br v18, b1(v17), b2
b2:
  ret v1
}}
",
                        if cut.is_empty() { "v4" } else { "v5" }
                    );
                    let text = text.replace("VECTOR", &format!("{scalar}x{lanes}")).replace("SCALAR", scalar).replace("MOST", &(bits - 1).to_string()).replace("BITS", &bits.to_string());
                    let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
                    for amount in [0u64, 1, 5, bits - 1, bits, bits + 3, 2 * bits - 1, 255, 256, 0x7fff, 0x8001, u64::MAX, u64::MAX << 8, 1 << 40] {
                        let mut mem: Vec<u8> = (0..1024u32).map(|k| (k.wrapping_mul(2_654_435_761) >> 13) as u8).collect();
                        mem[1000..1008].copy_from_slice(&amount.to_le_bytes());
                        agree(m.clone(), m.find("main").unwrap(), mem).unwrap_or_else(|e| panic!("{op} by {amount}: {e}\n{text}"));
                    }
                }
            }
        }
    }
}

#[test]
fn lanes_are_compared_with_bounds_of_any_size() {
    for (scalar, bits, lanes) in [("i8", 8u64, [8u64, 16, 32]), ("i16", 16, [4, 8, 16]), ("i32", 32, [2, 4, 8]), ("i64", 64, [2, 4, 8])] {
        let all = u64::MAX >> (64 - bits);
        let bounds = [0, 1, 26, all >> 1, (all >> 1) + 1, all - 1, all];
        for (lanes, (k, bound)) in lanes.into_iter().flat_map(|n| bounds.into_iter().enumerate().map(move |b| (n, b))) {
            let vector = format!("{scalar}x{lanes}");
            let size = bits as usize / 8;
            let as_bytes = |of: &dyn Fn(usize) -> u64| (0..lanes as usize).flat_map(|n| of(n).to_le_bytes()[..size].to_vec()).map(|b| format!("{b:02x}")).collect::<String>();
            let mixed = as_bytes(&|n| if n % 3 == 1 { 26 } else { bound });
            let mut body = format!("  v1 = load.{vector} v0 align 1\n  v2 = load.{vector} v0 + 64 align 1\n  v3 = vconst.{vector} x{}\n  v4 = vconst.{vector} x{mixed}\n  v5 = iconst.i64 0\n", as_bytes(&|_| bound));
            let (mut next, mut at, mut sum) = (6, 128, 5);
            let mut put = |line: String| {
                body += &format!("  v{next} = {line}\n");
                next += 1;
                next - 1
            };
            let mut stores = vec![];
            for cc in ["eq", "ne", "ult", "ule", "ugt", "uge", "slt", "sle", "sgt", "sge"] {
                for (a, b) in [(1, 3), (3, 1), (1, 4), (4, 1), (1, 2)] {
                    for user in ["", "select C, v1, v2", "and C, v2", "and v2, C", "movemask C"] {
                        let made = put(format!("cmp.{cc} v{a}, v{b}"));
                        let made = if user.is_empty() { made } else { put(user.replace('C', &format!("v{made}"))) };
                        if user.starts_with("movemask") {
                            let wide = put(format!("zext.i64 v{made}"));
                            let turned = put(format!("mul v{sum}, v{sum}"));
                            sum = put(format!("add v{turned}, v{wide}"));
                        } else {
                            stores.push((made, at));
                            at += lanes as usize * size;
                        }
                    }
                }
            }
            for (v, at) in stores {
                body += &format!("  store v{v}, v0 + {at} align 1\n");
            }
            let text = format!("func @main(v0: ptr) -> i64 export {{\nb0:\n{body}  ret v{sum}\n}}\n");
            let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
            let near = [bound, bound.wrapping_sub(1), bound.wrapping_add(1), 25, 26, 27, 0, all, all >> 1, (all >> 1) + 1];
            for turn in 0..3 {
                let mut mem = vec![0; at.next_multiple_of(64)];
                for n in 0..128 / size {
                    mem[n * size..(n + 1) * size].copy_from_slice(&near[(n * 7 + n / 10 + turn * 3 + k) % near.len()].to_le_bytes()[..size]);
                }
                agree(m.clone(), m.find("main").unwrap(), mem).unwrap_or_else(|e| panic!("{e}\n{text}"));
            }
        }
    }
}

#[test]
#[cfg(target_arch = "x86_64")]
fn odd_lanes_come_beside_the_even_ones_without_a_shift() {
    let shifted_down_by_half = |w: &[u8]| w[0] == 0x73 && w[1] >> 3 & 7 == 2 && w[1] >= 0xc0 && w[2] == 32;
    for (op, vectors) in [("smulhi", ["i32x4", "i32x8", "i32x16"]), ("umulhi", ["i32x4", "i32x8", "i32x16"]), ("mul", ["i64x2", "i64x4", "i64x8"])] {
        for vector in vectors {
            let text = format!("func @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.{vector} v0 align 1\n  v2 = load.{vector} v0 + 64 align 1\n  v3 = {op} v1, v2\n  store v3, v0 + 128 align 1\n  v4 = iconst.i64 0\n  ret v4\n}}\n");
            let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
            for cpu in ["x86-64-v3", "znver4"] {
                let cpu = Cpu::named(cpu).unwrap();
                if !common::fits(cpu, &m) {
                    continue;
                }
                let code = common::compile_all(&m, cpu, 0);
                let bytes = &code[m.find("main").unwrap().0 as usize].as_ref().unwrap().bytes;
                let shifts = bytes.windows(3).filter(|w| shifted_down_by_half(w)).count();
                let shuffles = bytes.windows(3).filter(|w| w[0] == 0x70 && w[1] >= 0xc0 && w[2] == 0xf5).count();
                let direct = op == "mul" && cpu.name == "znver4";
                let blends = bytes.windows(6).filter(|w| w[0] == 0x62 && w[4] == 0x64).count();
                assert_eq!((shifts, shuffles > 0, blends), (0, !direct, 0), "{op}.{vector} for {}: {bytes:02x?}", cpu.name);
            }
            for turn in 0..4u32 {
                let mem = (0..192u32).map(|k| ((k + 192 * turn).wrapping_mul(2_654_435_761) >> 19) as u8).collect();
                agree(m.clone(), m.find("main").unwrap(), mem).unwrap_or_else(|e| panic!("{e}\n{text}"));
            }
        }
    }
}
