#![cfg(all(target_arch = "x86_64", any(target_os = "linux", target_os = "freebsd")))]

mod common;
use common::{agree, agree_on, compile_all, valid};
use dream_cpu::Cpu;
use dream_interp::rng::Rng;
use dream_ir::FuncId;
use dream_ir::parse::parse_module;
use std::fmt::Write;

const TWO_RARE_WAYS: &str = "
sig 0 (i64) -> i64
func @odd(v0: i64) -> i64 noinline {
b0:
  v1 = iconst.i64 77
  v2 = mul v0, v1
  ret v2
}
func @mixed(v0: ptr, v1: ptr) -> i64 noinline {
b0:
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 64
  jump b1(v2, v2, v3, v3)
b1(v5: i64, v6: i64, v7: i64, v9: i64):
  v10 = addr v0 + v5*8
  v11 = load.i64 v10 + 0 align 8
  v12 = xor v11, v6
  v13 = add v6, v12
  v14 = xor v7, v13
  v16 = xor v9, v14
  v17 = cmp.eq v12, v4
  br v17, b2, b3(v16) unlikely
b2:
  v18 = call v1:sig0(v12)
  v19 = xor v18, v12
  v20 = add v19, v11
  v21 = add v16, v20
  jump b3(v21)
b3(v22: i64):
  v23 = cmp.eq v14, v4
  br v23, b4, b5(v22) unlikely
b4:
  v24 = call v1:sig0(v14)
  v25 = mul v24, v12
  v26 = xor v25, v11
  v27 = add v22, v26
  jump b5(v27)
b5(v28: i64):
  v29 = add v5, v3
  v30 = cmp.ult v29, v4
  br v30, b1(v29, v13, v14, v28), b6
b6:
  v31 = xor v13, v14
  v33 = xor v31, v28
  ret v33
}
func @main(v0: ptr) -> i64 {
b0:
  v1 = funcaddr @odd
  v2 = call @mixed(v0, v1)
  ret v2
}
";

#[test]
fn a_value_is_stored_on_the_rare_ways_that_need_it_in_memory() {
    let m = parse_module(TWO_RARE_WAYS).unwrap();
    valid(&m);
    for x in [0u8, 64, 65, 3] {
        agree(m.clone(), m.find("main").unwrap(), (0..1024).map(|i| if i % 8 == 0 { x } else { 0 }).collect()).unwrap();
    }
    let code = compile_all(&m, Cpu::baseline(), 0)[m.find("mixed").unwrap().0 as usize].clone().unwrap();
    let find = |what: &dyn Fn(&[u8]) -> bool| code.bytes.windows(4).position(what).unwrap_or_else(|| panic!("{:02x?}", code.bytes));
    let reads = find(&|w| w[0] & 0xf8 == 0x48 && w[1] == 0x8b && w[2] & 0xc7 == 0x04 && w[3] & 0xc0 == 0xc0);
    let returns = find(&|w| w[0] == 0xc3);
    assert!(reads < returns, "{:02x?}", code.bytes);
    let stores = code.bytes[reads..returns].windows(3).filter(|w| w[0] & 0xf8 == 0x48 && w[1] == 0x89 && matches!(w[2] & 0xc7, 0x44 | 0x04)).count();
    assert_eq!(stores, 0, "{:02x?}", code.bytes);
}

#[test]
fn sums_in_memory_that_may_not_fit() {
    for (ty, bits) in [("i8", 8u32), ("i16", 16), ("i32", 32), ("i64", 64)] {
        let (most, top) = (u64::MAX >> (64 - bits), 1u64 << (bits - 1));
        for op in ["ck.uadd", "ck.sadd", "ck.usub", "ck.ssub"] {
            for given in [None, Some(1i64), Some(-1), Some(100), Some(-128)] {
                for (turned, own) in [(false, false), (true, false), (false, true), (true, true)] {
                    let slot = if own { "  slot s0 8 align 8\n" } else { "" };
                    let mut text = format!("func @main(v0: ptr) -> i64 {{\n{slot}b0:\n  v1 = load.{ty} v0 + 8 align 8\n");
                    if own {
                        write!(text, "  v7 = slotaddr s0+0\n  v8 = load.{ty} v0 + 0 align 8\n  store v8, v7 + 0 align 8\n").unwrap();
                    }
                    let at = if own { "v7" } else { "v0" };
                    match given {
                        Some(k) => writeln!(text, "  v2 = iconst.{ty} {k}").unwrap(),
                        None => writeln!(text, "  v2 = add v1, v1").unwrap(),
                    }
                    let (x, y) = if turned { ("v2", "v3") } else { ("v3", "v2") };
                    let wide = if bits == 64 { "add v5, v5" } else { "zext.i64 v5" };
                    write!(text, "  v3 = load.{ty} {at} + 0 align 8\n  v4 = {op} {x}, {y}\n  store v4, {at} + 0 align 8\n  v5 = load.{ty} {at} + 0 align 8\n  v6 = {wide}\n  ret v6\n}}\n").unwrap();
                    let m = parse_module(&text).unwrap();
                    valid(&m);
                    let edges = [0, 1, 2, 99, 100, 127, 128, top - 2, top - 1, top, top + 1, most - 100, most - 1, most];
                    let memories = edges.iter().flat_map(|a| edges.iter().map(move |b| [(a & most).to_le_bytes(), (b & most).to_le_bytes(), [0; 8], [0; 8]].concat().repeat(4)));
                    if let Err(e) = agree_on(m, FuncId(0), memories) {
                        panic!("{e}\n{text}");
                    }
                }
            }
        }
    }
}

#[test]
fn a_slot_that_a_loop_walks_over_holds_sums_that_may_not_fit() {
    let text = "func @main(v0: ptr) -> i64 {\n  slot s0 64 align 8\nb0:\n  v1 = slotaddr s0+0\n  v2 = addr v1 + 64\n  v3 = iconst.i64 0\n  v4 = load.i32 v0 + 0 align 4\n  v5 = load.i32 v0 + 4 align 4\n  v6 = load.i64 v0 + 8 align 8\n  v7 = iconst.i64 7\n  v8 = and v6, v7\n  jump b1(v1)\nb1(v9: ptr):\n  store v4, v9 + 0 align 4\n  store v4, v9 + 4 align 4\n  v10 = addr v9 + 8\n  v11 = cmp.ult v10, v2\n  br v11, b1(v10), b2(v3, v3)\nb2(v12: i64, v13: i64):\n  v14 = addr v1 + v8 * 8 + 4\n  v15 = load.i32 v14 + 0 align 4\n  v16 = ck.uadd v15, v5\n  store v16, v14 + 0 align 4\n  v17 = load.i32 v14 + 0 align 4\n  v18 = zext.i64 v17\n  v19 = add v13, v18\n  v20 = iconst.i64 1\n  v21 = add v12, v20\n  v22 = cmp.ult v21, v7\n  br v22, b2(v21, v19), b3\nb3:\n  ret v19\n}\n";
    let m = parse_module(text).unwrap();
    valid(&m);
    let edges = [0u32, 1, 2, 0x1fff_ffff, 0x2000_0000, 0x7fff_ffff, 0x8000_0000, u32::MAX - 7, u32::MAX - 1, u32::MAX];
    let memories = edges.iter().flat_map(|a| edges.iter().map(move |b| [a.to_le_bytes(), b.to_le_bytes(), (a ^ b).to_le_bytes(), [0; 4]].concat().repeat(8)));
    agree_on(m, FuncId(0), memories).unwrap_or_else(|e| panic!("{e}\n{text}"));
}

#[test]
fn a_division_stays_behind_its_check_where_floats_become_whole_numbers_before_it() {
    let floats = [0f32, 1.5, -7.25, 2147483520.0, 2147483648.0, -2147483648.0, f32::NAN, f32::INFINITY];
    for op in ["udiv", "sdiv", "urem", "srem"] {
        for (ty, bits) in [("i8", 8u32), ("i16", 16), ("i32", 32), ("i64", 64)] {
            let wide = if bits == 64 { "add v13, v13" } else { "zext.i64 v13" };
            let text = format!(
                "func @main(v0: ptr) -> i64 {{\nb0:\n  v1 = load.f32x8 v0 + 0 align 4\n  v2 = load.f32x8 v0 + 32 align 4\n  v3 = load.{ty} v0 + 64 align 8\n  v4 = load.{ty} v0 + 72 align 8\n  v5 = fptosi.i32x8 v1\n  v6 = fptosi.i32x8 v2\n  store v5, v0 + 0 align 4\n  store v6, v0 + 32 align 4\n  v11 = iconst.{ty} 0\n  v12 = cmp.ne v4, v11\n  check.divzero v12\n  v13 = {op} v3, v4\n  v14 = {wide}\n  ret v14\n}}\n"
            );
            let m = parse_module(&text).unwrap();
            valid(&m);
            let memories = [0u64, 1, 3, 100].iter().flat_map(|by| {
                floats.iter().map(move |odd| {
                    let lanes = (0..16).flat_map(|k| if k == 11 { *odd } else { k as f32 }.to_le_bytes());
                    lanes.chain(77u64.to_le_bytes()).chain(by.to_le_bytes()).chain([0; 48]).collect::<Vec<u8>>()
                })
            });
            agree_on(m, FuncId(0), memories).unwrap_or_else(|e| panic!("{e}\n{text}"));
        }
    }
}

fn a_turn_whose_places_meet(r: &mut Rng, inner: bool) -> String {
    let classes = "  alias a0 domain 1 class 0 depth 1\n  alias a1 domain 1 class 1 depth 1\n";
    let mut text = format!("func @main(v0: ptr) -> i64 export {{\n{classes}b0:\n  v1 = iconst.i64 0\n  v2 = iconst.i64 6364136223846793005\n  v3 = iconst.i64 1\n  jump b1(v1, v2)\nb1(v4: i64, v5: i64):\n  v6 = addr v0 + v4 * 8 + 0\n");
    let (mut next, mut known) = (7, vec![2, 5]);
    for _ in 0..r.range(50, 110) {
        let (a, b) = (known[known.len() - 1 - r.below(known.len().min(4))], known[r.below(known.len())]);
        let at = 8 * r.below(3);
        match r.below(5) {
            0 | 1 => writeln!(text, "  store v{a}, v6 + {at} align 8 alias a{}", r.below(2)).unwrap(),
            2 => writeln!(text, "  v{next} = load.i64 v6 + {at} align 8 alias a{}", r.below(2)).unwrap(),
            k => writeln!(text, "  v{next} = {} v{a}, v{b}", ["mul", "add"][k - 3]).unwrap(),
        }
        if text.lines().last().unwrap().contains(" = ") {
            known.push(next);
            next += 1;
        }
    }
    let last = known[known.len() - 1];
    let (turned, more, sum) = (next, next + 1, next + 2);
    text + &format!("  v{sum} = add v{last}, v5\n  v{turned} = add v4, v3\n  v{} = iconst.i64 {}\n  v{more} = cmp.ult v{turned}, v{}\n  br v{more}, b1(v{turned}, v{sum}), b2\nb2:\n  ret v{sum}\n}}\n", next + 3, if inner { 20 } else { 1 }, next + 3)
}

#[test]
fn what_is_told_of_one_turn_of_an_inner_loop_says_nothing_of_the_outer_one() {
    for seed in 0..std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(300) {
        let r = &mut Rng::new(seed);
        let text = a_turn_whose_places_meet(r, seed % 4 != 0);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        dream_ir::verify::module(&m).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        agree(m.clone(), m.find("main").unwrap(), (0..256).map(|_| r.below(256) as u8).collect()).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
    }
}
