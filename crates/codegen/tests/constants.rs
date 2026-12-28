#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

mod common;

use common::*;
use dream_cpu::Cpu;
use dream_interp::rng::Rng;
use dream_ir::parse::parse_module;
use std::fmt::Write;

fn pool_of(text: &str, cpu: &str) -> usize {
    let m = parse_module(text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    valid(&m);
    let code = compile_all(&m, Cpu::named(cpu).unwrap(), 0);
    code[m.find("main").unwrap().0 as usize].as_ref().unwrap().rodata.len()
}

fn over_and_over(ty: &str, lane: &str, one: &str, uses: usize) -> String {
    let mut t = format!("func @main(v0: ptr) -> i64 {{\nb0:\n  v1 = iconst.i64 0\n  v2 = {one}\n  v3 = splat.{ty} v2\n  jump b1(v1)\nb1(v4: i64):\n  v5 = addr v0 + v4 * 1 + 0\n  v10 = load.{ty} v5 + 0 align 1\n");
    for k in 0..uses {
        let op = if k % 2 == 0 { "mul" } else { "add" };
        writeln!(t, "  v{} = {}{op} v{}, v3", 11 + k, if lane.starts_with('f') { "f" } else { "" }, 10 + k).unwrap();
    }
    write!(t, "  store v{}, v5 + 0 align 1\n  v6 = iconst.i64 64\n  v7 = add v4, v6\n  v8 = iconst.i64 512\n  v9 = cmp.ult v7, v8\n  br v9, b1(v7), b2\nb2:\n  ret v1\n}}\n", 10 + uses).unwrap();
    t
}

#[test]
fn what_is_equal_in_all_lanes_is_stored_once() {
    for (ty, lane, one, size) in [("i32x8", "i32", "iconst.i32 1234567", 4), ("f32x8", "f32", "fconst.f32 0x3fc00000", 4), ("f64x4", "f64", "fconst.f64 0x3ff8000000000000", 8), ("i16x16", "i16", "iconst.i16 77", 4)] {
        let text = over_and_over(ty, lane, one, 4);
        assert_eq!(pool_of(&text, "skylake"), size, "{ty}");
        assert_eq!(pool_of(&text, "znver5"), size, "{ty}");
        assert_eq!(pool_of(&text, "x86-64-v2"), 16, "{ty}");
        let m = parse_module(&text).unwrap();
        agree(m.clone(), m.find("main").unwrap(), (0..1024u32).map(|k| (k * 37 >> 2) as u8).collect()).unwrap();
    }
}

#[test]
fn an_instruction_finds_as_much_of_a_constant_as_it_reads() {
    for (ty, op) in [("i64", "add"), ("i64", "sub"), ("i64", "xor"), ("i64", "umin"), ("f64", "fadd"), ("f64", "fmul")] {
        for (lanes, part) in [2, 4, 8].into_iter().flat_map(|n| ["01010101", "ff00ff00", "0000c03f", "78563412"].map(|p| (n, p))) {
            let vector = format!("{ty}x{lanes}");
            let text = format!("func @main(v0: ptr) -> i64 {{\nb0:\n  v1 = load.{vector} v0 align 1\n  v2 = vconst.{vector} x{}\n  v3 = {op} v1, v2\n  store v3, v0 + 64 align 1\n  store v1, v0 + 128 align 1\n  v4 = iconst.i64 0\n  ret v4\n}}\n", part.repeat(lanes * 2));
            let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
            agree(m.clone(), m.find("main").unwrap(), (0..256u32).map(|k| (k * 41 >> 2) as u8 & 0x3f).collect()).unwrap();
            if op == "add" {
                assert_eq!(pool_of(&text, "znver5"), 8, "{text}");
            }
        }
    }
}

const LANES: [(&str, usize); 6] = [("i8", 1), ("i16", 2), ("i32", 4), ("i64", 8), ("f32", 4), ("f64", 8)];

fn program(r: &mut Rng, crowd: usize) -> String {
    let bytes = [16, 32, 64][r.below(3)];
    let (lane, size) = LANES[r.below(6)];
    let ty = format!("{lane}x{}", bytes / size);
    let mut t = String::from("func @main(v0: ptr) -> i64 {\nb0:\n");
    let mut next = 1;
    let constants = 1 + r.below(5);
    let looped = r.below(2) == 0;
    for _ in 0..constants {
        let period = [size, size, 4.max(size), 8, 16, 32, 64][r.below(7)].min(bytes);
        let part: Vec<u8> = (0..period / size).flat_map(|k| {
            let one = match lane {
                "f32" => (1.5f32 + k as f32 * 0.25 + r.below(9) as f32).to_le_bytes().to_vec(),
                "f64" => (1.5f64 + k as f64 * 0.25 + r.below(9) as f64).to_le_bytes().to_vec(),
                _ => r.int(64).to_le_bytes()[..size].to_vec(),
            };
            one
        }).collect();
        let part = if size == 8 && r.below(3) == 0 { part[4..8].to_vec() } else { part };
        let data: String = part.iter().cycle().take(bytes).map(|b| format!("{b:02x}")).collect();
        writeln!(t, "  v{next} = vconst.{ty} x{data}").unwrap();
        next += 1;
    }
    let first = 100;
    if looped {
        write!(t, "  v90 = iconst.i64 0\n  jump b1(v90)\nb1(v91: i64):\n  v92 = addr v0 + v91 * 1 + 0\n").unwrap();
    } else {
        t.push_str("  v92 = addr v0 + 0\n");
    }
    writeln!(t, "  v{first} = load.{ty} v92 + 0 align 1").unwrap();
    let ops: &[&str] = if lane.starts_with('f') { &["fadd", "fmul", "fsub", "fmin", "fmax"] } else { &["add", "sub", "and", "or", "xor", "umin", "smax", "mul"] };
    for k in 0..crowd {
        writeln!(t, "  v{} = load.{ty} v92 + {} align 1", 200 + k, 8 * k + 8).unwrap();
    }
    let steps = 1 + r.below(9);
    for k in 0..steps {
        let c = format!("v{}", 1 + r.below(constants));
        let v = format!("v{}", first + k);
        let (a, b) = if r.below(2) == 0 { (v, c) } else { (c, v) };
        writeln!(t, "  v{} = {} {a}, {b}", first + k + 1, ops[r.below(ops.len())]).unwrap();
    }
    let mut last = first + steps;
    for turn in 0..2 {
        for k in 0..crowd {
            let (own, c) = (300 + 100 * turn + 2 * k, 1 + r.below(constants));
            writeln!(t, "  v{own} = {} v{}, v{c}\n  v{} = {} v{last}, v{own}", ops[r.below(ops.len())], 200 + k, own + 1, ops[r.below(2)]).unwrap();
            last = own + 1;
        }
    }
    writeln!(t, "  store v{last}, v92 + 0 align 1").unwrap();
    if looped {
        write!(t, "  v93 = iconst.i64 64\n  v94 = add v91, v93\n  v95 = iconst.i64 512\n  v96 = cmp.ult v94, v95\n  br v96, b1(v94), b2\nb2:\n  ret v90\n}}\n").unwrap();
    } else {
        t.push_str("  v97 = iconst.i64 0\n  ret v97\n}\n");
    }
    t
}

#[test]
fn constants_mean_the_same_however_little_of_them_is_stored() {
    let setting = |name: &str, usual: u64| std::env::var(name).map_or(usual, |s| s.parse().unwrap());
    let r = &mut Rng::new(64 + setting("FUZZ_FIRST", 0));
    let (mut now, mut whole) = (0, 0);
    for seed in 0..setting("FUZZ_COUNT", 600) as u32 {
        let crowd = if seed % 3 == 0 { 15 + r.below(16) } else { 0 };
        let text = program(r, crowd);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        valid(&m);
        let mem = (0..1024u32).map(|k| (k.wrapping_mul(seed * 2 + 0x9e37_79b1) >> 21) as u8 & 0x3f).collect();
        agree(m.clone(), m.find("main").unwrap(), mem).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        now += pool_of(&text, "znver5");
        whole += text.lines().filter(|l| l.contains("vconst")).map(|l| (l.rsplit(" x").next().unwrap().len()) / 2).sum::<usize>();
    }
    assert!(now * 3 < whole * 2, "{now} of {whole}");
}
