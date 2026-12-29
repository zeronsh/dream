#![cfg(all(target_arch = "x86_64", any(target_os = "linux", target_os = "freebsd")))]

mod common;
#[path = "../../dream/tests/common/skipped.rs"]
mod told;
use common::{compile_all, execute_on, run_code, runnable};
use dream_fast::jit::Edge;
use dream_codegen::{Ctx, estimate_loops};
use dream_cpu::{Arch, Cpu, Feature, Features, Kind, Width};
use dream_interp::fuzz::{Config, generate};
use dream_interp::rng::Rng;
use dream_ir::parse::parse_module;
use dream_ir::{BinOp, FuncId, Module};
use dream_opt::{Opts, optimize};
use std::cmp::Ordering;
use std::process::Command;

const BEYOND_AVX2: [&str; 10] = ["zmm", "{k", "vprol", "vpror", "vpternlog", "vpmullq", "vpsraq", "vpopcnt", "vpabsq", "vpsravw"];

const ONLY_WITH: [(&str, Feature); 9] = [
    ("zmm", Feature::Avx512f),
    ("kortest", Feature::Avx512bw),
    ("{z}", Feature::Avx512vl),
    ("vpmullq", Feature::Avx512dq),
    ("vpopcntq", Feature::Vpopcntdq),
    ("vpopcntb", Feature::Bitalg),
    ("vpermt2b", Feature::Vbmi),
    ("vpermb", Feature::Vbmi),
    ("vplzcnt", Feature::Avx512cd),
];

fn disassembly(name: &str, bytes: &[u8]) -> Option<String> {
    let path = std::env::temp_dir().join(format!("dream-targets-{name}-{}", std::process::id()));
    std::fs::write(&path, bytes).unwrap();
    let out = Command::new("objdump").args(["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", "--no-show-raw-insn"]).arg(&path).output();
    std::fs::remove_file(&path).unwrap();
    let Ok(out) = out else {
        told::skipped("the reading of machine code", "this system has no objdump");
        return None;
    };
    Some(String::from_utf8(out.stdout).unwrap())
}

fn wide_operations() -> Module {
    let mut text = String::new();
    let of = |ty: &str, body: &str| format!("func @{}(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.{ty} v0 + 0 align 8\n  v2 = load.{ty} v0 + 32 align 8\n  v3 = load.{ty} v0 + 64 align 8\n{body}  store v9, v0 + 96 align 8\n  v10 = iconst.i64 0\n  ret v10\n}}\n", "f$");
    let mut n = 0;
    let mut add = |f: String| {
        text += &f.replace("f$", &format!("f{n}"));
        n += 1;
    };
    let logic = [BinOp::And, BinOp::Or, BinOp::Xor, BinOp::AndNot];
    for a in logic {
        for b in logic {
            add(of("i32x8", &format!("  v4 = {a} v1, v2\n  v9 = {b} v4, v3\n")));
            add(of("i64x4", &format!("  v4 = {a} v1, v2\n  v9 = {b} v3, v4\n")));
            add(of("i32x8", &format!("  v4 = {a} v1, v2\n  v5 = {b} v4, v3\n  v9 = {a} v5, v4\n")));
        }
    }
    for ty in ["i16x16", "i32x8", "i64x4"] {
        for o in ["mul", "shl", "lshr", "ashr", "rotl", "rotr", "smin", "smax", "umin", "umax"] {
            add(of(ty, &format!("  v9 = {o} v1, v2\n")));
        }
        for o in ["popcnt", "abs"] {
            add(of(ty, &format!("  v9 = {o} v1\n")));
        }
        for o in ["rotl", "rotr", "ashr"] {
            for by in [5, 8, 16, 24] {
                add(of(ty, &format!("  v4 = iconst.{} {by}\n  v5 = splat.{ty} v4\n  v9 = {o} v1, v5\n", ty.split('x').next().unwrap())));
            }
        }
    }
    parse_module(&text).unwrap()
}

fn masked_operations() -> Module {
    let mut text = String::new();
    let mut n = 0;
    let mut add = |ty: &str, body: &str| {
        text += &format!("func @f{n}(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.{ty} v0 + 0 align 8\n  v2 = load.{ty} v0 + 32 align 8\n  v3 = load.{ty} v0 + 64 align 8\n{body}  store v9, v0 + 96 align 8\n  v90 = iconst.i64 0\n  ret v90\n}}\n");
        n += 1;
    };
    for (one, lanes) in [("i8", 64), ("i16", 32), ("i32", 16), ("i64", 8), ("i8", 32), ("i16", 16), ("i32", 8), ("i64", 4)] {
        let ty = format!("{one}x{lanes}");
        let wide = lanes * one[1..].parse::<u32>().unwrap() == 512;
        let count = |text: &str| text.replace("$", &ty);
        for o in ["add", "sub", "mul", "shl", "lshr", "ashr", "rotl", "rotr", "smin", "umax", "uaddsat", "ssubsat", "smulhi", "umulhi"] {
            if o.ends_with("hi") && one.len() > 3 || o.ends_with("sat") && one.len() > 3 {
                continue;
            }
            add(&ty, &format!("  v4 = cmp.ult v1, v3\n  v5 = {o} v1, v2\n  v9 = select v4, v5, v3\n"));
            if wide {
                add(&ty, &format!("  v9 = {o} v1, v2\n"));
            }
        }
        for o in ["popcnt", "abs", "clz", "neg"] {
            add(&ty, &format!("  v4 = cmp.slt v1, v3\n  v5 = {o} v1\n  v6 = not v4\n  v9 = select v6, v2, v5\n"));
        }
        for cc in ["eq", "ne", "slt", "sle", "sgt", "sge", "ult", "ule", "ugt", "uge"] {
            add(&ty, &format!("  v4 = cmp.{cc} v1, v2\n  v5 = maskload.{ty} v4, v0 + 40 align 1\n  v9 = add v5, v4\n"));
            add(&ty, &format!("  v4 = cmp.{cc} v1, v2\n  v5 = cmp.eq v2, v3\n  v6 = or v4, v5\n  maskstore v3, v6, v0 + 17 align 1\n  v9 = and v2, v6\n"));
        }
        let int = if lanes == 64 { "i64" } else { "i32" };
        for (cc, c) in [("eq", 0), ("ne", 0), ("eq", -1), ("ne", -1)] {
            let c = if c == 0 { 0 } else if lanes >= 32 { -1 } else { (1i64 << lanes) - 1 };
            add(&ty, &format!("  v4 = cmp.sle v1, v3\n  v5 = movemask v4\n  v6 = iconst.{int} {c}\n  v7 = cmp.{cc} v5, v6\n  v8 = zext.i8 v7\n  v9 = splat.i8x16 v8\n"));
        }
        for o in ["add", "umax", "smin", "xor"] {
            add(&ty, &count(&format!("  v4 = reduce.{o} v1\n  v5 = extract v2, {}\n  v6 = xor v4, v5\n  v9 = insert v3, v6, {}\n", lanes - 1, lanes / 2)));
        }
        let hex = |f: &dyn Fn(u32) -> u32| (0..lanes).map(|k| format!("{:02x}", f(k) % (2 * lanes))).collect::<String>();
        let picks: [&dyn Fn(u32) -> u32; 6] = [&|k| k / 2 + k % 2 * lanes, &|k| lanes - 1 - k, &|k| k * 7 + 3, &|k| k + 1, &|k| if k % 3 == 0 { k } else { k + lanes }, &|k| k ^ 1];
        for f in picks {
            add(&ty, &format!("  v9 = shuffle v1, v2, x{}\n", hex(f)));
        }
        let run = |from: u32, n: u32| (from..from + n).map(|k| format!("{k:02x}")).collect::<String>();
        let (half, bits) = (lanes / 2, one[1..].parse::<u32>().unwrap());
        for (from, n) in [(0, half), (half, half), (half / 2, half), (lanes / 4, lanes / 4), (lanes + half, half), (lanes - 2, 2)] {
            for to in [8, 16, 32, 64].into_iter().filter(|to| to * n >= 128 && to * n <= 512) {
                let take = format!("  v4 = cmp.slt v1, v3\n  v5 = cmp.ne v2, v3\n  v6 = shuffle v4, v5, x{}\n", run(from, n));
                let mask = match to.cmp(&bits) {
                    Ordering::Less => format!("  v7 = trunc.i{to}x{n} v6\n"),
                    Ordering::Equal => "  v80 = not v6\n  v7 = not v80\n".into(),
                    Ordering::Greater => format!("  v7 = sext.i{to}x{n} v6\n"),
                };
                let loads = format!("  v20 = load.i{to}x{n} v0 + 3 align 1\n  v21 = load.i{to}x{n} v0 + 40 align 1\n");
                add(&ty, &format!("{take}{mask}{loads}  v22 = add v20, v21\n  v9 = select v7, v22, v20\n"));
                add(&ty, &format!("{take}{mask}  v9 = maskload.i{to}x{n} v7, v0 + 8 align 1\n"));
            }
        }
        for flip in [false, true] {
            let (x, y) = if flip { ("v8", "v7") } else { ("v7", "v8") };
            let parts = format!("  v4 = shuffle v1, v1, x{}\n  v5 = shuffle v3, v3, x{}\n  v6 = shuffle v2, v2, x{}\n", run(0, half), run(half, half), run(0, half));
            add(&ty, &format!("{parts}  v7 = cmp.slt v4, v5\n  v8 = cmp.ugt v6, v5\n  v10 = shuffle {x}, {y}, x{}\n  v11 = sub v1, v2\n  v9 = select v10, v11, v3\n", run(0, lanes)));
        }
    }
    for from in [0, 4, 8] {
        let half = (from..from + 8).map(|k| format!("{k:02x}")).collect::<String>();
        let take = format!("  v4 = cmp.slt v1, v3\n  v5 = shuffle v4, v4, x{half}\n");
        add("i8x16", &format!("{take}  v6 = maskload.i8x8 v5, v0 + 8 align 1\n  v7 = load.i8x8 v0 + 16 align 1\n  v9 = add v6, v7\n"));
        add("i8x16", &format!("{take}  v7 = load.i8x8 v0 + 16 align 1\n  maskstore v7, v5, v0 + 70 align 1\n  v9 = and v7, v5\n"));
    }
    parse_module(&text).unwrap()
}

fn agree_on_every_cpu(m: &Module) {
    let input: Vec<u8> = (0..160u32).map(|i| (i.wrapping_mul(0x9e37_79b1) >> 13) as u8).collect();
    let mut expected: Option<(String, Vec<Vec<u8>>)> = None;
    for cpu in runnable() {
        let code = compile_all(m, cpu, 0);
        let run = |i: u32| {
            let mut mem = input.clone();
            let result = run_code(m, &code, FuncId(i), &mut mem, Edge::Start);
            assert!(matches!(result, dream_interp::diff::Native::Returned(0)), "{} @f{i}", cpu.name);
            mem
        };
        let all: Vec<Vec<u8>> = (0..m.bodies.len() as u32).map(run).collect();
        match &expected {
            Some((name, e)) => assert_eq!(e.iter().zip(&all).position(|(a, b)| a != b), None, "{} and {name} differ on this function", cpu.name),
            None => expected = Some((cpu.name.clone(), all)),
        }
    }
}

#[test]
fn every_cpu_computes_the_same() {
    agree_on_every_cpu(&wide_operations());
    agree_on_every_cpu(&masked_operations());
}

#[test]
fn lanes_that_nobody_asks_for_may_lie_where_no_memory_is() {
    for (one, bytes) in [("i32", 4), ("f32", 4), ("i64", 8), ("f64", 8)] {
        for lanes in [2, 4, 8, 16].into_iter().filter(|n| (16..=64).contains(&(n * bytes))) {
            let word = format!("i{}", 8 * bytes);
            let steps: String = (0..lanes as u64).flat_map(|k| k.to_le_bytes()[..bytes].to_vec()).map(|b| format!("{b:02x}")).collect();
            for (edge, asked, first) in [(Edge::End, "slt v3, v5", 8), (Edge::Start, "sge v3, v5", 0)] {
                for n in 0..=lanes {
                    let (limit, off) = if edge == Edge::End { (n, first) } else { (lanes - n, -(((lanes - n) * bytes) as i64)) };
                    let text = format!("func @main(v0: ptr) -> i64 {{\nb0:\n  v3 = vconst.{word}x{lanes} x{steps}\n  v4 = iconst.{word} {limit}\n  v5 = splat.{word}x{lanes} v4\n  v6 = cmp.{asked}\n  v7 = maskload.{one}x{lanes} v6, v0 + {off} align 1\n  v8 = bitcast.{word}x{lanes} v7\n  v9 = reduce.add v8\n  v10 = {}\n  ret v10\n}}\n", if bytes == 8 { "bitcast.i64 v9" } else { "zext.i64 v9" });
                    let m = parse_module(&text).unwrap();
                    let mut memory: Vec<u8> = (0..first as usize + n * bytes).map(|k| (k * 37 + 11) as u8).collect();
                    memory.resize(memory.len().max(1), 0);
                    let told = memory[first as usize..].chunks_exact(bytes).map(|c| c.iter().rev().fold(0u64, |a, b| a << 8 | *b as u64)).fold(0u64, u64::wrapping_add) & u64::MAX >> (64 - 8 * bytes);
                    for cpu in runnable() {
                        let got = run_code(&m, &compile_all(&m, cpu, 0), FuncId(0), &mut memory, edge);
                        assert!(matches!(got, dream_interp::diff::Native::Returned(x) if x as u64 == told), "{} {told:#x} {got:?}\n{text}", cpu.name);
                    }
                }
            }
        }
    }
}

#[test]
fn shuffles_beside_zeros() {
    let mut r = Rng::new(5);
    let input: Vec<u8> = (0..160u32).map(|i| (i.wrapping_mul(0x9e37_79b1) >> 13) as u8 | 1).collect();
    let (mut text, mut expected) = (String::new(), vec![]);
    for (size, width) in [1usize, 2, 4, 8].into_iter().flat_map(|s| [16usize, 32, 64].map(|w| (s, w))) {
        let n = width / size;
        for round in 0..90 {
            let group = 1 << r.below(n.ilog2() as usize);
            let (groups, by) = (n / group, r.below(n / group));
            let picks: Vec<Option<usize>> = (0..groups)
                .map(|k| match round % 5 {
                    0 => k.checked_sub(by),
                    1 => Some(k + by).filter(|k| *k < groups),
                    _ if r.chance(40) => None,
                    2 => Some(k ^ by),
                    3 => Some(k ^ by & 1),
                    _ => Some(r.below(groups)),
                })
                .collect();
            let first = r.chance(50);
            let lane = |k: usize| picks[k / group].map(|p| p * group + k % group);
            let mask: String = (0..n).map(|k| format!("{:02x}", lane(k).map_or(k + if first { 0 } else { n }, |l| l + if first { n } else { 0 }))).collect();
            let ty = format!("i{}x{n}", 8 * size);
            let sources = if first { "v2, v1" } else { "v1, v2" };
            let zeros = "00".repeat(width);
            text += &format!("func @f{}(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.{ty} v0 + 0 align 8\n  v2 = vconst.{ty} x{zeros}\n  v3 = shuffle {sources}, x{mask}\n  store v3, v0 + 64 align 8\n  v4 = iconst.i64 0\n  ret v4\n}}\n", expected.len());
            let mut mem = input.clone();
            (0..width).for_each(|b| mem[64 + b] = lane(b / size).map_or(0, |l| input[l * size + b % size]));
            expected.push((mask, ty, mem));
        }
    }
    let m = parse_module(&text).unwrap();
    for cpu in runnable() {
        let code = compile_all(&m, cpu, 0);
        for (i, (mask, ty, after)) in expected.iter().enumerate() {
            let mut mem = input.clone();
            run_code(&m, &code, FuncId(i as u32), &mut mem, Edge::Start);
            assert!(mem == *after, "{} {ty} {mask}", cpu.name);
        }
    }
}

#[test]
fn quotients_by_constants() {
    let edges = [0i32, 1, -1, 2, 9, 10, 11, i32::MAX, i32::MIN, i32::MIN + 1, 0x7fff, -0x8000, 1_999_999_999, -1_999_999_999, 0x6666_6667, 0x3333_3333];
    let mut input: Vec<u8> = edges.iter().flat_map(|x| x.to_le_bytes()).collect();
    input.resize(192, 0);
    let (mut text, mut expected) = (String::new(), vec![]);
    for n in [4, 8, 16] {
        for by in [3u32, 0x6666_6667, 0xcccc_cccd, u32::MAX, 1 << 31] {
            for shift in [1, 2, 7, 30, 31] {
                for (high, right) in [("umulhi", "lshr"), ("smulhi", "ashr"), ("umulhi", "ashr"), ("smulhi", "lshr")] {
                    let splat = |x: u32| x.to_le_bytes().iter().map(|b| format!("{b:02x}")).collect::<String>().repeat(n);
                    let id = expected.len();
                    text += &format!("func @f{id}(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.i32x{n} v0 + 0 align 4\n  v2 = vconst.i32x{n} x{}\n  v3 = vconst.i32x{n} x{}\n  v4 = {high} v1, v2\n  v5 = {right} v4, v3\n  store v5, v0 + 64 align 4\n  v6 = iconst.i64 0\n  ret v6\n}}\n", splat(by), splat(shift));
                    let mut mem = input.clone();
                    for (k, x) in edges[..n].iter().enumerate() {
                        let h = if high == "umulhi" { (*x as u32 as u64 * by as u64 >> 32) as u32 } else { (*x as i64 * by as i32 as i64 >> 32) as u32 };
                        let q = if right == "lshr" { h >> shift } else { (h as i32 >> shift) as u32 };
                        mem[64 + 4 * k..][..4].copy_from_slice(&q.to_le_bytes());
                    }
                    expected.push((format!("{high} {by} {right} {shift} x{n}"), mem));
                }
            }
        }
    }
    let m = parse_module(&text).unwrap();
    for cpu in runnable() {
        let code = compile_all(&m, cpu, 0);
        for (i, (what, after)) in expected.iter().enumerate() {
            let mut mem = input.clone();
            run_code(&m, &code, FuncId(i as u32), &mut mem, Edge::Start);
            assert!(mem == *after, "{} {what}", cpu.name);
        }
    }
}

#[test]
fn no_cpu_gets_instructions_it_does_not_have() {
    let narrow = Config { wide_vectors: false, ..Config::default() };
    let mut modules: Vec<Module> = (0..60).map(|seed| generate(seed, &narrow).module).collect();
    modules.iter_mut().flat_map(|m| m.bodies.raw.iter_mut().flatten()).for_each(|f| f.attrs.newer = false);
    modules.iter_mut().for_each(|m| m.decls.raw.iter_mut().for_each(|d| d.attrs.newer = false));
    modules.push(parse_module(include_str!("../examples/kernels/kernels.ir")).unwrap());
    modules.push(wide_operations());
    for name in Cpu::names(Arch::X64) {
        let cpu = Cpu::named(name).unwrap();
        let mut bytes = vec![];
        for m in modules.iter().filter(|m| common::fits(cpu, m)) {
            let mut m = m.clone();
            optimize(&mut m, &Opts { cpu, ..Opts::default() });
            compile_all(&m, cpu, 0).iter().flatten().for_each(|c| bytes.extend_from_slice(&c.bytes));
        }
        let Some(text) = disassembly(name, &bytes) else { continue };
        let beyond = BEYOND_AVX2.iter().filter(|x| text.contains(**x)).collect::<Vec<_>>();
        if cpu.features.has(Feature::Avx512vl) {
            assert!(beyond.contains(&&"vpternlog") && beyond.contains(&&"vprol"), "{name} {beyond:?}");
            assert_eq!(beyond.contains(&&"zmm"), cpu.vector_bytes() == 64, "{name}");
            assert_eq!(beyond.contains(&&"vpopcnt"), cpu.features.has(Feature::Vpopcntdq), "{name}");
        } else {
            assert!(beyond.is_empty(), "{name} {beyond:?}");
        }
        let wide: Vec<u8> = compile_all(&masked_operations(), cpu, 0).into_iter().flatten().flat_map(|c| c.bytes).collect();
        let Some(text) = disassembly(&format!("{name}-wide"), &wide) else { continue };
        for (what, feature) in ONLY_WITH {
            assert!(cpu.features.has(feature) == text.contains(what), "{name} {what}");
        }
    }
}

fn listing(what: &str, cpu: &str, text: &str) -> Option<String> {
    let m = parse_module(text).unwrap();
    let code = compile_all(&m, Cpu::named(cpu).unwrap(), 0);
    disassembly(&format!("{what}-{cpu}"), &code[0].as_ref().unwrap().bytes)
}

#[test]
fn a_result_that_the_processor_reads_is_cleared_before() {
    let text = "func @main(v0: i64, v1: ptr) -> i64 export {\nb0:\n  v2 = ctz v0\n  v3 = load.i64 v1 + 0 align 8\n  v4 = ctz v3\n  v5 = iconst.i64 1\n  v6 = sub v0, v5\n  v7 = and v0, v6\n  v8 = popcnt v0\n  v9 = add v2, v4\n  v10 = mul v7, v8\n  v11 = xor v9, v10\n  v12 = add v11, v0\n  ret v12\n}\n";
    for (cpu, reads) in [("znver5", ["tzcnt", "blsr"].as_slice()), ("x86-64-v3", &["tzcnt", "blsr", "popcnt"]), ("skylake", &["popcnt"]), ("znver4", &[])] {
        let Some(code) = listing("reads", cpu, text) else { return };
        let lines: Vec<&str> = code.lines().filter_map(|l| l.split_once(":\t")).map(|(_, l)| l.trim()).collect();
        for (k, line) in lines.iter().enumerate() {
            let Some((op, rest)) = line.split_once(' ') else { continue };
            if !["tzcnt", "blsr", "popcnt"].contains(&op) {
                continue;
            }
            let (to, from) = rest.trim().split_once(',').unwrap();
            let cleared = k > 0 && lines[k - 1].starts_with("xor") && lines[k - 1].ends_with(&format!("{0},{0}", to.replacen('r', "e", 1)));
            assert_eq!(cleared, reads.contains(&op) && to != from, "{line} for {cpu}\n{code}");
        }
        assert!(code.contains("tzcnt") && code.contains("blsr") && code.contains("popcnt"), "{code}");
    }
}

fn whole_register(name: &str) -> Option<String> {
    let name = name.trim();
    if let Some(n) = name.strip_prefix('r').filter(|n| n.starts_with(|c: char| c.is_ascii_digit())) {
        return Some(format!("r{}", n.trim_end_matches(['b', 'w', 'd'])));
    }
    let short = ["al", "bl", "cl", "dl", "sil", "dil", "bpl"].iter().position(|r| *r == name);
    let wide = ["ax", "bx", "cx", "dx", "si", "di", "bp"];
    let at = short.or_else(|| wide.iter().position(|r| name.len() == 3 && name.ends_with(r) && name.starts_with(['e', 'r'])))?;
    Some(wide[at].to_string())
}

#[test]
fn a_truth_waits_for_nothing_that_its_register_held() {
    let narrow = Config { wide_vectors: false, ..Config::default() };
    let mut seen = 0;
    for seed in 0..60 {
        let m = generate(seed, &narrow).module;
        for code in compile_all(&m, Cpu::named("x86-64-v3").unwrap(), 0).iter().flatten() {
            let Some(text) = disassembly(&format!("truths-{seed}"), &code.bytes) else { return };
            let lines: Vec<&str> = text.lines().filter_map(|l| l.split_once(":\t")).map(|(_, l)| l.trim()).collect();
            for (k, line) in lines.iter().enumerate() {
                let Some(mut from) = line.strip_prefix("set").and_then(|l| l.split_once(' ')).and_then(|(_, r)| whole_register(r)) else { continue };
                let mut clears = false;
                for before in lines[..k].iter().rev() {
                    let (op, rest) = before.split_once(' ').unwrap_or((before, ""));
                    let (to, source) = rest.trim().split_once(',').unwrap_or((rest, ""));
                    if ["cmp", "test", "push"].contains(&op) || whole_register(to).as_ref() != Some(&from) {
                        continue;
                    }
                    match whole_register(source).filter(|_| op == "mov") {
                        Some(copied) => from = copied,
                        None => {
                            clears = op == "xor" && to == source || op == "mov" && source == "0x0";
                            break;
                        }
                    }
                }
                assert!(clears, "seed {seed}: {line}\n{text}");
                seen += 1;
            }
        }
    }
    assert!(seen > 100, "{seen}");
}

#[test]
fn halves_of_a_mask_stay_in_mask_registers() {
    let (low, high, both) = ("x0001020304050607", "x08090a0b0c0d0e0f", "x000102030405060708090a0b0c0d0e0f");
    let halved = format!("func @f(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.i32x16 v0 + 0 align 4\n  v2 = load.i32x16 v0 + 64 align 4\n  v3 = cmp.slt v1, v2\n  v4 = shuffle v3, v3, {low}\n  v5 = shuffle v3, v3, {high}\n  v6 = sext.i64x8 v4\n  v7 = sext.i64x8 v5\n  v8 = load.i64x8 v0 + 128 align 8\n  v9 = load.i64x8 v0 + 192 align 8\n  v10 = select v6, v8, v9\n  v11 = select v7, v9, v8\n  store v10, v0 + 0 align 8\n  store v11, v0 + 64 align 8\n  v12 = iconst.i64 0\n  ret v12\n}}\n");
    let joined = format!("func @f(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.i64x8 v0 + 0 align 8\n  v2 = load.i64x8 v0 + 64 align 8\n  v3 = cmp.slt v1, v2\n  v4 = cmp.eq v1, v2\n  v5 = trunc.i32x8 v3\n  v6 = trunc.i32x8 v4\n  v7 = shuffle v5, v6, {both}\n  v8 = load.i32x16 v0 + 128 align 4\n  v9 = load.i32x16 v0 + 192 align 4\n  v10 = select v7, v8, v9\n  store v10, v0 + 0 align 4\n  v11 = iconst.i64 0\n  ret v11\n}}\n");
    let part = |k: usize, half: &str, narrow: bool| {
        let masked = if narrow { "  vK4 = and vK1, vK2\n  vK5 = sext.i64x8 vK4\n" } else { "  vK3 = sext.i64x8 vK2\n  vK4 = sext.i64x8 vK1\n  vK5 = and vK4, vK3\n" };
        let at = 128 + 64 * k;
        let lines = format!("  vK1 = load.i32x8 v0 + {} align 4\n  vK2 = shuffle v3, v3, {half}\n{masked}  vK6 = load.i64x8 v0 + {at} align 8\n  vK7 = add vK6, vK5\n  store vK7, v0 + {at} align 8\n", 32 * k);
        lines.replace('K', &(k + 2).to_string())
    };
    let added = |narrow: bool| {
        let parts = part(0, low, narrow) + &part(1, high, narrow);
        format!("func @f(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.i32x16 v0 + 0 align 4\n  v2 = load.i32x16 v0 + 64 align 4\n  v3 = cmp.eq v1, v2\n{parts}  v12 = iconst.i64 0\n  ret v12\n}}\n")
    };
    for (text, needed, most) in [(&halved, "kshiftr", 1), (&joined, "kunpck", 1), (&added(true), "kshiftr", 1), (&added(false), "kshiftr", 1)] {
        for cpu in ["znver4", "znver5", "cascadelake", "sapphirerapids"] {
            let Some(code) = listing("halves", cpu, text) else { return };
            assert_eq!(code.matches(needed).count(), most, "{cpu}\n{code}");
            for away in ["vpmovm2", "2m ", "vextracti", "vinserti", "vpand", "kmov"].into_iter().chain((needed == "kunpck" || text == &halved).then_some("vpmovsx")) {
                assert!(!code.contains(away), "{cpu} {away}\n{code}");
            }
        }
    }
}

#[test]
fn clamping_and_narrowing_is_one_instruction() {
    let program = |from: &str, to: &str, first: &str, a: i64, second: &str, b: i64| {
        let one = from.split('x').next().unwrap();
        format!("func @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.{from} v0 + 0 align 1\n  v2 = iconst.{one} {a}\n  v3 = splat.{from} v2\n  v4 = iconst.{one} {b}\n  v5 = splat.{from} v4\n  v6 = {first} v1, v3\n  v7 = {second} v6, v5\n  v8 = trunc.{to} v7\n  store v8, v0 + 64 align 1\n  v9 = iconst.i64 0\n  ret v9\n}}\n")
    };
    let cases = [
        ("i16x32", "i8x32", "smin", 255, "smax", 0, "vpmovuswb"),
        ("i16x32", "i8x32", "smax", 0, "smin", 255, "vpmovuswb"),
        ("i16x32", "i8x32", "smin", 127, "smax", -128, "vpmovswb"),
        ("i16x32", "i8x32", "smax", -128, "smin", 127, "vpmovswb"),
        ("i32x16", "i8x16", "smin", 255, "smax", 0, "vpmovusdb"),
        ("i32x16", "i8x16", "smin", 127, "smax", -128, "vpmovsdb"),
        ("i32x16", "i16x16", "smin", 65535, "smax", 0, "vpmovusdw"),
        ("i32x16", "i16x16", "smax", -32768, "smin", 32767, "vpmovsdw"),
        ("i16x32", "i8x32", "smin", 254, "smax", 0, "vpmovwb"),
        ("i16x32", "i8x32", "smin", 255, "smax", -1, "vpmovwb"),
        ("i32x16", "i8x16", "smin", 127, "smax", -127, "vpmovdb"),
    ];
    for (from, to, first, a, second, b, wanted) in cases {
        let text = program(from, to, first, a, second, b);
        let Some(code) = listing("clamped", "znver5", &text) else { return };
        assert!(code.contains(wanted), "{wanted}\n{code}");
        assert_eq!(code.contains("vpmins"), wanted.len() == 7, "{code}");
        for seed in 0..8u32 {
            let bytes = (0..256u32).map(|k| (k.wrapping_mul(k + seed).wrapping_mul(2654435761) >> (9 + seed)) as u8).collect();
            let m = parse_module(&text).unwrap();
            let id = m.find("main").unwrap();
            common::agree(m, id, bytes).unwrap_or_else(|e| panic!("{wanted}: {e}"));
        }
    }
}

#[test]
fn numbers_become_a_wide_vector_by_quarters() {
    let mut r = Rng::new(7);
    for (ty, size) in [("f32x8", 4), ("f64x4", 8), ("i32x8", 4), ("i64x4", 8), ("i16x16", 2), ("i8x32", 1), ("f32x16", 4), ("i32x16", 4), ("f64x8", 8)] {
        let (one, lanes) = ty.split_once('x').unwrap();
        let lanes: usize = lanes.parse().unwrap();
        for turn in 0..24 {
            let mut text = "func @main(v0: ptr) -> i64 export {\nb0:\n".to_string();
            for k in 0..lanes {
                let load = |ty: &str| format!("load.{ty} v0 + {} align 1", 3 * k);
                text += &match (one, r.below(4)) {
                    (_, 0) => format!("  v{} = {}.{one} {}\n", 100 + k, if one.starts_with('f') { "fconst" } else { "iconst" }, [0, 0, 1][r.below(3)]),
                    ("i32", 1 | 2) => format!("  v{} = {}\n  v{} = fadd v{}, v{}\n  v{} = bitcast.i32 v{}\n", 200 + k, load("f32"), 300 + k, 200 + k, 200 + k, 100 + k, 300 + k),
                    _ => format!("  v{} = {}\n", 100 + k, load(one)),
                };
            }
            text += &match turn % 4 {
                0 => format!("  v1 = vconst.{ty} x{}\n", "00".repeat(lanes * size)),
                1 => format!("  v1 = vconst.{ty} x{}\n", (0..lanes * size).map(|k| format!("{:02x}", k % 100)).collect::<String>()),
                2 => format!("  v2 = load.{one} v0 + 200 align 1\n  v1 = splat.{ty} v2\n"),
                _ => format!("  v1 = load.{ty} v0 + 128 align 1\n"),
            };
            let skipped = if turn < 8 { 0 } else { 40 };
            let (mut last, mut next) = (1, 400);
            for k in 0..lanes {
                let k = if turn % 3 == 0 { k } else { (k * 5 + turn) % lanes };
                if r.below(100) < skipped {
                    continue;
                }
                text += &format!("  v{next} = insert v{last}, v{}, {k}\n", 100 + k);
                (last, next) = (next, next + 1);
                if r.below(40) == 0 {
                    text += &format!("  store v{last}, v0 + 320 align 1\n");
                }
            }
            text += &format!("  store v{last}, v0 + 256 align 1\n  v3 = iconst.i64 0\n  ret v3\n}}\n");
            for seed in 0..3u32 {
                let bytes = (0..384u32).map(|k| (k.wrapping_mul(k + seed).wrapping_mul(2654435761) >> 13) as u8 & 0x3f).collect();
                let m = parse_module(&text).unwrap();
                let id = m.find("main").unwrap();
                common::agree(m, id, bytes).unwrap_or_else(|e| panic!("{ty} {turn}: {e}\n{text}"));
            }
        }
    }
    let zero = format!("  v1 = vconst.i32x8 x{}\n  v2 = iconst.i32 0\n", "00".repeat(32));
    let loads: String = (0..8).filter(|k| k % 4 != 3).map(|k| format!("  v{} = load.f32 v0 + {} align 4\n  v{} = fmul v{}, v{}\n  v{} = bitcast.i32 v{}\n", 10 + k, 4 * k, 20 + k, 10 + k, 10 + k, 30 + k, 20 + k)).collect();
    let puts: String = (0..8).map(|k| format!("  v{} = insert v{}, v{}, {k}\n", 41 + k, if k == 0 { 1 } else { 40 + k }, if k % 4 == 3 { 2 } else { 30 + k })).collect();
    let text = format!("func @main(v0: ptr) -> i64 export {{\nb0:\n{zero}{loads}{puts}  store v48, v0 + 64 align 4\n  v3 = iconst.i64 0\n  ret v3\n}}\n");
    for cpu in ["x86-64-v3", "znver5"] {
        let Some(code) = listing("quarters", cpu, &text) else { return };
        assert!(code.matches("vinsertps").count() == 4 && code.matches("vinserti128").count() + code.matches("vinsertf128").count() == 1 && !code.contains("vmovd"), "{cpu}\n{code}");
    }
}

#[test]
fn whether_a_high_bit_is_set_is_asked_without_a_shift() {
    for (ty, bits) in [("i64x8", 64), ("i32x16", 32), ("i16x32", 16)] {
        for by in [1, bits / 2, bits - 1] {
            for (k, op) in ["eq", "ne"].into_iter().enumerate() {
                let one = ty.split('x').next().unwrap();
                let text = format!("func @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.{ty} v0 + 0 align 1\n  v2 = iconst.{one} {by}\n  v3 = splat.{ty} v2\n  v4 = iconst.{one} 0\n  v5 = splat.{ty} v4\n  v6 = lshr v1, v3\n  v7 = cmp.{op} v6, v5\n  v8 = select v7, v1, v3\n  store v8, v0 + 64 align 1\n  v9 = iconst.i64 0\n  ret v9\n}}\n");
                let Some(code) = listing("high", "znver5", &text) else { return };
                assert!(code.contains(["vptestnm", "vptestm"][k]) && !code.contains("vpsrl"), "{ty} {by}\n{code}");
                for seed in 0..8u32 {
                    let bytes = (0..128u32).map(|k| if (k / 8 + seed) % 3 == 0 { (k % 8 == seed) as u8 } else { (k.wrapping_mul(k + seed).wrapping_mul(2654435761) >> 11) as u8 >> (k % 8) }).collect();
                    let m = parse_module(&text).unwrap();
                    let id = m.find("main").unwrap();
                    common::agree(m, id, bytes).unwrap_or_else(|e| panic!("{ty} {by} {op}: {e}"));
                }
            }
        }
    }
}

#[test]
fn members_of_a_record_found_by_its_number_need_no_sum() {
    for size in [6, 7, 12, 16, 24, 28, 40, 48, 56, 80, 88] {
        for ahead in [0, 3, -2] {
            let text = format!("func @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = iconst.i64 0\n  v2 = iconst.i64 1\n  v3 = iconst.i64 7\n  v4 = iconst.i64 {ahead}\n  v5 = iconst.i64 20\n  jump b1(v1, v1)\nb1(v6: i64, v7: i64):\n  v8 = and v7, v3\n  v9 = add v8, v4\n  v10 = addr v0 + v9 * {size} + 256\n  v11 = load.i16 v10 + 0 align 1\n  v12 = load.i16 v10 + 4 align 1\n  v13 = addr v10 + 2\n  v14 = load.i16 v13 + 0 align 1\n  v15 = zext.i64 v11\n  v16 = zext.i64 v12\n  v17 = zext.i64 v14\n  v18 = xor v15, v16\n  v19 = add v18, v17\n  v20 = xor v19, v6\n  store v12, v10 + 2 align 1\n  v21 = add v6, v2\n  v22 = cmp.ult v21, v5\n  br v22, b1(v21, v20), b2\nb2:\n  ret v20\n}}\n");
            for seed in 0..6u32 {
                let bytes = (0..1200u32).map(|k| (k.wrapping_mul(k + seed).wrapping_mul(2654435761) >> 13) as u8).collect();
                let m = parse_module(&text).unwrap();
                let id = m.find("main").unwrap();
                common::agree(m, id, bytes).unwrap_or_else(|e| panic!("{size} {ahead}: {e}"));
            }
            let Some(code) = listing("members", "x86-64-v3", &text) else { return };
            let lines: Vec<&str> = code.lines().filter(|l| l.contains("movzx") && l.contains("PTR")).collect();
            assert!(lines.len() == 3 && lines.iter().all(|l| l.split('[').nth(1).is_some_and(|m| m.contains("rdi+") && m.contains('*'))), "{size} {ahead}\n{code}");
        }
    }
}

#[test]
fn a_product_that_the_next_turn_waits_for_is_a_shift_in_an_arm_too() {
    for (factor, waits) in [(31, true), (17, true), (127, true), (31, false)] {
        let on = if waits { "v7" } else { "v10" };
        let text = format!("func @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = iconst.i64 0\n  v2 = iconst.i64 1\n  v3 = iconst.i64 {factor}\n  v4 = iconst.i64 100\n  v5 = iconst.i64 64\n  jump b1(v1, v2)\nb1(v6: i64, v7: i64):\n  v8 = addr v0 + v6 * 8 + 0\n  v10 = load.i64 v8 + 0 align 8\n  v11 = cmp.ult v10, v4\n  br v11, b2, b3\nb2:\n  v12 = mul {on}, v3\n  v13 = add v12, v10\n  jump b4(v13)\nb3:\n  v14 = load.i64 v8 + 8 align 8\n  v15 = xor v7, v14\n  jump b4(v15)\nb4(v16: i64):\n  v17 = add v6, v2\n  v18 = cmp.ult v17, v5\n  br v18, b1(v17, v16), b5\nb5:\n  ret v16\n}}\n");
        let m = parse_module(&text).unwrap();
        let id = m.find("main").unwrap();
        let bytes = (0..520u32).map(|k| if k % 24 >= 8 && k % 8 > 0 { 0 } else { (k * k * 37 >> 3) as u8 }).collect();
        common::agree(m, id, bytes).unwrap_or_else(|e| panic!("{factor}: {e}"));
        let Some(code) = listing("waits", "x86-64-v3", &text) else { return };
        assert_eq!(code.contains("imul"), !waits, "{factor}\n{code}");
    }
}

#[test]
fn an_instruction_that_reaches_16_registers_leaves_the_others_to_the_rest() {
    let n = 24;
    let loads: String = (0..n).map(|k| format!("  v{} = load.i32x16 v0 + {} align 4\n", 10 + k, 64 * k)).collect();
    let sums: String = (0..n).map(|k| format!("  v{} = mul v{}, v{}\n  store v{}, v0 + {} align 4\n", 50 + k, 10 + k, 10 + (k + 7) % n, 50 + k, 64 * k)).collect();
    let text = format!("func @f(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.f64 v0 + 0 align 8\n  v2 = load.f64 v0 + 8 align 8\n  v3 = fptosi.i32 v1\n  v4 = fptosi.i32 v2\n{loads}{sums}  store v3, v0 + 0 align 4\n  store v4, v0 + 8 align 4\n  v6 = iconst.i64 0\n  ret v6\n}}\n");
    for cpu in ["znver4", "znver5", "cascadelake", "sapphirerapids"] {
        let Some(code) = listing("scalar", cpu, &text) else { return };
        assert!(code.contains("vcmp") && code.contains("zmm20") && !code.contains("[rsp"), "{cpu}\n{code}");
    }
}

#[test]
fn many_comparisons_wait_for_few() {
    let n = 12;
    let tests: String = (0..n).map(|k| format!("  v{} = load.f32x16 v0 + {} align 4\n  v{} = fcmp.ogt v{}, v3\n", 10 + k, 64 * k, 30 + k, 10 + k)).collect();
    let joined: String = (1..n).map(|k| format!("  v{} = or v{}, v{}\n", 50 + k, if k == 1 { 30 } else { 49 + k }, 30 + k)).collect();
    let text = format!("func @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.f32 v0 + 1024 align 4\n  v3 = splat.f32x16 v1\n{tests}{joined}  v80 = movemask v{}\n  v81 = iconst.i32 0\n  v82 = cmp.ne v80, v81\n  v83 = zext.i64 v82\n  ret v83\n}}\n", 49 + n);
    let m = parse_module(&text).unwrap();
    let id = m.find("main").unwrap();
    for hit in [None, Some(0), Some(5 * 64 + 60), Some(n * 64 - 4)] {
        let mut bytes = vec![0u8; 2048];
        bytes[1024..1028].copy_from_slice(&1.5f32.to_le_bytes());
        if let Some(at) = hit {
            bytes[at..at + 4].copy_from_slice(&2f32.to_le_bytes());
        }
        common::agree(m.clone(), id, bytes).unwrap_or_else(|e| panic!("{hit:?}: {e}"));
    }
    for cpu in ["znver4", "znver5", "sapphirerapids"] {
        let Some(code) = listing("joined", cpu, &text) else { return };
        let mut waits = std::collections::HashMap::new();
        for line in code.lines().filter(|l| l.contains("vcmp")) {
            let to = line.split_whitespace().find(|w| w.starts_with('k')).unwrap();
            let (to, rest) = to.split_at(2);
            let before = if rest.starts_with('{') { waits[&rest[1..3]] } else { 0 };
            waits.insert(to.to_string(), before + 1);
            assert!(before < 3, "{cpu}\n{code}");
        }
        assert_eq!(waits.len(), 4, "{cpu}\n{code}");
    }
}

#[test]
fn a_limit_at_zero_is_met_after_the_conversion() {
    let tops = [("f32x8", "i32x8", 0x437f0000u32), ("f32x16", "i32x16", 0x4effffff)];
    for (from, to, top) in tops {
        let lanes: usize = from[4..].parse().unwrap();
        let splat = |bits: u32| bits.to_le_bytes().repeat(lanes).iter().map(|b| format!("{b:02x}")).collect::<String>();
        let text = format!("func @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.{from} v0 + 0 align 4\n  v2 = vconst.{from} x{}\n  v3 = vconst.{from} x{}\n  v4 = fmin v1, v2\n  v5 = fmax v4, v3\n  v6 = fptosi.{to} v5\n  v7 = fmin v2, v1\n  v8 = fmax v7, v3\n  v9 = fptosi.{to} v8\n  store v6, v0 + 64 align 4\n  store v9, v0 + 128 align 4\n  v10 = iconst.i64 0\n  ret v10\n}}\n", splat(top), splat(0));
        let m = parse_module(&text).unwrap();
        let id = m.find("main").unwrap();
        let odd = [f32::NAN, -f32::NAN, f32::INFINITY, f32::NEG_INFINITY, -0.0, 0.0, -0.99, 0.99, -1.0, 254.99, 255.0, 256.0, -2147483648.0, -3e9, 2147483520.0, 3e9, 1e-45, -1e-45, 77.5, 1.5];
        for first in 0..odd.len() {
            let numbers: Vec<u8> = (0..48).flat_map(|k| odd[(first + k * 3) % odd.len()].to_le_bytes()).collect();
            common::agree(m.clone(), id, numbers).unwrap_or_else(|e| panic!("{from} from {first}: {e}"));
        }
        for cpu in if lanes == 8 { ["x86-64-v3", "znver4"] } else { ["znver4", "znver5"] } {
            let Some(code) = listing("zero", cpu, &text) else { return };
            assert!(code.contains("vpmaxsd") && !code.contains("vmaxps"), "{cpu}\n{code}");
        }
    }
}

#[test]
fn digests_beside_more_vectors_than_registers_below_16() {
    let (n, many) = (12, 12);
    let loads: String = (0..n).map(|k| format!("  v{} = load.i32x16 v0 + {} align 4\n", 10 + k, 64 * k)).collect();
    let sums: String = (0..n).map(|k| format!("  v{} = mul v{}, v{}\n  store v{}, v0 + {} align 4\n", 30 + k, 10 + k, 10 + (k + 7) % n, 30 + k, 64 * k)).collect();
    let digests = [
        ("i8x16", "digest.aesenc", Feature::Aes),
        ("i8x32", "digest.aesdeclast", Feature::Vaes),
        ("i64x2", "digest.clmulhigh", Feature::Pclmul),
        ("i64x4", "digest.clmullow", Feature::Vpclmul),
        ("i32x4", "digest.shamsg1", Feature::Sha),
        ("i32x4", "digest.shamsg2", Feature::Sha),
        ("i32x4", "sha.rounds", Feature::Sha),
    ];
    for (ty, op, needed) in digests {
        let own = (0..=many).map(|k| format!("  v{} = load.{ty} v0 + {} align 1\n", 50 + k, 64 * k + 3)).collect::<String>();
        let third = |k: usize| if op == "sha.rounds" { format!(", v{}", 50 + (k + 5) % many) } else { String::new() };
        let digests = (0..many).map(|k| format!("  v{} = {op} v{}, v{}{}\n", 70 + k, 50 + k, 51 + k, third(k))).collect::<String>();
        let joins = (0..many).map(|k| format!("  v{} = sub v{}, v{}\n", 91 + k, 90 + k, 81 - k)).collect::<String>();
        let text = format!("func @main(v0: ptr) -> i64 export {{\nb0:\n{loads}{own}{digests}  v90 = add v50, v62\n{joins}{sums}  store v{}, v0 + 1536 align 1\n  v8 = iconst.i64 0\n  ret v8\n}}\n", 90 + many);
        let m = parse_module(&text).unwrap();
        let id = m.find("main").unwrap();
        let code = compile_all(&m, Cpu::named("cascadelake").unwrap(), 0);
        if let Some(text) = disassembly("digests-cascadelake", &code[id.0 as usize].as_ref().unwrap().bytes) {
            for line in text.lines().filter(|l| ["aes", "clmul", "sha"].iter().any(|n| l.contains(n))) {
                assert!((16..32).all(|r| !line.contains(&format!("mm{r}"))), "{line}");
            }
        }
        if !Features::of_this_machine().has(needed) {
            told::skipped(&format!("the run of {op} of {ty}"), &format!("this processor lacks {}", needed.name()));
            continue;
        }
        common::agree(m.clone(), id, (0..1600u32).map(|k| (k * k * 37 >> 3) as u8).collect()).unwrap_or_else(|e| panic!("{op}: {e}"));
    }
}

#[test]
fn loads_wait_behind_stores_they_cannot_meet() {
    let n = 40;
    let loads: String = (0..n).map(|k| format!("  v{} = load.i64 v0 + {} align 8 alias a0\n", 10 + k, 8 * k)).collect();
    let stores: String = (0..n).map(|k| format!("  v{} = add v{}, v{}\n  store v{}, v1 + {} align 8 alias a1\n", 100 + k, 10 + k, 10 + (k + 1) % n, 100 + k, 8 * k)).collect();
    let of = |other: u32| format!("func @main(v0: ptr) -> i64 export {{\n  alias a0 domain 0\n  alias a1 domain {other}\nb0:\n  v1 = addr v0 + 320\n{loads}{stores}  v9 = iconst.i64 0\n  ret v9\n}}\n");
    for (other, apart) in [(0, true), (1, false)] {
        let m = parse_module(&of(other)).unwrap();
        let id = m.find("main").unwrap();
        common::agree(m.clone(), id, (0..=255).cycle().take(1024).collect()).unwrap();
        let code = compile_all(&m, Cpu::named("x86-64-v3").unwrap(), 0);
        let Some(text) = disassembly("apart", &code[id.0 as usize].as_ref().unwrap().bytes) else { continue };
        assert_eq!(!text.contains("[rsp"), apart, "{text}");
    }
}

#[test]
fn a_root_does_not_wait_behind_what_waits_for_other_roots() {
    let (groups, sums) = (4, 24);
    let names = |first: usize, n: usize, ty: &str| (first..first + n).map(|v| format!(", v{v}{ty}")).collect::<String>();
    let at = |g: usize| 100 * (g + 1);
    let turns: String = (0..groups)
        .map(|g| {
            let (own, sum) = (at(g), if g == 0 { 40 } else { at(g - 1) + 10 });
            let root = format!("  v{own} = fsub v{}, v3\n  v{} = fma v{own}, v{own}, v3\n  v{} = fsqrt v{}\n  v{} = fdiv v3, v{}\n", 20 + g, own + 1, own + 2, own + 1, own + 3, own + 2);
            root + &(0..sums).map(|k| format!("  v{} = fma v{}, v{own}, v{}\n", own + 10 + k, own + 3, sum + k)).collect::<String>()
        })
        .collect();
    let last = at(groups - 1) + 10;
    let moved: String = (0..groups).map(|g| format!("  v{} = fmul v{}, v3\n", 70 + g, last + g)).collect();
    let read: String = (0..groups + sums).map(|k| format!("  v{} = load.f64 v0 + {} align 8\n", 1000 + k, 8 * k)).collect();
    let written: String = (0..sums).map(|k| format!("  store v{}, v0 + {} align 8\n", last + k, 8 * k)).collect();
    let text = format!(
        "func @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = iconst.i64 0\n  v2 = iconst.i64 1\n  v3 = fconst.f64 0x3fd0000000000000\n  v4 = iconst.i64 9\n{read}  jump b1(v1{})\nb1(v5: i64{}{}):\n{turns}{moved}  v6 = add v5, v2\n  v7 = cmp.ult v6, v4\n  br v7, b1(v6{}{}), b2\nb2:\n{written}  ret v1\n}}\n",
        names(1000, groups + sums, ""),
        names(20, groups, ": f64"),
        names(40, sums, ": f64"),
        names(70, groups, ""),
        names(last, sums, "")
    );
    let m = parse_module(&text).unwrap();
    let id = m.find("main").unwrap();
    common::agree(m.clone(), id, (0..groups + sums).flat_map(|k| (k as f64 * 0.5 + 1.0).to_le_bytes()).collect()).unwrap();
    for name in ["znver4", "znver5"] {
        let cpu = Cpu::named(name).unwrap();
        let [estimate] = estimate_loops(&m, m.bodies[id].as_ref().unwrap(), &Ctx { cpu, ..Ctx::default() })[..] else { panic!() };
        let of = |k| cpu.latency(k, Width::B16);
        let longest = of(Kind::FAdd) + of(Kind::Fma) * (groups as u32 + 1) + of(Kind::FSqrtS64) + of(Kind::FDivS64) + of(Kind::FMul);
        assert!(estimate.cycles < 1.85 * longest as f64, "{name}: {estimate:?} where the longest way takes {longest}");
    }
}

#[test]
fn independent_chains_are_interleaved() {
    let m = parse_module(include_str!("../examples/kernels/loops.ir")).unwrap();
    let id = m.find("two_chains").unwrap();
    for name in Cpu::names(Arch::X64).filter(|n| common::fits(Cpu::named(n).unwrap(), &m)) {
        let cpu = Cpu::named(name).unwrap();
        let code = compile_all(&m, cpu, 0);
        let Some(text) = disassembly(&format!("chains-{name}"), &code[id.0 as usize].as_ref().unwrap().bytes) else { continue };
        let results = |lines: &str| lines.lines().filter_map(|l| Some(l.split_once("imul")?.1.trim().split(',').next()?.to_owned())).take(20).collect::<std::collections::BTreeSet<_>>().len();
        assert_eq!(results(&text), 2, "{name}\n{text}");
        let [estimate] = estimate_loops(&m, m.bodies[id].as_ref().unwrap(), &Ctx { cpu, ..Ctx::default() })[..] else { panic!() };
        let chain = 60 * (cpu.latency(Kind::Mul, Width::B16) + cpu.latency(Kind::Alu, Width::B16));
        assert!((estimate.cycles / chain as f64 - 1.0).abs() < 0.05, "{name}: {estimate:?} for a chain of {chain}");
    }
}

#[test]
fn what_the_next_turn_waits_for_goes_first() {
    let text = "func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.f64 v0 + 0
  v2 = load.f64 v0 + 8
  v3 = fconst.f64 0x4010000000000000
  v4 = fconst.f64 0x0
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  jump b1(v4, v4, v5)
b1(v10: f64, v11: f64, v12: i64):
  v13 = fmul v10, v10
  v14 = fmul v11, v11
  v15 = fadd v13, v14
  v16 = fcmp.ogt v15, v3
  br v16, b3(v12), b2
b2:
  v17 = fadd v10, v10
  v18 = fmul v17, v11
  v19 = fadd v2, v18
  v20 = fsub v13, v14
  v21 = fadd v1, v20
  v22 = add v12, v6
  v23 = iconst.i64 100
  v24 = cmp.ult v22, v23
  br v24, b1(v21, v19, v22), b3(v22)
b3(v30: i64):
  ret v30
}
";
    let m = parse_module(text).unwrap();
    let id = m.find("main").unwrap();
    for start in [[0.0, 0.0], [0.3, 0.5], [-0.7, 0.2], [1.5, 1.5]] {
        let mut data: Vec<u8> = start.iter().flat_map(|x: &f64| x.to_le_bytes()).collect();
        data.resize(1024, 0);
        common::agree(m.clone(), id, data).unwrap();
    }
    for name in ["skylake", "znver4", "znver5"] {
        let code = compile_all(&m, Cpu::named(name).unwrap(), 0);
        let Some(text) = disassembly(&format!("recurrence-{name}"), &code[id.0 as usize].as_ref().unwrap().bytes) else { continue };
        let ops: Vec<&str> = text.lines().filter_map(|l| ["vaddsd", "vsubsd", "vmulsd"].into_iter().find(|o| l.contains(o))).collect();
        assert_eq!(ops[ops.len() - 5..], ["vaddsd", "vmulsd", "vsubsd", "vaddsd", "vaddsd"], "{name}\n{text}");
    }
}

#[test]
fn the_lowest_bit_of_a_value_in_memory_leaves_the_flags() {
    let n = 24;
    let loads: String = (0..n).map(|k| format!("  v{} = load.i64 v0 + {} align 8\n", k + 1, 8 * k)).collect();
    let sums: String = (1..n).map(|k| format!("  v{} = add v{}, v{}\n", 40 + k, if k == 1 { 1 } else { 39 + k }, k + 1)).collect();
    for x in 1..=n {
        let others: Vec<u64> = (1..=n).filter(|k| *k != x).collect();
        let before: String = others.iter().enumerate().map(|(k, v)| format!("  v{} = xor v{}, v{v}\n", 70 + k, if k == 0 { *v } else { 69 + k as u64 })).collect();
        let before = format!("{before}  store v{}, v0 + 520 align 8\n", 69 + others.len());
        let bits = format!("{before}  v30 = iconst.i64 -1\n  v31 = add v{x}, v30\n  v32 = and v{x}, v31\n  v33 = iconst.i64 0\n  v34 = cmp.eq v32, v33\n  br v34, b1, b2\n");
        let text = format!("func @main(v0: ptr) -> i64 export {{\nb0:\n{loads}{bits}b1:\n{sums}  ret v{}\nb2:\n  store v32, v0 + 512 align 8\n  jump b1\n}}\n", 39 + n);
        let m = parse_module(&text).unwrap();
        let id = m.find("main").unwrap();
        for value in [0u64, 1 << 40, 5 << 33] {
            let mem: Vec<u8> = (0..n).flat_map(|k| (value + k * (value & 1 << 33)).to_le_bytes()).chain([0; 1024]).collect();
            common::agree(m.clone(), id, mem).unwrap();
        }
    }
}

#[test]
fn arithmetic_leaves_the_flags_of_its_result() {
    let of = |ty: &str, op: &str, cc: &str| format!("func @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.{ty} v0 + 0 align 8\n  v2 = load.{ty} v0 + 8 align 8\n{op}  v8 = iconst.{ty} 0\n  v9 = cmp.{cc} v5, v8\n  br v9, b1, b2\nb1:\n  store v5, v0 + 16 align 8\n  v10 = iconst.i64 1\n  ret v10\nb2:\n  v11 = iconst.i64 2\n  ret v11\n}}\n");
    let small = "  v3 = iconst.i64 16776960\n  v5 = and v1, v3\n";
    let lowest = "  v3 = iconst.i64 -1\n  v4 = add v1, v3\n  v5 = and v1, v4\n";
    let plain = ["add", "sub", "and", "or", "xor"].map(|o| format!("  v5 = {o} v1, v2\n"));
    let mut all: Vec<String> = vec![];
    for cc in ["eq", "ne", "slt", "sge"] {
        for ty in ["i32", "i64"] {
            all.extend(plain.iter().map(|o| of(ty, o, cc)));
        }
    }
    all.extend(["eq", "ne"].into_iter().flat_map(|cc| [of("i64", small, cc), of("i64", lowest, cc)]));
    for (i, text) in all.iter().enumerate() {
        let m = parse_module(text).unwrap();
        let id = m.find("main").unwrap();
        for (a, b) in [(5u64, 5u64), (0, 0), (1 << 63, 1), (7, u64::MAX - 6), (3 << 8, 0xffff_ffff_0000_0000), (16, 1 << 31)] {
            let mem: Vec<u8> = [a, b].into_iter().flat_map(u64::to_le_bytes).chain([0; 1008]).collect();
            common::agree(m.clone(), id, mem).unwrap();
        }
        let code = compile_all(&m, Cpu::baseline(), 0);
        let Some(text) = disassembly(&format!("flags-{i}"), &code[id.0 as usize].as_ref().unwrap().bytes) else { continue };
        assert!(!text.contains("cmp ") && !text.contains("test "), "{text}");
    }
}

#[test]
fn a_state_in_memory_is_written_where_it_changes() {
    let (states, arms) = (30, 10);
    let list = |f: &dyn Fn(usize) -> String| (0..states).map(f).collect::<Vec<_>>().join(", ");
    let entry: String = (0..states).map(|k| format!("  v{} = load.i64 v0 + {} align 8\n", 10 + k, 8 * k)).collect();
    let typed = list(&|k| format!("v{}: i64", 100 + k));
    let cases: String = (0..arms - 1).map(|a| format!("{a}: b{}, ", 10 + a)).collect();
    let mut text = format!("func @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = iconst.i64 0\n  v2 = iconst.i64 1\n  v3 = iconst.i64 {arms}\n  v8 = iconst.i64 500\n{entry}  jump b1(v1, {})\n", list(&|k| format!("v{}", 10 + k)));
    text += &format!("b1(v4: i64, {typed}):\n  v5 = urem v4, v3\n  switch v5 [{cases}else b{}]\n", 9 + arms);
    for a in 0..arms {
        let (x, y) = (100 + a * 3, 100 + (a * 3 + 1) % states);
        let new = 300 + a;
        text += &format!("b{}:\n  v{new} = add v{x}, v{y}\n  jump b2({})\n", 10 + a, list(&|k| if 100 + k == x { format!("v{new}") } else { format!("v{}", 100 + k) }));
    }
    text += &format!("b2({}):\n  v6 = add v4, v2\n  v7 = cmp.ult v6, v8\n  br v7, b1(v6, {}), b3\nb3:\n", list(&|k| format!("v{}: i64", 200 + k)), list(&|k| format!("v{}", 200 + k)));
    text += &(0..states).map(|k| format!("  store v{}, v0 + {} align 8\n", 200 + k, 8 * k)).collect::<String>();
    text += "  ret v1\n}\n";
    let m = parse_module(&text).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
    let id = m.find("main").unwrap();
    common::agree(m.clone(), id, (0..1024u32).map(|k| (k * k * 37 >> 3) as u8).collect()).unwrap();
    let code = compile_all(&m, Cpu::baseline(), 0);
    let Some(text) = disassembly("states", &code[id.0 as usize].as_ref().unwrap().bytes) else { return };
    let stores = text.lines().filter(|l| l.contains("mov ") && l.split_once("PTR [rsp").is_some_and(|(_, to)| to.contains(','))).count();
    let copies = text.lines().filter(|l| l.contains("pop ") && l.contains("[rsp")).count();
    assert!(stores + copies <= states + arms, "{stores} stores and {copies} copies\n{text}");
}

#[test]
fn frame_sizes_include_the_return_address() {
    let text = "func @leaf(v0: i64) -> i64 {\nb0:\n  ret v0\n}\nfunc @slots(v0: i64) -> i64 {\n  slot s0 64 align 8\nb0:\n  v1 = slotaddr s0+0\n  store v0, v1 + 0 align 8 volatile\n  ret v0\n}\n";
    let m = parse_module(text).unwrap();
    let sizes: Vec<u32> = compile_all(&m, Cpu::baseline(), 0).iter().flatten().map(|c| c.frame_size).collect();
    assert_eq!(sizes, [8, 72]);
}

#[test]
fn parts_of_wide_vectors_beyond_the_largest_displacement() {
    let bytes = 64 * 3;
    let text = format!(
        "func @f(v0: ptr) -> i64 export {{
b0:
  v1 = iconst.i64 {}
  v2 = blackbox v1
  v3 = addr v0 + v2 * 1 + 0
  v4 = load.i64 v0 + 0 align 8
  v5 = iconst.i64 1
  v6 = and v4, v5
  v7 = iconst.i64 268435455
  v8 = add v6, v7
  v9 = addr v3 + v8 * 8 + 0
  v10 = load.i64x8 v9 + 0 align 8
  v14 = add v6, v7
  v11 = addr v3 + v14 * 8 + 0
  v12 = add v10, v10
  store v12, v11 + 64 align 8
  v13 = iconst.i64 0
  ret v13
}}
",
        -268435455i64 * 8
    );
    let m = parse_module(&text).unwrap();
    for odd in [0u64, 1] {
        let mut words: Vec<u64> = (0..bytes / 8).map(|i| i * 0x0123_4567_89ab).collect();
        words[0] = odd;
        let mut expected = words.clone();
        (0..8).for_each(|k| expected[8 + odd as usize + k] = words[odd as usize + k] * 2);
        for cpu in runnable() {
            let mut mem: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
            let result = execute_on(cpu, &m, FuncId(0), &mut mem);
            assert!(matches!(result, dream_interp::diff::Native::Returned(0)), "{}: {result:?}", cpu.name);
            assert_eq!(mem, expected.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>(), "{}", cpu.name);
        }
    }
}

#[test]
fn a_function_reads_where_it_jumps_to_before_it_gives_its_frame_back() {
    let program = |slots: &str, tables: &str| {
        format!("sig 0 (ptr, i64) chain -> i64\nfunc @main(v0: ptr, v1: i64) chain -> i64 {{\n{slots}b0:\n{tables}  v5 = iconst.i64 1\n  v6 = cmp.sgt v1, v5\n  v7 = select v6, v3, v4\n  v8 = load.ptr v7 + 0 align 8\n  tailcall v8:sig0(v0, v1)\n}}\n")
    };
    let own = program("  slot s0 512 align 8\n  slot s1 512 align 8\n", "  v3 = slotaddr s0+0\n  v4 = slotaddr s1+0\n  v9 = load.ptr v0 + 0 align 8\n  store v9, v3 + 0 align 8\n  store v9, v4 + 0 align 8\n");
    let given = program("", "  v3 = load.ptr v0 + 0 align 8\n  v4 = load.ptr v0 + 8 align 8\n");
    for (what, text, through_memory) in [("own", own, false), ("given", given, true)] {
        let Some(code) = listing(what, "x86-64-v3", &text) else { return };
        assert_eq!(code.lines().any(|l| l.contains("jmp") && l.contains("PTR")), through_memory, "{code}");
    }
}

#[test]
fn a_checked_sum_of_words_is_not_extended_again() {
    for op in ["ovf.sadd", "ovf.uadd", "ovf.ssub", "ovf.usub"] {
        let text = format!("func @main(v0: ptr, v1: i32, v2: i32) -> i64 export {{\nb0:\n  v3, v4 = {op} v1, v2\n  br v4, b1, b2\nb1:\n  v5 = iconst.i64 0\n  ret v5\nb2:\n  v6 = zext.i64 v3\n  store v6, v0 + 0\n  ret v6\n}}\n");
        let Some(code) = listing("extended", "x86-64-v3", &text) else { return };
        let lines: Vec<&str> = code.lines().filter_map(|l| l.split_once(":\t")).map(|(_, l)| l.trim()).collect();
        let at = lines.iter().position(|l| l.starts_with("add ") || l.starts_with("sub ")).unwrap_or_else(|| panic!("{code}"));
        let stored = lines.iter().position(|l| l.starts_with("mov ") && l.contains("PTR [")).unwrap_or_else(|| panic!("{code}"));
        assert!(!lines[at..stored].iter().any(|l| l.starts_with("mov ")), "{op}: {code}");
    }
}

#[test]
fn a_mask_reaches_the_operation_behind_a_change_of_kind() {
    const KINDS: [(&str, u32, [&str; 3]); 6] = [("f32", 4, ["fdiv", "fsub", "fmul"]), ("f64", 8, ["fdiv", "fadd", "fmax"]), ("i8", 1, ["add", "sub", "xor"]), ("i16", 2, ["add", "mul", "and"]), ("i32", 4, ["sub", "mul", "or"]), ("i64", 8, ["add", "xor", "sub"])];
    let bytes: Vec<u8> = (0..512u32).map(|k| 0x40 + (k.wrapping_mul(2654435761) >> 29) as u8).collect();
    for width in [8, 16, 32, 64] {
        for (inner, size, ops) in KINDS {
            for (outer, lane, _) in KINDS {
                let [of, to] = [(inner, size), (outer, lane)].map(|(t, n)| format!("{t}x{}", width / n));
                if inner == outer || width / size < 2 || width / lane < 2 {
                    continue;
                }
                let compare = if outer.starts_with('f') { "fcmp.olt" } else { "cmp.ult" };
                let mask = format!("i{}x{}", lane * 8, width / lane);
                for (n, op) in ops.iter().enumerate() {
                    for how in ["and", "chosen", "kept", "twice"] {
                        if outer.starts_with('f') && (how == "and" || how == "twice") {
                            continue;
                        }
                        let result = match how {
                            "and" => "  v9 = and v7, v8\n".to_owned(),
                            "chosen" => "  v9 = select v7, v8, v4\n".to_owned(),
                            "kept" => "  v9 = select v7, v4, v8\n".to_owned(),
                            _ => "  v10 = and v7, v8\n  v9 = sub v10, v8\n".to_owned(),
                        };
                        let text = format!("func @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.{of} v0 + 0 align 1\n  v2 = load.{of} v0 + 64 align 1\n  v3 = load.{to} v0 + 128 align 1\n  v4 = load.{to} v0 + 192 align 1\n  v7 = {compare} v3, v4\n  v5 = {op} v1, v2\n  v8 = bitcast.{to} v5\n{result}  store v9, v0 + 256 align 1\n  v11 = iconst.i64 0\n  ret v11\n}}\n");
                        let m = parse_module(&text).unwrap_or_else(|e| panic!("{mask}: {e:?}\n{text}"));
                        let id = m.find("main").unwrap();
                        common::agree(m, id, bytes.clone()).unwrap_or_else(|e| panic!("{of} {to} {op} {how}: {e}"));
                        if size != lane || width < 64 || n > 0 || how == "twice" || !inner.starts_with('f') {
                            continue;
                        }
                        let Some(code) = listing("beneath", "znver4", &text) else { continue };
                        assert!(code.lines().any(|l| l.contains("vdivp") && l.contains("{k")), "{of} {to} {how}\n{code}");
                    }
                }
            }
        }
    }
}

#[test]
fn a_lane_of_memory_is_given_to_each_by_the_operation_itself() {
    const KINDS: [(&str, u32, &[&str]); 4] = [
        ("f32", 4, &["fadd", "fsub", "fmul", "fdiv", "fmin", "fmax", "fcmp.olt", "fcmp.une", "fma"]),
        ("f64", 8, &["fadd", "fsub", "fmul", "fdiv", "fmin", "fmax", "fcmp.ole", "fma"]),
        ("i32", 4, &["add", "sub", "mul", "and", "or", "xor", "smin", "umax", "shl", "ashr", "cmp.slt", "cmp.eq", "cmp.uge"]),
        ("i64", 8, &["add", "sub", "mul", "and", "or", "xor", "smax", "umin", "lshr", "cmp.sgt", "cmp.ne"]),
    ];
    let bytes: Vec<u8> = (0..512u32).map(|k| 0x3a + (k.wrapping_mul(2654435761) >> 28) as u8).collect();
    for width in [8, 16, 32, 64] {
        for (one, size, ops) in KINDS {
            if width / size < 2 {
                continue;
            }
            let ty = format!("{one}x{}", width / size);
            for op in ops {
                for side in 0..if *op == "fma" { 3 } else { 2 } {
                    for how in ["plain", "zeros", "kept"] {
                        let mut v = ["v1", "v2", "v3"];
                        v[side] = "v5";
                        let compares = op.contains("cmp");
                        let made = if *op == "fma" { format!("  v6 = fma {}, {}, {}\n", v[0], v[1], v[2]) } else { format!("  v6 = {op} {}, {}\n", v[0], v[1]) };
                        let test = if one.starts_with('f') { "fcmp.olt" } else { "cmp.ult" };
                        let result = match how {
                            _ if compares => "  v9 = select v6, v1, v2\n".to_owned(),
                            "plain" => "  v9 = select v7, v6, v6\n".to_owned(),
                            "zeros" => format!("  v10 = {}\n  v11 = splat.{ty} v10\n  v9 = select v7, v6, v11\n", if one.starts_with('f') { format!("fconst.{one} 0") } else { format!("iconst.{one} 0") }),
                            _ => "  v9 = select v7, v6, v3\n".to_owned(),
                        };
                        let text = format!("func @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.{ty} v0 + 0 align 1\n  v2 = load.{ty} v0 + 64 align 1\n  v3 = load.{ty} v0 + 128 align 1\n  v4 = load.{one} v0 + 204 align 4\n  v7 = {test} v2, v3\n  v5 = splat.{ty} v4\n{made}{result}  store v9, v0 + 256 align 1\n  v12 = iconst.i64 0\n  ret v12\n}}\n");
                        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
                        let id = m.find("main").unwrap();
                        common::agree(m, id, bytes.clone()).unwrap_or_else(|e| panic!("{ty} {op} {side} {how}: {e}"));
                        if width < 16 || width < 64 && (compares || one == "i64") || side == 0 || matches!(*op, "shl" | "ashr" | "lshr") {
                            continue;
                        }
                        let Some(code) = listing("each", "znver4", &text) else { continue };
                        assert!(code.contains(" BCST "), "{ty} {op} {side} {how}\n{code}");
                    }
                }
            }
        }
    }
}

#[test]
fn a_limit_takes_what_is_no_number_only_where_nothing_shows_it() {
    const NUMBERS: [f64; 16] = [f64::NAN, -0.0, 0.0, 0.25, 0.5, 0.75, 1.0, 1.5, -0.5, -1.0, -3.5, 255.0, 1e20, -1e20, f64::INFINITY, f64::NEG_INFINITY];
    const LIMITS: [(f64, f64); 6] = [(0.0, 1.0), (-0.0, 1.0), (0.5, 255.0), (-1.0, 1.0), (-255.0, 0.0), (1.0, 0.0)];
    let hex = |one: &str, x: f64| if one == "f32" { format!("{:#x}", (x as f32).to_bits()) } else { format!("{:#x}", x.to_bits()) };
    for (one, size) in [("f32", 4), ("f64", 8)] {
        let bytes: Vec<u8> = NUMBERS.iter().flat_map(|x| if size == 4 { (*x as f32).to_le_bytes().to_vec() } else { x.to_le_bytes().to_vec() }).collect();
        for lanes in [1, 16 / size, 32 / size] {
            let (ty, ints) = if lanes == 1 { (one.to_owned(), "i32".to_owned()) } else { (format!("{one}x{lanes}"), format!("i32x{lanes}")) };
            for (low, high) in LIMITS {
                for (scale, more) in [(255.0, 0.5), (255.0, -0.5), (1.0, 0.0), (-3.0, 0.75), (1.0, 1.0)] {
                    for form in ["limits", "low by hand", "high by hand"] {
                        let clamped = match form {
                            "limits" => "  v20 = fmax v11, v4\n  v21 = fmin v12, v20\n",
                            "low by hand" => "  v22 = fcmp.olt v11, v4\n  v20 = fmin v12, v4\n  v21 = select v22, v20, v11\n",
                            _ => "  v22 = fcmp.olt v4, v12\n  v20 = fmax v11, v4\n  v21 = select v22, v20, v12\n",
                        };
                        let mut text = format!("func @main(v0: ptr) -> i64 export {{\nb0:\n");
                        let numbers = [low, high, scale, more];
                        for (k, x) in numbers.iter().enumerate() {
                            text += &if lanes == 1 { format!("  v{} = fconst.{one} {}\n", 11 + k, hex(one, *x)) } else { format!("  v{} = fconst.{one} {}\n  v{} = splat.{ty} v{}\n", 31 + k, hex(one, *x), 11 + k, 31 + k) };
                        }
                        text += &format!("  jump b1\nb1:\n  v4 = load.{ty} v0 + AT align 1\n{clamped}  v23 = fmul v21, v13\n  v24 = fadd v23, v14\n  v25 = fptosi.{ints} v24\n  store v25, v0 + 128 align 1\n  v26 = iconst.i64 0\n  ret v26\n}}\n");
                        for at in 0..NUMBERS.len() / lanes {
                            let text = text.replace("AT", &(at * lanes * size).to_string());
                            let m = parse_module(&text).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
                            let mut better = m.clone();
                            dream_opt::optimize(&mut better, &common::options());
                            for m in [m, better] {
                                let id = m.find("main").unwrap();
                                let mut memory = bytes.clone();
                                memory.resize(256, 0);
                                common::agree(m, id, memory).unwrap_or_else(|e| panic!("{ty} {low} {high} {scale} {more} {form} {at}: {e}"));
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn numbers_of_a_loop_are_judged_after_it_and_made_again_where_one_does_not_fit() {
    const ODD: [f64; 7] = [f64::NAN, 3e9, -3e9, f64::INFINITY, 2147483648.0, -2147483648.0, 7.75];
    for (one, size, lanes) in [("f32", 4, 4), ("f32", 4, 8), ("f32", 4, 16), ("f64", 8, 4), ("f64", 8, 8)] {
        for casts in [1, 2, 4] {
            for shape in ["stored", "summed", "last", "steers", "read again", "counted down"] {
                let step = lanes * casts;
                let own = if shape == "read again" { "a0" } else { "a1" };
                let mut body = String::new();
                let mut sum = "v5".to_owned();
                for k in 0..casts {
                    let v = |n: usize| 20 + 10 * k + n;
                    let from = k * lanes;
                    body += &format!("  v{} = addr v0 + v4 * {size} + {}\n  v{} = load.{one}x{lanes} v{} + 0 align {size} alias a0\n  v{} = fadd v{}, v3\n  v{} = fptosi.i32x{lanes} v{}\n", v(0), from * size, v(1), v(0), v(2), v(1), v(3), v(2));
                    body += &format!("  v{} = add {sum}, v{}\n", v(4), v(3));
                    sum = format!("v{}", v(4));
                    if shape != "summed" {
                        body += &format!("  v{} = addr v1 + v4 * 4 + {}\n  store v{}, v{} + 0 align 4 alias {own}\n", v(5), from * 4, v(3), v(5));
                    }
                    if shape == "steers" && k == 0 {
                        body += &format!("  v{} = extract v{}, 1\n  v{} = iconst.i32 63\n  v{} = and v{}, v{}\n  v{} = zext.i64 v{}\n  v{} = addr v1 + v{} * 1 + 512\n  store v{}, v{} + 0 align 1 alias a1\n", v(6), v(3), v(7), v(8), v(6), v(7), v(9), v(8), 90, v(9), v(8), 90);
                    }
                }
                let test = if shape == "counted down" { "  v83 = cmp.sge v81, v82\n  br v83, b2, b1(v81, SUM)\n" } else { "  v83 = cmp.slt v81, v82\n  br v83, b1(v81, SUM), b2\n" };
                let shown = match shape {
                    "summed" => sum.clone(),
                    _ => format!("v{}", 20 + 10 * (casts - 1) + 3),
                };
                let text = format!(
                    "func @main(v7: ptr) -> i64 export {{\n  alias a0 domain 0 class 0\n  alias a1 domain 0 class 1\nb0:\n  v0 = addr v7 + 0\n  v1 = addr v7 + 512\n  v2 = fconst.{one} 0\n  v3 = splat.{one}x{lanes} v2\n  v6 = iconst.i64 0\n  v8 = iconst.i32 5\n  v9 = splat.i32x{lanes} v8\n  jump b1(v6, v9)\nb1(v4: i64, v5: i32x{lanes}):\n{body}  v80 = iconst.i64 {step}\n  v81 = add v4, v80\n  v82 = iconst.i64 64\n{}b2:\n  store {shown}, v7 + 1152 align 4\n  store {sum}, v7 + 1216 align 4\n  ret v6\n}}\n",
                    test.replace("SUM", &sum)
                );
                let m = parse_module(&text).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
                let id = m.find("main").unwrap();
                let memories = (0..=ODD.len() * 5).map(|k| {
                    let mut all: Vec<f64> = (0..64).map(|i| (i * 37 % 101) as f64 * 12.5 - 600.0).collect();
                    if k > 0 {
                        all[[0, 5, 31, 50, 63][k % 5]] = ODD[(k - 1) / 5];
                    }
                    let mut memory: Vec<u8> = if size == 4 { all.iter().flat_map(|x| (*x as f32).to_le_bytes()).collect() } else { all.iter().flat_map(|x| x.to_le_bytes()).collect() };
                    memory.resize(1408, 0);
                    memory
                });
                common::agree_on(m, id, memories).unwrap_or_else(|e| panic!("{one}x{lanes} {casts} {shape}: {e}"));
                let Some(code) = listing("judged", "x86-64-v3", &text) else { continue };
                let place = |what: &str| code.lines().position(|l| l.contains(what));
                if casts > 1 && shape == "stored" {
                    assert!(code.matches("vmovmskp").count() == 1 && place("vmovmskp") > place("jl "), "{one}x{lanes} {casts}\n{code}");
                }
            }
        }
    }
}
