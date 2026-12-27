#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

mod common;

use common::*;
use dream_cpu::{Cpu, X86_64_V2};
use dream_interp::diff::Campaign;
use dream_ir::parse::parse_module;
use dream_ir::{FuncDecl, Module};
use dream_opt::optimize;
use dream_x64::asm::vop::*;
use dream_x64::decode::{Arg, Decoded, Op, disassemble};
use dream_x64::{Reg, abi::INT_ARGS};

fn bit(r: Reg) -> u64 {
    1 << r.0
}
fn is_alone(d: &Decoded) -> bool {
    matches!(d.op, Op::Vec(VPXOR | VXORPS | VXORPD | VPCMPEQB | VPCMPEQW | VPCMPEQD)) && d.arg(1) == d.arg(2)
}
fn waits_for(d: &Decoded) -> u64 {
    let of = |a: Arg| if let Arg::R(r) = a { bit(r) } else { 0 };
    let asked = |d: &Decoded| d.args()[1..].iter().fold(0, |all, a| all | of(a.0));
    match d.op {
        Op::Popcnt | Op::Lzcnt | Op::Tzcnt | Op::Bsf | Op::Bsr | Op::Bls(_) | Op::Set(_) => {
            let within = d.address().map_or(0, |(m, _)| m.base.map_or(0, bit) | m.index.map_or(0, |i| bit(i.0)));
            of(d.arg(0)) & !(asked(d) | within)
        }
        Op::Vec(VPGATHERDD | VPGATHERDQ | VPGATHERQD | VPGATHERQQ | VGATHERDPS | VGATHERDPD | VGATHERQPS | VGATHERQPD) => of(d.arg(0)),
        Op::Vec(_) | Op::VecShift(_) if !is_alone(d) => asked(d) & !0xffff,
        _ => 0,
    }
}
fn made_by(d: &Decoded) -> u64 {
    match d.op {
        Op::Call | Op::Syscall | Op::Cpuid | Op::Rdtsc | Op::Rdtscp | Op::Cmpxchg | Op::Cmpxchg16b | Op::Xadd | Op::Xchg | Op::Unary(_) | Op::SignToDx => u64::MAX,
        _ => d.args().iter().take(1).map(|(a, _)| if let Arg::R(r) = a { bit(*r) } else { 0 }).sum(),
    }
}
fn given(d: &FuncDecl) -> u64 {
    let halves: u32 = d.sig.params.iter().filter(|p| !p.ty.is_gpr()).map(|p| p.ty.bytes().div_ceil(16)).sum();
    let numbers = d.sig.params.iter().filter(|p| p.ty.is_gpr()).count();
    let vectors = (0..halves.min(16) as u8).map(|k| bit(Reg::v(k)));
    INT_ARGS.iter().take(numbers + 1).map(|r| bit(*r)).chain(vectors).fold(0, |all, r| all | r)
}
fn unmade(bytes: &[u8], given: u64) -> Option<String> {
    let all = disassemble(bytes).unwrap();
    let place = |at: i64| all.binary_search_by_key(&at, |d| d.at as i64).ok();
    if all.iter().any(|d| d.op == Op::Jmp && !matches!(d.arg(0), Arg::Code(_))) {
        return None;
    }
    let mut made = vec![None; all.len()];
    let mut left = vec![(0, given)];
    while let Some((k, have)) = left.pop() {
        if k >= all.len() || made[k].is_some_and(|m: u64| m | have == m) {
            continue;
        }
        let have = made[k].unwrap_or(0) | have;
        made[k] = Some(have);
        let d = &all[k];
        let after = have | made_by(d);
        if let (Op::Jmp | Op::Jcc(_), Arg::Code(to)) = (d.op, d.args().first().map_or(Arg::I(0), |a| a.0)) {
            left.extend(place(to).map(|to| (to, after)));
        }
        if !matches!(d.op, Op::Jmp | Op::Ret | Op::Ud2 | Op::Int3) {
            left.push((k + 1, after));
        }
    }
    let listing = |k: usize| all[k.saturating_sub(8)..=k].iter().map(|d| format!("  {d}\n")).collect::<String>();
    (0..all.len()).find(|&k| made[k].is_some_and(|m| waits_for(&all[k]) & !m != 0)).map(listing)
}
fn all_made(m: &Module, name: &str) {
    let cpu = Cpu::named(name).unwrap();
    if !fits(cpu, m) {
        return;
    }
    for (id, code) in m.decls.ids().zip(compile_all(m, cpu, 0)) {
        if let Some(found) = code.and_then(|c| unmade(&c.bytes, given(&m.decls[id]))) {
            panic!("{name}: the last instruction waits for a register that nobody wrote\n{found}{}", m);
        }
    }
}
const EVERYWHERE: [&str; 2] = [X86_64_V2, "x86-64-v3"];

#[test]
fn one_operation_waits_for_nothing_but_its_operands() {
    let mut texts = vec![];
    let mut one = |params: &str, ret: &str, body: String| texts.push(format!("func @f({params}) -> {ret} {{\nb0:\n{body}  ret v9\n}}\n"));
    for (ty, lanes) in [("i8", "i8x16"), ("i16", "i16x8"), ("i32", "i32x4"), ("i64", "i64x2"), ("f32", "f32x4"), ("f64", "f64x2")] {
        one("v0: ptr", lanes, format!("  v1 = load.{ty} v0 align 1\n  v9 = splat.{lanes} v1\n"));
        one(&format!("v0: ptr, v1: {ty}"), lanes, format!("  v9 = splat.{lanes} v1\n"));
    }
    for (from, to) in ["i8", "i16", "i32", "i64"].into_iter().flat_map(|from| [(from, "f32"), (from, "f64")]) {
        for how in ["sitofp", "uitofp"] {
            one("v0: ptr", to, format!("  v1 = load.{from} v0 align 1\n  v9 = {how}.{to} v1\n"));
            one(&format!("v0: {from}"), to, format!("  v9 = {how}.{to} v0\n"));
        }
    }
    for (from, to, how) in [("f32", "f64", "fpext"), ("f64", "f32", "fptrunc")] {
        one("v0: ptr", to, format!("  v1 = load.{from} v0 align 1\n  v9 = {how}.{to} v1\n"));
        one(&format!("v0: ptr, v1: {from}, v2: {from}"), to, format!("  v9 = {how}.{to} v2\n"));
    }
    for (ty, how) in ["f32", "f64"].into_iter().flat_map(|ty| ["fsqrt", "ffloor", "fceil", "ftrunc", "fround"].map(|how| (ty, how))) {
        one("v0: ptr", ty, format!("  v1 = load.{ty} v0 align 1\n  v9 = {how} v1\n"));
        one(&format!("v0: {ty}, v1: {ty}"), ty, format!("  v9 = {how} v1\n"));
    }
    for (ty, how) in ["i32", "i64"].into_iter().flat_map(|ty| ["popcnt", "clz", "ctz"].map(|how| (ty, how))) {
        one("v0: ptr", ty, format!("  v1 = load.{ty} v0 align 1\n  v9 = {how} v1\n"));
        one(&format!("v0: ptr, v1: {ty}"), ty, format!("  v9 = {how} v1\n"));
    }
    for text in texts {
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
        valid(&m);
        EVERYWHERE.iter().for_each(|name| all_made(&m, name));
    }
}

#[test]
fn no_instruction_of_a_program_waits_for_a_register_that_nobody_wrote() {
    let campaigns: [fn(u64, u64) -> Campaign; 4] = [Campaign::new, Campaign::kernels, Campaign::rings, Campaign::laws];
    let seeds: Vec<(usize, u64)> = (0..campaigns.len()).flat_map(|k| (0..400).map(move |seed| (k, seed))).collect();
    dream_base::par::par_for(seeds.len(), 8, |at| {
        let (k, seed) = seeds[at];
        let mut m = campaigns[k](0, 1).case(seed).module;
        optimize(&mut m, &options());
        EVERYWHERE.iter().for_each(|name| all_made(&m, name));
    });
}
