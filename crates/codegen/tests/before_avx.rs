#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

mod common;

use common::*;
use dream_cpu::{Cpu, X86_64_V2};
use dream_ir::parse::parse_module;
use dream_x64::decode::{Op, disassemble};
use dream_x64::asm::{Alu, vop, vop::*};

fn operations(text: &str) -> Vec<Op> {
    let m = parse_module(text).unwrap();
    valid(&m);
    let code = compile_all(&m, Cpu::named(X86_64_V2).unwrap(), 0);
    let first = code[m.find("f").unwrap().0 as usize].as_ref().unwrap();
    disassemble(&first.bytes).unwrap().iter().map(|d| d.op).collect()
}

fn asks_for_none(ops: &[Op]) -> bool {
    assert!(ops.iter().any(|o| matches!(o, Op::Bsf | Op::Bsr)));
    ops.iter().any(|o| matches!(o, Op::Cmov(_)))
}

#[test]
fn a_number_that_is_not_zero_is_searched_without_a_question() {
    let bits = |after: &str| {
        format!(
            "func @f(v0: i64) -> i64 {{\nb0:\n  v1 = iconst.i64 0\n  v2 = cmp.ne v0, v1\n  br v2, b1(v0, v1), b2(v1)\nb1(v3: i64, v4: i64):\n  v5 = ctz v3\n  v6 = add v4, v5\n  v7 = iconst.i64 1\n  v8 = sub v3, v7\n  v9 = and v3, v8\n  v10 = cmp.ne v9, v1\n  br v10, b1({after}, v6), b2(v6)\nb2(v11: i64):\n  ret v11\n}}\n"
        )
    };
    assert!(!asks_for_none(&operations(&bits("v9"))));
    assert!(asks_for_none(&operations(&bits("v6"))));
    let either = |op: &str, cc: &str| format!("func @f(v0: i64) -> i64 {{\nb0:\n  v1 = iconst.i64 0\n  v2 = cmp.{cc} v0, v1\n  br v2, b1, b2\nb1:\n  v3 = {op} v0\n  ret v3\nb2:\n  v4 = iconst.i64 7\n  ret v4\n}}\n");
    for op in ["ctz", "clz"] {
        for (cc, may_be_none) in [("ne", false), ("ugt", false), ("eq", true), ("sge", true)] {
            assert_eq!(asks_for_none(&operations(&either(op, cc))), may_be_none, "{op} behind {cc}");
        }
    }
}

#[test]
fn what_commutes_reads_memory_without_a_copy() {
    for (op, joined, ty) in [("add", "sub", "i32x4"), ("fadd", "fsub", "f32x4"), ("fmul", "fsub", "f64x2")] {
        let sums: String = (0..3).map(|k| format!("  v{} = load.{ty} v0 + {} align 4\n  v{} = {op} v1, v{}\n", 2 * k + 2, 16 * k, 2 * k + 3, 2 * k + 2)).collect();
        let ops = operations(&format!("func @f(v0: ptr, v1: {ty}) -> {ty} {{\nb0:\n{sums}  v8 = {joined} v3, v5\n  v9 = {joined} v8, v7\n  ret v9\n}}\n"));
        let copies = ops.iter().filter(|o| **o == Op::Vec(vop::VMOVAPS)).count();
        assert!(copies <= 1, "{op}: {ops:?}");
    }
}

fn vectors(ops: &[Op]) -> Vec<Op> {
    let moves = [VMOVAPS, VMOVAPS_ST, VMOVUPS];
    ops.iter().copied().filter(|o| matches!(o, Op::Vec(v) if !moves.contains(v)) || matches!(o, Op::Movzx | Op::Alu(_))).collect()
}

#[test]
fn a_loaded_byte_is_spread_by_way_of_a_number() {
    for (ty, lanes, rest) in [("i8", "i8x16", vec![VPXOR, VPSHUFB]), ("i16", "i16x8", vec![VPSHUFLW, VPUNPCKLQDQ])] {
        let ops = vectors(&operations(&format!("func @f(v0: ptr) -> {lanes} {{\nb0:\n  v1 = load.{ty} v0 align 1\n  v2 = splat.{lanes} v1\n  ret v2\n}}\n")));
        let wanted: Vec<Op> = [Op::Movzx, Op::Vec(VMOVD)].into_iter().chain(rest.into_iter().map(Op::Vec)).collect();
        assert_eq!(ops, wanted, "{ty}");
    }
}

#[test]
fn lanes_beside_a_constant_are_compared_without_turning_the_answer() {
    let of = |ty: &str, cc: &str, params: &str, body: &str| vectors(&operations(&format!("func @f(v0: {ty}{params}) -> {ty} {{\nb0:\n{body}  v9 = cmp.{cc} v0, v3\n  ret v9\n}}\n")));
    for (k, (lane, count)) in [("i8", 16), ("i16", 8), ("i32", 4)].into_iter().enumerate() {
        let ty = format!("{lane}x{count}");
        let equal = [VPCMPEQB, VPCMPEQW, VPCMPEQD][k];
        let (least, most) = ([VPMINUB, VPMINUW, VPMINUD][k], [VPMAXUB, VPMAXUW, VPMAXUD][k]);
        let constant = |c: i64| format!("  v2 = iconst.{lane} {c}\n  v3 = splat.{ty} v2\n");
        for (cc, pick) in [("ult", least), ("ule", least), ("ugt", most), ("uge", most)] {
            assert_eq!(of(&ty, cc, "", &constant(26)), [Op::Vec(pick), Op::Vec(equal)], "{ty} {cc}");
        }
        let above = [VPCMPGTB, VPCMPGTW, VPCMPGTD][k];
        for cc in ["slt", "sle", "sgt", "sge"] {
            assert_eq!(of(&ty, cc, "", &constant(26)), [Op::Vec(above)], "{ty} {cc}");
        }
        let turned = of(&ty, "ult", &format!(", v3: {ty}"), "");
        assert_eq!(turned.len(), 4, "{ty}: {turned:?}");
    }
}

#[test]
fn whoever_takes_the_answer_turns_it() {
    let of = |ret: &str, use_of_it: &str| vectors(&operations(&format!("func @f(v0: i8x16, v1: i8x16, v2: i8x16, v3: i8x16) -> {ret} {{\nb0:\n  v4 = cmp.ult v0, v1\n{use_of_it}  ret v9\n}}\n")));
    let compared = [Op::Vec(VPMAXUB), Op::Vec(VPCMPEQB)];
    for (ret, use_of_it, last) in [
        ("i8x16", "  v9 = select v4, v2, v3\n", Op::Vec(VPBLENDVB)),
        ("i8x16", "  v9 = and v4, v2\n", Op::Vec(VPANDN)),
        ("i8x16", "  v9 = and v2, v4\n", Op::Vec(VPANDN)),
    ] {
        assert_eq!(of(ret, use_of_it), [&compared[..], &[last]].concat(), "{use_of_it}");
    }
    assert_eq!(of("i32", "  v9 = movemask v4\n"), [&compared[..], &[Op::Vec(VPMOVMSKB), Op::Alu(Alu::Xor)]].concat());
}
