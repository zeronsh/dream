#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

mod common;

use common::*;
use dream_cpu::{Cpu, X86_64_V2};
use dream_ir::parse::parse_module;
use dream_x64::decode::{Op, disassemble};
use dream_x64::asm::vop;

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
