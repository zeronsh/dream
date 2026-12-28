#![cfg(all(target_arch = "riscv64", target_os = "linux"))]

mod common;
#[path = "../../dream/tests/common/skipped.rs"]
mod skipped;
use common::{compile_mixed, run_code, runnable, valid};
use dream_cpu::Feature;
use dream_fast::jit::Edge;
use dream_interp::diff::Native;
use dream_ir::parse::parse_module;

const HELD_ACROSS: &str = "sig 0 (ptr) -> i64

func @stores(v0: ptr) -> i64 {
b0:
  v1 = vconst.i8x16 x0102030405060708090a0b0c0d0e0f10
  v2 = load.i8x16 v0 + 32 align 1
  v3 = add v1, v2
  store v3, v0 + 48 align 1
  v4 = iconst.i64 0
  ret v4
}

func @between(v0: ptr) -> i64 {
b0:
  v1 = funcaddr @stores
  v2 = call v1:sig0(v0)
  ret v2
}

func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i64x2 v0 + 0 align 1
  v2 = add v1, v1
  v3 = call @between(v0)
  v4 = reduce.add v2
  v5 = add v3, v4
  ret v5
}
";

#[test]
fn what_debug_code_calls_may_use_every_register_of_vectors() {
    let m = parse_module(HELD_ACROSS).unwrap();
    valid(&m);
    let (between, main) = (m.find("between").unwrap(), m.find("main").unwrap());
    if !runnable().iter().any(|c| c.features.has(Feature::Rvv)) {
        skipped::skipped("code with vectors of RISC-V", "this processor has none");
    }
    for cpu in runnable() {
        let mut mem = [3u8; 64];
        let code = compile_mixed(&m, cpu, 0, &|f| f == between);
        let word = i64::from_le_bytes([3; 8]);
        assert_eq!(run_code(&m, &code, main, &mut mem, Edge::Start), Native::Returned(word.wrapping_mul(4)), "{}", cpu.name);
    }
}
