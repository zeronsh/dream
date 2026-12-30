#![cfg(all(target_arch = "x86_64", any(target_os = "linux", target_os = "freebsd")))]
#![allow(dead_code)]
mod common;

use common::compile_mixed;
use dream_cpu::Cpu;
use dream_ir::parse::parse_module;
use dream_ir::verify;

const CLEARS: [u8; 3] = [0xc5, 0xf8, 0x77];
const PROGRAM: &str = "
declare @\"extern.puts@c\"(ptr) sysv -> i32

func @own(v0: ptr) noinline {
b0:
  v1 = iconst.i64 1
  store v1, v0 + 0 align 8
  ret
}

func @asks_first(v0: ptr, v1: i64) sysv {
b0:
  v2 = iconst.i64 0
  v3 = cmp.eq v1, v2
  br v3, b1, b2
b1:
  ret
b2:
  v4 = load.i64x4 v0 + 0 align 8
  store v4, v0 + 32 align 8
  ret
}

func @calls_its_own(v0: ptr, v1: i64) sysv {
b0:
  v2 = iconst.i64 0
  v3 = cmp.eq v1, v2
  br v3, b1, b2
b1:
  ret
b2:
  call @own(v0)
  ret
}

func @only_calls_c(v0: ptr) sysv -> i32 {
b0:
  v1 = call @\"extern.puts@c\"(v0)
  v2 = iconst.i32 1
  v3 = add v1, v2
  ret v3
}

func @meets_again(v0: ptr, v1: i64) sysv {
b0:
  v2 = iconst.i64 0
  v3 = cmp.eq v1, v2
  br v3, b1, b2
b1:
  v4 = load.i64x4 v0 + 0 align 8
  store v4, v0 + 32 align 8
  jump b2
b2:
  ret
}

func @turns(v0: ptr, v1: i64) sysv {
b0:
  v2 = iconst.i64 0
  v3 = iconst.i64 32
  v4 = cmp.eq v1, v2
  br v4, b1, b2
b1:
  ret
b2:
  jump b3(v2)
b3(v5: i64):
  v6 = cmp.eq v5, v1
  br v6, b5, b4
b4:
  v7 = addr v0 + v5 * 1 + 0
  v8 = load.i32x8 v7 + 0 align 4
  v9 = vconst.i32x8 x0100000002000000030000000400000005000000060000000700000008000000
  v10 = add v8, v9
  store v10, v7 + 0 align 4
  v11 = add v5, v3
  jump b3(v11)
b5:
  ret
}

func @calls_c_in_a_row(v0: ptr) {
b0:
  v1 = call @\"extern.puts@c\"(v0)
  v2 = call @\"extern.puts@c\"(v0)
  v3 = call @\"extern.puts@c\"(v0)
  ret
}

func @calls_c_around_its_own(v0: ptr) {
b0:
  v1 = call @\"extern.puts@c\"(v0)
  call @own(v0)
  v2 = call @\"extern.puts@c\"(v0)
  v3 = call @\"extern.puts@c\"(v0)
  ret
}

func @calls_c_around_something_wide(v0: ptr) {
b0:
  v1 = call @\"extern.puts@c\"(v0)
  v2 = load.i64x4 v0 + 0 align 8
  store v2, v0 + 32 align 8
  v3 = call @\"extern.puts@c\"(v0)
  ret
}

func @calls_c_in_turns(v0: ptr, v1: i64) {
b0:
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = call @\"extern.puts@c\"(v0)
  jump b1(v2)
b1(v5: i64):
  v6 = call @\"extern.puts@c\"(v0)
  v7 = cmp.eq v5, v2
  br v7, b2, b3
b2:
  jump b4
b3:
  v8 = load.i64x4 v0 + 0 align 8
  store v8, v0 + 32 align 8
  jump b4
b4:
  v9 = call @\"extern.puts@c\"(v0)
  v10 = add v5, v3
  v11 = cmp.ult v10, v1
  br v11, b1(v10), b5
b5:
  ret
}
";

#[test]
fn only_ways_that_met_something_wide_clear_the_upper_halves() {
    let m = parse_module(PROGRAM).unwrap();
    verify::module(&m).unwrap();
    let cpu = Cpu::named("x86-64-v3").unwrap();
    for debug in [false, true] {
        let compiled = compile_mixed(&m, cpu, 0, &|_| debug);
        for (name, returns) in [("own", 0), ("asks_first", 1), ("calls_its_own", 1), ("only_calls_c", 0), ("meets_again", 1), ("turns", 1)] {
            let code = compiled[m.find(name).unwrap().0 as usize].as_ref().unwrap();
            let clears = code.bytes.windows(CLEARS.len()).filter(|w| **w == CLEARS).count();
            let before_c = (debug && name == "only_calls_c") as usize;
            assert_eq!(clears, returns + before_c, "@{name}, debug: {debug}");
        }
    }
}

#[test]
fn a_call_of_c_clears_only_what_something_wide_may_have_left() {
    let m = parse_module(PROGRAM).unwrap();
    let cpu = Cpu::named("x86-64-v3").unwrap();
    let compiled = compile_mixed(&m, cpu, 0, &|_| false);
    for (name, clears) in [("calls_c_in_a_row", 1), ("calls_c_around_its_own", 2), ("calls_c_around_something_wide", 2), ("calls_c_in_turns", 2)] {
        let code = compiled[m.find(name).unwrap().0 as usize].as_ref().unwrap();
        assert_eq!(code.bytes.windows(CLEARS.len()).filter(|w| **w == CLEARS).count(), clears, "@{name}");
    }
}
