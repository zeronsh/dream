#![cfg(all(target_arch = "x86_64", any(target_os = "linux", target_os = "freebsd")))]

mod common;
use common::{agree, compile_all, valid};
use dream_cpu::Cpu;
use dream_ir::parse::parse_module;

const TWO_CHAINS: &str = "
func @walk(v0: ptr, v1: i64, v2: i64) -> i64 noinline {
b0:
  v3 = iconst.i64 0
  v13 = iconst.i64 1
  v18 = cmp.eq v1, v3
  br v18, b4(v3), b1(v1, v2, v3)
b1(v4: i64, v5: i64, v14: i64):
  v6 = addr v0 + v4*8
  v7 = load.i64 v6 + 0 align 8
  v8 = cmp.eq v7, v3
  br v8, b3(v14), b2
b2:
  v9 = addr v0 + v5*8
  v10 = load.i64 v9 + 0 align 8
  v11 = cmp.eq v10, v3
  v15 = add v14, v13
  br v11, b4(v15), b1(v7, v10, v15)
b3(v12: i64):
  ret v12
b4(v16: i64):
  v17 = mul v16, v16
  v19 = cmp.eq v17, v13
  br v19, b3(v13), b5
b5:
  ret v17
}
func @main(v0: ptr) -> i64 {
b0:
  v1 = iconst.i64 1
  v2 = iconst.i64 2
  v3 = iconst.i64 3
  v4 = iconst.i64 4
  v5 = iconst.i64 0
  store v3, v0 + 8 align 8
  store v4, v0 + 16 align 8
  store v2, v0 + 24 align 8
  store v5, v0 + 32 align 8
  v6 = call @walk(v0, v1, v2)
  ret v6
}
";

#[test]
fn a_loop_that_ends_in_a_branch_out_jumps_once_a_turn() {
    let m = parse_module(TWO_CHAINS).unwrap();
    valid(&m);
    agree(m.clone(), m.find("main").unwrap(), vec![0; 1024]).unwrap();
    let code = compile_all(&m, Cpu::baseline(), 0)[m.find("walk").unwrap().0 as usize].clone().unwrap();
    let stays_first = |w: &[u8]| w[0] == 0x75 && w[1] >= 0x80 && w[2] == 0xeb;
    assert!(code.bytes.windows(3).any(stays_first), "{:02x?}", code.bytes);
}

const READ_AFTER_THE_LOOP: &str = "
func @turns(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64) -> i64 noinline {
b0:
  v6 = iconst.i64 0
  v7 = xor v1, v2
  v8 = add v3, v4
  v9 = sub v5, v1
  jump b1(v6, v6)
b1(v10: i64, v11: i64):
  v12 = cmp.ult v10, v0
  br v12, b2, b3
b2:
  v13 = xor v11, v10
  v14 = call @turns(v6, v13, v10, v6, v6, v6)
  v15 = iconst.i64 1
  v16 = add v10, v15
  jump b1(v16, v14)
b3:
  v17 = mul v11, v1
  v18 = xor v17, v2
  v19 = mul v18, v3
  v20 = xor v19, v4
  v21 = mul v20, v5
  v22 = xor v21, v7
  v23 = mul v22, v8
  v24 = xor v23, v9
  ret v24
}
func @main(v0: ptr) -> i64 {
b0:
  v1 = iconst.i64 9
  v2 = iconst.i64 2
  v3 = iconst.i64 3
  v4 = iconst.i64 4
  v5 = iconst.i64 5
  v6 = iconst.i64 6
  v7 = call @turns(v1, v2, v3, v4, v5, v6)
  ret v7
}
";

#[test]
fn what_is_read_after_a_loop_is_not_fetched_every_turn() {
    let m = parse_module(READ_AFTER_THE_LOOP).unwrap();
    valid(&m);
    agree(m.clone(), m.find("main").unwrap(), vec![0; 64]).unwrap();
    let code = compile_all(&m, Cpu::baseline(), 0)[m.find("turns").unwrap().0 as usize].clone().unwrap();
    let fetches = |w: &[u8]| w[0] & 0xfb == 0x48 && w[1] == 0x8b && w[2] & 0xc7 == 0x04 | w[2] & 0x40 && w[3] == 0x24;
    let again = code.bytes.windows(2).rposition(|w| w[0] == 0x72 && w[1] >= 0x80).unwrap();
    assert_eq!(code.bytes[..again].windows(4).filter(|w| fetches(w)).count(), 0, "{:02x?}", code.bytes);
}
