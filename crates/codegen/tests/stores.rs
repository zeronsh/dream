#![cfg(all(target_arch = "x86_64", any(target_os = "linux", target_os = "freebsd")))]

mod common;
use common::{agree, compile_all, valid};
use dream_cpu::Cpu;
use dream_ir::parse::parse_module;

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
