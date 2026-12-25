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

const TWO_LOOPS_WITH_ONE_END: &str = "
func @walk(v0: ptr, v1: i64, v2: i64) -> i64 noinline {
b0:
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = cmp.slt v1, v2
  br v5, b1(v1, v3), b2(v2, v3)
b1(v6: i64, v7: i64):
  v8 = addr v0 + v6*8
  v9 = load.i64 v8 + 0 align 8
  v10 = add v7, v4
  v11 = cmp.eq v9, v3
  br v11, b3(v10), b1(v9, v10)
b2(v12: i64, v13: i64):
  v14 = addr v0 + v12*8
  v15 = load.i64 v14 + 0 align 8
  v16 = xor v13, v15
  v17 = cmp.eq v15, v3
  br v17, b3(v16), b2(v15, v16)
b3(v18: i64):
  v19 = mul v18, v18
  v20 = add v19, v1
  v21 = mul v20, v2
  v22 = xor v21, v18
  v23 = mul v22, v20
  v24 = add v23, v19
  v25 = mul v24, v22
  v26 = xor v25, v21
  v27 = mul v26, v24
  v28 = add v27, v25
  ret v28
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
  v7 = call @walk(v0, v2, v1)
  v8 = xor v6, v7
  ret v8
}
";

struct Jump {
    at: i64,
    end: i64,
    to: i64,
    asks: bool,
}

fn jumps_of_walk(text: &str) -> (usize, usize, bool) {
    let m = parse_module(text).unwrap();
    valid(&m);
    agree(m.clone(), m.find("main").unwrap(), vec![0; 1024]).unwrap();
    let code = compile_all(&m, Cpu::baseline(), 0)[m.find("walk").unwrap().0 as usize].clone().unwrap();
    let jumps: Vec<Jump> = dream_x64::decode::disassemble(&code.bytes)
        .unwrap()
        .iter()
        .filter_map(|i| {
            let (at, end) = (i.at as usize, (i.at + i.len) as usize);
            let far = || i32::from_le_bytes(code.bytes[end - 4..end].try_into().unwrap()) as i64;
            let (asks, by) = match code.bytes[at..end] {
                [0x70..=0x7f, by] => (true, by as i8 as i64),
                [0xeb, by] => (false, by as i8 as i64),
                [0x0f, 0x80..=0x8f, ..] => (true, far()),
                [0xe9, ..] => (false, far()),
                _ => return None,
            };
            Some(Jump { at: at as i64, end: end as i64, to: end as i64 + by, asks })
        })
        .collect();
    let turns = || jumps.iter().filter(|j| j.asks && j.to < j.at);
    let inside = jumps.iter().filter(|j| !j.asks && turns().any(|t| t.to <= j.at && j.at < t.at)).count();
    let leaves_by_a_jump = turns().any(|t| jumps.iter().any(|j| !j.asks && j.at == t.end));
    (turns().count(), inside, leaves_by_a_jump)
}

#[test]
fn a_loop_that_ends_in_a_branch_out_jumps_once_a_turn() {
    let (turns, inside, _) = jumps_of_walk(TWO_CHAINS);
    assert_eq!((turns, inside), (1, 0));
}

#[test]
fn a_loop_without_its_end_behind_it_jumps_once_a_turn() {
    assert_eq!(jumps_of_walk(TWO_LOOPS_WITH_ONE_END), (2, 0, true));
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
