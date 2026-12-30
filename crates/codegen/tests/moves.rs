use dream_codegen::{Ctx, compile};
use dream_ir::parse::parse_module;
use dream_obj::Target;

fn code(text: &str) -> Vec<u8> {
    let m = parse_module(text).unwrap();
    let id = m.find("main").unwrap();
    let target = Target::X64_LINUX;
    compile(&m, id, m.bodies[id].as_ref().unwrap(), &Ctx { cpu: dream_cpu::Cpu::named("znver4").unwrap(), check: true, target, ..Ctx::default() }).bytes
}

#[test]
fn the_first_lane_is_read_where_it_lies() {
    let bytes = code("
func @main(v0: ptr, v1: i64) -> f64 {
b0:
  v2 = fconst.f64 0x0000000000000000
  v3 = iconst.i64 2
  jump b1(v1, v2)
b1(v4: i64, v5: f64):
  v6 = addr v0 + v4 * 8 + 0
  v7 = load.f64x2 v6 + 0 align 8
  v8 = fmul v7, v7
  v9 = extract v8, 0
  v10 = fadd v5, v9
  v11 = extract v8, 1
  v12 = fadd v10, v11
  v13 = sub v4, v3
  v14 = iconst.i64 0
  v15 = cmp.ne v13, v14
  br v15, b1(v13, v12), b2
b2:
  ret v12
}
");
    let copies = bytes.windows(3).filter(|w| w[0] == 0xc5 && w[1] & 0x7b == 0x78 && w[2] == 0x28).count();
    assert_eq!(copies, 0, "{bytes:02x?}");
}

#[test]
fn a_move_that_the_next_edge_takes_back_is_not_made() {
    let bytes = code("
func @main(v0: ptr readonly nonnull, v1: i64) -> i64 {
b0:
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i32 0
  v5 = cmp.ugt v1, v3
  br v5, b1, b8(v2)
b1:
  jump b2(v3, v2)
b2(v6: i64, v7: i64):
  v8 = addr v0 + v6 * 4 + 0
  v9 = load.i32 v8 + -4 align 4
  v10 = load.i32 v8 + 0 align 4
  v11 = cmp.ne v10, v4
  br v11, b3, b6(v9)
b3:
  jump b4(v10, v9)
b4(v12: i32, v13: i32):
  v14 = urem v13, v12
  v15 = cmp.ne v14, v4
  br v15, b4(v14, v12), b5
b5:
  jump b6(v12)
b6(v16: i32):
  v17 = zext.i64 v16
  v18 = add v17, v7
  v19 = add v6, v3
  v20 = cmp.ult v19, v1
  br v20, b2(v19, v18), b7
b7:
  jump b8(v18)
b8(v21: i64):
  ret v21
}
");
    let move_at = |k: usize| match bytes[k..k + 3] {
        [0x48, 0x89, m] if m >> 6 == 3 => Some((m & 7, m >> 3 & 7)),
        [0x48, 0x8b, m] if m >> 6 == 3 => Some((m >> 3 & 7, m & 7)),
        _ => None,
    };
    let moves: Vec<Option<(u8, u8)>> = (0..bytes.len() - 2).map(move_at).collect();
    let taken_back = (3..moves.len()).any(|k| matches!((moves[k - 3], moves[k]), (Some((a, b)), Some((c, d))) if (a, b) == (d, c)));
    assert!(!taken_back, "{bytes:02x?}");
}

#[test]
fn a_counter_that_is_read_twice_after_its_next_value_steps_in_place() {
    let bytes = code("
func @main(v0: ptr, v1: ptr readonly, v2: i64) -> i32 {
b0:
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i32 7
  jump b1(v3, v5)
b1(v6: i64, v7: i32):
  v8 = add v6, v4
  v9 = addr v0 + v6 * 4 + 4
  v10 = load.i32 v9 + 0 align 4
  v11 = addr v1 + v6 * 4 + 0
  v12 = load.i32 v11 + 0 align 4
  v13 = xor v12, v10
  v16 = add v13, v7
  store v16, v9 + 0 align 4
  v17 = cmp.ult v8, v2
  br v17, b1(v8, v16), b2
b2:
  ret v16
}
");
    let moves = bytes.windows(3).filter(|w| w[0] & 0xf8 == 0x48 && matches!(w[1], 0x89 | 0x8b) && w[2] >> 6 == 3).count();
    assert_eq!(moves, 0, "{bytes:02x?}");
}

#[test]
fn masks_change_places() {
    let bytes = code("
func @main(v0: ptr, v1: ptr, v2: i64) {
b0:
  v3 = iconst.i64 0
  v4 = iconst.i32 0
  v5 = splat.i32x16 v4
  v6 = load.i32x16 v0 + 0 align 4
  v7 = load.i32x16 v0 + 64 align 4
  v8 = cmp.sgt v6, v5
  v9 = cmp.sgt v7, v5
  jump b1(v3, v8, v9)
b1(v10: i64, v11: i32x16, v12: i32x16):
  v13 = iconst.i64 64
  v14 = addr v1 + v10 * 1 + 0
  v15 = load.i32x16 v14 + 0 align 4
  v16 = select v11, v15, v5
  store v16, v14 + 0 align 4
  v17 = add v10, v13
  v18 = cmp.ult v17, v2
  br v18, b1(v17, v12, v11), b2
b2:
  ret
}
");
    let exchanged = bytes.windows(15).filter(|w| w.chunks(5).all(|c| c[..4] == [0xc4, 0xe1, 0xf8, 0x90])).count();
    assert_eq!(exchanged, 1, "{bytes:02x?}");
}
