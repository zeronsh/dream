#![cfg(any(all(target_arch = "x86_64", target_os = "linux"), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"), feature = "arm")))]
#![allow(dead_code)]

mod common;
use common::compile_all;
use dream_ir::parse::parse_module;
use dream_obj::Target;

#[test]
fn a_trap_is_unframed_where_the_check_is() {
    let text = "
func @leaf(v0: i64) -> i64 {
b0:
  ret v0
}

func @both(v0: ptr, v1: i64) -> i64 {
b0:
  v2 = iconst.i64 100
  v3 = cmp.ult v1, v2
  check.bounds v3
  v4 = iconst.i64 0
  v5 = cmp.eq v1, v4
  br v5, b1(v4), b2
b1(v6: i64):
  ret v6
b2:
  v7 = call @leaf(v1)
  v8 = add v7, v1
  v9 = cmp.ult v8, v2
  check.bounds v9
  v10 = call @leaf(v8)
  v11 = add v10, v8
  jump b1(v11)
}
";
    let m = parse_module(text).unwrap();
    let c = compile_all(&m, Target::host().baseline(), 0)[m.find("both").unwrap().0 as usize].clone().unwrap();
    assert!(c.prologue > 0, "the frame is built where it is needed");
    let bare: Vec<bool> = c.traps.iter().map(|t| c.unframed.iter().any(|r| (r.0..r.1).contains(&t.0))).collect();
    assert_eq!(bare, [true, false], "{:?} {:?}", c.traps, c.unframed);
}

#[test]
fn copies_for_a_path_with_calls_leave_the_other_path_without_a_frame() {
    let text = "
func @walk(v0: ptr, v1: i64) {
b0:
  v2 = load.i32 v0 + 0 align 4
  v3 = iconst.i32 1
  v4 = add v2, v3
  store v4, v0 + 0 align 4
  v5 = iconst.i64 1
  v6 = cmp.ne v1, v5
  br v6, b1, b2
b1:
  v7 = sub v1, v5
  call @walk(v0, v7)
  v8 = addr v0 + v1 * 4 + 0
  v9 = load.i32 v8 + 0 align 4
  store v9, v0 + 4 align 4
  call @walk(v0, v7)
  v10 = load.i32 v8 + 0 align 4
  store v10, v0 + 8 align 4
  ret
b2:
  v11 = load.i32 v0 + 4 align 4
  v12 = add v11, v4
  store v12, v0 + 4 align 4
  ret
}
";
    let m = parse_module(text).unwrap();
    let c = compile_all(&m, Target::host().baseline(), 0)[0].clone().unwrap();
    assert!(c.prologue > 0, "the frame is built before the path is chosen");
}
