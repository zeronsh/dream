#![cfg(any(all(target_arch = "x86_64", target_os = "freebsd"), all(any(target_arch = "x86_64", target_arch = "riscv64"), target_os = "linux"), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))))]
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

#[cfg(target_arch = "x86_64")]
#[test]
fn a_path_without_vectors_and_calls_returns_to_c_at_once() {
    let text = "
func @dream(v0: i64) -> i64 {
b0:
  ret v0
}

func @short(v0: i64) sysv -> i64 {
b0:
  v1 = add v0, v0
  ret v1
}

func @calls_on_one_path(v0: i64) sysv -> i64 {
b0:
  v1 = iconst.i64 0
  v2 = cmp.eq v0, v1
  br v2, b1, b2
b1:
  ret v1
b2:
  v3 = call @dream(v0)
  v4 = call @dream(v3)
  v5 = add v3, v4
  ret v5
}

func @has_vectors(v0: ptr) sysv {
b0:
  v1 = load.i64x4 v0 + 0 align 8
  v2 = add v1, v1
  store v2, v0 + 0 align 8
  ret
}
";
    let m = parse_module(text).unwrap();
    let code = compile_all(&m, Target::host().baseline(), 0);
    let clears = |name: &str| code[m.find(name).unwrap().0 as usize].as_ref().unwrap().bytes.windows(3).filter(|w| *w == [0xc5, 0xf8, 0x77]).count();
    assert_eq!(["short", "calls_on_one_path", "has_vectors"].map(clears), [0, 1, 1]);
}

#[cfg(target_arch = "x86_64")]
#[test]
fn what_clears_vectors_says_so_and_a_function_without_vectors_clears_none() {
    let text = |how: &str| {
        format!(
            "func @leaf(v0: i64) sysv -> i64 noinline{how} {{
b0:
  v1 = add v0, v0
  ret v1
}}

func @calls(v0: i64) sysv -> i64 noinline{how} {{
b0:
  v1 = call @leaf(v0)
  v2 = add v1, v0
  ret v2
}}

func @enters(v0: i64) -> i64 noinline{how} {{
b0:
  v1 = call @leaf(v0)
  v2 = add v1, v0
  ret v2
}}
"
        )
    };
    let low = 0xffffu64 << 16;
    for (how, clears) in [("", true), (" scalar", false)] {
        let m = parse_module(&text(how)).unwrap();
        for (d, c) in m.decls.iter().zip(compile_all(&m, Target::host().baseline(), 0)) {
            let c = c.unwrap();
            let clears = clears && d.name != "leaf";
            assert_eq!(c.bytes.windows(3).any(|w| w == [0xc5, 0xf8, 0x77]), clears && d.name == "enters", "@{}{how}", d.name);
            assert_eq!(c.clobbers & low, if clears { low } else { 0 }, "@{}{how}", d.name);
        }
    }
}
