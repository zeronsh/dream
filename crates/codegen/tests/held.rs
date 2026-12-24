use dream_codegen::{Ctx, compile};
use dream_ir::parse::parse_module;
use dream_obj::Target;

const ONE: &str = "(v0: ptr) -> i64 {
b0:
  v5 = load.i64 v0 + 0 align 8
  v6 = call @other(v5)
  v7 = load.i64 v0 + 8 align 8
  v8 = add v6, v7
  ret v8
}";

const SUMS: [(&str, &str); 4] = [
    (
        "read on both sides",
        "(v0: ptr, v1: i64) -> i64 {
b0:
  v2 = iconst.i64 4
  v3 = shl v1, v2
  v4 = addr v0 + v3 * 1 + 0
  v5 = load.i64 v4 + 0 align 8
  v6 = call @other(v5)
  v7 = load.i64 v4 + 8 align 8
  v8 = add v6, v7
  ret v8
}",
    ),
    (
        "read behind the call",
        "(v0: ptr, v1: i64) -> i64 {
b0:
  v4 = addr v0 + v1 * 8 + 0
  v6 = call @other(v1)
  v7 = load.i64 v4 + 8 align 8
  v8 = add v6, v7
  ret v8
}",
    ),
    (
        "read on one way behind the call",
        "(v0: ptr, v1: i64) -> i64 {
b0:
  v4 = addr v0 + v1 * 8 + 0
  v6 = call @other(v1)
  v9 = iconst.i64 0
  v10 = cmp.eq v6, v9
  br v10, b1, b2(v6)
b1:
  v7 = load.i64 v4 + 8 align 8
  jump b2(v7)
b2(v8: i64):
  ret v8
}",
    ),
    (
        "read behind a call of each turn",
        "(v0: ptr, v1: i64) -> i64 {
b0:
  v4 = addr v0 + v1 * 8 + 0
  v2 = load.i64 v4 + 0 align 8
  jump b1
b1:
  v6 = call @other(v2)
  v7 = load.i64 v4 + 8 align 8
  v10 = cmp.eq v6, v7
  br v10, b1, b2
b2:
  ret v7
}",
    ),
];

fn frame(target: Target, body: &str) -> u32 {
    let m = parse_module(&format!("declare @other(i64) -> i64\nfunc @main{body}\n")).unwrap();
    let id = m.find("main").unwrap();
    compile(&m, id, m.bodies[id].as_ref().unwrap(), &Ctx { cpu: target.baseline(), check: true, target, ..Ctx::default() }).frame_size
}

#[test]
fn a_place_that_outlives_a_call_alone_takes_one_register_and_not_two() {
    for target in [Target::X64_LINUX, Target::A64_LINUX, Target::RV64_LINUX] {
        let one = frame(target, ONE);
        for (what, body) in SUMS {
            let more = if what.ends_with("turn") { 16 } else { 0 };
            assert!(frame(target, body) <= one + more, "{target:?}: {what}");
        }
    }
}
