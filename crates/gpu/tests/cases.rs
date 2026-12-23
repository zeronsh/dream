mod common;
use common::{Engine, Way, has_card, run_on};
use dream_interp::diff::check_native;
use dream_interp::fuzz::Case;
use dream_ir::FuncId;
use dream_ir::parse::parse_module;

fn agrees(text: &str) {
    let module = parse_module(text).unwrap();
    let case = Case { module, entry: FuncId(0), mem: (0..256u32).map(|k| (k * 37 + 11) as u8).collect() };
    for which in [Engine::Vulkan, Engine::Chrome] {
        if !has_card(which) {
            continue;
        }
        for way in [Way::Plain, Way::Optimized] {
            check_native(&case, &|m, f, mem| run_on(which, m, f, mem, way)).unwrap_or_else(|e| panic!("{which:?} {way:?}: {e}"));
        }
    }
}

#[test]
fn a_lane_of_a_mask_is_asked_for_its_own_bits() {
    agrees(
        "func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i8x16 v0 + 16 align 16
  v2 = vconst.i8x16 x00000000000000000000000000000000
  v3 = cmp.uge v1, v2
  v4 = vconst.i8x16 x0000000000000000000000ffffffffff
  v5 = andnot v3, v4
  v6 = vconst.i8x16 x3d7f10407f22008001017f8008017fe9
  v7 = select v5, v2, v6
  v8 = bitcast.i64x2 v7
  v9 = reduce.xor v8
  ret v9
}
",
    );
}

#[test]
fn a_float_past_the_words_becomes_the_nearest_word() {
    agrees(
        "func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i32 v0 + 0 align 4
  v2 = iconst.i32 1
  v3 = and v1, v2
  v4 = sitofp.f32 v3
  v5 = fconst.f32 0x4f800001
  v6 = fadd v4, v5
  v7 = fptosi.i32 v6
  v8 = fptoui.i32 v6
  v9 = zext.i64 v7
  v10 = zext.i64 v8
  v11 = iconst.i64 32
  v12 = shl v10, v11
  v13 = or v12, v9
  ret v13
}
",
    );
}
