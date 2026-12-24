mod common;
use common::{Engine, Way, has_card, run_on};
use dream_interp::diff::check_native;
use dream_interp::fuzz::Case;
use dream_ir::FuncId;
use dream_ir::parse::parse_module;

fn agrees(text: &str) {
    let module = parse_module(text).unwrap();
    let case = Case { module, entry: FuncId(0), mem: (0..256u32).map(|k| (k * 37 + 11) as u8).collect() };
    for which in [Engine::Vulkan, Engine::Chrome, Engine::Metal] {
        if !has_card(which) {
            _ = run_on(which, &case.module, case.entry, &mut case.mem.clone(), Way::Optimized);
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
fn what_is_left_of_a_number_below_zero_is_below_zero() {
    agrees(
        "func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i32 v0 + 0 align 4
  v2 = iconst.i32 4095
  v3 = and v1, v2
  v4 = neg v3
  v5 = iconst.i32 -2816
  v6 = srem v4, v5
  v7 = iconst.i32 7
  v8 = srem v4, v7
  v9 = load.i32 v0 + 4 align 4
  v10 = iconst.i32 1
  v11 = or v9, v10
  v12 = srem v4, v11
  v13 = xor v6, v8
  v14 = zext.i64 v13
  v15 = zext.i64 v12
  v16 = iconst.i64 32
  v17 = shl v15, v16
  v18 = or v17, v14
  ret v18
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

#[test]
fn zero_divided_by_what_is_no_number_is_no_number() {
    for zero in ["0x0", "0x80000000"] {
        for by in ["0x7fc00000", "0x7f800000", "0xff800000", "0x0", "0x80000000", "0xc0a00000", "0x40a00000"] {
            agrees(&format!(
                "func @main(v0: ptr) -> i64 export {{
b0:
  v1 = fconst.f32 {by}
  store v1, v0 + 8 align 4
  v2 = load.i32 v0 + 0 align 4
  v3 = iconst.i32 0
  v4 = and v2, v3
  v5 = zext.i64 v4
  v6 = addr v0 + v5 * 1 + 8
  v7 = load.f32 v6 + 0 align 4
  v8 = fconst.f32 {zero}
  v9 = fdiv v8, v7
  v10 = bitcast.i32 v9
  v11 = fcmp.oeq v9, v9
  v12 = iconst.i32 7
  v13 = select v11, v10, v12
  v14 = zext.i64 v13
  ret v14
}}
"
            ));
        }
    }
}

#[test]
fn a_table_keeps_what_is_no_plain_number() {
    for at in 0..5 {
        agrees(&format!(
            "global $numbers align 4 x0000c07f0000807f000080ff0000008000006040

func @main(v0: ptr) -> i64 export {{
b0:
  v1 = iconst.i32 {at}
  store v1, v0 + 8 align 4
  v2 = load.i32 v0 + 0 align 4
  v3 = iconst.i32 0
  v4 = and v2, v3
  v5 = zext.i64 v4
  v6 = addr v0 + v5 * 1 + 8
  v7 = load.i32 v6 + 0 align 4
  v8 = zext.i64 v7
  v9 = global $numbers+0
  v10 = addr v9 + v8 * 4 + 0
  v11 = load.f32 v10 + 0 align 4
  store v11, v0 + 16 align 4
  v12 = iconst.i64 0
  ret v12
}}
"
        ));
    }
}

#[test]
fn a_loop_with_two_ways_out_runs_its_last_round() {
    agrees(
        "func @main(v0: ptr) export {
b0:
  v1 = load.i8 v0 + 0 align 1
  v2 = zext.i64 v1
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = fconst.f32 0x3f800000
  jump b1(v2)
b1(v6: i64):
  v7 = sub v6, v4
  v8 = addr v0 + v7 * 4 + 0
  store v5, v8 + 0 align 4
  v9 = cmp.ne v7, v4
  br v9, b2, b3
b2:
  v10 = cmp.ne v7, v3
  br v10, b1(v7), b3
b3:
  ret
}
",
    );
}

#[test]
fn bytes_back_and_words_forth_end_where_they_began() {
    agrees(
        "func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i8 v0 + 0 align 1
  v2 = zext.i64 v1
  v3 = iconst.i64 -1000
  v4 = mul v2, v3
  v5 = addr v0 + v2 * 1000 + 16
  v6 = addr v5 + v4 * 1 + 0
  v7 = load.i32 v6 + 0 align 4
  v8 = zext.i64 v7
  ret v8
}
",
    );
}

#[test]
fn a_long_search_that_ends_early_stays_a_loop() {
    agrees(
        "func @main(v0: ptr) -> i64 export {
b0:
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 42
  v4 = iconst.i64 114
  jump b1(v1)
b1(v14: i64):
  v15 = addr v0 + v14 * 1 + 0
  v16 = load.i8 v15 + 2 align 1
  v17 = iconst.i8 201
  v18 = cmp.eq v16, v17
  br v18, b4(v14), b2
b2:
  v19 = iconst.i8 203
  v20 = cmp.eq v16, v19
  br v20, b4(v4), b3
b3:
  v21 = add v14, v2
  v22 = cmp.ult v21, v3
  br v22, b1(v21), b4(v2)
b4(v23: i64):
  ret v23
}
",
    );
}

#[test]
fn the_greatest_and_the_least_floats_are_written_as_they_are() {
    for bits in ["0x7f7fffff", "0xff7fffff", "0x7f7ffffe", "0x800000", "0x80800000", "0x4e6e6b28", "0x38d1b717"] {
        agrees(&format!(
            "global $all align 4 x{table}00000000

func @main(v0: ptr) -> i64 export {{
b0:
  v1 = load.i32 v0 + 0 align 4
  v2 = iconst.i32 1
  v3 = and v1, v2
  v4 = cmp.eq v3, v2
  v5 = fconst.f32 {bits}
  v6 = fconst.f32 0x3f800000
  v7 = select v4, v5, v6
  v8 = bitcast.i32 v7
  v9 = zext.i64 v3
  v10 = global $all+0
  v11 = addr v10 + v9 * 4 + 0
  v12 = load.f32 v11 + 0 align 4
  v13 = bitcast.i32 v12
  v14 = zext.i64 v8
  v15 = zext.i64 v13
  v16 = iconst.i64 32
  v17 = shl v15, v16
  v18 = or v17, v14
  ret v18
}}
",
            table = u32::from_str_radix(&bits[2..], 16).unwrap().to_le_bytes().map(|b| format!("{b:02x}")).concat()
        ));
    }
}

#[test]
fn a_choice_between_a_smaller_and_a_larger_is_no_list_of_types() {
    agrees(
        "func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i32 v0 + 0 align 4
  v2 = load.i32 v0 + 4 align 4
  v3 = load.i32 v0 + 8 align 4
  v4 = cmp.ult v1, v2
  v5 = cmp.ugt v2, v3
  v6 = cmp.ugt v1, v3
  v7 = select v6, v4, v5
  v8 = select v6, v5, v4
  v9 = zext.i32 v7
  v10 = zext.i32 v8
  store v9, v0 + 16 align 4
  store v10, v0 + 20 align 4
  v11 = zext.i64 v9
  ret v11
}
",
    );
}

#[test]
fn a_count_that_starts_past_its_end_goes_round_through_nothing() {
    for (step, asks) in [(1, "ugt v2, v6"), (1, "uge v2, v6"), (2, "ugt v2, v6"), (1, "ult v6, v2")] {
        agrees(&format!(
            "func @main(v0: ptr) -> i64 export {{
b0:
  v1 = iconst.i32 -3
  v3 = iconst.i32 0
  v4 = iconst.i32 1
  v5 = iconst.i32 {step}
  v6 = iconst.i32 3
  jump b1(v1, v3)
b1(v2: i32, v7: i32):
  v8 = cmp.{asks}
  br v8, b2, b3
b2:
  v9 = add v2, v5
  v10 = add v7, v4
  store v2, v0 + 16 align 4
  jump b1(v9, v10)
b3:
  v11 = zext.i64 v7
  ret v11
}}
"
        ));
    }
}
