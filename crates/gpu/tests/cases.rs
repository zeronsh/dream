mod common;
use common::{Engine, Way, elements_fill_words, has_card, run_on};
use dream_gpu::{Code, Target, Tongue, Vulkan};
use dream_interp::diff::check_native;
use dream_interp::fuzz::Case;
use dream_ir::FuncId;
use dream_ir::parse::parse_module;

fn agrees(text: &str) {
    let mut module = parse_module(text).unwrap();
    elements_fill_words(&mut module, FuncId(0), true);
    let case = Case { module, entry: FuncId(0), mem: (0..256u32).map(|k| (k * 37 + 11) as u8).collect() };
    for which in [Engine::Strict, Engine::Vulkan, Engine::Chrome, Engine::Metal] {
        if !has_card(which) {
            _ = run_on(which, &case.module, case.entry, &mut case.mem.clone(), Way::Optimized);
            continue;
        }
        for way in [Way::Plain, Way::Optimized] {
            check_native(&case, &|m, f, mem| run_on(which, m, f, mem, way)).unwrap_or_else(|e| panic!("{which:?} {way:?}: {e}"));
        }
    }
}

fn stands(text: &str, to: Tongue, way: Way, wanted: &[&str]) {
    let Code::Text(made) = common::written(text, &Target::Text(to), way) else { unreachable!() };
    if std::env::var_os("SHOW").is_some() {
        println!("{to:?} {way:?}\n{made}");
    }
    for part in wanted {
        assert!(made.contains(part), "{to:?} {way:?}: `{part}` is not in\n{made}");
    }
}

fn has_orders(text: &str, wanted: &[u32]) {
    let Code::Words(made) = common::written(text, &Target::Vulkan(Vulkan::default()), Way::Optimized) else { unreachable!() };
    let all: Vec<u32> = common::orders(&made).collect();
    for op in wanted {
        assert!(all.contains(op), "no order {op} in {all:?}");
    }
}

const BITCAST: u32 = 124;
const LOGICAL_AND: u32 = 167;
const U_LESS_EQUAL: u32 = 178;
const LABEL: u32 = 248;
const RETURN: u32 = 253;
const LOOP_MERGE: u32 = 246;
const SELECTION_MERGE: u32 = 247;
const BIT_FIELD_U_EXTRACT: u32 = 203;
const NEVER: &str = "(index == 4294967295u)";

#[test]
fn what_a_loop_gives_to_itself_is_read_at_the_end_of_the_turn() {
    agrees(common::names::GIVEN_ITSELF);
}

#[test]
fn the_least_that_a_loop_keeps_is_told_from_no_number() {
    let text = "func @main(v0: ptr) -> i64 export {
b0:
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  v3 = iconst.i32 8
  v4 = load.f32 v0 + 0 align 4
  jump b1(v1, v4)
b1(v5: i32, v6: f32):
  v7 = cmp.ult v5, v3
  br v7, b2, b5
b2:
  v8 = add v5, v2
  v9 = zext.i64 v5
  v10 = addr v0 + v9 * 4 + 0
  v11 = load.f32 v10 + 0 align 4
  v12 = fcmp.olt v11, v6
  br v12, b3, b4
b3:
  store v5, v0 + 68 align 4
  jump b1(v8, v11)
b4:
  store v5, v0 + 72 align 4
  jump b1(v8, v6)
b5:
  store v6, v0 + 64 align 4
  v13 = iconst.i64 0
  ret v13
}
";
    agrees(text);
    for way in [Way::Plain, Way::Optimized] {
        let Code::Words(made) = common::written(text, &Target::Vulkan(Vulkan::default()), way) else { unreachable!() };
        assert!(common::orders(&made).any(|o| o == U_LESS_EQUAL), "{way:?}");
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
fn a_clamped_sum_beside_other_bytes_leaves_them() {
    let text = "func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i8 v0 + 1 align 1
  v2 = load.i8 v0 + 2 align 1
  v3 = saddsat v1, v2
  v4 = ssubsat v2, v1
  store v3, v0 + 16 align 1
  store v4, v0 + 21 align 1
  v5 = load.i16 v0 + 4 align 2
  v6 = load.i16 v0 + 6 align 2
  v7 = saddsat v5, v6
  v8 = ssubsat v6, v5
  store v7, v0 + 24 align 2
  store v8, v0 + 34 align 2
  v9 = zext.i64 v7
  ret v9
}
";
    agrees(text);
    has_orders(text, &[BIT_FIELD_U_EXTRACT]);
}

#[test]
fn a_loop_ends_when_its_number_falls_past_zero() {
    let text = "func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i32 v0 + 0 align 4
  v2 = iconst.i32 7
  v3 = and v1, v2
  v4 = iconst.i32 -2147483645
  v5 = add v4, v3
  v6 = iconst.i32 0
  jump b1(v3, v6)
b1(v7: i32, v8: i32):
  v9 = iconst.i32 1000
  v10 = cmp.ult v7, v9
  br v10, b2, b3(v5, v8)
b2:
  v11 = add v8, v7
  v12 = iconst.i32 -2
  v13 = add v7, v12
  jump b1(v13, v11)
b3(v14: i32, v15: i32):
  v16 = iconst.i32 65533
  v17 = cmp.slt v14, v16
  br v17, b4, b5
b4:
  v18 = iconst.i32 3
  v19 = add v15, v18
  v20 = iconst.i32 -2
  v21 = add v14, v20
  jump b3(v21, v19)
b5:
  v22 = zext.i64 v15
  v23 = zext.i64 v14
  v24 = iconst.i64 32
  v25 = shl v23, v24
  v26 = or v25, v22
  ret v26
}
";
    agrees(text);
    for way in [Way::Plain, Way::Optimized] {
        stands(text, Tongue::Metal, way, &["if (int(", ") >= 0) | (index"]);
        stands(text, Tongue::Wgsl, way, &["if (i32(", ") >= 0i) | (index"]);
    }
}

#[test]
fn a_loop_that_falls_by_steps_ends_below_its_step() {
    agrees(
        "func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i32 v0 + 0 align 4
  v2 = iconst.i32 7
  v3 = and v1, v2
  v4 = iconst.i32 0
  jump b1(v3, v4)
b1(v5: i32, v6: i32):
  v7 = iconst.i32 -3
  v8 = add v5, v7
  v9 = add v6, v1
  v10 = iconst.i32 -4
  v11 = cmp.sgt v8, v10
  br v11, b1(v8, v9), b2
b2:
  v12 = zext.i64 v9
  ret v12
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
fn a_known_array_moves_within_itself() {
    let text = "global $t0 align 16 writable x277e2bd0c8925cafbdc66aae87b423c72675c7c75b750886b45270ff86fab8b6c43fb2d9840bbe28c642d9d4c9369d733ae270c1836822d78f874ac37319fc04

func @main(v0: ptr) -> i64 export {
b0:
  v1 = global $t0+0
  v2 = iconst.i64 59
  v3 = addr v1 + 5
  memmove v3, v1, v2 align 1
  v4 = iconst.i64 6
  v5 = memcmp v1, v0, v4
  v6 = iconst.i32 0
  v7 = cmp.sgt v5, v6
  check.assert v7
  v8 = iconst.i64 16
  memcopy v0, v1, v8 align 1
  v9 = iconst.i64 0
  ret v9
}
";
    agrees(text);
    for way in [Way::Plain, Way::Optimized] {
        stands(text, Tongue::Metal, way, &[&format!("| {NEVER}")]);
        stands(text, Tongue::Wgsl, way, &[&format!("if {NEVER} {{ break; }}")]);
    }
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

const STEP_OF_NOTHING: &str = "func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i32 v0 + 200 align 4
  v2 = iconst.i32 WIDTH
  v3 = and v1, v2
  v4 = load.i32 v0 + 204 align 4
  v5 = iconst.i32 AT
  v6 = and v4, v5
  v7 = fconst.f32 0x3f000000
  v8 = fconst.f32 0x0
  CHECK
b1:
  v10 = uitofp.f32 v3
  v11 = uitofp.f32 v6
  v12 = fdiv v7, v10
  v13 = fmul v12, v8
  v14 = fadd v11, v7
  v15 = fdiv v14, v10
  v16 = fadd v15, v13
  store v16, v0 + 12 align 4
  v17 = fcmp.oeq v16, v16
  v18 = zext.i64 v17
  ret v18
b2:
  v19 = iconst.i64 7
  ret v19
}
";

#[test]
fn a_step_of_nothing_is_left_out_where_the_width_is_no_zero() {
    let of = |width: &str, at: &str, check: &str| STEP_OF_NOTHING.replace("WIDTH", width).replace("AT", at).replace("CHECK", check);
    let outside = "v9 = cmp.ule v3, v6\n  br v9, b2, b1";
    let inside = "v9 = cmp.ult v6, v3\n  br v9, b1, b2";
    let wrong = "v9 = cmp.ule v3, v6\n  br v9, b1, b2";
    let unasked = "jump b1";
    for (width, at) in [("63", "31"), ("0", "0"), ("0", "31"), ("63", "0")] {
        for check in [outside, inside, wrong, unasked] {
            agrees(&of(width, at, check));
        }
    }
    let takes = |check: &str| {
        let Code::Text(made) = common::written(&of("63", "31", check), &Target::Text(Tongue::Metal), Way::Optimized) else { unreachable!() };
        made.contains("* 0.0f")
    };
    assert_eq!([outside, inside, wrong, unasked].map(takes), [false, false, true, true]);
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
fn what_is_no_number_is_equal_to_nothing() {
    for cc in ["oeq", "une", "olt", "ole", "ogt", "oge"] {
        for x in ["0x7fc00000", "0x0", "0x40a00000"] {
            for ways in ["b2(v1), b1", "b1, b2(v1)"] {
                agrees(&format!(
                    "func @main(v0: ptr) -> i64 export {{
b0:
  v1 = iconst.i32 {x}
  store v1, v0 + 8 align 4
  store v1, v0 + 12 align 4
  v2 = load.i32 v0 + 0 align 4
  v3 = iconst.i32 1
  v4 = and v2, v3
  v5 = zext.i64 v4
  v6 = addr v0 + v5 * 4 + 8
  v7 = load.f32 v6 + 0 align 4
  v8 = fconst.f32 0x0
  v9 = fcmp.{cc} v7, v8
  br v9, {ways}
b1:
  v10 = iconst.i32 7
  store v10, v0 + 16 align 4
  jump b2(v10)
b2(v11: i32):
  v12 = iconst.i32 3
  v13 = iconst.i32 5
  v14 = select v9, v12, v13
  v15 = mul v11, v14
  v16 = zext.i64 v15
  ret v16
}}
"
                ));
            }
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

const FAILS_INSIDE: &str = "func @main(v0: ptr) -> i64 export {
b0:
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 6
  v4 = load.i8 v0 + 1 align 1
  v5 = zext.i64 v4
  v6 = iconst.i64 OFTEN
  jump b9(v1, v1)
b9(v40: i64, v41: i64):
  jump b1(v1, v41)
b1(v10: i64, v11: i64):
  jump b2(v10, v11)
b2(v12: i64, v13: i64):
  v14 = cmp.ugt v13, v6
  br v14, b7, b3
b3:
  v15 = addr v0 + v12 * 1 + 2
  v16 = load.i8 v15 + 0 align 1
  v17 = zext.i64 v16
  v18 = add v13, v17
  v19 = add v12, v2
  store v16, v15 + 100 align 1
  v20 = and v17, v3
  v21 = cmp.eq v20, v1
  br v21, b4, b5
b4:
  v22 = cmp.ugt v18, v6
  br v22, b6(v19), b2(v19, v18)
b5:
  v23 = cmp.ult v19, v5
  br v23, b2(v19, v18), b6(v17)
b6(v24: i64):
  v25 = add v10, v2
  v26 = add v24, v18
  v27 = cmp.ult v25, v3
  br v27, b1(v25, v26), b8
b7:
  trap.bounds
b8:
  v42 = add v40, v2
  v43 = cmp.ult v42, v3
  br v43, b9(v42, v26), b10
b10:
  ret v26
}
";

#[test]
fn loops_in_a_loop_that_fail_are_left_at_their_end() {
    let in_three = |often: &str| FAILS_INSIDE.replace("OFTEN", often);
    let in_two = |often: &str| in_three(often).replace("br v43, b9(v42, v26), b10", "jump b10");
    for often in ["250", "900", "4000", "100000"] {
        agrees(&in_three(often));
        agrees(&in_two(often));
    }
    let left_at_once = |text: String| {
        let Code::Words(made) = common::written(&text, &Target::Vulkan(Vulkan::default()), Way::Optimized) else { unreachable!() };
        let (mut ends, mut most, mut at) = (vec![], 0, 5);
        while at < made.len() {
            match made[at] & 0xffff {
                LABEL => ends.retain(|e| *e != made[at + 1]),
                LOOP_MERGE => ends.push(made[at + 1]),
                RETURN => most = most.max(ends.len()),
                _ => {}
            }
            at += (made[at] >> 16) as usize;
        }
        most
    };
    assert_eq!((left_at_once(in_three("900")), left_at_once(in_two("900"))), (1, 2), "rays that bounce through a tree are left at one place, a single walk through a tree returns where it fails");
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
        let text = format!(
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
        );
        agrees(&text);
        if step == 1 {
            for to in [Tongue::Metal, Tongue::Wgsl] {
                stands(&text, to, Way::Plain, &["== 0u)"]);
            }
        }
    }
}

#[test]
fn the_upper_half_of_a_number_is_divided_as_a_whole() {
    let halves = [
        "  v9 = iconst.i32 16\n  v10 = lshr v4, v9\n",
        "  v9 = iconst.i32 16\n  v10 = ashr v4, v9\n",
        "  v5 = zext.i64 v4\n  v6 = iconst.i64 77777\n  v7 = mul v5, v6\n  v8 = iconst.i64 32\n  v9 = lshr v7, v8\n  v10 = trunc.i32 v9\n",
    ];
    for half in halves {
        for op in ["udiv", "urem", "sdiv", "srem"] {
            for by in [3, 6, 7, 11, 100, 641, 65521, 65537, -7] {
                let text = format!(
                    "func @main(v0: ptr) -> i64 export {{
b0:
  v41 = load.i32 v0 + 0 align 4
  v42 = iconst.i32 7
  v43 = and v41, v42
  v44 = zext.i64 v43
  v45 = addr v0 + v44 * 4 + 128
  v1 = load.i32 v45 + 0 align 4
  v2 = iconst.i32 -1640531527
  v3 = iconst.i32 1
  v40 = or v1, v3
  v4 = mul v40, v2
{half}  v11 = iconst.i32 {by}
  v12 = {op} v10, v11
  v13 = zext.i64 v12
  ret v13
}}
"
                );
                agrees(&text);
                if by == 3 && !half.contains("mul") {
                    let own = if op.ends_with("rem") { "rest(" } else { "quotient(" };
                    stands(&text, Tongue::Metal, Way::Optimized, &[own]);
                    stands(&text, Tongue::Wgsl, Way::Optimized, &[&format!("+ select(0u, 1u, {NEVER}))")]);
                }
            }
            agrees(&format!(
                "func @main(v0: ptr) -> i64 export {{
b0:
  v41 = load.i32 v0 + 0 align 4
  v42 = iconst.i32 7
  v43 = and v41, v42
  v44 = zext.i64 v43
  v45 = addr v0 + v44 * 4 + 128
  v1 = load.i32 v45 + 0 align 4
  v2 = iconst.i32 -1640531527
  v3 = iconst.i32 1
  v40 = or v1, v3
  v4 = mul v40, v2
{half}  v11 = iconst.i32 3
  v12 = iconst.i32 0
  jump b1(v11, v12)
b1(v13: i32, v14: i32):
  v15 = {op} v10, v13
  v16 = add v14, v15
  v17 = add v13, v3
  v18 = iconst.i32 7
  v19 = cmp.ult v17, v18
  br v19, b1(v17, v16), b2
b2:
  v20 = zext.i64 v16
  ret v20
}}
"
            ));
        }
    }
}

#[test]
fn a_loop_reads_what_its_last_round_wrote() {
    for (rounds, many) in [(2, 13), (3, 5), (16, 13)] {
        let text = format!(
            "func @main(v0: ptr) export {{
b0:
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 {rounds}
  v4 = iconst.i64 {many}
  v5 = iconst.i32 1
  jump b1(v1)
b1(v6: i64):
  v7 = cmp.ult v6, v3
  br v7, b2(v1), b4
b2(v8: i64):
  v9 = addr v0 + v8 * 4 + 128
  v10 = load.i32 v9 + 0 align 4
  v11 = add v10, v5
  store v11, v9 + 0 align 4
  v12 = add v8, v2
  v13 = cmp.ult v12, v4
  br v13, b2(v12), b3
b3:
  v14 = add v6, v2
  jump b1(v14)
b4:
  ret
}}
"
        );
        agrees(&text);
        stands(&text, Tongue::Metal, Way::Plain, &["((device volatile ", &format!("| {NEVER}")]);
        stands(&text, Tongue::Wgsl, Way::Plain, &[&format!("+ select(0u, 1u, {NEVER})]"), &format!("| {NEVER}")]);
    }
}

#[test]
fn words_and_bytes_at_one_place_keep_their_order() {
    agrees(
        "func @main(v0: ptr) export {
b0:
  v1 = iconst.i32 1
  store v1, v0 + 128 align 2
  store v1, v0 + 130 align 2
  store v1, v0 + 132 align 2
  store v1, v0 + 134 align 2
  store v1, v0 + 136 align 2
  ret
}
",
    );
    agrees(
        "func @main(v0: ptr) -> i64 export {
b0:
  v1 = iconst.i32 1
  v2 = load.i32 v0 + 144 align 4
  store v1, v0 + 150 align 2
  v3 = load.i32 v0 + 148 align 4
  store v1, v0 + 154 align 2
  v4 = load.i32 v0 + 152 align 4
  v5 = xor v2, v3
  v6 = iconst.i32 3
  v7 = mul v4, v6
  v8 = xor v5, v7
  v9 = zext.i64 v8
  ret v9
}
",
    );
}

#[test]
fn a_long_array_keeps_what_is_written_after_it_was_filled() {
    for first in [0, 64] {
        let text = format!(
            "func @main(v0: ptr) -> i64 export {{
  slot s0 160 align 16
b0:
  v1 = slotaddr s0
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 40
  v5 = iconst.i32 7
  jump b1(v2)
b1(v6: i64):
  v7 = addr v1 + v6 * 4 + 0
  store v5, v7 + 0 align 4
  v8 = add v6, v3
  v9 = cmp.ult v8, v4
  br v9, b1(v8), b2
b2:
  v10 = load.i32 v0 + 200 align 4
  v11 = load.i32 v0 + 204 align 4
  store v10, v1 + {first} align 4
  store v11, v1 + {} align 4
  v12 = load.i32 v0 + 208 align 4
  v13 = zext.i64 v12
  v14 = iconst.i64 1
  v15 = and v13, v14
  v16 = addr v1 + v15 * 4 + {first}
  v17 = load.i64 v16 + 0 align 4
  ret v17
}}
",
            first + 4
        );
        agrees(&text);
        for way in [Way::Plain, Way::Optimized] {
            stands(&text, Tongue::Metal, way, &["((thread volatile uint*)s0)["]);
            stands(&text, Tongue::Wgsl, way, &[&format!("u + select(0u, 1u, {NEVER})] =")]);
        }
    }
}

#[test]
fn a_row_is_counted_by_itself_where_its_column_stays_inside() {
    let text = |row: &str, at: i32, mask: i32| {
        format!(
            "func @main(v0: ptr) -> i64 export {{
b0:
  v1 = load.i32 v0 + 0 align 4
  v2 = iconst.i32 3
  v3 = and v1, v2
  v4 = zext.i64 v3
  v5 = load.i64 v0 + 8 align 8
  v6 = iconst.i64 2
  v7 = and v5, v6
  v8 = sub v4, v7
  v9 = addr v0 + {row} * 32 + {at}
  v10 = load.i32 v0 + 4 align 4
  v11 = iconst.i32 {mask}
  v12 = and v10, v11
  v13 = zext.i64 v12
  v14 = addr v9 + v13 * 4 + 4
  v15 = load.i32 v14 + 0 align 4
  v16 = zext.i64 v15
  ret v16
}}
"
        )
    };
    let sure = text("v4", 0, 6);
    agrees(&sure);
    for way in [Way::Plain, Way::Optimized] {
        stands(&sure, Tongue::Metal, way, &["(((device uint (*)[8])b0)[", "] + 1)["]);
        for other in [text("v8", 64, 6), text("v4", 0, 7), text("v4", 32, 6)] {
            agrees(&other);
            let Code::Text(made) = common::written(&other, &Target::Text(Tongue::Metal), way) else { unreachable!() };
            assert!(!made.contains("(*)["), "{made}");
        }
    }
}

#[test]
fn numbers_that_go_round_are_read_after_their_loop() {
    let text = "func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i64 v0 + 200 align 8
  v2 = load.i64 v0 + 208 align 8
  v3 = load.i64 v0 + 216 align 8
  v4 = iconst.i64 70
  v5 = iconst.i64 0
  v6 = iconst.i64 1
  jump b1(v4, v1, v2, v3)
b1(v7: i64, v8: i64, v9: i64, v10: i64):
  v11 = cmp.ugt v7, v5
  br v11, b2, b3
b2:
  v12 = sub v7, v6
  jump b1(v12, v9, v10, v8)
b3:
  v13 = iconst.i64 3
  v14 = mul v9, v13
  v15 = xor v14, v8
  ret v15
}
";
    agrees(text);
    for way in [Way::Plain, Way::Optimized] {
        stands(text, Tongue::Metal, way, &[&format!("| {NEVER}")]);
        stands(text, Tongue::Wgsl, way, &[NEVER]);
    }
}

#[test]
fn many_ways_out_of_blocks_in_each_other_stand_side_by_side() {
    let (ways, asked) = (64u32, 127u32);
    for seed in 0..2u32 {
        let mut text = format!("func @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.i32 v0 + 0 align 4\n  v2 = iconst.i32 {seed}\n  v3 = iconst.i32 1103515245\n  v4 = iconst.i32 12345\n  v5 = iconst.i32 0\n  v6 = iconst.i32 1073741824\n  v7 = xor v1, v2\n  jump b1(v7)\n");
        let to = |k: u32, v: u32| if k > asked { format!("b{}(v{v})", 1000 + k * 37 % ways) } else { format!("b{k}(v{v})") };
        for b in 1..=asked {
            let v = 100 + 10 * b;
            text += &format!("b{b}(v{v}: i32):\n  v{} = mul v{v}, v3\n  v{} = add v{}, v4\n  v{} = and v{}, v6\n  v{} = cmp.ne v{}, v5\n  br v{}, {}, {}\n", v + 1, v + 2, v + 1, v + 3, v + 2, v + 4, v + 3, v + 4, to(2 * b, v + 2), to(2 * b + 1, v + 2));
        }
        for k in 0..ways {
            let v = 5000 + 10 * k;
            text += &format!("b{}(v{v}: i32):\n  v{} = iconst.i32 {}\n  v{} = mul v{v}, v{}\n  v{} = xor v{}, v{}\n", 1000 + k, v + 1, 2 * k + 3, v + 2, v + 1, v + 3, v + 2, v + 1);
            text += &if k + 1 == ways { format!("  v{} = zext.i64 v{}\n  ret v{}\n", v + 4, v + 3, v + 4) } else { format!("  jump b{}(v{})\n", 1001 + k, v + 3) };
        }
        agrees(&(text + "}\n"));
    }
}

#[test]
fn a_loop_with_many_ways_out_is_not_nested_in_itself() {
    agrees(
        "func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i32 v0 + 0 align 4
  v2 = load.i32 v0 + 4 align 4
  v3 = iconst.i32 0
  v4 = iconst.i32 1
  v5 = iconst.i32 60
  v6 = iconst.i32 2147483647
  jump b1(v3)
b1(v7: i32):
  v8 = cmp.ult v7, v1
  br v8, b2, b5(v7)
b2:
  v9 = zext.i64 v7
  v10 = addr v0 + v9 * 4 + 0
  store v7, v10 + 8 align 4
  v11 = cmp.ult v7, v2
  br v11, b3, b5(v5)
b3:
  v12 = load.i32 v10 + 12 align 4
  v13 = and v12, v6
  v14 = cmp.ule v13, v6
  check.assert v14
  v15 = ck.uadd v7, v4
  v16 = and v12, v4
  v17 = cmp.ne v16, v4
  v18 = cmp.eq v12, v6
  check.assert v17
  v19 = cmp.ult v15, v5
  br v19, b1(v15), b5(v12)
b5(v20: i32):
  v21 = zext.i64 v20
  ret v21
}
",
    );
}

#[test]
fn the_least_number_is_taken_away_as_it_is() {
    agrees(
        "func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i64 v0 + 0 align 8
  v2 = load.i64 v0 + 8 align 8
  v3 = iconst.i64 -9223372036854775808
  v4 = iconst.i64 3
  v5 = sub v1, v2
  store v5, v0 + 16 align 8
  v6 = add v5, v3
  v7 = cmp.ult v6, v4
  check.bounds v7
  store v6, v0 + 24 align 8
  ret v6
}
",
    );
}

#[test]
fn a_float_that_is_known_and_past_the_words_becomes_the_nearest_word() {
    for most in ["0x4f000347", "0x4f800001", "0x7f7fffff"] {
        for op in ["fptosi", "fptoui"] {
            let text = format!(
                "func @main(v0: ptr) -> i64 export {{
b0:
  v11 = load.i32 v0 + 0 align 4
  v12 = iconst.i32 7
  v13 = and v11, v12
  v14 = zext.i64 v13
  v15 = addr v0 + v14 * 4 + 64
  v1 = load.i32 v15 + 0 align 4
  v2 = iconst.i32 1065353215
  v3 = and v1, v2
  v4 = bitcast.f32 v3
  v5 = fconst.f32 0x3f800000
  v6 = fmin v4, v5
  v7 = fconst.f32 {most}
  v16 = fcmp.ogt v7, v6
  v8 = select v16, v7, v6
  v9 = {op}.i32 v8
  v10 = zext.i64 v9
  ret v10
}}
"
            );
            agrees(&text);
            if op == "fptosi" || most != "0x4f000347" {
                stands(&text, Tongue::Metal, Way::Optimized, &[&format!(" + float{NEVER}")]);
            }
        }
    }
}

#[test]
fn a_loop_that_is_the_same_for_all_runs_keeps_each_of_three_choices() {
    let text = "func @main(v0: ptr) -> i64 export {
b0:
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  v3 = iconst.i32 3
  v4 = iconst.i32 5
  v5 = iconst.i32 31
  v6 = iconst.i32 15
  v24 = iconst.i32 4
  v26 = iconst.i32 7
  jump b1(v1, v1)
b1(v7: i32, v8: i32):
  v9 = zext.i64 v7
  v10 = addr v0 + v9 * 4 + 0
  v11 = load.i32 v10 + 0 align 4
  v28 = lshr v11, v24
  v12 = and v28, v26
  v13 = cmp.eq v12, v1
  br v13, b5, b2
b2:
  v14 = cmp.eq v12, v2
  br v14, b6, b3
b3:
  v15 = cmp.eq v12, v3
  br v15, b5, b9
b9:
  v25 = cmp.eq v12, v24
  br v25, b6, b4
b4:
  v16 = load.i32 v10 + 64 align 4
  jump b7(v16)
b5:
  v27 = load.i32 v10 + 100 align 4
  jump b7(v27)
b6:
  v17 = load.i32 v10 + 128 align 4
  jump b7(v17)
b7(v18: i32):
  v19 = mul v8, v5
  v20 = add v19, v18
  v21 = add v7, v2
  v22 = cmp.ult v21, v6
  br v22, b1(v21, v20), b8
b8:
  v23 = zext.i64 v20
  ret v23
}
";
    agrees(text);
    for way in [Way::Plain, Way::Optimized] {
        stands(text, Tongue::Metal, way, &[&format!("| {NEVER}")]);
        stands(text, Tongue::Wgsl, way, &[&format!("if {NEVER} {{ break; }}")]);
    }
}

#[test]
fn a_byte_beside_a_number_that_all_runs_change_is_read_by_a_sum() {
    let text = "func @main(v0: ptr) -> i64 export {
b0:
  v1 = iconst.i32 5
  v2 = armw.add v0, v1 relaxed
  v3 = addr v0 + 4
  v4 = load.i8 v3 + 0 align 1
  store v4, v0 + 13 align 1
  v5 = zext.i64 v4
  ret v5
}
";
    agrees(text);
    stands(text, Tongue::Metal, Way::Optimized, &[&format!("+ uint{NEVER}) & (")]);
}

#[test]
fn a_store_waits_for_the_checks_behind_it() {
    let text = "func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i8 v0 + 1 align 1
  v2 = load.i8 v0 + 2 align 1
  store v1, v0 + 16 align 1
  v3 = ck.sadd v1, v2
  store v3, v0 + 21 align 1
  v4 = zext.i64 v3
  ret v4
}
";
    agrees(text);
    for way in [Way::Plain, Way::Optimized] {
        stands(text, Tongue::Metal, way, &["return;\n  }\n  ((device uchar*)b0)[16u] ="]);
    }
}

#[test]
fn a_choice_of_the_larger_float_is_told_apart_from_a_max() {
    let text = "func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.f32 v0 + 0 align 4
  v2 = load.f32 v0 + 4 align 4
  v3 = fcmp.ogt v1, v2
  v4 = select v3, v1, v2
  store v4, v0 + 8 align 4
  v5 = iconst.i64 0
  ret v5
}
";
    agrees(text);
    has_orders(text, &[BITCAST, U_LESS_EQUAL, LOGICAL_AND]);
}

#[test]
fn a_loop_that_begins_at_the_last_number_goes_round_past_it() {
    let start = "func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i8 v0 + 228 align 1
  v2 = sext.i32 v1
  v3 = iconst.i32 1
  v4 = iconst.i32 2
  jump b1(v2)
b1(v5: i32):
";
    let last = "  v6 = add v5, v3
  v7 = cmp.ult v6, v4
  br v7, b1(v6), b2(v6)
b2(v8: i32):
  v9 = zext.i64 v8
  ret v9
}
";
    agrees(&format!("{start}{last}"));
    let and_asks = "  v10 = iconst.i32 0
  v11 = cmp.ne v5, v10
  check.assert v11
";
    agrees(&format!("{start}{and_asks}{last}"));
}

#[test]
fn an_element_is_not_read_as_a_whole_before_a_part_of_it_is_written() {
    agrees(
        "func @main(v0: ptr) export {
b0:
  v1 = load.i64 v0 + 0 align 8
  v2 = addr v0 + 192
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = cmp.slt v3, v1
  v6 = zext.i64 v5
  v7 = shl v6, v4
  jump b1(v3)
b1(v8: i64):
  v9 = iconst.i64 3
  v10 = cmp.ult v8, v9
  br v10, b2, b6
b2:
  v11 = cmp.ult v3, v7
  br v11, b3, b5
b3:
  jump b4(v3)
b4(v12: i64):
  v13 = sub v7, v12
  v14 = sub v13, v4
  v15 = addr v2 + v14 * 4 + 0
  v16 = load.f32 v15 + 0 align 4
  store v16, v2 + 0 align 4
  v17 = ck.uadd v12, v4
  v18 = cmp.ult v17, v7
  br v18, b4(v17), b5
b5:
  v19 = add v8, v4
  jump b1(v19)
b6:
  ret
}
",
    );
}

fn functions_of_the_library(text: &str) -> Vec<u32> {
    let Code::Words(made) = common::written(text, &Target::Vulkan(Vulkan::default()), Way::Optimized) else { unreachable!() };
    let (mut at, mut all) = (5, vec![]);
    while at < made.len() {
        if made[at] & 0xffff == 12 {
            all.push(made[at + 4]);
        }
        at += (made[at] >> 16) as usize;
    }
    all
}

#[test]
fn a_number_is_kept_between_two_bounds_at_once_only_in_the_order_that_means_it() {
    const N_CLAMP: u32 = 81;
    let numbers = [f32::NAN, f32::INFINITY, f32::NEG_INFINITY, 0.0, 1.0, 2.5, 7.0, -7.0];
    let ways = [("fmax", 1.0f32, "fmin", 3.0f32, true), ("fmax", 2.0, "fmin", 2.0, true), ("fmin", 3.0, "fmax", 1.0, false), ("fmax", 3.0, "fmin", 1.0, false)];
    let table: String = numbers.iter().flat_map(|x| x.to_bits().to_le_bytes()).map(|b| format!("{b:02x}")).collect();
    let program = |ways: &[(&str, f32, &str, f32, bool)]| {
        let mut text = format!("global $all align 4 x{table}\n\nfunc @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.i32 v0 + 0 align 4\n  v2 = iconst.i32 7\n  v3 = and v1, v2\n  v4 = global $all+0\n");
        let mut v = 5;
        let mut to = 8;
        for k in 0..numbers.len() {
            text += &format!("  v{} = iconst.i32 {k}\n  v{} = xor v3, v{}\n  v{} = zext.i64 v{}\n  v{} = addr v4 + v{} * 4 + 0\n  v{} = load.f32 v{} + 0 align 4\n", v, v + 1, v, v + 2, v + 1, v + 3, v + 2, v + 4, v + 3);
            let x = v + 4;
            v += 5;
            for (first, one, second, other, _) in ways {
                text += &format!("  v{} = fconst.f32 {:#x}\n  v{} = {first} v{x}, v{v}\n  v{} = fconst.f32 {:#x}\n  v{} = {second} v{}, v{}\n  store v{}, v0 + {to} align 4\n", v, one.to_bits(), v + 1, v + 2, other.to_bits(), v + 3, v + 1, v + 2, v + 3);
                v += 4;
                to += 4;
            }
        }
        text + &format!("  v{v} = iconst.i64 0\n  ret v{v}\n}}\n")
    };
    for way in &ways {
        let all = functions_of_the_library(&program(&[*way]));
        assert_eq!(all.contains(&N_CLAMP), way.4, "{way:?}: {all:?}");
    }
    agrees(&program(&ways));
}

#[test]
fn a_store_in_a_loop_that_counts_in_bytes_is_written_for_every_card() {
    let text = "
func @main(v0: ptr) -> i64 export {
b0:
  v1 = fconst.f32 0x0
  v2 = iconst.i8 0
  jump b1(v2)
b1(v3: i8):
  v4 = iconst.i8 -1
  v5 = cmp.ult v3, v4
  check.bounds v5
  store v1, v0 + 488 align 4
  v6 = iconst.i8 3
  v7 = ck.uadd v3, v6
  jump b1(v7)
}
";
    for way in [Way::Plain, Way::Optimized] {
        for to in [Target::Vulkan(Vulkan::default()), Target::Direct { exact: true }, Target::Direct { exact: false }, Target::Text(Tongue::Metal), Target::Text(Tongue::Wgsl)] {
            common::written(text, &to, way);
        }
    }
}

#[test]
fn a_number_held_between_nothing_and_one_and_one_through_a_root_are_one_order_each() {
    const SQRT: u32 = 31;
    const N_MAX: u32 = 80;
    const N_CLAMP: u32 = 81;
    let program = |to: &str, numbers: [f32; 4], k: u32| {
        let table: String = numbers.iter().flat_map(|x| x.to_bits().to_le_bytes()).map(|b| format!("{b:02x}")).collect();
        format!(
            "global $all align 4 x{table}

func @main(v0: ptr) -> i64 export {{
b0:
  v20 = load.i32 v0 + 0 align 4
  v21 = iconst.i32 3
  v22 = and v20, v21
  v23 = iconst.i32 {k}
  v24 = xor v22, v23
  v25 = zext.i64 v24
  v26 = global $all+0
  v27 = addr v26 + v25 * 4 + 0
  v1 = load.f32 v27 + 0 align 4
  v2 = fconst.f32 0x0
  v3 = fconst.f32 0x3f800000
{to}  v10 = iconst.i64 0
  ret v10
}}

declare @gpu.max(f32, f32) -> f32 pure
declare @gpu.min(f32, f32) -> f32 pure
"
        )
    };
    let held = "  v4 = call @gpu.max(v1, v2)\n  v5 = call @gpu.min(v4, v3)\n  store v5, v0 + 8 align 4\n";
    let kept = "  v4 = call @gpu.max(v1, v2)\n  v5 = call @gpu.min(v4, v3)\n  store v5, v0 + 8 align 4\n  store v4, v0 + 12 align 4\n";
    let root = "  v4 = fsqrt v1\n  v5 = fdiv v3, v4\n  store v5, v0 + 8 align 4\n";
    let both = "  v4 = fsqrt v1\n  v5 = fdiv v3, v4\n  store v5, v0 + 8 align 4\n  store v4, v0 + 12 align 4\n";
    let odd = [f32::NAN, f32::INFINITY, f32::NEG_INFINITY, -0.0];
    let plain = [0.25, 1.0, 7.0, -7.0];
    let squares = [0.25, 1.0, 4.0, 16.0];
    for (to, numbers, orders, word) in [(held, odd, vec![N_CLAMP], "precise::saturate("), (kept, odd, vec![N_MAX, N_CLAMP], "min("), (root, squares, vec![SQRT], "rsqrt("), (both, squares, vec![SQRT], "sqrt(")] {
        let text = program(to, numbers, 0);
        stands(&text, Tongue::Metal, Way::Optimized, &[word]);
        assert_eq!(functions_of_the_library(&text), orders, "{text}");
    }
    let Code::Text(made) = common::written(&program(both, squares, 0), &Target::Text(Tongue::Metal), Way::Optimized) else { unreachable!() };
    assert!(!made.contains("rsqrt("), "{made}");
    let within = |x: f32| x.max(0.0).min(1.0);
    for which in [Engine::Strict, Engine::Vulkan, Engine::Metal].into_iter().filter(|w| has_card(*w)) {
        for k in 0..4u32 {
            for (to, numbers, wanted) in [(held, odd, &within as &dyn Fn(f32) -> f32), (held, plain, &within), (kept, odd, &within), (kept, plain, &within), (root, squares, &|x| 1.0 / x.sqrt())] {
                let mut module = parse_module(&program(to, numbers, k)).unwrap();
                elements_fill_words(&mut module, FuncId(0), true);
                let mut mem = vec![0u8; 256];
                let ended = run_on(which, &module, FuncId(0), &mut mem, Way::Optimized);
                let found = f32::from_le_bytes(mem[8..12].try_into().unwrap());
                assert!(matches!(ended, dream_interp::diff::Native::Returned(0)) && found == wanted(numbers[k as usize]), "{which:?}: {found} of {}\n{to}", numbers[k as usize]);
            }
        }
    }
}

#[test]
fn a_loop_over_a_part_of_a_list_counts_the_places_themselves() {
    let program = |turn: &str| {
        format!(
            "
func @main(v0: ptr) -> i64 export {{
b0:
  v1 = load.i32 v0 + 192 align 4
  v2 = load.i32 v0 + 196 align 4
  v3 = iconst.i32 7
  v4 = and v1, v3
  v5 = and v2, v3
  v6 = iconst.i32 0
  v7 = cmp.ne v5, v6
  br v7, b1, b3(v6)
b1:
  jump b2(v6, v6)
b2(v10: i32, v11: i32):
  v12 = add v4, v10
  v13 = zext.i64 v12
  v14 = addr v0 + v13 * 4 + 0
  v15 = load.i32 v14 + 0 align 4
{turn}  v18 = iconst.i32 1
  v19 = add v10, v18
  v20 = cmp.ult v19, v5
  br v20, b2(v19, v16), b3(v16)
b3(v21: i32):
  store v21, v0 + 8 align 4
  v22 = iconst.i64 0
  ret v22
}}
"
        )
    };
    let simple = program("  v16 = xor v11, v15\n");
    let reads_its_number = program("  v17 = mul v10, v15\n  v16 = xor v11, v17\n");
    for (text, sums) in [(&simple, 1), (&reads_its_number, 2)] {
        let Code::Text(made) = common::written(text, &Target::Text(Tongue::Metal), Way::Optimized) else { unreachable!() };
        let inside = &made[made.find("while (true)").or(made.find("do {")).unwrap()..];
        assert_eq!(inside.matches(" + ").count(), sums, "{made}");
        agrees(text);
    }
}

#[test]
fn a_part_that_goes_round_past_the_last_number_ends_at_its_end_on_every_card() {
    let programs = common::around::programs();
    for which in [Engine::Strict, Engine::Vulkan, Engine::Direct, Engine::Chrome, Engine::Metal] {
        if !has_card(which) {
            continue;
        }
        for (name, text) in &programs {
            let mut module = parse_module(text).unwrap();
            elements_fill_words(&mut module, FuncId(0), true);
            for part in common::around::PARTS {
                let case = Case { module: module.clone(), entry: FuncId(0), mem: common::around::memory(part) };
                assert!(dream_interp::diff::well_defined(&case).is_ok(), "{name} {part:?}");
                for way in [Way::Plain, Way::Optimized] {
                    check_native(&case, &|m, f, mem| run_on(which, m, f, mem, way)).unwrap_or_else(|e| panic!("{which:?} {way:?} {name} {part:?}: {e}"));
                }
            }
        }
    }
}

#[test]
fn a_color_that_is_taken_apart_into_shares_of_one_is_taken_apart_at_once_for_metal() {
    let program = |lanes: &[u32], all: &str| {
        let mut text = String::from("
func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i32 v0 + 192 align 4
  v2 = iconst.i32 255
  v3 = fconst.f32 ALL
").replace("ALL", all);
        for k in lanes {
            let v = 10 + 10 * k;
            let last = if *k == 3 { format!("v{}", v + 1) } else { format!("v{}", v + 2) };
            text += &format!("  v{v} = iconst.i32 {}\n  v{} = lshr v1, v{v}\n  v{} = and v{}, v2\n  v{} = uitofp.f32 {last}\n  v{} = fdiv v{}, v3\n  store v{}, v0 + {} align 4\n", 8 * k, v + 1, v + 2, v + 1, v + 3, v + 4, v + 3, v + 4, 4 * k);
        }
        text + "  v60 = iconst.i64 0\n  ret v60\n}\n"
    };
    for (lanes, all, times) in [(&[0u32, 1, 2, 3][..], "0x437f0000", 4), (&[3, 0, 2], "0x437f0000", 3), (&[0, 1], "0x437f0000", 0), (&[0, 1, 2, 3], "0x43800000", 0)] {
        let text = program(lanes, all);
        let Code::Text(made) = common::written(&text, &Target::Text(Tongue::Metal), Way::Optimized) else { unreachable!() };
        assert_eq!(made.matches("unpack_unorm4x8_to_float(").count(), times, "{made}");
        for k in lanes.iter().filter(|_| times > 0) {
            assert!(made.contains(["(v0).x", "(v0).y", "(v0).z", "(v0).w"][*k as usize]), "{made}");
        }
    }
}

#[test]
fn a_pair_read_at_once_stays_when_two_vectors_are_made_of_it() {
    agrees(
        "func @main(v0: ptr) export {
b0:
  v1 = load.i8 v0 + 0 align 1
  v2 = iconst.i8 3
  v3 = udiv v1, v2
  v4 = load.i64 v0 + 56 align 8
  store v3, v0 + 128 align 1
  store v4, v0 + 144 align 8
  store v4, v0 + 152 align 8
  store v4, v0 + 160 align 8
  ret
}
",
    );
}

#[test]
fn the_low_bits_of_a_sum_need_only_the_low_bits_of_what_is_added() {
    agrees(
        "func @main(v0: ptr) -> i64 export {
  slot s0 16 align 4
b0:
  v1 = load.i8 v0 + 0 align 1
  v2 = slotaddr s0+0
  store v1, v2 + 0 align 1
  v3 = load.i8 v2 + 0 align 1
  v4 = neg v3
  v5 = mul v4, v3
  v6 = zext.i64 v5
  ret v6
}
",
    );
}

#[test]
fn what_lies_outside_of_an_array_and_is_never_read_stands_in_no_shader() {
    agrees(
        "func @main(v0: ptr) -> i64 export {
  slot s0 32 align 8
b0:
  v1 = load.i64 v0 + 8 align 8
  v2 = iconst.i64 3
  v10 = mul v1, v1
  v3 = and v10, v2
  v4 = slotaddr s0+0
  store v1, v4 + 0 align 8
  store v3, v4 + 8 align 8
  v5 = iconst.i64 2
  v6 = cmp.eq v3, v5
  br v6, b1, b2
b1:
  v7 = load.i64 v4 + 32 align 8
  store v7, v4 + 40 align 8
  jump b3(v7)
b2:
  v8 = load.i64 v4 + 8 align 8
  jump b3(v8)
b3(v9: i64):
  ret v9
}
",
    );
}

#[test]
fn a_table_of_one_byte_is_read_as_the_word_it_fills() {
    agrees(
        "global $table align 1 x0b

func @main(v0: ptr) -> i64 export {
  slot s0 5 align 1
b0:
  v1 = global $table+0
  v2 = load.i8 v1 + 0 align 1
  v3 = slotaddr s0+0
  store v2, v3 + 4 align 1
  v4 = load.i8 v3 + 4 align 1
  v5 = zext.i64 v4
  ret v5
}
",
    );
}

#[test]
fn a_loop_whose_questions_depend_on_what_it_reads_stays_a_loop() {
    const MOST_WORDS: usize = 1500;
    let text = "func @main(v0: ptr) -> i64 export {
b0:
  v1 = iconst.i64 72
  v2 = iconst.i64 46
  v3 = iconst.i64 0
  v4 = iconst.i64 1
  v5 = iconst.i8 0
  jump b1(v3, v1)
b1(v6: i64, v7: i64):
  v8 = addr v0 + v6 * 4 + 0
  v9 = load.i8 v8 + 3 align 1
  v10 = cmp.slt v9, v5
  br v10, b2(v1, v1), b3
b2(v11: i64, v12: i64):
  v13 = umax v11, v12
  v14 = xor v13, v1
  v15 = ck.uadd v7, v14
  v16 = add v6, v4
  v17 = cmp.ult v16, v2
  br v17, b1(v16, v15), b4
b3:
  v18 = load.i32 v8 + 0 align 4
  v19 = sext.i64 v18
  v20 = ck.uadd v19, v19
  jump b2(v20, v3)
b4:
  ret v15
}
";
    agrees(text);
    let Code::Words(made) = common::written(text, &Target::Vulkan(Vulkan::default()), Way::Optimized) else { unreachable!() };
    assert!(made.len() < MOST_WORDS, "{} words", made.len());
}

#[test]
fn stores_in_a_row_are_asked_for_once() {
    let text = "func @main(v0: ptr) export {
b0:
  v1 = load.i32 v0 + 0 align 4
  v2 = load.i32 v0 + 4 align 4
  v3 = iconst.i32 7
  v4 = and v1, v3
  v6 = iconst.i32 2
  v5 = shl v4, v6
  v10 = iconst.i32 0
  v11 = add v5, v10
  v12 = cmp.ult v11, v2
  br v12, b1, b2
b1:
  v13 = zext.i64 v11
  v14 = addr v0 + v13 * 4 + 64
  store v11, v14 + 0 align 4
  jump b2
b2:
  v20 = iconst.i32 1
  v21 = add v5, v20
  v22 = cmp.ult v21, v2
  br v22, b3, b4
b3:
  v23 = zext.i64 v21
  v24 = addr v0 + v23 * 4 + 64
  store v21, v24 + 0 align 4
  jump b4
b4:
  v30 = iconst.i32 2
  v31 = add v5, v30
  v32 = cmp.ult v31, v2
  br v32, b5, b6
b5:
  v33 = zext.i64 v31
  v34 = addr v0 + v33 * 4 + 64
  store v31, v34 + 0 align 4
  jump b6
b6:
  v40 = iconst.i32 3
  v41 = add v5, v40
  v42 = cmp.ult v41, v2
  br v42, b7, b8
b7:
  v43 = zext.i64 v41
  v44 = addr v0 + v43 * 4 + 64
  store v41, v44 + 0 align 4
  jump b8
b8:
  ret
}
";
    agrees(text);
    let Code::Text(made) = common::written(text, &Target::Text(Tongue::Wgsl), Way::Optimized) else { unreachable!() };
    let first: Vec<&str> = made.split_once("  if (").unwrap().1.lines().skip(1).take(5).map(str::trim_start).collect();
    assert!(first[..4].iter().all(|l| l.starts_with("b0[")) && first[4] == "} else {", "{made}");
}

#[test]
fn a_kernel_ends_where_nothing_follows() {
    let ask = |k: u32| format!("b{k}:\n  v{0} = iconst.i32 {k}\n  v{1} = and v1, v{0}\n  v{2} = cmp.ugt v{1}, v2\n  br v{2}, b9, b{3}\n", k * 10, k * 10 + 1, k * 10 + 2, k + 1);
    let asks: String = (1..8).map(ask).collect();
    let text = format!(
        "func @main(v0: ptr) export {{
b0:
  v1 = load.i32 v0 + 0 align 4
  v2 = load.i32 v0 + 4 align 4
  jump b1
{asks}b8:
  v99 = addr v0 + 64
  store v1, v99 + 0 align 4
  jump b9
b9:
  ret
}}
"
    );
    agrees(&text);
    let Code::Words(made) = common::written(&text, &Target::Vulkan(Vulkan::default()), Way::Optimized) else { unreachable!() };
    let all: Vec<u32> = common::orders(&made).collect();
    const PHI: u32 = 245;
    const RETURN: u32 = 253;
    assert!(!all.contains(&PHI) && all.iter().filter(|o| **o == RETURN).count() > 4, "{all:?}");
}

#[test]
fn stores_under_one_condition_stand_under_it_once() {
    let text = "func @main(v0: ptr) export {
b0:
  v1 = load.i32 v0 + 0 align 4
  v2 = load.i32 v0 + 4 align 4
  v3 = cmp.ult v1, v2
  br v3, b1, b2
b1:
  store v1, v0 + 64 align 4
  jump b2
b2:
  v4 = mul v1, v2
  v5 = add v4, v2
  v6 = xor v5, v1
  br v3, b3, b4
b3:
  store v6, v0 + 68 align 4
  jump b5
b4:
  store v5, v0 + 72 align 4
  jump b5
b5:
  store v4, v0 + 76 align 4
  ret
}
";
    agrees(text);
    let Code::Text(made) = common::written(text, &Target::Text(Tongue::Wgsl), Way::Optimized) else { unreachable!() };
    assert_eq!(made.matches("if (").count(), 1, "{made}");
}

#[test]
fn a_way_that_is_sure_is_asked_for_before_the_others() {
    for (sure, other) in [("cmp.ult v1, v2", "cmp.ult v10, v1"), ("cmp.ugt v1, v2", "cmp.eq v2, v10"), ("cmp.eq v1, v1", "cmp.ugt v1, v10"), ("cmp.ne v1, v1", "cmp.ult v1, v10")] {
        let text = format!(
            "func @main(v0: ptr) -> i64 export {{
b0:
  v1 = load.i32 v0 + 0 align 4
  v2 = load.i32 v0 + 4 align 4
  v10 = load.i32 v0 + 8 align 4
  v3 = {sure}
  v4 = {other}
  v5 = or v4, v3
  v6 = add v1, v2
  br v5, b1, b4(v1)
b1:
  v7 = xor v1, v2
  br v3, b2, b3
b2:
  store v7, v0 + 64 align 4
  jump b4(v2)
b3:
  store v6, v0 + 68 align 4
  jump b4(v7)
b4(v8: i32):
  v9 = zext.i64 v8
  ret v9
}}
"
        );
        agrees(&text);
        if !sure.ends_with("v1, v1") {
            stands(&text, Tongue::Wgsl, Way::Optimized, &["{\n    b0[", "} else {\n    if ("]);
        }
    }
}

#[test]
fn ways_that_only_carry_a_number_meet_where_it_is_used() {
    let text = "func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i32 v0 + 0 align 4
  v2 = load.i32 v0 + 4 align 4
  v3 = iconst.i32 1
  v4 = iconst.i32 0
  v5 = iconst.i32 7
  v6 = and v1, v5
  v7 = iconst.i64 0
  v8 = cmp.ult v6, v2
  br v8, b3, b1
b1:
  v9 = xor v1, v2
  v10 = cmp.eq v9, v5
  br v10, b2, b4
b2:
  v11 = zext.i64 v6
  v12 = addr v0 + v11 * 4 + 32
  v13 = load.i32 v12 + 0 align 4
  v14 = cmp.eq v13, v3
  br v14, b3, b4
b3:
  jump b5(v3)
b4:
  jump b5(v4)
b5(v15: i32):
  store v15, v0 + 64 align 4
  ret v7
}
";
    agrees(text);
    let Code::Text(made) = common::written(text, &Target::Text(Tongue::Wgsl), Way::Optimized) else { unreachable!() };
    assert!(!made.contains("way"), "{made}");
    assert_eq!(made.matches("if (").count(), 2, "{made}");
}

#[test]
fn a_place_that_is_as_far_as_can_be_is_not_near() {
    for far in ["-9223372036854775808", "9223372036854775807", "-9223372036854775807"] {
        agrees(&format!("func @main(v0: ptr) -> i64 export {{
b0:
  v1 = load.i64 v0 + 0 align 8
  v2 = load.i64 v0 + 8 align 8
  v3 = iconst.i64 {far}
  v4 = iconst.i64 1
  v5 = iconst.i32 7
  v6 = add v1, v3
  v7 = cmp.ult v6, v2
  br v7, b1, b2
b1:
  store v5, v0 + 64 align 4
  jump b2
b2:
  v8 = add v6, v4
  v9 = cmp.ult v8, v2
  br v9, b3, b4
b3:
  store v5, v0 + 68 align 4
  jump b4
b4:
  ret v4
}}
"));
    }
}

#[test]
fn a_loop_goes_on_and_ends_straight_from_inside_of_conditions() {
    let text = "func @main(v0: ptr) -> i64 export {
b0:
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  v3 = iconst.i32 40
  v4 = iconst.i32 7
  v5 = iconst.i32 90
  v6 = iconst.i32 3
  jump b1(v1, v1)
b1(v10: i32, v11: i32):
  v12 = cmp.ult v10, v3
  br v12, b2, b9
b2:
  v13 = zext.i64 v10
  v14 = addr v0 + v13 * 4 + 0
  v15 = load.i32 v14 + 0 align 4
  v16 = and v15, v4
  v17 = cmp.eq v16, v6
  br v17, b8(v11), b3
b3:
  v18 = lshr v15, v4
  v19 = and v18, v4
  v20 = cmp.eq v19, v2
  br v20, b8(v11), b4
b4:
  v21 = cmp.eq v11, v4
  br v21, b9, b5
b5:
  v22 = zext.i64 v11
  v23 = addr v0 + v22 * 4 + 192
  store v10, v23 + 0 align 4
  v24 = add v11, v2
  v25 = cmp.eq v18, v5
  br v25, b9, b8(v24)
b8(v26: i32):
  v27 = add v10, v2
  jump b1(v27, v26)
b9:
  store v11, v0 + 252 align 4
  v28 = zext.i64 v11
  ret v28
}
";
    agrees(text);
    let Code::Words(made) = common::written(text, &Target::Vulkan(Vulkan::default()), Way::Optimized) else { unreachable!() };
    let count = |op: u32| common::orders(&made).filter(|o| *o == op).count();
    assert_eq!((count(LOOP_MERGE), count(SELECTION_MERGE)), (1, 4));
}

#[test]
fn a_sum_beside_a_rest_becomes_the_same_float() {
    let text = |past: i64| format!("func @main(v0: ptr) -> i64 export {{
b0:
  v1 = iconst.i32 0
  v2 = iconst.i32 1
  v3 = iconst.i64 {past}
  v4 = iconst.i32 -1
  v5 = load.i32 v0 + 0 align 4
  v6 = load.i32 v0 + 4 align 4
  v7 = or v6, v2
  v8 = urem v5, v7
  v9 = zext.i64 v8
  v10 = add v9, v3
  v11 = sitofp.f32 v10
  store v11, v0 + 64 align 4
  v12 = urem v4, v7
  v13 = zext.i64 v12
  v14 = add v13, v3
  v15 = uitofp.f32 v14
  store v15, v0 + 68 align 4
  v16 = urem v4, v4
  v17 = zext.i64 v4
  v18 = add v17, v3
  v19 = uitofp.f32 v18
  store v19, v0 + 72 align 4
  v20 = zext.i64 v16
  ret v20
}}
");
    for past in [1, 2, 200, 4294967295, -1] {
        agrees(&text(past));
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Stack {
    Whole,
    StepsWithoutPutting,
    ReadsAbove,
    TakesFromNone,
    BeginsHigh,
    PutsHalf,
    PutsLater,
}

fn stack(how: Stack) -> String {
    let (kind, wide) = if how == Stack::PutsHalf { ("i16", "\n  v60 = trunc.i16 v11") } else { ("i32", "") };
    let put = if how == Stack::PutsHalf { "v60" } else { "v11" };
    let first = if how == Stack::BeginsHigh { "v5" } else { "v2" };
    let above = if how == Stack::ReadsAbove { "v2" } else { "v6" };
    let some = if how == Stack::TakesFromNone { "v5" } else { "v2" };
    let (to, next) = match how {
        Stack::StepsWithoutPutting => ("b7(v8)", "b4"),
        _ => ("b7(v8)", "b7(v8)"),
    };
    let stores = |at: &str| format!("{wide}\n  v{at}0 = zext.i64 v8\n  v{at}1 = addr v1 + v{at}0 * 4 + 0\n  store.{kind} {put}, v{at}1 + 0 align 2").replace(&format!("store.{kind}"), "store");
    let (now, later) = if how == Stack::PutsLater { (String::new(), stores("7")) } else { (stores("7"), String::new()) };
    format!(
        "func @main(v0: ptr) -> i64 export {{
  slot s0 64 align 16
b0:
  v1 = slotaddr s0
  v2 = iconst.i32 0
  v3 = iconst.i32 1
  v4 = iconst.i32 60
  v5 = iconst.i32 3
  v6 = iconst.i32 -1
  v50 = iconst.i32 15
  v51 = iconst.i64 64
  v52 = iconst.i8 0
  memset v1, v52, v51 align 16
  jump b1(v2, {first}, v2)
b1(v7: i32, v8: i32, v9: i32):
  v53 = zext.i64 v7
  v10 = addr v0 + v53 * 4 + 0
  v11 = load.i32 v10 + 0 align 4
  v12 = and v11, v3
  v13 = cmp.eq v12, v2
  br v13, b2, b3
b2:
  v14 = cmp.ult v8, v50
  br v14, b4, {next}
b4:{now}
  v15 = add v8, v3
  jump b7(v15)
b3:
  v16 = cmp.ne v8, {some}
  br v16, b5, {to}
b5:
  v17 = add v8, {above}
  v18 = and v17, v50
  v19 = zext.i64 v18
  v20 = addr v1 + v19 * 4 + 0
  v21 = load.i32 v20 + 0 align 4
  v22 = mul v9, v5
  v23 = add v22, v21
  v24 = add v8, v6
  jump b8(v24, v23)
b7(v25: i32):
  jump b8(v25, v9)
b8(v26: i32, v27: i32):{later}
  v28 = add v7, v3
  v29 = cmp.ult v28, v4
  br v29, b1(v28, v26, v27), b9
b9:
  v30 = zext.i64 v27
  ret v30
}}
"
    )
}

#[test]
fn an_array_is_not_filled_when_each_place_is_written_before_it_is_read() {
    for how in [Stack::Whole, Stack::StepsWithoutPutting, Stack::ReadsAbove, Stack::TakesFromNone, Stack::BeginsHigh, Stack::PutsHalf, Stack::PutsLater] {
        let text = stack(how);
        agrees(&text);
        let Code::Text(made) = common::written(&text, &Target::Text(Tongue::Metal), Way::Optimized) else { unreachable!() };
        assert_eq!(made.contains("s0[0u] = 0u;"), how != Stack::Whole, "{how:?}\n{made}");
    }
}

#[test]
fn an_index_below_nothing_leads_to_what_lies_before() {
    agrees(
        "func @main(v0: ptr) export {
b0:
  v90 = addr v0 + 0
  v91 = iconst.i16 0
  v16 = iconst.i8 -128
  v17 = iconst.i8 -80
  jump b1(v16)
b1(v18: i8):
  v19 = sext.i64 v18
  v20 = addr v90 + v19 * 2 + 0
  store v91, v20 + 260 align 2
  v21 = iconst.i8 11
  v22 = lshr v18, v21
  v23 = sext.i64 v22
  v24 = addr v90 + v23 * 2 + -24
  v25 = load.i16 v24 + 0 align 2
  store v25, v20 + 260 align 2
  v28 = iconst.i8 1
  v29 = add v18, v28
  v30 = cmp.ult v29, v17
  br v30, b1(v29), b2
b2:
  ret
}
",
    );
    agrees(
        "func @main(v0: ptr) -> i64 export {
  slot s0 128 align 4
b0:
  v1 = slotaddr s0+0
  v2 = iconst.i64 128
  memcopy v1, v0, v2 align 4
  v3 = load.i8 v0 + 200 align 1
  v4 = iconst.i8 15
  v5 = and v3, v4
  v6 = iconst.i8 16
  v7 = sub v5, v6
  v8 = sext.i64 v7
  v9 = iconst.i32 77
  v10 = addr v1 + v8 * 4 + 64
  store v9, v10 align 4
  v16 = zext.i64 v5
  v17 = addr v1 + v16 * 4 + 0
  v11 = load.i32 v17 align 4
  v12 = zext.i64 v11
  ret v12
}
",
    );
}

#[test]
fn a_known_place_below_nothing_is_counted_in_bytes() {
    agrees(
        "func @main(v0: ptr align 4) -> i64 export {
  slot s0 128 align 4
b0:
  v1 = slotaddr s0+0
  v2 = iconst.i64 128
  memcopy v1, v0, v2 align 4
  v3 = iconst.i32 -38
  jump b1(v3)
b1(v4: i32):
  v5 = iconst.i32 31
  v6 = and v4, v5
  v7 = sext.i64 v6
  v8 = sext.i64 v4
  v9 = sub v8, v7
  v10 = addr v1 + v9 * 1 + 152
  v11 = load.i32 v10 + 0 align 4
  v12 = add v11, v4
  store v12, v10 + 0 align 4
  v13 = iconst.i32 1
  v14 = add v4, v13
  v15 = iconst.i32 -32
  v16 = cmp.ne v14, v15
  br v16, b1(v14), b2
b2:
  v17 = load.i64 v1 + 88 align 4
  ret v17
}
",
    );
}

#[test]
fn what_a_loop_names_stands_before_it_for_metal() {
    let text = "func @main(v0: ptr align 4) -> i64 export {
b0:
  v1 = iconst.i32 0
  jump b1(v1, v1)
b1(v2: i32, v3: i32):
  v4 = iconst.i32 63
  v5 = and v3, v4
  v6 = zext.i64 v5
  v7 = addr v0 + v6 * 4 + 0
  v8 = load.i32 v7 + 0 align 4
  v9 = iconst.i32 7
  v10 = and v8, v9
  v11 = mul v8, v10
  v12 = iconst.i32 3
  v13 = cmp.eq v10, v12
  br v13, b3(v11), b2
b2:
  v14 = add v11, v10
  v15 = xor v14, v3
  v16 = iconst.i32 1
  v17 = add v2, v16
  v18 = iconst.i32 40
  v19 = cmp.ult v17, v18
  br v19, b1(v17, v15), b3(v15)
b3(v20: i32):
  v21 = zext.i64 v20
  ret v21
}
";
    agrees(text);
    for way in [Way::Plain, Way::Optimized] {
        let Code::Text(made) = common::written(text, &Target::Text(Tongue::Metal), way) else { unreachable!() };
        let body = made.split_once("while (true) {").unwrap_or_else(|| panic!("no loop in\n{made}")).1;
        let body = &body[..body.find("\n  }\n").unwrap()];
        let name = |word: &str| word.strip_prefix('v').is_some_and(|k| !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit()));
        let (mut set, mut lifted) = (vec![], 0);
        for line in body.lines().map(str::trim) {
            let (to, from) = line.split_once(" = ").map_or(("", line), |(to, from)| (to, from));
            assert!(!to.split(' ').skip(1).any(name), "{way:?}: `{line}` names something inside of the loop\n{made}");
            for word in from.split(|c: char| !c.is_ascii_alphanumeric()).filter(|w| name(w) && !set.contains(w)) {
                let before = made.split_once("while (true) {").unwrap().0;
                assert!(before.contains(&format!("  {word} = ")) || before.contains(&format!(" {word} = ")), "{way:?}: `{line}` reads {word} of the turn before\n{made}");
            }
            if name(to) {
                lifted += made.contains(&format!("\n  uint {to};\n")) as usize;
                set.push(to);
            }
        }
        assert!(lifted > 0, "{way:?}: nothing stands before the loop\n{made}");
    }
}

const ODD_FLOATS: [&str; 12] = ["0x42480000", "0xc0a00000", "0x42c7ffff", "0x42c80000", "0x4effffff", "0x4f000000", "0x4f32d05e", "0xcf000000", "0xcf32d05e", "0x7f800000", "0xff800000", "0x7fc00000"];

fn of_a_float(bits: &str, rest: &str) -> String {
    format!(
        "func @main(v0: ptr) -> i64 export {{
b0:
  v1 = fconst.f32 {bits}
  store v1, v0 + 8 align 4
  v2 = load.i32 v0 + 0 align 4
  v3 = iconst.i32 0
  v40 = iconst.i32 4
  v4 = and v2, v40
  v5 = zext.i64 v4
  v6 = addr v0 + v5 * 1 + 8
  v7 = load.f32 v6 + 0 align 4
  v8 = fconst.f32 0x0
  v9 = fconst.f32 0x42c80000
  v10 = iconst.i32 7
{rest}}}
"
    )
}

fn in_text_for_the_web(text: &str, way: Way) -> String {
    let Code::Text(made) = common::written(text, &Target::Text(Tongue::Wgsl), way) else { unreachable!() };
    made
}

#[test]
fn a_float_that_is_chosen_only_between_two_bounds_becomes_a_word_without_a_question() {
    for op in ["fptosi", "fptoui"] {
        for (cond, first, other) in [("v11 = fcmp.olt v8, v7\n  v12 = fcmp.olt v7, v9\n  v13 = and v11, v12", "v15", "v10"), ("v11 = fcmp.olt v7, v8\n  v12 = fcmp.oge v7, v9\n  v16 = fcmp.une v7, v7\n  v17 = or v11, v12\n  v13 = or v16, v17", "v10", "v15")] {
            let rest = format!("  {cond}\n  v14 = {op}.i32 v7\n  v15 = xor v14, v10\n  v18 = select v13, {first}, {other}\n  v19 = zext.i64 v18\n  ret v19\n");
            for bits in ODD_FLOATS {
                agrees(&of_a_float(bits, &rest));
            }
            let made = in_text_for_the_web(&of_a_float(ODD_FLOATS[0], &rest), Way::Optimized);
            assert!(["word(", ", 0u, (bitcast", ">= 2147483648.0f", "4294967295u"].iter().all(|asked| !made.contains(asked)), "{op}\n{made}");
        }
    }
}

#[test]
fn a_float_that_is_read_past_its_bounds_too_is_asked_about() {
    for rest in [
        "  v11 = fcmp.olt v8, v7
  v12 = fcmp.olt v7, v9
  v13 = and v11, v12
  v14 = fptosi.i32 v7
  v15 = select v13, v14, v10
  v16 = xor v15, v14
  v17 = zext.i64 v16
  ret v17
",
        "  v11 = fptosi.i32 v7
  v12 = iconst.i32 100
  v13 = cmp.slt v11, v12
  v14 = select v13, v11, v10
  v15 = zext.i64 v14
  ret v15
",
        "  v11 = fcmp.olt v8, v7
  v12 = fcmp.olt v7, v9
  v13 = and v11, v12
  v14 = fptosi.i32 v7
  v15 = cmp.sgt v14, v10
  v16 = select v13, v15, v15
  v17 = or v15, v13
  v18 = and v16, v17
  v19 = zext.i64 v18
  ret v19
",
        "  v11 = fcmp.olt v8, v7
  v12 = fcmp.olt v7, v9
  v13 = and v11, v12
  v14 = fptosi.i32 v7
  v15 = select v13, v14, v10
  store v15, v0 + 12 align 4
  v16 = and v2, v10
  v17 = cmp.eq v16, v3
  br v17, b1, b2
b1:
  store v3, v0 + 16 align 4
  jump b3(v3)
b2:
  store v10, v0 + 20 align 4
  jump b3(v14)
b3(v18: i32):
  v19 = zext.i64 v18
  ret v19
",
    ] {
        for bits in ODD_FLOATS {
            agrees(&of_a_float(bits, rest));
        }
        let made = in_text_for_the_web(&of_a_float(ODD_FLOATS[0], rest), Way::Optimized);
        assert!(made.contains(" word(") || made.contains("(word("), "{made}");
    }
}

#[test]
fn a_float_becomes_a_word_before_the_question_that_bounds_it() {
    let rest = "  v11 = fptosi.i32 v7
  v12 = fcmp.olt v8, v7
  v13 = fcmp.olt v7, v9
  v14 = cmp.sgt v11, v3
  v15 = and v13, v14
  v16 = and v12, v15
  br v16, b1(v3, v3), b2(v10)
b1(v20: i32, v21: i32):
  v22 = xor v20, v11
  v23 = iconst.i32 3
  v24 = mul v21, v23
  v25 = add v24, v22
  v26 = iconst.i32 1
  v27 = add v20, v26
  v28 = cmp.slt v27, v11
  br v28, b1(v27, v25), b2(v25)
b2(v30: i32):
  v31 = zext.i64 v30
  ret v31
";
    for bits in ODD_FLOATS {
        agrees(&of_a_float(bits, rest));
    }
    let made = in_text_for_the_web(&of_a_float(ODD_FLOATS[0], rest), Way::Optimized);
    assert!(!made.contains("word(") && !made.contains("2147483647u"), "{made}");
}

#[test]
fn what_is_left_of_a_float_past_its_whole_part_is_at_most_one() {
    let rest = "  v11 = ffloor v7
  v12 = fsub v7, v11
  v13 = fmul v12, v9
  v14 = fptosi.i32 v13
  v15 = zext.i64 v14
  ret v15
";
    for bits in ODD_FLOATS.into_iter().chain(["0xb0000000", "0x4b000001"]) {
        agrees(&of_a_float(bits, rest));
    }
    let made = in_text_for_the_web(&of_a_float(ODD_FLOATS[0], rest), Way::Optimized);
    assert!(!made.contains("word(") && !made.contains("2147483648.0f"), "{made}");
}

#[test]
fn a_place_that_is_counted_in_an_outer_loop_stays_a_word() {
    agrees(
        "func @main(v0: ptr) -> i64 export {
b0:
  v1 = iconst.i64 2
  v2 = iconst.i64 2
  v3 = iconst.i64 1
  v6 = iconst.i64 0
  jump b1(v6)
b1(v7: i64):
  v8 = iconst.i64 1
  jump b2(v8)
b2(v9: i64):
  v10 = cmp.ult v9, v1
  br v10, b3, b7
b3:
  v11 = addr v0 + v7 * 4 + 0
  v12 = load.f32 v11 + 0 align 4
  jump b4(v9)
b4(v13: i64):
  v14 = cmp.ult v13, v2
  br v14, b5, b6
b5:
  v15 = iconst.i64 1
  v16 = add v13, v15
  jump b4(v16)
b6:
  v17 = cmp.ult v7, v3
  check.bounds v17
  store v12, v0 + 0 align 4
  v18 = iconst.i64 1
  v19 = add v9, v18
  jump b2(v19)
b7:
  v20 = fconst.f32 0x0 ; 0
  v21 = addr v0 + v7 * 4 + 0
  store v20, v21 + 0 align 4
  v22 = iconst.i64 1
  jump b1(v22)
}
",
    );
}

#[test]
fn what_metal_is_told_of_is_what_the_function_reads() {
    let text = "func @main(v0: ptr) -> i64 export {
b0:
  v1 = iconst.i64 0
  ret v1
}
";
    let Code::Text(made) = common::written(text, &Target::Text(Tongue::Metal), Way::Optimized) else { unreachable!() };
    let bound: Vec<&str> = made.split("[[buffer(").skip(1).map(|t| t.split(')').next().unwrap()).collect();
    assert!(!bound.contains(&"0") && bound.contains(&"1"), "{made}");
    let read = text.replace("  ret v1\n", "  store v1, v0 + 8 align 8\n  ret v1\n");
    let Code::Text(made) = common::written(&read, &Target::Text(Tongue::Metal), Way::Optimized) else { unreachable!() };
    assert!(made.contains("b0 [[buffer(0)]]") && made.contains("b1 [[buffer(1)]]"), "{made}");
}
