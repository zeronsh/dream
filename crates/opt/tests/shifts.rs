use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{parse::parse_module, verify};
use dream_opt::{Opts, control::{CLEAN_CFG, THREAD}, optimize_with, simplify::SIMPLIFY};

fn simplified(text: &str) -> usize {
    let m = parse_module(text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    verify::module(&m).unwrap();
    let mut after = m.clone();
    optimize_with(&mut after, &Opts { verify: true, ..Opts::default() }, &[SIMPLIFY]);
    let f = m.find("f").unwrap();
    for x in (i8::MIN..=i8::MAX).step_by(3) {
        for y in (i8::MIN..=i8::MAX).step_by(5) {
            let run = |m| match Machine::new(m).call(f, &[Val::i8(x), Val::i8(y)]) {
                Outcome::Returned(v) => v,
                o => panic!("{o:?}\n{text}"),
            };
            assert_eq!(run(&m), run(&after), "{x} {y}\n{text}\n{after}");
        }
    }
    let after = after.to_string();
    ["shl", "lshr", "ashr", " add ", " sub ", "mul"].iter().map(|o| after.matches(o).count()).sum()
}

#[test]
fn what_is_added_below_a_shift_is_lost() {
    for shift in ["lshr", "ashr"] {
        for by in 1..12 {
            for (c, free) in [(1, 1), (7, 3), (8, 4), (9, 4), (15, 4), (16, 5), (-1, 16), (300, 9)] {
                for known in [0, 1, 3, 4, 5] {
                    let text = format!(
                        "func @f(v0: i8, v1: i8) -> i16 {{\nb0:\n v2 = sext.i16 v0\n v3 = iconst.i16 {known}\n v4 = shl v2, v3\n v5 = iconst.i16 {c}\n v6 = add v4, v5\n v7 = iconst.i16 {by}\n v8 = {shift} v6, v7\n ret v8\n}}"
                    );
                    let left = simplified(&text);
                    assert!(left <= if free <= known && free <= by { 2 } else { 3 }, "{left} left of\n{text}");
                }
            }
        }
    }
}

#[test]
fn numbers_shifted_alike_are_shifted_once() {
    for op in ["add", "sub"] {
        for (by, factor) in [("shl", 1), ("shl", 7), ("shl", 15), ("mul", 3), ("mul", -5), ("mul", 640)] {
            let text = format!(
                "func @f(v0: i8, v1: i8) -> i16 {{\nb0:\n v2 = sext.i16 v0\n v3 = zext.i16 v1\n v4 = iconst.i16 {factor}\n v5 = {by} v2, v4\n v6 = {by} v3, v4\n v7 = {op} v5, v6\n ret v7\n}}"
            );
            assert_eq!(simplified(&text), 2, "{text}");
        }
    }
}

#[test]
fn a_shifted_number_is_compared_before_its_shift() {
    for (wide, orders) in [("sext", ["slt", "sle", "sgt", "sge"]), ("zext", ["ult", "ule", "ugt", "uge"])] {
        for order in orders {
            for by in [0, 1, 4, 8, 9, 15] {
                for k in [0i16, 1, -1, 15, 16, 17, -16, -17, 4095, 32767, -32768] {
                    let text = format!(
                        "func @f(v0: i8, v1: i8) -> i8 {{\nb0:\n v2 = {wide}.i16 v0\n v3 = iconst.i16 {by}\n v4 = shl v2, v3\n v5 = iconst.i16 {k}\n v6 = cmp.{order} v4, v5\n v7 = select v6, v0, v1\n ret v7\n}}"
                    );
                    assert!(simplified(&text) <= (by > 8) as usize, "{text}");
                }
            }
        }
    }
}

#[test]
fn a_shift_of_which_the_low_part_is_kept_shifts_the_low_part() {
    for by in [1, 5, 15, 16, 31] {
        let text = format!(
            "func @f(v0: i8, v1: i8) -> i16 {{\nb0:\n v2 = sext.i32 v0\n v3 = zext.i32 v1\n v4 = mul v2, v3\n v5 = iconst.i32 {by}\n v6 = shl v4, v5\n v7 = trunc.i16 v6\n ret v7\n}}"
        );
        assert!(simplified(&text) <= 2, "{text}");
    }
}

#[test]
fn the_sign_is_the_same_after_a_signed_shift() {
    for by in 1..16 {
        let text = format!("func @f(v0: i8, v1: i8) -> i16 {{\nb0:\n v2 = sext.i16 v0\n v3 = zext.i16 v1\n v4 = mul v2, v3\n v5 = iconst.i16 {by}\n v6 = ashr v4, v5\n v7 = iconst.i16 15\n v8 = lshr v6, v7\n ret v8\n}}");
        assert_eq!(simplified(&text), 2, "{text}");
    }
}

#[test]
fn a_union_is_never_below_its_parts_and_a_mask_never_above() {
    for (join, order, turned, known) in [("or", "ule", false, true), ("or", "ugt", false, true), ("or", "uge", true, true), ("or", "ult", true, true), ("and", "uge", false, true), ("and", "ult", false, true), ("and", "ule", true, true), ("or", "ult", false, false), ("or", "sle", false, false), ("and", "ugt", false, false), ("xor", "ule", false, false)] {
        for part in ["v0", "v1"] {
            let sides = if turned { format!("v2, {part}") } else { format!("{part}, v2") };
            let text = format!("func @f(v0: i8, v1: i8) -> i8 {{\nb0:\n v2 = {join} v0, v1\n v3 = cmp.{order} {sides}\n v4 = select v3, v0, v1\n ret v4\n}}");
            simplified(&text);
            let mut m = parse_module(&text).unwrap();
            optimize_with(&mut m, &Opts { verify: true, ..Opts::default() }, &[SIMPLIFY]);
            assert_eq!(!m.to_string().contains("cmp"), known, "{m}");
        }
    }
}

#[test]
fn two_choices_by_one_comparison_become_one() {
    let orders = ["eq", "ne", "slt", "sle", "sgt", "sge", "ult", "ule", "ugt", "uge"];
    let signed = |o: &str| o.starts_with('s');
    let unsigned = |o: &str| o.starts_with('u');
    for first in orders {
        for second in orders {
            for (outer, inner) in [("v0, v4", "v0, v1"), ("v0, v4", "v1, v0"), ("v4, v0", "v0, v1"), ("v4, v0", "v1, v0")] {
                for sides in ["v0, v1", "v1, v0"] {
                    let text = format!("func @f(v0: i8, v1: i8) -> i8 {{\nb0:\n v2 = cmp.{first} v0, v1\n v3 = cmp.{second} {sides}\n v4 = select v3, {inner}\n v5 = select v2, {outer}\n ret v5\n}}");
                    simplified(&text);
                    let mut m = parse_module(&text).unwrap();
                    optimize_with(&mut m, &Opts { verify: true, ..Opts::default() }, &[SIMPLIFY]);
                    let mixed = signed(first) && unsigned(second) || unsigned(first) && signed(second);
                    assert!(mixed || m.to_string().matches("cmp").count() < 2, "{text}\n{m}");
                }
            }
        }
    }
}

#[test]
fn what_was_read_a_turn_ago_is_not_a_part_of_what_is_read_now() {
    for (join, order) in [("or", "ult"), ("or", "uge"), ("and", "ugt"), ("and", "ule")] {
        let text = format!(
            "func @f(v0: ptr, v1: i64) -> i64 {{
b0:
 v2 = iconst.i64 0
 v3 = iconst.i64 5
 jump b1(v3, v2)
b1(v4: i64, v5: i64):
 v6 = addr v0 + v5 * 8 + 0
 v7 = load.i64 v6 + 0
 v8 = iconst.i64 1
 v9 = {join} v7, v8
 v10 = cmp.{order} v9, v4
 br v10, b2, b3
b2:
 ret v5
b3:
 v11 = add v5, v8
 v12 = cmp.ult v11, v1
 br v12, b1(v7, v11), b4
b4:
 v13 = iconst.i64 -1
 ret v13
}}"
        );
        let m = parse_module(&text).unwrap();
        verify::module(&m).unwrap();
        for passes in [&[THREAD][..], &[SIMPLIFY, THREAD, CLEAN_CFG]] {
            let mut after = m.clone();
            optimize_with(&mut after, &Opts { verify: true, ..Opts::default() }, passes);
            let f = m.find("f").unwrap();
            let mut r = Rng::new(3);
            for _ in 0..200 {
                let bytes: Vec<u8> = (0..6).flat_map(|_| (r.below(9) as u64).to_le_bytes()).collect();
                let run = |m| {
                    let mut machine = Machine::new(m);
                    let p = machine.buffer(&bytes, 8).ok().unwrap();
                    match machine.call(f, &[p, Val::i64(6)]) {
                        Outcome::Returned(v) => v,
                        o => panic!("{o:?}"),
                    }
                };
                assert_eq!(run(&m), run(&after), "{after}");
            }
        }
    }
}
