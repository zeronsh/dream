use dream_interp::{Machine, Outcome, Val};
use dream_ir::{parse::parse_module, verify};
use dream_opt::{Opts, optimize_with, control::IF_CONVERT_LATE};

#[test]
fn a_count_under_a_condition_needs_no_branch_and_traps_as_before() {
    let mut compared = 0;
    for op in ["ck.sadd", "ck.uadd", "ck.ssub", "ck.usub"] {
        for by in [1i8, 3, -1, 127, -128] {
            for counts_when_equal in [true, false] {
                let (then, els) = if counts_when_equal { ("b1", "b2(v0, v1)") } else { ("b2(v0, v1)", "b1") };
                let text = format!(
                    "func @f(v0: i8, v1: i8) -> i8 {{\nb0:\n v2 = iconst.i8 5\n v3 = cmp.eq v1, v2\n br v3, {then}, {els}\nb1:\n v4 = iconst.i8 {by}\n v5 = {op} v0, v4\n jump b2(v5, v1)\nb2(v6: i8, v7: i8):\n v8 = xor v6, v7\n ret v8\n}}"
                );
                let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
                verify::module(&m).unwrap();
                let mut after = m.clone();
                optimize_with(&mut after, &Opts { verify: true, ..Opts::default() }, &[IF_CONVERT_LATE]);
                assert!(!after.to_string().contains("br "), "{after}");
                let f = m.find("f").unwrap();
                for x in i8::MIN..=i8::MAX {
                    for y in [5, 4, 0, -5] {
                        let run = |m| Machine::new(m).call(f, &[Val::i8(x), Val::i8(y)]);
                        let same = match (run(&m), run(&after)) {
                            (Outcome::Returned(a), Outcome::Returned(b)) => a == b,
                            (Outcome::Trapped(a, _), Outcome::Trapped(b, _)) => a == b,
                            _ => false,
                        };
                        assert!(same, "{x} {y}\n{text}\n{after}");
                        compared += 1;
                    }
                }
            }
        }
    }
    assert_eq!(compared, 4 * 5 * 2 * 256 * 4);
}

#[test]
fn a_count_that_is_not_the_only_difference_keeps_its_branch() {
    let text = "func @f(v0: i8, v1: i8) -> i8 {\nb0:\n v2 = iconst.i8 5\n v3 = cmp.eq v1, v2\n br v3, b1, b2(v0, v1)\nb1:\n v4 = iconst.i8 1\n v5 = ck.sadd v0, v4\n jump b2(v5, v2)\nb2(v6: i8, v7: i8):\n v8 = xor v6, v7\n ret v8\n}";
    let mut m = parse_module(text).unwrap();
    optimize_with(&mut m, &Opts { verify: true, ..Opts::default() }, &[IF_CONVERT_LATE]);
    assert!(m.to_string().contains("br "), "{m}");
}
