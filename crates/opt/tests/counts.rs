use dream_interp::{Machine, Outcome, Val};
use dream_ir::{parse::parse_module, verify};
use dream_opt::{Opts, optimize, optimize_with, control::IF_CONVERT_LATE};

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

const COMMON: &str = "func @f(v0: ptr, v1: ptr, v2: i64) -> i64 {
b0:
 v3 = iconst.i64 0
 v30 = cmp.eq v2, v3
 br v30, b7(v3), b1(v3, v3, v3)
b1(v4: i64, v5: i64, v6: i64):
 v7 = addr v0 + v4 * 4 + 0
 v8 = addr v1 + v5 * 4 + 0
 v9 = load.i32 v7 + 0 align 2
 v10 = load.i32 v8 + 0 align 2
 v11 = iconst.i64 1
 v12 = cmp.eq v9, v10
 v13 = add v4, v11
 v14 = add v5, v11
 br v12, b2, b3
b2:
 v15 = add v6, v11
 jump b6(v13, v14, v15)
b3:
 v16 = cmp.slt v9, v10
 br v16, b4, b5
b4:
 jump b6(v13, v5, v6)
b5:
 jump b6(v4, v14, v6)
b6(v19: i64, v20: i64, v21: i64):
 v22 = cmp.ult v19, v2
 v23 = cmp.ult v20, v2
 v24 = and v22, v23
 br v24, b1(v19, v20, v21), b7(v21)
b7(v25: i64):
 ret v25
}";

#[test]
fn a_ladder_of_which_the_rest_is_chosen_loses_its_last_branch() {
    let m = parse_module(COMMON).unwrap();
    verify::module(&m).unwrap();
    let branches = |cpu: &str| {
        let mut after = m.clone();
        optimize_with(&mut after, &Opts { verify: true, cpu: dream_cpu::Cpu::named(cpu).unwrap(), ..Opts::default() }, &[IF_CONVERT_LATE]);
        let f = after.find("f").unwrap();
        let mut r = dream_interp::rng::Rng::new(7);
        for _ in 0..200 {
            let mut sorted = || {
                let mut v: Vec<i32> = (0..9).map(|_| r.below(20) as i32).collect();
                v.sort();
                v
            };
            let (a, b) = (sorted(), sorted());
            let run = |m| {
                let mut machine = Machine::new(m);
                let bytes = |v: &[i32]| v.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
                let (p, q) = (machine.buffer(&bytes(&a), 4).ok().unwrap(), machine.buffer(&bytes(&b), 4).ok().unwrap());
                machine.call(f, &[p, q, Val::i64(9)])
            };
            let (Outcome::Returned(x), Outcome::Returned(y)) = (run(&m), run(&after)) else { panic!("{after}") };
            assert_eq!(x, y, "{a:?} {b:?}\n{after}");
        }
        after.to_string().matches("br ").count()
    };
    assert_eq!(branches("apple-m1"), 2);
    assert_eq!(branches("x86-64-v3"), 3);
}

#[test]
fn a_run_of_pairs_that_are_equal_has_a_loop_of_its_own() {
    let m = parse_module(COMMON).unwrap();
    for (cpu, loops) in [("znver5", 3), ("apple-m1", 3), ("x86-64-v3", 4)] {
        let mut after = m.clone();
        optimize(&mut after, &Opts { verify: true, cpu: dream_cpu::Cpu::named(cpu).unwrap(), ..Opts::default() });
        verify::module(&after).unwrap();
        let text = after.to_string();
        let read = |v: &str| text.contains(&format!(" {v} = load."));
        let equal = text.lines().filter_map(|l| l.trim().split_once(" = cmp.eq ")).filter(|(_, of)| of.split(", ").all(read));
        let kept = equal.filter(|(v, _)| text.contains(&format!("br {v}, "))).count();
        assert_eq!(kept, loops, "{cpu}\n{after}");
        let f = after.find("f").unwrap();
        let mut r = dream_interp::rng::Rng::new(11);
        for _ in 0..60 {
            let (mut a, mut b, mut next) = (vec![], vec![], 0i32);
            while a.len().min(b.len()) < 500 {
                let how = r.below(4);
                for _ in 0..1 + r.below(200) {
                    next += r.below(3) as i32;
                    let which = if how == 3 { r.below(3) } else { how };
                    if which != 1 {
                        a.push(next);
                    }
                    if which != 0 {
                        b.push(next);
                    }
                }
            }
            let n = a.len().min(b.len());
            let run = |m| {
                let mut machine = Machine::new(m);
                let bytes = |v: &[i32]| v[..n].iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
                let (p, q) = (machine.buffer(&bytes(&a), 4).ok().unwrap(), machine.buffer(&bytes(&b), 4).ok().unwrap());
                machine.call(f, &[p, q, Val::i64(n as i64)])
            };
            let (Outcome::Returned(x), Outcome::Returned(y)) = (run(&m), run(&after)) else { panic!("{after}") };
            assert_eq!(x, y, "{a:?} {b:?}\n{after}");
        }
    }
}
