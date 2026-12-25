use dream_ir::{parse::parse_module, verify};
use dream_opt::{Opts, optimize};

fn down(name: &str, next: &str, step: i64) -> String {
    format!(
        "func @{name}(v0: ptr, v1: i64) -> i64 noinline {{\nb0:\n v2 = iconst.i64 0\n v3 = cmp.eq v1, v2\n br v3, b1, b2\nb1:\n ret v1\nb2:\n v4 = load.i64 v0 + 0 align 8\n v5 = iconst.i64 {step}\n v6 = sub v1, v5\n store.i64 v6, v0 + 8 align 8\n v7 = call @{next}(v0, v6)\n v8 = xor v7, v4\n ret v8\n}}\n"
    )
}

fn left(functions: &[String], called: &[&str]) -> usize {
    let calls: String = called.iter().enumerate().map(|(k, f)| format!(" v{} = call @{f}(v0, v1)\n store.i64 v{}, v0 + {} align 8\n", k + 2, k + 2, 16 + k * 8)).collect();
    let text = format!("{}func @f(v0: ptr, v1: i64) export {{\nb0:\n{calls} ret\n}}\n", functions.concat());
    let mut m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    verify::module(&m).unwrap();
    optimize(&mut m, &Opts { verify: true, ..Opts::default() });
    m.bodies.iter().flatten().count() - 1
}

#[test]
fn functions_that_call_themselves_are_one_when_they_are_the_same() {
    let same = [down("a", "a", 1), down("b", "b", 1)];
    assert_eq!(left(&same, &["a", "b"]), 1);
    let other = [down("a", "a", 1), down("b", "b", 2)];
    assert_eq!(left(&other, &["a", "b"]), 2);
}

#[test]
fn circles_of_functions_are_one_when_each_has_its_double() {
    let circle = |names: [&str; 3], steps: [i64; 3]| (0..3).map(|k| down(names[k], names[(k + 1) % 3], steps[k])).collect::<Vec<_>>();
    let both = |steps: [i64; 3]| [circle(["a", "b", "c"], [1, 2, 3]), circle(["x", "y", "z"], steps)].concat();
    assert_eq!(left(&both([1, 2, 3]), &["a", "x"]), 3);
    assert_eq!(left(&both([2, 3, 1]), &["a", "x"]), 3);
    assert_eq!(left(&both([1, 3, 2]), &["a", "x"]), 6);
    assert_eq!(left(&both([1, 2, 4]), &["a", "x"]), 6);
}

#[test]
fn a_function_that_calls_another_is_not_one_that_calls_itself() {
    let two = [down("a", "a", 1), down("b", "a", 1)];
    assert_eq!(left(&two, &["a", "b"]), 2);
    let crossed = [down("a", "b", 1), down("b", "a", 1), down("c", "c", 1)];
    assert_eq!(left(&crossed, &["a", "c"]), 3);
}
