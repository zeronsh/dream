use dream_interp::{Machine, Outcome, Val};
use dream_ir::{Type, parse::parse_module, verify};
use dream_opt::{Opts, optimize_with, simplify::SIMPLIFY};

const ALL: [f32; 9] = [0.0, -0.0, 1.0, 2.0, -1.0, f32::INFINITY, f32::NEG_INFINITY, f32::NAN, f32::MIN_POSITIVE];

fn after(text: &str) -> String {
    let m = parse_module(text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    verify::module(&m).unwrap();
    let mut new = m.clone();
    optimize_with(&mut new, &Opts { verify: true, ..Opts::default() }, &[SIMPLIFY]);
    let f = m.find("f").unwrap();
    for x in ALL {
        for y in ALL {
            for hit in [0, 1] {
                let run = |m| match Machine::new(m).call(f, &[Val::new(Type::F32, x.to_bits() as u64), Val::new(Type::F32, y.to_bits() as u64), Val::new(Type::B1, hit)]) {
                    Outcome::Returned(v) => v[0].lane(0) as u64,
                    o => panic!("{o:?}\n{text}"),
                };
                assert_eq!(run(&m), run(&new), "{x} {y} {hit}\n{text}\n{new}");
            }
        }
    }
    new.to_string()
}

fn chosen(first: &str, then: &str) -> String {
    after(&format!(
        "func @f(v0: f32, v1: f32, v2: b1) -> i32 {{
b0:
  v3 = fcmp.olt {first}
  v4 = and v2, v3
  v5 = select v4, v0, v1
  v6 = fcmp.olt {then}
  v7 = iconst.i32 7
  v8 = iconst.i32 9
  br v6, b1, b2(v1, v8)
b1:
  jump b2(v5, v7)
b2(v9: f32, v10: i32):
  v11 = fcmp.olt v9, v1
  v12 = select v11, v10, v8
  ret v12
}}"
    ))
}

#[test]
fn what_was_chosen_for_being_nearer_is_not_compared_again() {
    let text = chosen("v0, v1", "v5, v1");
    assert_eq!(text.matches("fcmp").count(), 2, "{text}");
    assert_eq!(text.matches("select").count(), 1, "{text}");
}

#[test]
fn nor_for_being_farther() {
    let text = chosen("v1, v0", "v1, v5");
    assert_eq!(text.matches("fcmp").count(), 2, "{text}");
}

#[test]
fn another_comparison_stays() {
    for (first, then) in [("v0, v1", "v1, v5"), ("v1, v0", "v5, v1")] {
        let text = chosen(first, then);
        assert_eq!(text.matches("fcmp").count(), 3, "{text}");
    }
}
