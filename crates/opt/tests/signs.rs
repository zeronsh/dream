use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{Type, parse::parse_module, verify};
use dream_opt::{Opts, optimize_with, simplify::SIMPLIFY};

fn special(ty: &str) -> Vec<u64> {
    let (signs, all): (u64, Vec<u64>) = if ty == "f32" {
        (1 << 31, [0.0f32, 1.0, 1.5, f32::MIN_POSITIVE, f32::MAX, f32::INFINITY, f32::NAN, f32::from_bits(1), f32::from_bits(0x7f_ffff)].iter().map(|x| x.to_bits() as u64).collect())
    } else {
        (1 << 63, [0.0f64, 1.0, 1.5, f64::MIN_POSITIVE, f64::MAX, f64::INFINITY, f64::NAN, f64::from_bits(1), f64::from_bits((1 << 52) - 1)].iter().map(|x| x.to_bits()).collect())
    };
    let mut rng = Rng::new(7);
    let more: Vec<u64> = (0..12).map(|_| rng.next() & (signs | (signs - 1))).collect();
    all.into_iter().chain(more).flat_map(|x| [x, x ^ signs]).collect()
}

fn is_nan(ty: &str, x: u64) -> bool {
    if ty == "f32" { f32::from_bits(x as u32).is_nan() } else { f64::from_bits(x).is_nan() }
}

fn negations_left(ty: &str, body: &str) -> usize {
    let text = format!("func @f(v0: {ty}, v1: {ty}) -> {ty} {{\nb0:\n{body}\n}}");
    let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    verify::module(&m).unwrap();
    let mut after = m.clone();
    optimize_with(&mut after, &Opts { verify: true, ..Opts::default() }, &[SIMPLIFY]);
    let f = m.find("f").unwrap();
    let kind = if ty == "f32" { Type::F32 } else { Type::F64 };
    let all = special(ty);
    for &x in &all {
        for &y in &all {
            let run = |m| match Machine::new(m).call(f, &[Val::new(kind, x), Val::new(kind, y)]) {
                Outcome::Returned(v) => v[0].lane(0) as u64,
                o => panic!("{o:?}\n{text}"),
            };
            let (a, b) = (run(&m), run(&after));
            assert!(a == b || is_nan(ty, a) && is_nan(ty, b), "{x:x} {y:x}: {a:x} became {b:x}\n{text}\n{after}");
        }
    }
    let after = after.to_string();
    after.matches("fneg").count() + after.matches("fconst").count()
}

#[test]
fn a_negation_goes_into_the_sum_with_the_same_zeros_and_nans() {
    for ty in ["f32", "f64"] {
        for body in [
            " v2 = fneg v1\n v3 = fadd v0, v2\n ret v3",
            " v2 = fneg v1\n v3 = fsub v0, v2\n ret v3",
            " v2 = fneg v0\n v3 = fadd v2, v1\n ret v3",
        ] {
            assert_eq!(negations_left(ty, body), 0, "{ty}\n{body}");
        }
        let one = if ty == "f32" { 1f32.to_bits() as u64 } else { 1f64.to_bits() };
        let sign = if ty == "f32" { 1u64 << 31 } else { 1 << 63 };
        for (zero, k, left) in [(0, one, 1), (0, one | sign, 1), (0, 0, 1), (0, sign, 1), (sign, one, 2)] {
            let body = format!(" v2 = fconst.{ty} 0x{zero:x}\n v3 = fsub v2, v0\n v4 = fconst.{ty} 0x{k:x}\n v5 = fadd v3, v4\n ret v5");
            assert!(negations_left(ty, &body) <= left, "{ty}\n{body}");
        }
    }
}
