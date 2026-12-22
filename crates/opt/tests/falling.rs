use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{parse::parse_module, verify};
use dream_opt::{Opts, loops, optimize_with};

fn between(r: &mut Rng) -> (String, &'static str) {
    let ty = ["i64", "i64", "i32", "i8"][r.below(4)];
    let again = ["ult", "ult", "ult", "ule", "ne", "slt", "ugt"][r.below(7)];
    let enter = ["ult", "ult", "ult", "ule", "ne"][r.below(5)];
    let turned = r.below(2) == 0;
    let (up, down) = (r.below(3), if r.below(4) == 0 { 2 } else { 1 });
    let cc = |cc: &str, a: &str, b: &str| {
        let swapped = match cc {
            "ult" => "ugt",
            "ugt" => "ult",
            "ule" => "uge",
            "slt" => "sgt",
            x => x,
        };
        if turned { format!("cmp.{swapped} {b}, {a}") } else { format!("cmp.{cc} {a}, {b}") }
    };
    let step = if r.below(2) == 0 { format!("sub v5, v{}", 6 + down) } else { format!("add v5, v{}", 10 + down) };
    let test = ["ult", "ule", "ugt", "ne"][r.below(4)];
    let limit = [16, 9, 3, 40][r.below(4)];
    let late = if r.below(3) == 0 { " v19 = cmp.eq v18, v4\n check.assert v19\n" } else { "" };
    let text = format!(
        "func @f(v0: {ty}, v1: {ty}) -> i64 export {{
 slot s0 8 align 8
b0:
 v2 = slotaddr s0+0
 v3 = iconst.i64 1
 store v3, v2 + 0 align 8
 v20 = {}
 br v20, b1(v0, v1), b2
b1(v4: {ty}, v5: {ty}):
 v6 = iconst.{ty} 0
 v7 = iconst.{ty} 1
 v8 = iconst.{ty} 2
 v10 = iconst.{ty} 0
 v11 = iconst.{ty} -1
 v12 = iconst.{ty} -2
 v13 = iconst.{ty} {limit}
 v14 = cmp.{test} v5, v13
 check.bounds v14
 v15 = load.i64 v2 + 0 align 8
 v16 = iconst.i64 31
 v17 = mul v15, v16
 v18 = add v4, v6
{late} v21 = zext.i64 v{}
 v22 = add v17, v21
 store v22, v2 + 0 align 8
 v23 = add v4, v{}
 v24 = {step}
 v25 = {}
 br v25, b1(v23, v24), b2
b2:
 v26 = load.i64 v2 + 0 align 8
 ret v26
}}",
        cc(enter, "v0", "v1"),
        if ty == "i64" { "14" } else { "5" },
        6 + up,
        cc(again, "v23", "v24"),
    );
    (text, ty)
}

#[test]
fn a_check_of_a_falling_place_is_done_once() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(800);
    let (mut lifted, mut trapped, mut returned) = (0, 0, 0);
    for seed in 0..count {
        let r = &mut Rng::new(seed);
        let (text, ty) = between(r);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&m).unwrap();
        let mut after = m.clone();
        optimize_with(&mut after, &Opts { verify: true, ..Opts::default() }, &[loops::MAIN]);
        let shown = after.to_string();
        lifted += (shown.find("check.bounds") < shown.find("load.i64")) as u64;
        let f = m.find("f").unwrap();
        for _ in 0..12 {
            let bits = match ty {
                "i64" => 64,
                "i32" => 32,
                _ => 8,
            };
            let whole = u64::MAX >> (64 - bits);
            let one = |r: &mut Rng| [r.below(4) as u64, r.below(20) as u64, r.below(45) as u64, whole - r.below(3) as u64][r.below(4)];
            let args = [one(r), one(r)].map(|v| Val::new(m.decls[f].sig.params[0].ty, v));
            let run = |m| {
                let mut machine = Machine::new(m);
                machine.fuel = 20_000;
                match machine.call(f, &args) {
                    Outcome::Returned(v) => Some(format!("{:#x}", v[0].w[0])),
                    Outcome::Trapped(t, _) => Some(format!("{t:?}")),
                    Outcome::OutOfFuel => None,
                    o => panic!("seed {seed}: {o:?}\n{text}\n{m}"),
                }
            };
            let (Some(x), Some(y)) = (run(&m), run(&after)) else { continue };
            assert_eq!(x, y, "seed {seed}: {args:?}\n{text}\n{after}");
            trapped += (x == "Bounds") as u64;
            returned += x.starts_with("0x") as u64;
        }
    }
    assert!(lifted * 8 > count && trapped > count && returned > count, "{lifted} lifted, {trapped} trapped, {returned} returned of {count}");
}
