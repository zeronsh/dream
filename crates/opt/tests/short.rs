use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{parse::parse_module, verify};
use dream_opt::{Opts, control, loops, optimize_with, simplify};

fn mirrored(cc: &str) -> &str {
    match cc {
        "ult" => "ugt",
        "ule" => "uge",
        "slt" => "sgt",
        "sle" => "sge",
        "ugt" => "ult",
        "sge" => "sle",
        x => x,
    }
}

fn few_turns(r: &mut Rng) -> (String, u32) {
    let bits = [64, 64, 32, 8][r.below(4)];
    let ty = format!("i{bits}");
    let start = |r: &mut Rng, v: &str, to: u32| {
        let mask = [0, 1, 3, 3, 7, 7, 15][r.below(7)];
        let from = match r.below(10) {
            0 => -(r.below(12) as i64),
            1 => (1i64 << (bits - 2)) - 6 + (1i64 << (bits - 2)),
            2 => r.below(9) as i64,
            _ => 0,
        };
        format!(" v{} = iconst.{ty} {mask}\n v{} = and {v}, v{}\n v{} = iconst.{ty} {from}\n v{to} = add v{}, v{}\n", to + 1, to + 2, to + 1, to + 3, to + 2, to + 3)
    };
    let (a, b) = (start(r, "v0", 10), start(r, "v1", 20));
    let (up, down) = ([1, 1, 1, 2, 3, 0, -1][r.below(7)], [1, 1, 0, 0, 0, 2, -1][r.below(7)]);
    let cc = ["ult", "ult", "ult", "ule", "slt", "sle", "ne", "ugt", "sge"][r.below(9)];
    let test = |r: &mut Rng, to: &str, x: &str, y: &str| if r.below(3) == 0 { format!(" {to} = cmp.{} {y}, {x}\n", mirrored(cc)) } else { format!(" {to} = cmp.{cc} {x}, {y}\n") };
    let early = r.below(3) == 0;
    let body = format!(" v40 = mul v32, v7\n v41 = zext.i64 v{}\n v42 = add v40, v41\n v43 = and v42, v7\n v44 = cmp.eq v43, v6\n", if r.below(2) == 0 { 30 } else { 31 }).replace("zext.i64", if bits == 64 { "add v6," } else { "zext.i64" });
    let steps = format!(" v50 = iconst.{ty} {up}\n v51 = iconst.{ty} {}\n v52 = add v30, v50\n v53 = add v31, v51\n", -down);
    let (to_latch, latch) = if early { (" br v44, b4(v42), b3\n", "b3:\n") } else { ("", "") };
    let text = if r.below(2) == 0 {
        let c = test(r, "v33", "v30", "v31");
        format!("b1(v30: {ty}, v31: {ty}, v32: i64):\n{c} br v33, b2, b4(v32)\nb2:\n{body}{to_latch}{latch}{steps} jump b1(v52, v53, v42)\n")
    } else {
        let c = test(r, "v33", "v52", "v53");
        format!("b1(v30: {ty}, v31: {ty}, v32: i64):\n{body}{to_latch}{latch}{steps}{c} br v33, b1(v52, v53, v42), b4(v42)\n")
    };
    (format!("func @f(v0: {ty}, v1: {ty}) -> i64 export {{\nb0:\n v5 = iconst.i64 1\n v6 = iconst.i64 0\n v7 = iconst.i64 31\n{a}{b} jump b1(v10, v20, v5)\n{text}b4(v60: i64):\n ret v60\n}}"), bits)
}

#[test]
fn loops_of_few_turns_are_laid_out_flat() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(1500);
    let (mut flat, mut returned) = (0, 0);
    for seed in 0..count {
        let r = &mut Rng::new(seed);
        let (text, bits) = few_turns(r);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&m).unwrap();
        let mut after = m.clone();
        optimize_with(&mut after, &Opts { verify: true, ..Opts::default() }, &[simplify::SIMPLIFY, control::CLEAN_CFG, loops::MAIN]);
        let f = m.find("f").unwrap();
        let body = after.bodies[f].as_ref().unwrap();
        flat += Loops::compute(body, &Cfg::compute(body)).loops.is_empty() as u64;
        for _ in 0..16 {
            let args = [0; 2].map(|_| Val::new(m.decls[f].sig.params[0].ty, r.next() >> (64 - bits)));
            let run = |m| {
                let mut machine = Machine::new(m);
                machine.fuel = 5_000;
                match machine.call(f, &args) {
                    Outcome::Returned(v) => Some(v[0].w[0]),
                    Outcome::OutOfFuel => None,
                    o => panic!("seed {seed}: {o:?}\n{text}\n{m}"),
                }
            };
            let (Some(x), Some(y)) = (run(&m), run(&after)) else { continue };
            assert_eq!(x, y, "seed {seed}: {args:?}\n{text}\n{after}");
            returned += 1;
        }
    }
    assert!(flat * 12 > count && returned > count * 8, "{flat} are flat, {returned} returned, of {count}");
}
