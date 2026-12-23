use dream_interp::{Limits, Machine, NoHost, Outcome, Val, rng::Rng};
use dream_ir::{Module, parse::parse_module};
use dream_opt::{Opts, optimize, optimize_with, pass_named};

const WORDS: u64 = 64;

fn program(r: &mut Rng) -> String {
    let (step, first) = ([4u64, 8, 16][r.below(3) as usize], ["1", "2", "0"][r.below(3) as usize]);
    let along = if r.below(4) == 0 { 1 } else { first.parse::<i64>().unwrap() << 2 };
    let shift = if r.below(5) == 0 { 1 } else { 2 };
    let off = [0, 4, 8][r.below(3) as usize];
    let written = |r: &mut Rng| if r.below(6) == 0 { format!("  store v2, v0 + {} align 1\n", 4 * r.below(32)) } else { String::new() };
    let mut t = format!(
        "func @f(v0: ptr, v1: i32, v2: i32, v3: i64) -> i64 export {{\nb0:\n  v4 = iconst.i64 {first}\n  v5 = iconst.i64 {along}\n  v6 = iconst.i64 {shift}\n  v7 = iconst.i64 0\n  v8 = iconst.i64 1\n  jump b1(v4, v5, v7, v7)\nb1(v10: i64, v11: i64, v12: i64, v13: i64):\n"
    );
    t.push_str(&format!("  v14 = addr v0 + v10 * {} + 0\n  v15 = load.i32 v14 + {off} align 1\n", 4 * step));
    t.push_str(&written(r));
    t.push_str(&format!("  v16 = load.i32 v14 + {} align 1\n", off as u64 + if r.below(6) == 0 { 4 } else { step }));
    t.push_str(&written(r));
    t.push_str(&format!("  v17 = cmp.{} v16, v15\n  v18 = zext.i64 v17\n  v19 = add {}\n  v20 = addr v0 + v19 * {step} + 0\n", ["ult", "eq", "sgt"][r.below(3) as usize], ["v11, v18", "v18, v11"][r.below(2) as usize]));
    t.push_str(&written(r));
    t.push_str(&format!("  v21 = load.i32 v20 + {off} align 1\n  v22 = zext.i64 v21\n  v23 = mul v13, v3\n  v24 = add v23, v22\n  v25 = add v12, v8\n  v26 = iconst.i64 3\n  v27 = and v22, v26\n  v28 = sext.i64 v17\n  v29 = and v27, v28\n  v30 = add v7, v29\n  v31 = shl v30, v6\n  v32 = cmp.ult v25, v26\n  br v32, b1(v30, v31, v25, v24), b2\nb2:\n  ret v24\n}}\n"));
    t
}

fn run(m: &Module, words: &[u8], args: [u64; 3]) -> (Outcome, Vec<u8>) {
    let mut machine = Machine::with(m, Limits::default(), Box::new(NoHost)).unwrap();
    let place = machine.buffer(words, 8).unwrap();
    let out = machine.call(m.find("f").unwrap(), &[place, Val::i32(args[0] as i32), Val::i32(args[1] as i32), Val::i64(args[2] as i64)]);
    let left = if matches!(out, Outcome::Returned(_)) { machine.read(place, words.len() as u64).unwrap().0 } else { vec![] };
    (out, left)
}

#[test]
fn a_value_loaded_before_is_chosen_and_never_a_stale_one() {
    let r = &mut Rng::new(3);
    let mut chosen = 0;
    for turn in 0..4000 {
        let text = program(r);
        let before = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        let mut after = before.clone();
        let opts = Opts { verify: true, ..Opts::default() };
        if turn % 2 == 0 {
            optimize_with(&mut after, &opts, &[pass_named("choose-loaded").unwrap()]);
            chosen += after.to_string().contains("select") as u32;
        } else {
            optimize(&mut after, &opts);
        }
        for _ in 0..4 {
            let words: Vec<u8> = (0..WORDS * 16).map(|k| if k % 4 == 0 { r.below(4) as u8 } else { 0 }).collect();
            let args = [r.int(32), r.below(4) as u64, r.int(64)];
            let (x, y) = (run(&before, &words, args), run(&after, &words, args));
            assert_eq!(format!("{x:?}"), format!("{y:?}"), "{args:?}\n{text}\n{after}");
        }
    }
    assert!(chosen > 300, "{chosen}");
}
