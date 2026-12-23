use dream_interp::{Limits, Machine, NoHost, Outcome, Val, rng::Rng};
use dream_ir::{Module, parse::parse_module};
use dream_opt::{Opts, optimize, optimize_with, pass_named};

fn arm(r: &mut Rng, first: u32, text: &mut String) -> String {
    let given = ["v1", "v2", "v3"];
    let mut last = given[r.below(3) as usize].to_string();
    for k in 0..r.below(3) as u32 {
        let v = format!("v{}", first + k);
        let op = ["add", "sub", "mul", "xor", "and", "or", "smin", "umax"][r.below(8) as usize];
        text.push_str(&format!("  {v} = {op} {last}, {}\n", given[r.below(3) as usize]));
        last = v;
    }
    last
}

fn program(r: &mut Rng) -> String {
    let key = ["i8", "i32", "i64"][r.below(3) as usize];
    let keys: [i64; 3] = [[1, 2, 0], [2, 0, 1], [-1, 1, 3], [5, 3, 2]][r.below(4) as usize];
    let four = r.below(2) == 0;
    let widened = r.below(3) == 0 && key != "i64";
    let mut t = format!("func @f(v0: ptr, v1: i64, v2: i64, v3: i64) -> i64 export {{\nb0:\n  v4 = load.{key} v0 + 0 align 1\n");
    let ty = if widened { "i64" } else { key };
    if widened {
        t.push_str("  v5 = zext.i64 v4\n");
    }
    let x = if widened { "v5" } else { "v4" };
    let more = r.below(3) == 0;
    let extra = |r: &mut Rng, v: String| if more { format!("{v}, v{}", 1 + r.below(2)) } else { v };
    if r.below(2) == 0 {
        let unsigned = r.below(2) == 0;
        let written = |k: i64| match ty {
            "i8" if unsigned => k as u8 as i64,
            "i32" if unsigned => k as u32 as i64,
            _ => k,
        };
        let third = if four { format!(", {}: b6", written(keys[2])) } else { String::new() };
        t.push_str(&format!("  switch {x} [{}: b1, {}: b2{third}, else b3]\n", written(keys[0]), written(keys[1])));
    } else {
        t.push_str(&format!("  v6 = iconst.{ty} {}\n  v7 = cmp.eq {x}, v6\n  br v7, b1, b5\nb5:\n  v8 = iconst.{ty} {}\n  v9 = cmp.ne {x}, v8\n  br v9, {}, b2\n", keys[0], keys[1], if four { "b7" } else { "b3" }));
        if four {
            t.push_str(&format!("b7:\n  v58 = iconst.{ty} {}\n  v59 = cmp.eq {x}, v58\n  br v59, b6, b3\n", keys[2]));
        }
    }
    for b in [1, 2, 3, 6].into_iter().take(3 + four as usize) {
        t.push_str(&format!("b{b}:\n"));
        let v = arm(r, 10 * b, &mut t);
        let v = extra(r, v);
        t.push_str(&format!("  jump b4({v})\n"));
    }
    t.push_str(if more { "b4(v50: i64, v51: i64):\n  v52 = sub v50, v51\n  ret v52\n}\n" } else { "b4(v50: i64):\n  ret v50\n}\n" });
    t
}

fn run(m: &Module, key: u64, args: [u64; 3]) -> Outcome {
    let mut machine = Machine::with(m, Limits::default(), Box::new(NoHost)).unwrap();
    let place = machine.buffer(&key.to_le_bytes(), 8).unwrap();
    machine.call(m.find("f").unwrap(), &[place, Val::i64(args[0] as i64), Val::i64(args[1] as i64), Val::i64(args[2] as i64)])
}

#[test]
fn a_match_that_becomes_a_choice_keeps_its_answers() {
    let r = &mut Rng::new(11);
    let mut chosen = [0; 2];
    for turn in 0..3000 {
        let text = program(r);
        let before = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        let mut after = before.clone();
        let opts = Opts { verify: true, ..Opts::default() };
        if turn % 2 == 0 {
            optimize_with(&mut after, &opts, &[pass_named("if-convert-late").unwrap()]);
        } else {
            optimize(&mut after, &opts);
        }
        let last = after.to_string();
        chosen[text.contains("b6:") as usize] += (last.matches("select").count() == 2 + text.contains("b6:") as usize && !last.contains("switch") && !last.contains("  br ")) as u32;
        for key in [0, 1, 2, 3, 5, 255, 256, u32::MAX as u64, 1 << 32, (1 << 32) + 1, u64::MAX, r.int(64)] {
            let args = [r.int(64), r.int(8), r.int(64)];
            let (x, y) = (run(&before, key, args), run(&after, key, args));
            assert_eq!(format!("{x:?}"), format!("{y:?}"), "key {key} {args:?}\n{text}\n{after}");
        }
    }
    assert!(chosen[0] > 350 && chosen[1] > 100, "{chosen:?}");
}
