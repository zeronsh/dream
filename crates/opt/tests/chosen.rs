use dream_interp::{Limits, Machine, NoHost, Outcome, Val, rng::Rng};
use dream_ir::{Module, parse::parse_module, verify};
use dream_opt::{Opts, balance::BALANCE, chosen::CHOOSE_LOADED, dce::DCE, optimize, optimize_with, pass_named, simplify::SIMPLIFY};

fn places(r: &mut Rng) -> (String, usize, bool) {
    let (ty, size): (&str, i64) = [("i64", 8), ("i32", 4), ("f64", 8), ("i16", 2)][r.below(4)];
    let sum = if ty == "f64" { "fadd" } else { "add" };
    let start = r.below(3) as i64;
    let (first, second) = (r.below(8) as i64, r.below(8) as i64);
    let broken = r.below(5) == 0;
    let write = if broken { [format!(" store v{}, v1 + {}\n", 20, r.below(16) as i64 * size), " call @other()\n".into()][r.below(2)].clone() } else { String::new() };
    let (a, b) = (start + first, start + second);
    let index = match r.below(5) {
        0 => format!(" v30 = select v22, v3, v4\n v31 = add v2, v30\n"),
        1 => format!(" v30 = select v22, v12, v13\n v31 = or v30, v30\n"),
        2 => format!(" v29 = sext.i64 v22\n v28 = sub v3, v4\n v27 = and v28, v29\n v30 = add v27, v4\n v31 = add v30, v2\n"),
        3 => format!(" v29 = zext.i64 v22\n v28 = sub v3, v4\n v27 = mul v29, v28\n v30 = add v27, v4\n v31 = add v30, v2\n"),
        _ => format!(" v30 = select v22, v3, v4\n v31 = add v30, v2\n"),
    };
    let known = !matches!(index.as_bytes(), x if x.windows(5).any(|w| w == b" or v" || w == b" mul "));
    let last = match r.below(3) {
        0 => format!(" v32 = iconst.i64 {size}\n v33 = mul v31, v32\n v34 = addr v0 + v33 * 1 + {}\n v40 = load.{ty} v34 + {}\n", size * 2, -2 * size),
        1 => format!(" v34 = addr v0 + v31 * {size} + 0\n v35 = iconst.i64 {size}\n v36 = addr v1 + 0\n memcopy v36, v34, v35 align 1\n v40 = load.{ty} v1 + 0\n"),
        _ => format!(" v34 = addr v0 + v31 * {size} + {size}\n v40 = load.{ty} v34 + {}\n", -size),
    };
    let mut text = format!(
        "declare @other()\n\nfunc @f(v0: ptr, v1: ptr, v2: i64) -> {ty} {{
b0:
 v3 = iconst.i64 {a}
 v4 = iconst.i64 {b}
 v12 = add v2, v3
 v13 = add v2, v4
 v10 = addr v0 + v2 * {size} + {}
 v11 = addr v0 + v13 * {size} + 0
 v20 = load.{ty} v10 + 0
 v21 = load.{ty} v11 + 0
{} v22 = {} v20, v21
{index}{last} v41 = {sum} v40, v20
 ret v41
}}
",
        a * size,
        write,
        if ty == "f64" { "fcmp.olt" } else { "cmp.slt" },
    );
    if broken && write.contains("call") {
        text = text.replace(" call @other()\n", " v23 = iconst.i64 1\n v24 = iconst.i8 1\n memset v1, v24, v23\n");
    }
    (text, 0, known && !broken && a != b)
}

#[test]
fn a_place_chosen_of_two_that_were_read_is_not_read_again() {
    let mut chosen = 0;
    for seed in 0..2000 {
        let r = &mut Rng::new(seed);
        let (text, _, known) = places(r);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&m).unwrap();
        let mut after = m.clone();
        let loads = |m: &dream_ir::Module| m.to_string().matches(" = load").count() + m.to_string().matches("memcopy").count();
        optimize_with(&mut after, &Opts { verify: true, ..Opts::default() }, &[SIMPLIFY]);
        let before = loads(&after);
        optimize_with(&mut after, &Opts { verify: true, ..Opts::default() }, &[CHOOSE_LOADED, SIMPLIFY, DCE]);
        let lost = loads(&after) < before;
        chosen += lost as usize;
        assert!(lost || !known, "seed {seed}\n{after}");
        let f = m.find("f").unwrap();
        for _ in 0..4 {
            let bytes: Vec<u8> = (0..256).map(|_| r.below(256) as u8).collect();
            let at = r.below(8) as i64;
            let same = r.below(3) == 0 && !text.contains("memcopy");
            let run = |m| {
                let mut machine = Machine::new(m);
                let p = machine.buffer(&bytes, 8).ok().unwrap();
                let q = if same { p.clone() } else { machine.buffer(&bytes, 8).ok().unwrap() };
                match machine.call(f, &[p, q, Val::i64(at)]) {
                    Outcome::Returned(v) => v,
                    o => panic!("{o:?}\n{text}"),
                }
            };
            assert_eq!(run(&m), run(&after), "seed {seed}\n{text}\n{after}");
        }
    }
    assert!(chosen > 1000, "{chosen}");
}

#[test]
fn what_a_walk_carries_is_added_last_to_a_place() {
    for (state, input, shared) in [(8, 9, false), (9, 8, false), (8, 9, true), (9, 8, true)] {
        for size in [1, 2, 4] {
            let kept = if shared { "v17 = zext.i64 v12\n v13 = and v17, v10" } else { "v13 = zext.i64 v12" };
            let ty = format!("i{}", size * 8);
            let text = format!(
                "func @f(v0: ptr, v1: ptr, v2: i64) -> i64 {{
b0:
 v3 = iconst.i64 0
 jump b1(v3, v3)
b1(v4: i64, v5: i64):
 v6 = addr v1 + v4 * 1 + 0
 v7 = load.i8 v6 + 0
 v8 = zext.i64 v7
 v9 = add v5, v3
 v10 = add v{state}, v{input}
 v11 = addr v0 + v10 * {size} + 0
 v12 = load.{ty} v11 + 0
 {kept}
 v14 = iconst.i64 1
 v15 = add v4, v14
 v16 = cmp.ne v15, v2
 br v16, b1(v15, v13), b2
b2:
 ret v13
}}
"
            );

            let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
            let mut after = m.clone();
            optimize_with(&mut after, &Opts { verify: true, ..Opts::default() }, &[SIMPLIFY, BALANCE, DCE]);
            let shown = after.to_string();
            assert_eq!(shown.matches(" = addr ").count(), 3 - shared as usize, "{after}");
            assert_eq!(shown.matches(" = add ").count(), 1 + shared as usize, "{after}");
            let f = m.find("f").unwrap();
            let r = &mut Rng::new(size);
            let table: Vec<u8> = (0..512 * size).map(|k| if k % size == 0 { r.below(200) as u8 } else { 0 }).collect();
            let input: Vec<u8> = (0..64).map(|_| r.below(200) as u8).collect();
            let run = |m| {
                let mut machine = Machine::new(m);
                let (p, q) = (machine.buffer(&table, 8).ok().unwrap(), machine.buffer(&input, 1).ok().unwrap());
                machine.call(f, &[p, q, Val::i64(64)])
            };
            let (Outcome::Returned(x), Outcome::Returned(y)) = (run(&m), run(&after)) else { panic!("{after}") };
            assert_eq!(x, y, "{after}");
        }
    }
}

#[test]
fn a_loop_that_only_fetches_ahead_stays() {
    let text = "func @f(v0: ptr, v1: ptr, v2: i64) {
b0:
 v3 = iconst.i64 0
 v4 = iconst.i64 3
 jump b1(v3)
b1(v5: i64):
 v6 = addr v0 + v5 * 8 + 0
 v7 = load.ptr v6 + 0
 prefetch v7
 v8 = iconst.i64 1
 v9 = add v5, v8
 v10 = cmp.ult v9, v4
 br v10, b1(v9), b2
b2:
 ret
}
";
    let m = parse_module(text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    let mut after = m.clone();
    dream_opt::optimize(&mut after, &Opts { verify: true, ..Opts::default() });
    assert_eq!(after.to_string().matches("prefetch").count(), 3, "{after}");
}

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

fn kept_in_many_places(r: &mut Rng) -> String {
    let (op, ty) = (["add", "xor", "and", "or"][r.below(4)], ["i64", "i32"][r.below(2)]);
    let places = r.below(4) + 1;
    let mut text = format!("func @f(v0: ptr, v1: i32, v2: i32, v3: i64) -> i64 {{\nb0:\n v4 = {}\n", if ty == "i32" { "add v1, v2" } else { "add v3, v3" });
    let mut next = 5;
    let mut open = vec![[4, 3 - (ty == "i32") as usize][r.below(2)], 4];
    for k in 0..places {
        text.push_str(&format!(" v{next} = load.{ty} v0 + {}\n", 8 * k));
        open.push(next);
        next += 1;
    }
    let mut sums = vec![];
    while open.len() > 1 {
        let a = open.remove(r.below(open.len()));
        let b = open.remove(r.below(open.len()));
        text.push_str(&format!(" v{next} = {op} v{a}, v{b}\n"));
        open.push(next);
        sums.push(next);
        next += 1;
    }
    for _ in 0..r.below(5) + 1 {
        let what = if r.below(4) == 0 { sums[r.below(sums.len())] } else { open[0] };
        text.push_str(&format!(" store v{what}, v0 + {}\n", 8 * r.below(places + 1)));
    }
    text + " ret v3\n}\n"
}

#[test]
fn a_sum_that_is_kept_in_many_places_is_added_up_before_each() {
    let r = &mut Rng::new(11);
    let mut changed = 0;
    for turn in 0..4000 {
        let text = kept_in_many_places(r);
        let before = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&before).unwrap();
        let mut after = before.clone();
        optimize_with(&mut after, &Opts { verify: true, ..Opts::default() }, &[BALANCE]);
        changed += (after.to_string() != before.to_string()) as usize;
        let words: Vec<u8> = (0..64).map(|_| r.below(256) as u8).collect();
        let args = [0; 3].map(|_| r.next());
        assert_eq!(run(&before, &words, args), run(&after, &words, args), "turn {turn}\n{text}\n{after}");
    }
    assert!(changed > 1000, "{changed}");
}
