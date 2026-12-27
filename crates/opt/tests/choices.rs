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

struct Named {
    text: String,
    first: u64,
    count: u64,
    is_told: bool,
}

fn named_cases(r: &mut Rng) -> Named {
    let (key, bits) = [("i8", 8), ("i16", 16), ("i32", 32), ("i64", 64)][r.below(4)];
    let all = u64::MAX >> (64 - bits);
    let (count, narrow) = (2 + r.below(8) as u64, r.below(3) == 0);
    let count = if narrow { 2 } else { count };
    let first = [0, 0, 1, 5, all, all - 1, all / 2, all / 2 + 1 - count / 2][r.below(8)] & all;
    let (ty, width) = if narrow { ("b1", 1) } else { [("i8", 8), ("i16", 16), ("i32", 32), ("i64", 64)][r.below(4)] };
    let mask = u64::MAX >> (64 - width);
    let apart = [0, 0, 1, 100, u64::MAX, r.int(64)][r.below(6)];
    let wrong = r.below(4) == 0;
    let key_of = |k: u64| first.wrapping_add(k) & all;
    let mut answers: Vec<u64> = (0..count).map(|k| key_of(k).wrapping_add(apart) & mask).collect();
    if wrong {
        let at = r.below(count as usize);
        answers[at] ^= 1 << r.below(width as usize);
    }
    let shown = |v: u64, bits: u64| (v << (64 - bits)) as i64 >> (64 - bits);
    let shared = r.below(5) == 0;
    let one = r.below(3) == 0;
    let joins = r.below(3) == 0;
    let mut t = format!("func @f(v0: ptr, v1: i64, v8: i64, v9: i64) -> i64 export {{\nb0:\n  v10 = load.{key} v0 + 0 align 1\n  switch v10 [");
    let mut order: Vec<u64> = (0..count).collect();
    for k in (1..count as usize).rev() {
        order.swap(k, r.below(k + 1));
    }
    let arm = |k: u64| if shared { 20 + k / 2 } else { 20 + k };
    let cases: Vec<String> = order.iter().map(|k| format!("{}: b{}", shown(key_of(*k), bits), arm(*k))).collect();
    t.push_str(&format!("{}, else b1]\n", cases.join(", ")));
    for k in (0..count).filter(|k| !shared || k % 2 == 0) {
        let own = if one { "v1".to_string() } else { format!("v{}", 200 + k) };
        let made = if one { String::new() } else { format!("  {own} = iconst.i64 77\n") };
        t.push_str(&format!("b{}:\n  v{} = iconst.{ty} {}\n{made}  jump b2(v{}, {own})\n", arm(k), 100 + k, if narrow { answers[k as usize] as i64 } else { shown(answers[k as usize], width) }, 100 + k));
    }
    t.push_str(if joins { "" } else { "b1:\n  v3 = iconst.i64 -12345\n  ret v3\n" });
    if joins {
        t.push_str(&format!("b1:\n  v3 = iconst.{ty} 1\n  jump b2(v3, v1)\n"));
    }
    let wide = if ty == "i64" { "  v6 = xor v4, v5\n" } else { "  v7 = zext.i64 v4\n  v6 = xor v7, v5\n" };
    t.push_str(&format!("b2(v4: {ty}, v5: i64):\n{wide}  ret v6\n}}\n"));
    let wraps = first.checked_add(count - 1).is_none_or(|last| last > all);
    let told = answers.windows(2).all(|w| w[1] == if narrow { w[0] ^ 1 } else { w[0].wrapping_add(1) & mask });
    Named { text: t, first, count, is_told: told && !shared && !wraps }
}

#[test]
fn cases_whose_answer_is_the_number_itself_are_one_test() {
    let r = &mut Rng::new(5);
    let mut told = 0;
    for turn in 0..4000 {
        let n = named_cases(r);
        let before = parse_module(&n.text).unwrap_or_else(|e| panic!("{e}\n{}", n.text));
        let mut after = before.clone();
        let opts = Opts { verify: true, ..Opts::default() };
        if turn % 2 == 0 {
            optimize_with(&mut after, &opts, &[pass_named("if-convert-late").unwrap()]);
        } else {
            optimize(&mut after, &opts);
        }
        let last = after.to_string();
        if n.is_told && turn % 2 == 0 {
            told += 1;
            assert!(!last.contains("switch"), "{}\n{last}", n.text);
        }
        let near = (0..n.count + 2).map(|k| n.first.wrapping_add(k).wrapping_sub(1));
        for key in near.chain([0, 255, u64::MAX, r.int(64)]) {
            let (x, y) = (run(&before, key, [9, 0, 0]), run(&after, key, [9, 0, 0]));
            assert_eq!(format!("{x:?}"), format!("{y:?}"), "key {key}\n{}\n{last}", n.text);
        }
    }
    assert!(told > 400, "{told}");
}

fn fields_by_kind(r: &mut Rng) -> (String, bool) {
    let far = r.below(3) == 0;
    let called = r.below(4) == 0;
    let first = r.below(3);
    let mut t = String::from("func @f(v0: ptr, v1: i64, v2: i64, v3: i64) -> i64 export {\nb0:\n  v4 = addr v0 + 64\n  v5 = load.i8 v0 + 0 align 1\n");
    t.push_str(&format!("  v6 = load.i32 v0 + {} align 1\n  v7 = load.i32 v4 + 0 align 1\n  v8 = load.i32 v4 + {} align 1\n  v9 = add v6, v7\n  v10 = add v9, v8\n", if far { 4 } else { 24 }, if far { 4 } else { 24 }));
    if called {
        t.push_str("  call @touch(v0)\n");
    }
        let test = |t: &mut String, at: usize, k: usize, ty: &str| {
        t.push_str(&format!("  v{at} = load.{ty} v0 + {k} align 1\n  v{} = load.{ty} v4 + {k} align 1\n  v{} = cmp.eq v{at}, v{}\n", at + 1, at + 2, at + 1));
    };
    t.push_str(["  switch v5 [0: b5, 1: b2, else b3]\n", "  switch v5 [0: b6, 1: b2, else b3]\n", "  switch v5 [1: b2, 2: b3, else b5]\n"][first]);
    t.push_str("b2:\n");
    test(&mut t, 20, 8, "i32");
    t.push_str("  jump b4(v22)\nb3:\n");
    test(&mut t, 40, 16, "i64");
    t.push_str("  jump b4(v42)\nb4(v51: b1):\n  br v51, b5, b6\nb5:\n  ret v1\nb6:\n  ret v2\n}\n");
    if called {
        t.push_str("func @touch(v0: ptr) noinline {\nb0:\n  v1 = iconst.i8 3\n  store v1, v0 + 9 align 1\n  ret\n}\n");
    }
    (t, !far && !called)
}

#[test]
fn what_each_kind_compares_is_read_ahead_only_between_fields_that_were_read() {
    let r = &mut Rng::new(3);
    let mut ahead = 0;
    for turn in 0..400 {
        let (text, is_between) = fields_by_kind(r);
        let before = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        let mut after = before.clone();
        optimize_with(&mut after, &Opts { verify: true, ..Opts::default() }, &[pass_named("if-convert-late").unwrap()]);
        let last = after.to_string();
        assert_eq!(!last.contains("switch"), is_between, "{text}\n{last}");
        ahead += is_between as u32;
        for _ in 0..12 {
            let mut bytes: Vec<u8> = (0..96).map(|k| if (8..24).contains(&(k % 64)) { r.below(2) as u8 * (k % 3 == 0) as u8 } else { 0 }).collect();
            bytes[0] = r.below(4) as u8;
            let run = |m: &Module| {
                let mut machine = Machine::with(m, Limits::default(), Box::new(NoHost)).unwrap();
                let place = machine.buffer(&bytes, 8).unwrap();
                machine.call(m.find("f").unwrap(), &[place, Val::i64(1), Val::i64(2), Val::i64(3)])
            };
            assert_eq!(format!("{:?}", run(&before)), format!("{:?}", run(&after)), "{turn} {bytes:?}\n{text}\n{last}");
        }
    }
    assert!(ahead > 100, "{ahead}");
}

fn read_on_one_side(r: &mut Rng) -> String {
    let size = [1u32, 2, 4, 8][r.below(4)];
    let ty = ["i8", "i16", "i32", "i64"][size.trailing_zeros() as usize];
    let short = r.below(3) == 0;
    let mut t = String::from("func @f(v0: ptr, v1: i64, v2: i64, v3: i64) -> i64 export {\nb0:\n  v4 = trunc.i32 v1\n  v5 = zext.i64 v4\n");
    let len = if short { "v5" } else { "v1" };
    let claim = format!("  valid v0, {len} * {size}\n");
    let tests = 1 + r.below(2);
    let claimed = r.below(tests + 1);
    for k in 0..tests {
        if claimed == k {
            t.push_str(&claim);
        }
        let cc = ["ult", "ule", "ugt", "uge", "eq", "ne", "slt", "sge"][r.below(8)];
        let (x, y) = match r.below(4) {
            0 => ("v2".to_string(), len.to_string()),
            _ if short && r.below(2) == 0 => {
                t.push_str(&format!("  v{} = iconst.i32 {}\n", 10 + k, r.below(6)));
                ("v4".to_string(), format!("v{}", 10 + k))
            }
            _ => {
                t.push_str(&format!("  v{} = iconst.i64 {}\n", 10 + k, r.below(6)));
                (len.to_string(), format!("v{}", 10 + k))
            }
        };
        let (x, y) = if r.below(2) == 0 { (x, y) } else { (y, x) };
        let next = format!("b{}", k + 1);
        let (a, b) = if r.below(2) == 0 { (next.as_str(), "b9") } else { ("b9", next.as_str()) };
        t.push_str(&format!("  v{} = cmp.{cc} {x}, {y}\n  br v{}, {a}, {b}\n{next}:\n", 20 + k, 20 + k));
    }
    if claimed == tests {
        t.push_str(&claim);
    }
    let (a, b) = if r.below(2) == 0 { ("b7", "b8(v2)") } else { ("b8(v2)", "b7") };
    t.push_str(&format!("  v30 = iconst.i64 1\n  v31 = and v3, v30\n  v32 = cmp.eq v31, v30\n  br v32, {a}, {b}\nb7:\n"));
    let at = r.below(5) as u32 * size + if r.below(4) == 0 { r.below(8) as u32 } else { 0 };
    if r.below(2) == 0 {
        t.push_str(&format!("  v40 = addr v0 + v2 * {size} + 0\n  v41 = load.{ty} v40 + {} align 1\n", if r.below(3) == 0 { at } else { 0 }));
    } else {
        t.push_str(&format!("  v41 = load.{ty} v0 + {at} align 1\n"));
    }
    let given = if size < 8 { t.push_str("  v42 = zext.i64 v41\n"); "v42" } else { "v41" };
    t.push_str(&format!("  jump b8({given})\nb8(v50: i64):\n  v51 = xor v50, v3\n  ret v51\nb9:\n  v52 = iconst.i64 99\n  ret v52\n}}\n"));
    t
}

#[test]
fn what_one_side_reads_is_read_before_only_where_it_is_there() {
    let r = &mut Rng::new(35);
    let (mut ahead, mut stayed, mut ran) = (0, 0, 0);
    for turn in 0..4000 {
        let text = read_on_one_side(r);
        let before = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        let mut after = before.clone();
        let opts = Opts { verify: true, ..Opts::default() };
        if turn % 2 == 0 {
            optimize_with(&mut after, &opts, &[pass_named("if-convert-late").unwrap()]);
        } else {
            optimize(&mut after, &opts);
        }
        let read = after.to_string().contains(" ahead");
        ahead += read as u32;
        stayed += (!read && after.to_string().contains("load.")) as u32;
        let size: u64 = text.split("valid v0, ").nth(1).and_then(|t| t.split(" * ").nth(1)?.lines().next()?.parse().ok()).unwrap();
        for len in 0..8u64 {
            let bytes: Vec<u8> = (0..len * size).map(|k| (k as u8).wrapping_mul(7).wrapping_add(3)).collect();
            for at in 0..6u64 {
                for way in [0, 1] {
                    let run = |m: &Module| {
                        let mut machine = Machine::with(m, Limits::default(), Box::new(NoHost)).unwrap();
                        let place = machine.buffer(&bytes, 8).unwrap();
                        machine.call(m.find("f").unwrap(), &[place, Val::i64(len as i64), Val::i64(at as i64), Val::i64(way)])
                    };
                    let x = run(&before);
                    if !matches!(x, Outcome::Returned(_)) {
                        continue;
                    }
                    ran += 1;
                    assert_eq!(format!("{x:?}"), format!("{:?}", run(&after)), "{len} {at} {way}\n{text}\n{after}");
                }
            }
        }
    }
    assert!(ahead > 300 && stayed > 300 && ran > 100_000, "{ahead} {stayed} {ran}");
}

fn exchanged(r: &mut Rng) -> (String, usize, bool) {
    let kinds = [("i8", 1), ("i32", 4), ("i64", 8), ("f32", 4), ("f64", 8)];
    let fields: Vec<(&str, usize)> = (0..2 + r.below(3)).map(|_| kinds[r.below(kinds.len())]).collect();
    let mut at = 0;
    let places: Vec<usize> = fields.iter().map(|f| (at, at += f.1).0).collect();
    let mut t = "func @f(v0: ptr nonnull) -> i64 export {\nb0:\n".to_string();
    for (k, (ty, _)) in fields.iter().enumerate() {
        t.push_str(&format!("  v{} = load.{ty} v0 + {} align 1\n  v{} = load.{ty} v0 + {} align 1\n", 2 * k + 1, places[k], 2 * k + 2, at + places[k]));
    }
    let mut next = 2 * fields.len() + 1;
    let mut put = |t: &mut String, op: String| {
        t.push_str(&format!("  v{next} = {op}\n"));
        next += 1;
        next - 1
    };
    let key = r.below(fields.len());
    let is_float = |k: usize| fields[k].0.starts_with('f');
    let ask = |k: usize, cc: &str| format!("{}.{cc} v{}, v{}", if is_float(k) { "fcmp" } else { "cmp" }, 2 * k + 2, 2 * k + 1);
    let mut cond = put(&mut t, ask(key, if is_float(key) { ["olt", "ogt"][r.below(2)] } else { ["slt", "ult", "ugt", "sge"][r.below(4)] }));
    if r.below(2) == 0 {
        let (same, other) = (put(&mut t, ask(key, if is_float(key) { "oeq" } else { "eq" })), r.below(fields.len()));
        let less = put(&mut t, ask(other, if is_float(other) { "olt" } else { "ult" }));
        let both = put(&mut t, format!("and v{same}, v{less}"));
        cond = put(&mut t, format!("or v{cond}, v{both}"));
    }
    let astray = r.below(4) == 0;
    let odd = r.below(fields.len());
    t.push_str(&format!("  br v{cond}, b1, b2\n"));
    for swapped in [true, false] {
        t.push_str(if swapped { "b1:\n" } else { "b2:\n" });
        for (k, place) in places.iter().enumerate() {
            let (mut x, mut y) = (2 * k + 1, 2 * k + 2);
            if swapped {
                (x, y) = (y, x);
            }
            if astray && k == odd {
                y = x;
            }
            t.push_str(&format!("  store v{x}, v0 + {place} align 1\n  store v{y}, v0 + {} align 1\n", at + place));
        }
        t.push_str("  jump b3\n");
    }
    t.push_str("b3:\n  v99 = iconst.i64 1\n  ret v99\n}\n");
    (t, 2 * at, astray)
}

#[test]
fn records_that_change_places_by_their_order_need_no_branch() {
    let r = &mut Rng::new(90);
    let (mut chosen, mut all) = (0, 0);
    for turn in 0..2000 {
        let (text, size, astray) = exchanged(r);
        let before = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        let mut after = before.clone();
        let opts = Opts { verify: true, ..Opts::default() };
        if turn % 2 == 0 {
            optimize_with(&mut after, &opts, &[pass_named("if-convert-late").unwrap()]);
        } else {
            optimize(&mut after, &opts);
        }
        let is_chosen = !after.to_string().contains("  br ");
        all += !astray as u32;
        chosen += (is_chosen && !astray) as u32;
        for data in 0..24 {
            let mut bytes: Vec<u8> = (0..size).map(|_| r.below(if data % 2 == 0 { 3 } else { 256 }) as u8).collect();
            if data % 3 == 0 {
                bytes.copy_within(0..size / 2, size / 2);
            }
            let run = |m: &Module| {
                let mut machine = Machine::with(m, Limits::default(), Box::new(NoHost)).unwrap();
                let place = machine.buffer(&bytes, 8).unwrap();
                let done = machine.call(m.find("f").unwrap(), std::slice::from_ref(&place));
                format!("{done:?} {:?}", machine.read(place, size as u64))
            };
            assert_eq!(run(&before), run(&after), "{text}\n{after}");
        }
    }
    assert_eq!(chosen, all);
}
