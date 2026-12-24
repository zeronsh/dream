use super::Text;

fn ptr() -> (&'static str, String) {
    ("ptr", String::new())
}
fn long() -> (&'static str, String) {
    ("i64", String::new())
}

fn filler(t: &mut Text, seed: &str, many: usize) -> String {
    let mut x = seed.to_string();
    let k = t.i64(0x9e37_79b9);
    for _ in 0..many {
        let op = t.r.pick(&["mul", "xor", "add", "sub"]);
        x = t.v(format_args!("{op} {x}, {k}"));
    }
    x
}

struct Turns {
    i: String,
    sum: String,
    top: String,
    out: String,
}

fn enter(t: &mut Text, start: &str) -> Turns {
    let [top, out] = t.labels();
    t.line(format_args!("jump {top}({start}, {start})"));
    let [i, sum] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&sum, "i64")]);
    Turns { i, sum, top, out }
}

fn leave(t: &mut Text, l: &Turns, sum: &str, most: &str) {
    let one = t.i64(1);
    let next = t.add(&l.i, &one);
    let more = t.v(format_args!("cmp.ult {next}, {most}"));
    t.line(format_args!("br {more}, {}({next}, {sum}), {}", l.top, l.out));
    t.open(&l.out);
}

pub fn published(t: &mut Text) {
    let zeros = "00".repeat(16);
    t.globals.push_str(&format!("global $kept align 8 writable x{zeros}\n"));
    let how = t.callee();
    t.func("keep", &[ptr(), ptr()], "i64", how, "");
    let cell = t.v("global $kept+0");
    let whom = t.r.pick(&["v0", "v0", "v1"]);
    let kept = match t.r.below(4) {
        0 => t.v(format_args!("bitcast.i64 {whom}")),
        1 => t.v(format_args!("ptrtoint.i64 {whom}")),
        _ => whom.into(),
    };
    t.line(format_args!("store {kept}, {cell} + 0 align 8"));
    let r = t.i64(1);
    t.end(&r);
    let how = t.callee();
    t.func("use", &[long()], "i64", how, "");
    let cell = t.v("global $kept+0");
    let p = t.v(format_args!("load.ptr {cell} + 0 align 8"));
    let x = t.v(format_args!("load.i64 {p} + 0 align 8"));
    let y = t.add(&x, "v0");
    if t.r.chance(80) {
        t.line(format_args!("store {y}, {p} + 0 align 8"));
    }
    t.end(&x);
    t.main("  slot s0 16 align 8\n  slot s1 16 align 8\n");
    let places = [t.v("slotaddr s0+0"), t.v("slotaddr s1+0"), t.v("addr v0 + 64")];
    let [zero, one] = [0, 1].map(|k| t.i64(k));
    for p in &places {
        t.line(format_args!("store {one}, {p} + 0 align 8"));
        t.line(format_args!("store {zero}, {p} + 8 align 8"));
    }
    let [a, b] = [0, 1].map(|_| places[t.r.below(3)].clone());
    t.v(format_args!("call @keep({a}, {b})"));
    let most = t.r.range(1, 20) as i64;
    let most = t.i64(most);
    let l = enter(t, &zero);
    let mut sum = l.sum.clone();
    for _ in 0..t.r.range(2, 6) {
        let p = places[t.r.below(3)].clone();
        match t.r.below(6) {
            0 => {
                let r = t.v(format_args!("call @use({one})"));
                sum = t.add(&sum, &r);
            }
            1 => t.line(format_args!("store {sum}, {p} + 0 align 8")),
            2 => t.line("fence seqcst"),
            3 => {
                let [rare, on] = t.labels();
                let c = t.v(format_args!("cmp.eq {}, {one}", l.i));
                t.line(format_args!("br {c}, {rare}, {on}"));
                t.open(&rare);
                t.v(format_args!("call @use({one})"));
                t.line(format_args!("jump {on}"));
                t.open(&on);
            }
            _ => {
                let x = t.v(format_args!("load.i64 {p} + 0 align 8"));
                let three = t.i64(3);
                let y = t.v(format_args!("mul {sum}, {three}"));
                sum = t.add(&x, &y);
            }
        }
    }
    leave(t, &l, &sum, &most);
    for p in &places {
        let x = t.v(format_args!("load.i64 {p} + 0 align 8"));
        sum = t.add(&sum, &x);
    }
    t.end(&sum);
}

pub fn claimed(t: &mut Text) {
    let far = t.r.range(1, 4) as i64;
    let how = t.callee();
    t.func("rare", &[ptr()], "i64", how, "");
    let x = t.v("load.i64 v0 + 0 align 8");
    let k = t.i64(5);
    let y = t.add(&x, &k);
    t.line(format_args!("store {y}, v0 + 0 align 8"));
    t.end(&x);
    let how = t.callee();
    let classes = "  alias a0 domain 1 class 0 depth 1\n  alias a1 domain 1 class 1 depth 1\n";
    t.func("f", &[ptr(), ptr(), long(), ptr()], "i64", how, classes);
    let zero = t.i64(0);
    let l = enter(t, &zero);
    let own = t.v(format_args!("addr v0 + {} * 8", l.i));
    let mut sum = l.sum.clone();
    let reads = t.r.range(1, 4);
    let at = t.r.below(reads);
    for k in 0..reads {
        if k == at {
            let v = filler(t, &sum.clone(), 1);
            t.line(format_args!("store {v}, {own} + 0 align 8 alias a0"));
        }
        let (p, off, class) = match t.r.below(4) {
            0 => ("v1".to_string(), 0, ""),
            1 => ("v3".to_string(), 0, ""),
            _ => (own.clone(), far * 8, " alias a1"),
        };
        let x = t.v(format_args!("load.i64 {p} + {off} align 8{class}"));
        sum = t.add(&sum, &x);
    }
    if t.r.chance(70) {
        let [rare, on] = t.labels();
        let k = t.r.range(0, 12) as i64;
        let k = t.i64(k);
        let c = t.v(format_args!("cmp.eq {}, {k}", l.i));
        t.line(format_args!("br {c}, {rare}, {on}"));
        t.open(&rare);
        t.v("call @rare(v3)");
        t.line(format_args!("jump {on}"));
        t.open(&on);
    }
    leave(t, &l, &sum, "v2");
    t.end(&sum);
    t.main("");
    let [p, q, r] = [0, 1, 2].map(|_| {
        let at = t.r.below(20) * 8;
        t.v(format_args!("addr v0 + {at}"))
    });
    let turns = t.r.range(1, 70) as i64;
    let turns = t.i64(turns);
    let x = t.v(format_args!("call @f({p}, {q}, {turns}, {r})"));
    t.end(&x);
}

pub fn by_turns(t: &mut Text) {
    let how = t.callee();
    t.func("rare", &[ptr()], "i64", how, "");
    let x = t.v("load.i64 v0 + 64 align 8");
    let k = t.i64(3);
    let y = t.add(&x, &k);
    t.line(format_args!("store {y}, v0 + 64 align 8"));
    if t.r.chance(50) {
        t.line(format_args!("store {y}, v0 + 72 align 8"));
    }
    t.end(&x);
    let how = t.callee();
    let classes = "  alias a0 domain 1 class 0 depth 1\n  alias a1 domain 1 class 1 depth 1\n";
    t.func("f", &[("ptr", " noalias".into()), ("ptr", " deref 8 align 8".into()), long(), ptr()], "i64", how, classes);
    let [zero, one, most] = [0, 1, 2].map(|k| t.i64(k));
    let l = enter(t, &zero);
    let mut sum = l.sum.clone();
    for k in 0..t.r.range(1, 3) {
        let x = t.v(format_args!("load.i64 v0 + {} align 8", 64 + 8 * (k % 2)));
        sum = t.add(&sum, &x);
    }
    let [writes, reads, on, rare, last] = t.labels();
    let mask = if t.r.chance(70) { &one } else { &most };
    let low = t.v(format_args!("and {}, {mask}", l.i));
    let c = t.v(format_args!("cmp.eq {low}, {zero}"));
    t.line(format_args!("br {c}, {writes}, {reads}"));
    t.open(&writes);
    let kept = if t.r.chance(60) { &l.i } else { &sum };
    t.line(format_args!("store {kept}, v3 + 0 align 8 alias a1"));
    t.line(format_args!("jump {on}({sum})"));
    t.open(&reads);
    let sure = if t.r.chance(70) { " deref" } else { "" };
    let x = t.v(format_args!("load.i64 v1 + 0 align 8{sure} alias a0"));
    let y = t.add(&sum, &x);
    t.line(format_args!("jump {on}({y})"));
    let [got] = t.names();
    t.open_with(&on, &[(&got, "i64")]);
    if t.r.chance(85) {
        let k = t.r.range(0, 12) as i64;
        let k = t.i64(k);
        let c = t.v(format_args!("cmp.eq {}, {k}", l.i));
        t.line(format_args!("br {c}, {rare}, {last}"));
        t.open(&rare);
        t.v("call @rare(v0)");
    }
    t.line(format_args!("jump {last}"));
    t.open(&last);
    let sum = filler(t, &got, 1);
    leave(t, &l, &sum, "v2");
    t.end(&sum);
    t.main("");
    let p = t.v("addr v0 + 256");
    let turns = t.r.range(2, 40) as i64;
    let turns = t.i64(turns);
    let x = t.v(format_args!("call @f(v0, {p}, {turns}, {p})"));
    t.end(&x);
}

pub fn reloaded(t: &mut Text) {
    let how = t.callee();
    t.func("f", &[ptr(), long(), long()], "i64", how, "");
    let zero = t.i64(0);
    let l = enter(t, &zero);
    let base = if t.r.chance(70) { t.v("load.ptr v0 + 0 align 8") } else { "v0".into() };
    let at = t.v(format_args!("addr {base} + {} * 8", l.i));
    let off = t.r.range(2, 6) * 8;
    let x = t.v(format_args!("load.i64 {at} + {off} align 8"));
    let mixed = filler(t, &x, 1);
    let ahead = t.r.range(0, 3) * 8;
    t.line(format_args!("store {mixed}, {at} + {} align 8", off + ahead));
    if t.r.chance(30) {
        let other = t.v(format_args!("addr {base} + v2 * 8"));
        t.line(format_args!("store {other}, v0 + 0 align 8"));
    }
    let sum = filler(t, &l.sum.clone(), 1);
    let sum = t.add(&sum, &x);
    leave(t, &l, &sum, "v1");
    t.end(&sum);
    t.main("");
    let home = t.r.range(0, 4) * 8;
    let to = t.v(format_args!("addr v0 + {home}"));
    t.line(format_args!("store {to}, v0 + 0 align 8"));
    let turns = t.r.range(1, 60) as i64;
    let step = t.r.range(0, 2) as i64;
    let [turns, step] = [turns, step].map(|k| t.i64(k));
    let x = t.v(format_args!("call @f(v0, {turns}, {step})"));
    t.line(format_args!("store {turns}, v0 + 0 align 8"));
    t.end(&x);
}

pub fn guarded(t: &mut Text) {
    let how = t.callee();
    t.func("f", &[ptr(), long(), long(), long()], "i64", how, "");
    let [zero, seven] = [0, 7].map(|k| t.i64(k));
    let before = t.r.chance(70);
    let guard = before.then(|| t.v(format_args!("cmp.ne v2, {zero}")));
    let l = enter(t, &zero);
    let guard = guard.unwrap_or_else(|| t.v(format_args!("cmp.ne v2, {zero}")));
    let [ask, work, on, stop] = t.labels();
    t.line(format_args!("br {guard}, {ask}, {on}({})", l.sum));
    t.open(&ask);
    let op = t.r.pick(&["udiv", "sdiv", "urem", "srem"]);
    let of = if t.r.chance(50) { "v3" } else { l.sum.as_str() };
    let q = t.v(format_args!("{op} {of}, v2"));
    let c = if t.r.chance(60) { t.v(format_args!("cmp.ult {}, v3", l.i)) } else { t.v(format_args!("cmp.ult {}, {q}", l.i)) };
    let leaves = t.r.chance(30);
    let other = if leaves { stop.clone() } else { format!("{on}({})", l.sum) };
    t.line(format_args!("br {c}, {work}, {other}"));
    t.open(&work);
    let kept = t.add(&l.sum, &q);
    t.line(format_args!("store {kept}, v0 + 0 align 8"));
    t.line(format_args!("jump {on}({kept})"));
    let [got] = t.names();
    t.open_with(&on, &[(&got, "i64")]);
    let at = t.v(format_args!("addr v0 + {} * 8", l.i));
    let x = t.v(format_args!("load.i64 {at} + 0 align 8"));
    let sum = t.add(&got, &x);
    let many = t.r.pick(&[0, 3, 100, 100]);
    let sum = filler(t, &sum, many);
    leave(t, &l, &sum, "v1");
    t.end_early(&sum);
    if leaves {
        t.open(&stop);
        t.end_early(&seven);
    }
    t.out.push_str("}\n");
    t.main("");
    let mut all = t.i64(0);
    for _ in 0..3 {
        let turns = t.r.range(1, 40) as i64;
        let (by, of) = (t.r.pick(&[0, 0, 1, 3, -3]), t.r.pick(&[0, 5, 30, 100]));
        let [turns, by, of] = [turns, by, of].map(|k| t.i64(k));
        let x = t.v(format_args!("call @f(v0, {turns}, {by}, {of})"));
        all = t.add(&all, &x);
    }
    t.end(&all);
}

pub fn ordered(t: &mut Text) {
    let ty = t.r.pick(&["i64", "i64", "i32"]);
    let param = || (ty, String::new());
    let how = t.callee();
    t.func("f", &[param(), param(), param()], "i64", how, "");
    let count = t.r.range(3, 8);
    let labels: Vec<String> = (0..count + 3).map(|_| t.labels::<1>()[0].clone()).collect();
    let near = t.r.range(0, 30) as i64;
    let kinds = [0, 1, 2].map(|k| t.int(ty, k));
    let first = t.r.pick(&["ult", "ule", "ule", "ugt", "eq"]);
    let first = t.v(format_args!("cmp.{first} v0, v1"));
    let then = if t.r.chance(50) {
        "v2".to_string()
    } else {
        let c = t.r.pick(&["eq", "ult", "uge"]);
        let c = t.v(format_args!("cmp.{c} v0, v1"));
        t.v(format_args!("select {c}, {}, {}", kinds[1], kinds[2]))
    };
    let sides = if t.r.chance(75) { [&kinds[0], &then] } else { [&then, &kinds[0]] };
    let order = t.v(format_args!("select {first}, {}, {}", sides[0], sides[1]));
    let (asks, alike) = (t.r.pick(&[0, 40, 50]), t.r.pick(&[0, 60, 100]));
    let mut leaves = vec![];
    t.line(format_args!("jump {}", labels[0]));
    for k in 0..count {
        t.open(&labels[k]);
        let [x, y] = if t.r.chance(alike) { ["v0", "v1"] } else { [0, 1].map(|_| t.r.pick(&["v0", "v1", "v2"])) }.map(String::from);
        let y = if x == y || alike == 0 && t.r.chance(30) {
            let c = near + t.r.range(0, 3) as i64;
            t.int(ty, c)
        } else {
            y
        };
        let all = ["ult", "eq", "ule", "ugt", "uge", "ne", "slt", "sge"];
        let cc = t.r.pick(&all[..if alike == 0 { 8 } else { 3 }]);
        let (x, y) = match t.r.below(100) {
            r if r < asks => (order.clone(), kinds[t.r.pick(&[0, 1, 1, 1, 2])].clone()),
            r if r < 90 => (x, y),
            _ => ("v2".into(), kinds[0].clone()),
        };
        let c = t.v(format_args!("cmp.{cc} {x}, {y}"));
        let [a, b] = [0, 1].map(|_| t.r.range(k + 1, count + 2));
        if t.r.chance(35) {
            let w = t.v("add v0, v1");
            let [own] = t.labels();
            t.line(format_args!("br {c}, {own}, {}", labels[a]));
            leaves.push((own, w));
        } else {
            t.line(format_args!("br {c}, {}, {}", labels[a], labels[b]));
        }
    }
    for (own, w) in leaves {
        t.open(&own);
        let w = t.v(format_args!("mul {w}, v1"));
        let w = t.wide(ty, &w);
        t.end_early(&w);
    }
    for k in 0..3 {
        t.open(&labels[count + k]);
        let r = t.i64(k as i64 + 1);
        t.end_early(&r);
    }
    t.out.push_str("}\n");
    t.main("");
    let mut all = t.i64(0);
    let five = t.i64(5);
    for _ in 0..12 {
        let args = [0, 1, 2].map(|_| {
            let c = match t.r.below(10) {
                0 => -1,
                1..6 => near + t.r.range(0, 2) as i64,
                _ => t.r.range(0, 3) as i64,
            };
            t.int(ty, c)
        });
        let x = t.v(format_args!("call @f({})", args.join(", ")));
        let y = t.v(format_args!("mul {all}, {five}"));
        all = t.add(&x, &y);
    }
    t.end(&all);
}

pub fn short_words(t: &mut Text) {
    let how = t.callee();
    t.func("f", &[ptr()], "i64", how, "");
    let ty = t.r.pick(&["i32", "i32", "i16"]);
    let bits = 8 * super::bytes(ty);
    let word = |t: &mut Text, at: usize| {
        let x = t.v(format_args!("load.{ty} v0 + {at} align {}", bits / 8));
        t.v(format_args!("zext.i64 {x}"))
    };
    let (x, y) = (word(t, 0), word(t, 8));
    let whole = t.i64((1i64 << bits) - 1);
    let one = t.i64(1);
    let mut part = y;
    for _ in 0..t.r.range(0, 3) {
        let (op, by) = t.r.pick(&[("shl", &one), ("or", &one), ("mul", &whole), ("add", &whole), ("mul", &whole)]);
        part = t.v(format_args!("{op} {part}, {by}"));
    }
    let op = t.r.pick(&["sub", "sub", "add"]);
    let less = t.v(format_args!("{op} {x}, {part}"));
    let near = (1i64 << t.r.range(bits - 1, bits)) - t.r.pick(&[0, 1, 294_967_296 >> (32 - bits)]);
    let near = t.i64(near);
    let far = t.v("load.i64 v0 + 16 align 8");
    let limit = if t.r.chance(60) { t.v(format_args!("umin {far}, {near}")) } else { near };
    let mut checks = vec![(format!("cmp.uge {less}, {limit}"), 0), (format!("cmp.ule {part}, {x}"), 1), (format!("cmp.ule {less}, {whole}"), 2)];
    let cut = t.r.below(4);
    if cut < 3 {
        checks.remove(cut);
    }
    let turn = t.r.below(checks.len());
    checks.rotate_left(turn);
    for (c, _) in checks {
        let c = t.v(c);
        let word = t.r.pick(&["check.bounds", "check.overflow", "check.bounds"]);
        t.line(format_args!("{word} {c}"));
    }
    let shown = if t.r.chance(50) { t.v(format_args!("add {x}, {x}")) } else { less };
    t.end(&shown);
    t.main("");
    let mut all = t.i64(0);
    for _ in 0..t.r.range(1, 3) {
        let at = t.r.below(100) * 8;
        let p = t.v(format_args!("addr v0 + {at}"));
        let x = t.v(format_args!("call @f({p})"));
        all = t.add(&all, &x);
    }
    t.end(&all);
}
