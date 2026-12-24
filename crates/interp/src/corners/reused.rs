use super::Text;

struct Shared {
    mask: &'static str,
    whole: &'static str,
    size: usize,
}

const SHARED: [Shared; 8] = [
    Shared { mask: "b1", whole: "i8", size: 1 },
    Shared { mask: "b1x4", whole: "i32", size: 4 },
    Shared { mask: "b1x8", whole: "i64", size: 8 },
    Shared { mask: "b1x8", whole: "i64", size: 8 },
    Shared { mask: "b1x8", whole: "f64", size: 8 },
    Shared { mask: "b1x8", whole: "i8x8", size: 8 },
    Shared { mask: "b1x16", whole: "i8x16", size: 16 },
    Shared { mask: "b1x16", whole: "i64x2", size: 16 },
];

struct Steps<'a> {
    of: &'a Shared,
    place: String,
    other: String,
    sum: String,
    ends_early: bool,
}

pub fn masked(t: &mut Text) {
    let of = &SHARED[t.r.below(SHARED.len())];
    let size = of.size;
    let through = t.r.chance(55);
    if through {
        let promise = t.r.pick(&["", " noalias", " noalias", " noalias"]);
        let how = t.callee();
        t.func("f", &[("ptr", format!("{promise} deref {size} align {size}")), ("ptr", String::new())], "i64", how, "");
        let steps = Steps { of, place: "v0".into(), other: "v1".into(), sum: t.i64(0), ends_early: true };
        let sum = body(t, steps, false);
        t.end(&sum);
    }
    t.main("  slot s0 32 align 16\n");
    let place = if t.r.chance(65) { t.v("slotaddr s0+0") } else { t.v("addr v0 + 64") };
    let first = t.r.chance(50);
    let mut steps = Steps { of, place: place.clone(), other: "v0".into(), sum: t.i64(0), ends_early: !through };
    whole(t, &steps);
    if through {
        let is_known = first && {
            let bits = mask(t, of, "v0");
            t.line(format_args!("store {bits}, {place} + 0 align {size}"));
            true
        };
        if is_known && t.r.chance(50) {
            read_mask(t, &mut steps);
        }
        for _ in 0..t.r.range(1, 2) {
            let got = t.v(format_args!("call @f({place}, v0)"));
            steps.sum = t.add(&steps.sum, &got);
        }
        read_whole(t, &mut steps);
        let sum = steps.sum;
        return t.end(&sum);
    }
    let sum = body(t, steps, false);
    t.end(&sum);
}

fn mask(t: &mut Text, of: &Shared, other: &str) -> String {
    if of.size == 1 {
        return t.flag(other);
    }
    if t.r.chance(60) {
        let bits: String = (0..of.size).map(|_| t.r.pick(&["00", "01"])).collect();
        return t.v(format_args!("vconst.{} x{bits}", of.mask));
    }
    let lanes = &of.mask[3..];
    let at = t.r.below(8) * 8;
    let a = t.v(format_args!("load.i8x{lanes} {other} + {at} align 8"));
    let b = t.v(format_args!("load.i8x{lanes} {other} + {} align 8", at + 128));
    let cc = t.r.pick(&["eq", "ne", "ult"]);
    t.v(format_args!("cmp.{cc} {a}, {b}"))
}

fn whole(t: &mut Text, s: &Steps) {
    let at = t.r.below(4) * 16;
    let x = t.v(format_args!("load.{} {} + {at} align 8", s.of.whole, s.other));
    t.line(format_args!("store {x}, {} + 0 align {}", s.place, s.of.size));
}

fn read_mask(t: &mut Text, s: &mut Steps) {
    let m = t.v(format_args!("load.{} {} + 0 align {}", s.of.mask, s.place, s.of.size));
    let got = if s.of.size == 1 { m } else { t.v(format_args!("movemask {m}")) };
    let x = t.v(format_args!("zext.i64 {got}"));
    s.sum = t.v(format_args!("xor {}, {x}", s.sum));
}

fn read_whole(t: &mut Text, s: &mut Steps) {
    let parts = match s.of.size {
        1 => vec![("i8", 0)],
        4 => vec![("i32", 0)],
        8 => vec![("i64", 0)],
        _ if t.r.chance(50) => vec![("i64", 0), ("i64", 8)],
        _ => vec![("i64x2", 0)],
    };
    for (ty, at) in parts {
        let mut x = t.v(format_args!("load.{ty} {} + {at} align {}", s.place, s.of.size.min(8)));
        if ty == "i64x2" {
            x = t.v(format_args!("extract {x}, {}", at / 8));
        }
        let x = if s.of.size < 8 { t.v(format_args!("zext.i64 {x}")) } else { x };
        let three = t.i64(3);
        let v = t.v(format_args!("mul {}, {three}", s.sum));
        s.sum = t.add(&v, &x);
    }
}

fn body(t: &mut Text, mut s: Steps, is_mask: bool) -> String {
    let turns = if t.r.chance(35) { t.r.range(2, 5) as i64 } else { 0 };
    let (one, zero) = (t.i64(1), t.i64(0));
    let mut is_mask = is_mask;
    if turns > 0 && t.r.chance(70) {
        is_mask = put(t, &s);
    }
    let [top] = t.labels();
    let [i, sum] = t.names();
    if turns > 0 {
        t.line(format_args!("jump {top}({zero}, {})", s.sum));
        t.open_with(&top, &[(&i, "i64"), (&sum, "i64")]);
        (s.sum, is_mask) = (sum, is_mask && t.r.chance(30));
    }
    let count = t.r.range(2, 6);
    steps(t, &mut s, &mut is_mask, count, 2);
    if turns > 0 {
        let next = t.add(&i, &one);
        let n = t.i64(turns);
        let c = t.v(format_args!("cmp.ult {next}, {n}"));
        let [out] = t.labels();
        t.line(format_args!("br {c}, {top}({next}, {}), {out}", s.sum));
        t.open(&out);
    }
    if t.r.chance(60) {
        read_whole(t, &mut s);
    }
    s.sum
}

fn put(t: &mut Text, s: &Steps) -> bool {
    if t.r.chance(50) {
        let m = mask(t, s.of, &s.other);
        t.line(format_args!("store {m}, {} + 0 align {}", s.place, s.of.size));
        return true;
    }
    whole(t, s);
    false
}

fn steps(t: &mut Text, s: &mut Steps, is_mask: &mut bool, count: usize, depth: usize) {
    for _ in 0..count {
        match t.r.below(9) {
            0..=2 => *is_mask = put(t, s),
            3 if *is_mask || t.r.chance(5) => read_mask(t, s),
            3 | 4 => read_whole(t, s),
            5 if s.ends_early => {
                let at = t.r.below(8) * 8;
                let x = t.v(format_args!("load.i64 {} + {at} align 8", s.other));
                let k = t.i64(77);
                let c = t.v(format_args!("cmp.ne {x}, {k}"));
                t.line(format_args!("check.bounds {c}"));
            }
            6 => {
                let at = t.r.below(4) * 16 + 256;
                let n = t.i64(s.of.size as i64);
                let (from, to) = if t.r.chance(50) { (s.place.clone(), format!("{} + {at}", s.other)) } else { (format!("{} + {at}", s.other), s.place.clone()) };
                let is_kept = to != s.place;
                let [from, to] = [from, to].map(|p| if p.contains('+') { t.v(format_args!("addr {p}")) } else { p });
                t.line(format_args!("memcopy {to}, {from}, {n} align 1"));
                *is_mask &= is_kept;
            }
            _ if depth > 0 => {
                let other = s.other.clone();
                let c = t.flag(&other);
                let [a, b, join] = t.labels();
                let [sum] = t.names();
                let before = (s.sum.clone(), *is_mask);
                let is_whole = t.r.chance(50);
                if is_whole {
                    t.line(format_args!("br {c}, {a}, {b}"));
                } else {
                    t.line(format_args!("br {c}, {a}, {join}({})", before.0));
                }
                t.open(&a);
                let n = t.r.range(1, 3);
                steps(t, s, is_mask, n, depth - 1);
                t.line(format_args!("jump {join}({})", s.sum));
                let first = std::mem::replace(is_mask, before.1);
                s.sum = before.0;
                if is_whole {
                    t.open(&b);
                    let n = t.r.range(1, 3);
                    steps(t, s, is_mask, n, depth - 1);
                    t.line(format_args!("jump {join}({})", s.sum));
                }
                *is_mask &= first;
                t.open_with(&join, &[(&sum, "i64")]);
                s.sum = sum;
            }
            _ => {}
        }
    }
}

pub fn handed(t: &mut Text) {
    t.main("");
    let ty = t.r.pick(&["i64", "i64", "i64", "i32"]);
    let size = super::bytes(ty) as i64;
    let most = t.r.pick(&[7, 15, 63, 63, 100]);
    let past = most + t.r.pick(&[0, 1, 1, 1]);
    let (most_v, limit, one) = (t.int(ty, most), t.int(ty, past), t.int(ty, 1));
    let mut outside = vec![];
    for _ in 0..2 {
        let at = t.r.below(16) as i64 * 8;
        let x = t.v(format_args!("load.{ty} v0 + {at} align {size}"));
        outside.push(match t.r.below(4) {
            0 => {
                let c = t.v(format_args!("cmp.ule {x}, {most_v}"));
                t.line(format_args!("check.bounds {c}"));
                x
            }
            1 | 2 => {
                let k = t.int(ty, (most as u64 + 1).next_power_of_two() as i64 / 2 - 1);
                t.v(format_args!("and {x}, {k}"))
            }
            _ => t.v(format_args!("umin {x}, {most_v}")),
        });
    }
    let (low, high) = (outside[0].clone(), outside[1].clone());
    if t.r.chance(75) {
        let c = t.v(format_args!("cmp.ule {low}, {high}"));
        t.line(format_args!("check.bounds {c}"));
    }
    let count = t.r.range(2, 5);
    let mut start: Vec<String> = (0..count).map(|_| t.r.pick(&[&high, &high, &high, &low, &one, &most_v]).clone()).collect();
    let has_roles = count > 2 && t.r.chance(65);
    if has_roles {
        start.iter_mut().for_each(|s| *s = high.clone());
        start[count - 1] = one.clone();
    }
    let [top, out] = t.labels();
    let named: Vec<String> = (0..count).map(|_| t.name()).collect();
    let counts = t.r.chance(35);
    let [i] = t.names();
    let zero = t.i64(0);
    let with = |list: &[String], i: &str| if counts { format!("{}, {i}", list.join(", ")) } else { list.join(", ") };
    t.line(format_args!("jump {top}({})", with(&start, &zero)));
    let mut params: Vec<(&str, &str)> = named.iter().map(|p| (p.as_str(), ty)).collect();
    if counts {
        params.push((&i, "i64"));
    }
    t.open_with(&top, &params);
    let mut made: Vec<String> = vec![];
    let from = |t: &mut Text, made: &[String]| -> String {
        let k = t.r.below(named.len() + made.len() + 2);
        named.iter().chain(made).chain([&low, &high]).nth(k).unwrap().clone()
    };
    let mut roles = vec![];
    if has_roles {
        let late = &named[count - 1 - t.r.range(1, 2).min(count - 2)];
        let c = t.v(format_args!("cmp.ult {late}, {limit}"));
        t.line(format_args!("check.bounds {c}"));
        let gap = t.v(format_args!("sub {}, {low}", named[0]));
        let half = t.v(format_args!("lshr {gap}, {one}"));
        let middle = t.add(&low, &half);
        let moved = t.add(&named[0], &named[count - 1]);
        let moved = t.v(format_args!("umin {moved}, {most_v}"));
        let at = t.r.below(16) * 8;
        let x = t.v(format_args!("load.{ty} v0 + {at} align {size}"));
        let k = t.r.pick(&[-1, -45, -9]);
        let k = t.int(ty, k);
        let by = t.v(format_args!("mul {x}, {k}"));
        roles.push(moved);
        roles.push(middle);
        roles.extend_from_slice(&named[1..count - 2]);
        roles.push(by);
        roles.truncate(count);
        made.extend_from_slice(&roles);
    }
    let more = if has_roles { t.r.range(0, 2) } else { t.r.range(3, 8) };
    for k in 0..more {
        let (a, b) = (from(t, &made), from(t, &made));
        match if k == 0 && !has_roles { 9 } else { t.r.below(10) } {
            0 | 1 => {
                let less = if t.r.chance(70) { &low } else { &b };
                let gap = t.v(format_args!("sub {a}, {less}"));
                let half = t.v(format_args!("lshr {gap}, {one}"));
                let base = if t.r.chance(85) { &low } else { &b };
                made.push(t.add(base, &half));
            }
            2 | 3 => {
                let x = t.add(&a, &b);
                made.push(t.v(format_args!("umin {x}, {most_v}")));
            }
            4 => {
                let k = t.r.pick(&[1, 1, -1, 2, -45]);
                let k = t.int(ty, k);
                made.push(t.add(&a, &k));
            }
            5 => {
                let at = t.r.below(16) * 8;
                let x = t.v(format_args!("load.{ty} v0 + {at} align {size}"));
                let k = t.r.pick(&[1, -1, -45, 3]);
                let k = t.int(ty, k);
                made.push(t.v(format_args!("mul {x}, {k}")));
            }
            6 => {
                let cc = t.r.pick(&["ult", "ule", "slt", "ugt"]);
                let c = t.v(format_args!("cmp.{cc} {a}, {b}"));
                let (x, y) = (from(t, &made), from(t, &made));
                made.push(t.v(format_args!("select {c}, {x}, {y}")));
            }
            7 => {
                let op = t.r.pick(&["umin", "umax", "smin", "smax", "sub", "and"]);
                made.push(t.v(format_args!("{op} {a}, {b}")));
            }
            _ => {
                let cc = t.r.pick(&["ult", "ult", "ule", "slt"]);
                let end = if t.r.chance(75) { &limit } else { &high };
                let c = t.v(format_args!("cmp.{cc} {a}, {end}"));
                if t.r.chance(70) {
                    t.line(format_args!("check.bounds {c}"));
                } else {
                    let x = t.v(format_args!("select {c}, {one}, {a}"));
                    let at = 512 + t.r.below(8) * 8;
                    t.line(format_args!("store {x}, v0 + {at} align {size}"));
                }
            }
        }
    }
    let mut next: Vec<String> = named.iter().map(|p| if t.r.chance(15) { p.clone() } else if !made.is_empty() && t.r.chance(60) { made[t.r.below(made.len())].clone() } else { from(t, &made) }).collect();
    for (next, role) in next.iter_mut().zip(roles) {
        if t.r.chance(93) {
            *next = role;
        }
    }
    let step = t.i64(1);
    let turns = t.r.range(3, 9) as i64;
    let turns = t.i64(turns);
    let now = if counts {
        t.add(&i, &step)
    } else {
        let x = t.v("load.i64 v0 + 640 align 8");
        let k = t.i64(15);
        let x = t.v(format_args!("and {x}, {k}"));
        let x = t.add(&x, &step);
        t.line(format_args!("store {x}, v0 + 640 align 8"));
        x
    };
    let c = t.v(format_args!("cmp.ult {now}, {turns}"));
    t.line(format_args!("br {c}, {top}({}), {out}", with(&next, &now)));
    t.open(&out);
    let mut all = t.i64(0);
    let three = t.i64(3);
    for p in named.iter().chain(&next) {
        let x = if ty == "i64" { p.clone() } else { t.v(format_args!("zext.i64 {p}")) };
        all = t.v(format_args!("mul {all}, {three}"));
        all = t.add(&all, &x);
    }
    t.end(&all);
}

pub fn copied(t: &mut Text) {
    let words = t.r.range(1, 5);
    let size = words * 8;
    let count = t.r.range(2, 3);
    let has_context = t.r.chance(30);
    let mut writes = vec![];
    let mut params: Vec<(&str, String)> = vec![];
    for k in 0..count {
        let promise = if k == 0 && has_context { " nonnull ctx" } else { t.r.pick(&["", "", " noalias", " noalias", " noalias readonly", " readonly"]) };
        writes.push(!promise.contains("readonly") && t.r.chance(20));
        params.push(("ptr", format!("{promise} deref {} align 8", if k == 0 && has_context { 32 } else { size })));
    }
    params.push(("ptr", String::new()));
    t.func("f", &params, "i64", "noinline", "");
    let mut sum = t.i64(1);
    let three = t.i64(3);
    let common = t.r.below(words.min(4));
    let first = if t.r.chance(80) { count } else { 0 };
    for turn in 0..first + t.r.range(1, 4) {
        let (k, at) = if turn < first { (turn, common * 8) } else { (t.r.below(count), t.r.below(words.min(4)) * 8) };
        let apart = if has_context && k > 0 && t.r.chance(50) { " apart" } else { "" };
        if writes[k] && t.r.chance(50) {
            t.line(format_args!("store {sum}, v{k} + {at} align 8{apart}"));
        } else {
            let x = t.v(format_args!("load.i64 v{k} + {at} align 8{apart}"));
            let v = t.v(format_args!("mul {sum}, {three}"));
            sum = t.add(&v, &x);
        }
    }
    t.end(&sum);
    let promise = t.r.pick(&["", " noalias", " readonly", " nonnull ctx", " noalias readonly"]);
    let slots: String = (0..count).map(|k| format!("  slot s{k} 40 align 8\n")).collect();
    let how = t.callee();
    t.func("g", &[("ptr", format!("{promise} deref 64 align 8")), ("ptr", String::new())], "i64", how, &slots);
    let field = t.r.pick(&[0, 0, 8, 16]);
    let n = t.i64(size as i64);
    let mut given = vec![];
    for k in 0..count {
        let near = field + t.r.pick(&[0, 0, 0, 0, 0, 0, 8]);
        let source = if near == 0 { "v0".to_string() } else { t.v(format_args!("addr v0 + {near}")) };
        if t.r.chance(75) {
            let to = t.v(format_args!("slotaddr s{k}+0"));
            if k == 0 && has_context {
                let whole = t.i64(32);
                t.line(format_args!("memcopy {to}, {source}, {whole} align 8"));
            } else {
                t.line(format_args!("memcopy {to}, {source}, {n} align 8"));
            }
            given.push(to);
        } else {
            given.push(source);
        }
    }
    let mut sum = t.i64(0);
    for _ in 0..t.r.range(1, 2) {
        let got = t.v(format_args!("call @f({}, v1)", given.join(", ")));
        sum = t.v(format_args!("xor {sum}, {got}"));
        if t.r.chance(30) {
            let (a, b) = (t.r.below(count), t.r.below(count));
            if !(has_context && (a == 0 || b == 0)) {
                given.swap(a, b);
            }
        }
    }
    if t.r.chance(30) {
        let k = t.r.below(count);
        let x = t.v(format_args!("load.i64 {} + 0 align 8", given[k]));
        sum = t.add(&sum, &x);
    }
    t.end(&sum);
    t.main("  slot s0 64 align 8\n");
    let place = if t.r.chance(60) { t.v("slotaddr s0+0") } else { t.v("addr v0 + 128") };
    let n = t.i64(64);
    let from = t.v("addr v0 + 256");
    t.line(format_args!("memcopy {place}, {from}, {n} align 8"));
    let mut sum = t.v(format_args!("call @g({place}, v0)"));
    for k in 0..t.r.range(0, 3) {
        let x = t.v(format_args!("load.i64 {place} + {} align 8", k * 8));
        sum = t.add(&sum, &x);
    }
    t.end(&sum);
}
