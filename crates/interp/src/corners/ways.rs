use super::{SIZE, Text, bytes};

fn begin(t: &mut Text, words: usize) {
    let (a, b, how) = (t.apart(40), t.apart(40), t.callee());
    let mut params = vec![("ptr", a), ("ptr", b)];
    params.extend((0..words).map(|_| ("i64", String::new())));
    t.func("f", &params, "i64", how, "");
}

fn call(t: &mut Text, a: i64, b: i64, words: &[i64]) -> String {
    let mut args = [a, b].map(|at| t.v(format_args!("addr v0 + {at}"))).to_vec();
    for w in words {
        let w = t.i64(*w);
        args.push(t.hidden(w, 60));
    }
    t.v(format_args!("call @f({})", args.join(", ")))
}

fn extremes(t: &mut Text, percent: usize) {
    if !t.r.chance(percent) {
        return;
    }
    for at in (0..SIZE / 2).step_by(8) {
        let v = t.r.pick(&[i64::MIN, -1, 0x8000_8000_8000_8000u64 as i64, 0x8080_8080_8080_8080u64 as i64, 0x7fff_7fff_7fff_7fff, 0x7f80_7f80_7f80_7f80, 0x8000_7fff_8000_7fff_u64 as i64]);
        if t.r.chance(75) {
            let v = t.i64(v);
            t.line(format_args!("store {v}, v0 + {at} align 8"));
        }
    }
}

pub fn probing(t: &mut Text) {
    begin(t, 2);
    let zero = t.i64(0);
    let [top, test, aside, choose, late, on, out] = t.labels();
    let start = t.r.below(4) as i64;
    let start = t.i64(start);
    t.line(format_args!("jump {top}({zero}, {start}, {zero})"));
    let [i, x, sum] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&x, "i64"), (&sum, "i64")]);
    let (one, mask) = (t.i64(1), t.i64(127));
    let look = |t: &mut Text, from: &str, x: &str| {
        let low = t.v(format_args!("and {x}, {mask}"));
        let p = t.v(format_args!("addr {from} + {low}"));
        let v = t.v(format_args!("load.i8 {p} + 0 align 1"));
        t.v(format_args!("zext.i64 {v}"))
    };
    let next_of = |t: &mut Text| {
        let by = t.r.pick(&[0, 1, 1, 2, 3, -1, 5, 64]);
        let by = t.i64(by);
        t.add(&x, &by)
    };
    let mut total = sum.clone();
    let asides = t.r.pick(&[1, 1, 1, 2, 0]);
    for k in 0..asides {
        let w = look(t, if k == 0 { "v1" } else { "v0" }, &x);
        let by = t.i64(3 + k);
        let rare = t.v(format_args!("and {w}, {by}"));
        let cc = t.r.pick(&["eq", "ne", "ne"]);
        let to = if t.r.chance(50) { &zero } else { &by };
        let c = t.v(format_args!("cmp.{cc} {rare}, {to}"));
        let to = if k + 1 == asides { &choose } else { &test };
        if t.r.chance(20) {
            t.line(format_args!("br {c}, {to}, {out}({total})"));
        } else {
            t.line(format_args!("br {c}, {to}, {aside}"));
        }
        t.open(to);
        if t.r.chance(50) {
            total = t.add(&total, &w);
        }
    }
    let w = look(t, "v0", &x);
    let cc = t.r.pick(&["ult", "ult", "uge", "eq", "ne"]);
    let c = t.v(format_args!("cmp.{cc} {w}, v2"));
    let (a, b) = (next_of(t), next_of(t));
    if t.r.chance(20) {
        t.line(format_args!("store {i}, v1 + 128 align 8"));
    }
    let next = if t.r.chance(65) {
        t.v(format_args!("select {c}, {a}, {b}"))
    } else {
        let one = t.v(format_args!("zext.i64 {c}"));
        t.add(&x, &one)
    };
    let chosen = t.v(format_args!("zext.i64 {c}"));
    let more = t.add(&total, &chosen);
    let more = t.add(&more, &more);
    if t.r.chance(40) {
        t.line(format_args!("jump {late}"));
        t.open(&late);
        if t.r.chance(50) {
            t.line(format_args!("store {more}, v1 + 136 align 8"));
        }
    }
    t.line(format_args!("jump {on}({next}, {more})"));
    if asides > 0 {
        t.open(&aside);
        let n = if t.r.chance(25) { x.clone() } else { next_of(t) };
        let y = if t.r.chance(50) { sum.clone() } else { t.v(format_args!("xor {sum}, {n}")) };
        t.line(format_args!("jump {on}({n}, {y})"));
    }
    let [n, y] = t.names();
    t.open_with(&on, &[(&n, "i64"), (&y, "i64")]);
    let y = if t.r.chance(50) { t.v(format_args!("xor {y}, {n}")) } else { y };
    let up = t.add(&i, &one);
    let c = t.v(format_args!("cmp.ult {up}, v3"));
    t.line(format_args!("br {c}, {top}({up}, {n}, {y}), {out}({y})"));
    let [end] = t.names();
    t.open_with(&out, &[(&end, "i64")]);
    t.end(&end);
    t.main("");
    let (pivot, turns) = (t.r.pick(&[1, 2, 40, 128, 128, 255]), t.r.pick(&[1, 7, 8, 9, 17, 40, 63]));
    let every = t.r.pick(&[0, 1, 8, 16, 32]);
    if every > 0 {
        for at in 0..32 {
            let v = if at * 8 / every % 2 == 0 { 0 } else { -1 };
            let v = t.i64(v);
            t.line(format_args!("store {v}, v0 + {} align 8", at * 8));
        }
    }
    let r = call(t, 0, 256, &[pivot, turns]);
    t.end(&r);
}

pub fn texts(t: &mut Text) {
    let short = t.r.chance(25);
    let (a, b, how) = (t.apart(30), t.apart(30), t.callee());
    t.func("f", &[("ptr", a), ("ptr", b), ("i64", String::new()), ("i64", String::new())], "i64", how, if short { "  slot s0 32 align 8\n" } else { "" });
    let (zero, one) = (t.i64(0), t.i64(1));
    let own = if short { t.v("slotaddr s0+0") } else { String::new() };
    if short {
        t.line(format_args!("memcopy {own}, v1, v2 align 1"));
    }
    let deep = t.r.range(0, 4);
    let tops: Vec<[String; 2]> = (0..=deep).map(|_| t.labels()).collect();
    let [out] = t.labels();
    let mut held: Vec<[String; 2]> = vec![];
    let mut sum = zero.clone();
    for [top, _] in &tops {
        t.line(format_args!("jump {top}({zero}, {sum})"));
        let names: [String; 2] = t.names();
        t.open_with(top, &[(&names[0], "i64"), (&names[1], "i64")]);
        sum = names[1].clone();
        held.push(names);
    }
    let i = &held[deep][0].clone();
    let outer = &held[deep.saturating_sub(1)][0].clone();
    for _ in 0..t.r.range(1, 3) {
        let [by, wide] = [0; 2].map(|_| t.r.pick(&[1, 8, 2]));
        let p = t.v(format_args!("addr v0 + {i} * {by}"));
        let q = if short { own.clone() } else { t.v(format_args!("addr v1 + {outer} * {wide}")) };
        let n = match t.r.below(4) {
            0 if !short => t.add("v2", i),
            1 if !short => t.v(format_args!("xor v2, {outer}")),
            _ => "v2".to_string(),
        };
        let found = match t.r.below(6) {
            0..=2 => {
                let (p, q) = if t.r.chance(50) { (&p, &q) } else { (&q, &p) };
                let c = t.v(format_args!("memcmp {p}, {q}, {n}"));
                let none = t.int("i32", 0);
                let cc = t.r.pick(&["slt", "sgt", "eq", "sle"]);
                let c = t.v(format_args!("cmp.{cc} {c}, {none}"));
                t.v(format_args!("zext.i64 {c}"))
            }
            3 => {
                let c = t.v(format_args!("memeq {p}, {q}, {n}"));
                t.v(format_args!("zext.i64 {c}"))
            }
            4 => {
                let to = t.v("addr v0 + 512");
                t.line(format_args!("memcopy {to}, {p}, {n} align 1"));
                t.v(format_args!("load.i64 {to} + 0 align 1"))
            }
            _ => {
                let byte = t.v(format_args!("trunc.i8 {sum}"));
                let to = t.v("addr v0 + 512");
                t.line(format_args!("memset {to}, {byte}, {n} align 1"));
                t.v(format_args!("load.i64 {to} + 0 align 1"))
            }
        };
        let nine = t.i64(9);
        sum = t.v(format_args!("mul {sum}, {nine}"));
        sum = t.add(&sum, &found);
    }
    for (k, [top, after]) in tops.iter().enumerate().rev() {
        let next = t.add(&held[k][0], &one);
        let c = t.v(format_args!("cmp.ult {next}, v3"));
        t.line(format_args!("br {c}, {top}({next}, {sum}), {}", if k == 0 { &out } else { after }));
        if k > 0 {
            t.open(after);
        }
    }
    t.open(&out);
    t.end(&sum);
    t.main("");
    let differs = t.r.pick(&[0i64, 5, 8, 9, 20, 500]);
    let n = t.r.pick(&[0i64, 1, 3, 7, 8, 9, 15, 16, 20, 31, 32]);
    if t.r.chance(70) {
        for k in 0..64 {
            let v = t.r.range(0, 4) as i64;
            let other = v + t.r.pick(&[1, 128, 255]);
            for at in [0, 128] {
                let v = t.int("i8", if at == 0 && k == differs { other } else { v } as i8 as i64);
                t.line(format_args!("store {v}, v0 + {} align 1", at + k));
            }
        }
    }
    let r = call(t, 0, 128, &[n, 1 + n % 3]);
    t.end(&r);
}

pub fn products(t: &mut Text) {
    begin(t, 1);
    let ty = t.r.pick(&["i8", "i8", "i8", "i16"]);
    let (size, zero, one) = (bytes(ty), t.i64(0), t.i64(1));
    let none = t.int("i32", 0);
    let [top, out] = t.labels();
    t.line(format_args!("jump {top}({zero}, {none})"));
    let [i, sum] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&sum, "i32")]);
    let mut all = sum.clone();
    let which = t.r.below(6);
    for k in 0..t.r.pick(&[1, 1, 2]) {
        let mut sides = vec![];
        for (side, p) in ["v0", "v1"].iter().enumerate() {
            let q = t.v(format_args!("addr {p} + {i} * {size}"));
            let x = t.v(format_args!("load.{ty} {q} + {} align {size}", k * 64));
            let bound = side == which % 2 && which < 4;
            let x = match (bound, t.r.below(3)) {
                (true, 0) => {
                    let one = t.int(ty, 1);
                    t.v(format_args!("lshr {x}, {one}"))
                }
                (true, _) => {
                    let most = t.int(ty, if ty == "i8" { 127 } else { 32767 });
                    t.v(format_args!("and {x}, {most}"))
                }
                _ => x,
            };
            let how = if bound && t.r.chance(40) || t.r.chance(5) { "zext" } else { "sext" };
            sides.push(t.v(format_args!("{how}.i32 {x}")));
        }
        let (a, b) = if t.r.chance(50) { (&sides[0], &sides[1]) } else { (&sides[1], &sides[0]) };
        let m = t.v(format_args!("mul {a}, {b}"));
        all = t.add(&all, &m);
    }
    let next = t.add(&i, &one);
    let c = t.v(format_args!("cmp.ult {next}, v2"));
    t.line(format_args!("br {c}, {top}({next}, {all}), {out}"));
    t.open(&out);
    let r = t.v(format_args!("zext.i64 {all}"));
    t.end(&r);
    t.main("");
    extremes(t, 50);
    let n = t.r.range(1, 200) as i64;
    let r = call(t, 0, 512, &[n.min(256 / size as i64)]);
    t.end(&r);
}

pub fn pairs(t: &mut Text) {
    begin(t, 2);
    let (zero, one) = (t.i64(0), t.i64(1));
    let [top, out] = t.labels();
    let kind = t.r.below(3);
    t.line(format_args!("jump {top}({zero}, {zero})"));
    let [i, sum] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&sum, "i64")]);
    let mut all = sum.clone();
    let mut end = 0;
    if kind == 0 {
        let how = t.r.pick(&["sext", "zext"]);
        let members = t.r.pick(&[&[0][..], &[1], &[0, 1], &[0, 1], &[1, 0]]);
        for m in members {
            let how = if t.r.chance(85) { how } else { "sext" };
            let p = t.v(format_args!("addr v0 + {i} * 4"));
            let x = t.v(format_args!("load.i16 {p} + {} align 2", m * 2));
            let x = t.v(format_args!("{how}.i64 {x}"));
            all = t.add(&all, &x);
        }
        end = 127;
    } else {
        let ty = t.r.pick(&["i8", "i8", "i16", "i32", "i64"]);
        let size = bytes(ty);
        let by = t.r.range(1, 6) as i64;
        let k = t.i64(by);
        let at = t.v(format_args!("lshr {i}, {k}"));
        let far = if t.r.chance(30) { size * 2 } else { size };
        let p = t.v(format_args!("addr v0 + {at} * {far}"));
        let x = t.v(format_args!("load.{ty} {p} + 0 align {size}"));
        let q = t.v(format_args!("addr v1 + {i} * {size}"));
        let y = t.v(format_args!("load.{ty} {q} + 0 align {size}"));
        let op = t.r.pick(&["xor", "add", "and", "umax"]);
        let z = t.v(format_args!("{op} {x}, {y}"));
        if kind == 1 {
            t.line(format_args!("store {z}, {q} + 0 align {size}"));
        } else {
            let z = t.wide(ty, &z);
            all = t.add(&all, &z);
        }
        end = end.max(256 / size as i64);
    }
    let next = t.add(&i, &one);
    let c = t.v(format_args!("cmp.ult {next}, v2"));
    t.line(format_args!("br {c}, {top}({next}, {all}), {out}"));
    t.open(&out);
    t.end(&all);
    t.main("");
    extremes(t, 40);
    let n = t.r.range(1, end as usize + 1) as i64;
    let mut sum = call(t, 0, 512, &[n, 0]);
    for k in 0..8 {
        let x = t.v(format_args!("load.i64 v0 + {} align 8", 512 + k * 8));
        let twice = t.add(&sum, &sum);
        sum = t.add(&twice, &x);
    }
    t.end(&sum);
}

pub fn counted(t: &mut Text) {
    begin(t, 2);
    let (ty, other) = (t.r.pick(&super::INTS), t.r.pick(&super::INTS));
    let of = t.r.pick(&["i64", "i32", "i64", "i8"]);
    let (zero, one) = (t.i64(0), t.i64(1));
    let (none, step) = (t.int(of, 0), t.int(of, 1));
    let [top, then, els, join, out] = t.labels();
    t.line(format_args!("jump {top}({zero}, {none})"));
    let [i, n] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&n, of)]);
    let look = |t: &mut Text, ty: &str, p: &str| {
        let q = t.v(format_args!("addr {p} + {i} * {}", bytes(ty)));
        let x = t.v(format_args!("load.{ty} {q} + 0 align {}", bytes(ty)));
        let k = t.r.pick(&[0, 1, 2, 3, 100]);
        let k = t.int(ty, k);
        let cc = t.r.pick(&["ult", "eq", "ne", "sgt", "ule"]);
        t.v(format_args!("cmp.{cc} {x}, {k}"))
    };
    let early = t.r.chance(60);
    let more = |t: &mut Text, c: &str, n: &str| match t.r.below(4) {
        0 => {
            let c = t.v(format_args!("zext.{of} {c}"));
            t.add(n, &c)
        }
        1 => {
            let up = t.add(n, &step);
            t.v(format_args!("select {c}, {n}, {up}"))
        }
        _ => {
            let up = t.add(n, &step);
            t.v(format_args!("select {c}, {up}, {n}"))
        }
    };
    let b = if early { look(t, other, "v1") } else { String::new() };
    let a = look(t, ty, "v0");
    let both = t.r.chance(35);
    let (yes, no) = if t.r.chance(50) { (&then, if both { &els } else { &join }) } else { (if both { &els } else { &join }, &then) };
    let to = |b: &str| if b == join { format!("{b}({n})") } else { b.to_string() };
    t.line(format_args!("br {a}, {}, {}", to(yes), to(no)));
    for b_ in [&then, &els].into_iter().take(1 + both as usize) {
        t.open(b_);
        let c = if early { b.clone() } else { look(t, other, "v1") };
        let up = if t.r.chance(85) { more(t, &c, &n) } else { t.add(&n, &step) };
        t.line(format_args!("jump {join}({up})"));
    }
    let [all] = t.names();
    t.open_with(&join, &[(&all, of)]);
    let next = t.add(&i, &one);
    let c = t.v(format_args!("cmp.ult {next}, v2"));
    t.line(format_args!("br {c}, {top}({next}, {all}), {out}"));
    t.open(&out);
    let r = t.wide(of, &all);
    t.end(&r);
    t.main("");
    let n = t.r.range(1, 512 / bytes(ty).max(bytes(other))) as i64;
    let r = call(t, 0, 512, &[n, 0]);
    t.end(&r);
}

pub fn doubles(t: &mut Text) {
    let copies = t.r.range(2, 4);
    let length = t.r.range(2, 4);
    let how = t.r.pick(&["noinline", "noinline", "noinline", ""]);
    let ks: Vec<i64> = (0..length).map(|_| t.r.pick(&[1, 3, 5, 7])).collect();
    let ops: Vec<&str> = (0..length).map(|_| t.r.pick(&["add", "xor", "mul", "sub"])).collect();
    let far = t.r.below(length);
    for c in 0..copies {
        let odd = if c > 0 && t.r.chance(35) { t.r.below(length * 3) } else { usize::MAX };
        let from = if t.r.chance(30) { t.r.below(length) } else { 0 };
        for j in (0..length).map(|j| (j + from) % length) {
            t.func(&format!("r{c}x{j}"), &[("i64", String::new()), ("i64", String::new()), ("ptr", String::new())], "i64", how, "");
            let (zero, one) = (t.i64(0), t.i64(1));
            let c0 = t.v(format_args!("cmp.eq v0, {zero}"));
            let [done, on] = t.labels();
            t.line(format_args!("br {c0}, {done}, {on}"));
            t.open(&done);
            t.end_early("v1");
            t.open(&on);
            let k = t.i64(if odd == j { ks[j] + 2 } else { ks[j] });
            let op = if odd == length + j { "or" } else { ops[j] };
            let x = t.v(format_args!("{op} v1, {k}"));
            let less = t.v(format_args!("sub v0, {one}"));
            let to = if odd == 2 * length + j { j } else { (j + 1) % length };
            let y = t.v(format_args!("call @r{c}x{to}({less}, {x}, v2)"));
            let y = if j == far { t.v(format_args!("call @r{c}x0({zero}, {y}, v2)")) } else { y };
            let old = t.v(format_args!("load.i64 v2 + {} align 8", j * 8));
            let new = t.add(&old, &y);
            t.line(format_args!("store {new}, v2 + {} align 8", j * 8));
            let y = t.v(format_args!("xor {y}, {k}"));
            t.end(&y);
        }
    }
    t.main("");
    let mut sum = t.i64(1);
    let order = t.r.below(copies);
    for c in (0..copies).map(|c| (c + order) % copies) {
        let n = t.r.range(0, 9) as i64;
        let n = t.i64(n);
        let n = t.hidden(n, 70);
        let first = if t.r.chance(80) { 0 } else { 1 };
        let r = t.v(format_args!("call @r{c}x{first}({n}, {sum}, v0)"));
        let twice = t.add(&sum, &sum);
        sum = t.add(&twice, &r);
    }
    for k in 0..length {
        let x = t.v(format_args!("load.i64 v0 + {} align 8", k * 8));
        sum = t.v(format_args!("xor {sum}, {x}"));
    }
    t.end(&sum);
}

pub fn taken(t: &mut Text) {
    begin(t, 2);
    let ty = t.r.pick(&["i64", "i64", "i32"]);
    let size = bytes(ty) as i64;
    let shift = size.trailing_zeros() as i64;
    let (zero, one, by, mask) = (t.i64(0), t.i64(1), t.i64(shift), t.i64(31));
    let [top, left, right, on, out] = t.labels();
    let k = t.r.pick(&[0i64, 0, 3]);
    let (first, times) = (t.i64(k), t.i64(k << shift));
    t.line(format_args!("jump {top}({zero}, {first}, {times}, {zero})"));
    let [i, k, far, sum] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&k, "i64"), (&far, "i64"), (&sum, "i64")]);
    let place = |t: &mut Text, more: i64| {
        let p = if t.r.chance(60) { t.v(format_args!("addr v0 + {far}")) } else { t.v(format_args!("addr v0 + {k} * {size}")) };
        t.v(format_args!("addr {p} + {}", more * size))
    };
    let p = place(t, 0);
    let a = t.v(format_args!("load.{ty} {p} + 0 align {size}"));
    let q = place(t, 1);
    let b = t.v(format_args!("load.{ty} {q} + 0 align {size}"));
    let cc = t.r.pick(&["ult", "slt", "eq", "ugt", "ne"]);
    let c = t.v(format_args!("cmp.{cc} {b}, {a}"));
    let at = match t.r.below(5) {
        0 => {
            let m = t.v(format_args!("sext.i64 {c}"));
            let m = t.v(format_args!("and {m}, {one}"));
            t.add(&k, &m)
        }
        1 => {
            let m = t.v(format_args!("sext.i64 {c}"));
            let m = t.v(format_args!("and {one}, {m}"));
            t.add(&k, &m)
        }
        2 => {
            let m = t.v(format_args!("sext.i64 {c}"));
            t.v(format_args!("sub {k}, {m}"))
        }
        3 => {
            let up = t.add(&k, &one);
            t.v(format_args!("select {c}, {up}, {k}"))
        }
        _ => {
            let m = t.v(format_args!("zext.i64 {c}"));
            t.add(&k, &m)
        }
    };
    let from = match t.r.below(3) {
        0 => t.v(format_args!("addr v0 + {at} * {size}")),
        1 => {
            let p = t.v(format_args!("addr v0 + {at} * {size} + {size}"));
            t.v(format_args!("addr {p} + {}", -size))
        }
        _ => {
            let own = t.v(format_args!("sub {at}, {k}"));
            t.v(format_args!("addr {p} + {own} * {size}"))
        }
    };
    let to = t.v(format_args!("addr v1 + {i} * 8"));
    if t.r.chance(20) {
        t.line(format_args!("store {sum}, {to} + 0 align 8"));
    }
    if t.r.chance(65) {
        let n = if t.r.chance(85) { size } else { 12 - size };
        let n = t.i64(n);
        t.line(format_args!("memcopy {to}, {from}, {n} align {}", size.min(4)));
    } else {
        let x = t.v(format_args!("load.{ty} {from} + 0 align {size}"));
        t.line(format_args!("store {x}, {to} + 0 align {size}"));
    }
    let x = t.v(format_args!("load.{ty} {to} + 0 align {size}"));
    let x = t.wide(ty, &x);
    let nine = t.i64(9);
    let more = t.v(format_args!("mul {sum}, {nine}"));
    let more = t.add(&more, &x);
    t.line(format_args!("br {c}, {left}, {right}"));
    for (b, by_) in [(&left, 1), (&right, 3)] {
        t.open(b);
        let m = t.i64(by_);
        let n = t.add(&at, &m);
        let n = t.v(format_args!("and {n}, {mask}"));
        let up = if t.r.chance(85) { t.v(format_args!("shl {n}, {by}")) } else { t.v(format_args!("shl {at}, {by}")) };
        t.line(format_args!("jump {on}({n}, {up})"));
    }
    let [n, up] = t.names();
    t.open_with(&on, &[(&n, "i64"), (&up, "i64")]);
    let next = t.add(&i, &one);
    let c = t.v(format_args!("cmp.ult {next}, v2"));
    t.line(format_args!("br {c}, {top}({next}, {n}, {up}, {more}), {out}"));
    t.open(&out);
    t.end(&more);
    t.main("");
    let n = t.r.range(1, 24) as i64;
    let r = call(t, 0, 512, &[n, 0]);
    t.end(&r);
}

pub fn machines(t: &mut Text) {
    let ty = t.r.pick(&["i64", "i64", "i32", "i8"]);
    let size = bytes(ty);
    let values: String = (0..64).map(|k| (0..size).map(|b| if b == 0 { format!("{:02x}", (k * 7 + 3) % 48) } else { "00".into() }).collect::<String>()).collect();
    t.globals = format!("global $t0 align 32{} x{values}\n", if t.r.chance(60) { "" } else { " writable" });
    begin(t, 2);
    let (zero, one, mask) = (t.i64(0), t.i64(1), t.i64(15));
    let table = t.v("global $t0+0");
    let [top, out] = t.labels();
    t.line(format_args!("jump {top}({zero}, {zero}, {zero})"));
    let [i, state, sum] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&state, "i64"), (&sum, "i64")]);
    let p = t.v(format_args!("addr v0 + {i}"));
    let b = t.v(format_args!("load.i8 {p} + 0 align 1"));
    let b = t.v(format_args!("zext.i64 {b}"));
    let class = t.v(format_args!("and {b}, {mask}"));
    let mut now = state.clone();
    for _ in 0..t.r.range(1, 3) {
        let at = if t.r.chance(50) { t.add(&now, &class) } else { t.add(&class, &now) };
        let q = t.v(format_args!("addr {table} + {at} * {size}"));
        let x = t.v(format_args!("load.{ty} {q} + 0 align {size}"));
        now = if ty == "i64" { x } else { t.v(format_args!("zext.i64 {x}")) };
    }
    let all = t.v(format_args!("xor {sum}, {now}"));
    let all = if t.r.chance(50) { t.add(&all, &all) } else { all };
    let next = t.add(&i, &one);
    let c = t.v(format_args!("cmp.ult {next}, v2"));
    t.line(format_args!("br {c}, {top}({next}, {now}, {all}), {out}"));
    t.open(&out);
    let r = t.add(&all, &now);
    t.end(&r);
    t.main("");
    let n = t.r.range(1, 200) as i64;
    let r = call(t, 0, 512, &[n, 0]);
    t.end(&r);
}

pub fn lent(t: &mut Text) {
    super::may_fail(t);
    let (a, how) = (t.apart(40), t.callee());
    t.func("g", &[("ptr", " readonly".into())], "i64", "noinline", "");
    let x = t.v("load.i64 v0 + 0 align 8");
    let y = t.v("load.i64 v0 + 24 align 8");
    let x = t.add(&x, &y);
    t.end(&x);
    t.func("f", &[("ptr", a), ("ptr", String::new()), ("i64", String::new())], "i64", how, "  slot s0 64 align 8\n  slot s1 32 align 8\n");
    let zero = t.i64(0);
    let (s, o) = (t.v("slotaddr s0+0"), t.v("slotaddr s1+0"));
    let n = t.i64(64);
    t.line(format_args!("memcopy {s}, v0, {n} align 8"));
    let n = t.i64(32);
    t.line(format_args!("memcopy {o}, v1, {n} align 8"));
    let c = t.v(format_args!("cmp.ne v2, {zero}"));
    let [left, ok, err, on] = t.labels();
    let change = |t: &mut Text| {
        if t.r.chance(50) {
            let to = t.r.pick(&["v0", "v1", s.as_str(), o.as_str()]).to_string();
            let at = t.r.below(4) * 8;
            t.line(format_args!("store v2, {to} + {at} align 8"));
        }
    };
    let inner = t.v(format_args!("addr {s} + 32"));
    let lent = [&s, &o, &inner][t.r.below(3)].clone();
    let other = if t.r.chance(50) { "v1".to_string() } else { [&s, &o][t.r.below(2)].clone() };
    t.line(format_args!("br {c}, {left}, {on}({other})"));
    t.open(&left);
    change(t);
    let [got, bad] = t.names();
    if t.r.chance(50) {
        t.line(format_args!("invoke @w(v1, v2) ok {ok} err {err}"));
        t.open_with(&err, &[(&bad, "i64")]);
        t.line(format_args!("jump {on}({lent})"));
        t.open_with(&ok, &[(&got, "i64")]);
    }
    change(t);
    t.line(format_args!("jump {on}({lent})"));
    let [p] = t.names();
    t.open_with(&on, &[(&p, "ptr")]);
    let r = match t.r.below(3) {
        0 => t.v(format_args!("load.i64 {p} + 8 align 8")),
        1 => t.v(format_args!("call @g({p})")),
        _ => {
            t.line(format_args!("store {zero}, {p} + 0 align 8"));
            t.v(format_args!("load.i64 {p} + 8 align 8"))
        }
    };
    let x = t.v(format_args!("load.i64 {s} + 8 align 8"));
    let y = t.v(format_args!("call @g({o})"));
    let r = t.v(format_args!("xor {r}, {x}"));
    let r = t.add(&r, &y);
    t.end(&r);
    t.main("");
    let n = t.r.range(0, 5) as i64;
    let far = t.r.pick(&[0, 32, 64, 512]);
    let r = call(t, 0, far, &[n]);
    let x = t.v("load.i64 v0 + 0 align 8");
    let r = t.add(&r, &x);
    t.end(&r);
}
