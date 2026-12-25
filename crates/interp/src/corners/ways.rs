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
        let q = t.v(format_args!("addr v1 + {i} * {size}"));
        let y = t.v(format_args!("load.{ty} {q} + 0 align {size}"));
        let rare = t.r.chance(35);
        let [then, on] = t.labels();
        if rare {
            let k = t.r.pick(&[0, 1, 2, 50]);
            let k = t.int(ty, k);
            let cc = t.r.pick(&["ugt", "ult", "ne", "slt"]);
            let c = t.v(format_args!("cmp.{cc} {y}, {k}"));
            t.line(format_args!("br {c}, {then}, {on}({y})"));
            t.open(&then);
        }
        let p = t.v(format_args!("addr v0 + {at} * {far}"));
        let p = match t.r.below(5) {
            0 => t.v(format_args!("addr {p} + {i} * {}", size)),
            1 => {
                let up = t.i64(1 + by);
                let other = t.v(format_args!("lshr {i}, {up}"));
                t.v(format_args!("addr {p} + {other} * {size}"))
            }
            _ => p,
        };
        let mut x = t.v(format_args!("load.{ty} {p} + 0 align {size}"));
        if rare {
            t.line(format_args!("jump {on}({x})"));
            let [z] = t.names();
            t.open_with(&on, &[(&z, ty)]);
            x = z;
        }
        let op = t.r.pick(&["xor", "add", "and", "umax"]);
        let z = t.v(format_args!("{op} {x}, {y}"));
        if kind == 1 {
            t.line(format_args!("store {z}, {q} + 0 align {size}"));
        } else {
            let z = t.wide(ty, &z);
            all = t.add(&all, &z);
        }
        end = end.max(128 / size as i64);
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
    let odd = if t.r.chance(10) { size } else { 0 };
    let (first, times) = (t.i64(k), t.i64((k << shift) + odd));
    t.line(format_args!("jump {top}({zero}, {first}, {times}, {zero})"));
    let [i, k, far, sum] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&k, "i64"), (&far, "i64"), (&sum, "i64")]);
    let place = |t: &mut Text, more: i64| {
        let p = if t.r.chance(60) { t.v(format_args!("addr v0 + {far}")) } else { t.v(format_args!("addr v0 + {k} * {size}")) };
        t.v(format_args!("addr {p} + {}", more * size))
    };
    let mut early = sum.clone();
    let p = place(t, 0);
    let a = t.v(format_args!("load.{ty} {p} + 0 align {size}"));
    let q = place(t, 1);
    let b = t.v(format_args!("load.{ty} {q} + 0 align {size}"));
    if t.r.chance(25) {
        let other = if ty == "i64" { "i32" } else { "i64" };
        for p in [&p, &q] {
            let volatile = if t.r.chance(30) { " volatile" } else { "" };
            let x = t.v(format_args!("load.{other} {p} + 0 align 4{volatile}"));
            let x = t.wide(other, &x);
            early = t.add(&early, &x);
        }
    }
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
    let more = t.v(format_args!("mul {early}, {nine}"));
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

pub fn crossed(t: &mut Text) {
    let ty = t.r.pick(&["i8", "i16", "i32", "i32", "i64", "i64", "f64", "i32x4", "i8x16", "i64x2"]);
    let (one, lanes) = ty.split_once('x').map_or((ty, 1), |(one, n)| (one, n.parse::<usize>().unwrap()));
    let size = if one == "f64" { 8 } else { bytes(one) } * lanes;
    let width = if lanes > 1 { 2 } else { [16, 32, 16][t.r.below(3)] / size }.max(2);
    let (a, b, how) = (t.apart(10), t.apart(10), t.callee());
    t.func("f", &[("ptr", a), ("ptr", b), ("i64", String::new()), ("i64", String::new())], "i64", how, "");
    let scale = if size <= 8 { size } else { 8 };
    let mut rows = vec![];
    for _ in 0..t.r.range(2, 5) {
        let base = t.r.pick(&["v0", "v1"]);
        rows.push(match t.r.below(5) {
            0 | 1 => base.to_string(),
            2 => t.v(format_args!("addr {base} + v3 * {scale}")),
            _ => t.v(format_args!("addr {base} + v2 * {scale}")),
        });
    }
    let align = bytes(if one == "f64" { "i64" } else { one });
    let mut waiting: Vec<(String, usize, usize)> = vec![];
    let mut last = vec![];
    let ops = if one == "f64" { ["fadd", "fsub", "fmul"] } else { ["add", "xor", "sub"] };
    for _ in 0..t.r.range(1, 4) {
        let (from, other, to) = (t.r.below(rows.len()), t.r.below(rows.len()), t.r.below(rows.len()));
        let [k, m, n] = [0; 3].map(|_| t.r.below(4));
        let op = t.r.pick(&ops);
        let (loads_first, second) = (t.r.chance(50), t.r.chance(60));
        let back = t.r.chance(15);
        for lane in 0..width {
            let x = t.v(format_args!("load.{ty} {} + {} align {align}", rows[from], (k + lane) * size));
            let z = if second {
                let y = t.v(format_args!("load.{ty} {} + {} align {align}", rows[other], (m + lane) * size));
                t.v(format_args!("{op} {x}, {y}"))
            } else {
                x.clone()
            };
            let at = n + if back { width - 1 - lane } else { lane };
            if loads_first {
                waiting.push((z.clone(), to, at));
            } else {
                t.line(format_args!("store {z}, {} + {} align {align}", rows[to], at * size));
            }
            last.push(x);
            if t.r.chance(12) {
                let (row, at) = (t.r.below(rows.len()), t.r.below(6));
                if t.r.chance(50) {
                    t.line(format_args!("store {z}, {} + {} align {align}", rows[row], at * size));
                } else {
                    let x = t.v(format_args!("load.{ty} {} + {} align {align}", rows[row], at * size));
                    last.push(x);
                }
            }
        }
        if t.r.chance(75) {
            for (z, to, at) in std::mem::take(&mut waiting) {
                t.line(format_args!("store {z}, {} + {} align {align}", rows[to], at * size));
            }
        }
    }
    for (z, to, at) in waiting {
        t.line(format_args!("store {z}, {} + {} align {align}", rows[to], at * size));
    }
    for k in 0..t.r.range(0, 3) {
        let x = last[t.r.below(last.len())].clone();
        t.line(format_args!("store {x}, v0 + {} align {align}", 480 + k * 16));
    }
    let x = t.v("load.i64 v1 + 0 align 1");
    t.end(&x);
    t.main("");
    let mut sum = t.i64(1);
    for _ in 0..t.r.pick(&[1, 2, 2, 3]) {
        let apart = t.r.pick(&[0, 0, 1, 2, 3, 4, 5, 8]) * size as i64;
        let i = t.r.below(4) as i64;
        let j = i + t.r.pick(&[0, 0, 1, -1, 2, 8 / scale as i64]);
        let (a, b) = if t.r.chance(50) { (128, 128 + apart) } else { (128 + apart, 128) };
        let r = call(t, a, b, &[i, j]);
        sum = t.add(&sum, &r);
    }
    t.end(&sum);
}

const WHOLES: [&str; 6] = ["i8", "i8", "i16", "i32", "i32", "i64"];

fn bits(ty: &str) -> u32 {
    bytes(ty) as u32 * 8
}

fn within(ty: &str, c: i64) -> i64 {
    let up = 64 - bits(ty);
    c << up >> up
}

fn recast(t: &mut Text, x: &str, from: &str, to: &str) -> String {
    match bits(from).cmp(&bits(to)) {
        std::cmp::Ordering::Equal => x.to_string(),
        std::cmp::Ordering::Greater => t.v(format_args!("trunc.{to} {x}")),
        std::cmp::Ordering::Less => {
            let how = t.r.pick(&["zext", "zext", "sext"]);
            t.v(format_args!("{how}.{to} {x}"))
        }
    }
}

fn near_a_turn(t: &mut Text, ty: &str) -> i64 {
    let half = 1i64 << (bits(ty) - 1);
    let near: i64 = t.r.pick(&[0, 1, 2, 3, 4, 8, 12, 16, 64, 100, 250, -1, -2, -4, -8, -16, -100, -250]);
    let at = t.r.pick(&[0, 0, 0, half, half.wrapping_sub(1), 256, 128, 65536, 32768]);
    within(ty, near.wrapping_add(at))
}

fn turned(t: &mut Text, counters: &[(String, &'static str)]) -> (String, &'static str) {
    let (mut x, mut ty) = counters[t.r.below(counters.len())].clone();
    for _ in 0..t.r.below(5) {
        match t.r.below(9) {
            0..=2 => {
                let to = t.r.pick(&WHOLES);
                x = recast(t, &x, ty, to);
                ty = to;
            }
            3 | 4 => {
                let c = near_a_turn(t, ty);
                let c = t.int(ty, c);
                let op = t.r.pick(&["add", "add", "sub"]);
                x = t.v(format_args!("{op} {x}, {c}"));
            }
            5 => {
                let c = t.r.pick(&[2, 3, 4, 5, 7, 8, 16, 31, 100, -1, -2, -3]);
                let c = t.int(ty, c);
                x = t.v(format_args!("mul {x}, {c}"));
            }
            6 => {
                let c = t.r.pick(&[1, 1, 2, 3, 4, 5, 7]);
                let c = t.int(ty, c);
                let op = t.r.pick(&["lshr", "lshr", "lshr", "ashr", "shl"]);
                x = t.v(format_args!("{op} {x}, {c}"));
            }
            7 => {
                let c = t.r.pick(&[1, 3, 7, 15, 31, 63, 127, -2, -4, -8]);
                let c = t.int(ty, c);
                x = t.v(format_args!("and {x}, {c}"));
            }
            _ => {
                let (y, of) = counters[t.r.below(counters.len())].clone();
                let y = recast(t, &y, of, ty);
                let op = t.r.pick(&["add", "sub", "add", "mul"]);
                x = t.v(format_args!("{op} {x}, {y}"));
            }
        }
    }
    (x, ty)
}

fn inside(t: &mut Text, x: &str, ty: &'static str, size: usize) -> (String, usize) {
    let most = 512 / size as i64;
    if t.r.chance(25) {
        let how = t.r.pick(&["zext", "zext", "sext"]);
        let x = if ty == "i64" { x.to_string() } else { t.v(format_args!("{how}.i64 {x}")) };
        let k = t.i64(most);
        let c = t.v(format_args!("cmp.ult {x}, {k}"));
        t.line(format_args!("check.bounds {c}"));
        return (x, 0);
    }
    if ty == "i64" || t.r.chance(20) {
        let x = recast(t, x, ty, "i64");
        let k = t.i64(most.min(256) - 1);
        return (t.v(format_args!("and {x}, {k}")), 0);
    }
    let (mut x, mut of) = (x.to_string(), ty);
    if ty != "i8" {
        if t.r.chance(50) {
            let k = t.int(ty, bits(ty) as i64 - 8);
            x = t.v(format_args!("lshr {x}, {k}"));
        } else {
            x = recast(t, &x, ty, "i8");
            of = "i8";
        }
    }
    if size > 2 {
        let k = t.int(of, if size == 4 { 1 } else { 2 });
        x = t.v(format_args!("lshr {x}, {k}"));
    }
    if of == "i8" && size <= 2 && t.r.chance(35) {
        return (t.v(format_args!("sext.i64 {x}")), 128 * size);
    }
    (t.v(format_args!("zext.i64 {x}")), 0)
}

pub fn turning(t: &mut Text) {
    begin(t, 3);
    let deep = t.r.chance(25);
    let zero = t.i64(0);
    let of = t.r.pick(&["i64", "i64", "i64", "i32", "i32", "i16", "i8"]);
    let start = if t.r.chance(60) { t.r.pick(&[0, 0, 0, 1, 2, 4, 8, 16]) } else { near_a_turn(t, of) };
    let step = t.r.pick(&[1, 1, 1, 1, 1, 2, 3, 4, 8, -1, -1, -2]);
    let turns = match t.r.below(4) {
        0 => t.r.range(1, 20),
        1 => t.r.range(20, 130),
        _ => t.r.range(130, if deep { 280 } else { 700 }),
    } as i64;
    let limit = within(of, start.wrapping_add(step * turns));
    let cc = if step > 0 { t.r.pick(&["ne", "ult", "slt", "ult"]) } else { t.r.pick(&["ne", "ugt", "sgt", "ne"]) };
    let more = t.r.below(3);
    let mut held = vec![];
    for _ in 0..more {
        let ty = t.r.pick(&WHOLES);
        let from = near_a_turn(t, ty);
        let by = t.r.pick(&[1, 1, 1, -1, 2, 3, 5, 7, 16, 100, -3]);
        held.push((ty, from, by));
    }
    let [around, top, out, after] = t.labels();
    let limit = if t.r.chance(50) { t.int(of, limit) } else { recast(t, "v2", "i64", of) };
    let first = if t.r.chance(70) { t.int(of, start) } else { recast(t, "v3", "i64", of) };
    let by = t.int(of, step);
    let mut firsts: Vec<String> = vec![];
    for (ty, from, _) in &held {
        let v = t.int(ty, *from);
        firsts.push(v);
    }
    let mut counters: Vec<(String, &'static str)> = vec![];
    let red = t.r.pick(&["i32", "i32", "i64", "i8", "i16"]);
    let none = t.int(red, 0);
    let mut before = none.clone();
    let [o, before_of] = t.names();
    if deep {
        let ty = t.r.pick(&["i64", "i32", "i8"]);
        let from = if t.r.chance(50) { 0 } else { near_a_turn(t, ty) };
        let from = t.int(ty, from);
        t.line(format_args!("jump {around}({zero}, {from}, {none})"));
        let [w] = t.names();
        t.open_with(&around, &[(&o, "i64"), (&w, ty), (&before_of, red)]);
        counters.push((w, ty));
        before = before_of.clone();
        if t.r.chance(50) {
            for (k, (ty, ..)) in held.iter().enumerate() {
                if t.r.chance(50) {
                    let (w, of) = counters[0].clone();
                    firsts[k] = recast(t, &w, of, ty);
                }
            }
        }
    }
    let [i, sum] = t.names();
    let own: Vec<String> = held.iter().map(|_| { let [x] = t.names(); x }).collect();
    let mut args = vec![first, before.clone()];
    args.extend(firsts);
    t.line(format_args!("jump {top}({})", args.join(", ")));
    let mut params = vec![(i.as_str(), of), (sum.as_str(), red)];
    params.extend(own.iter().zip(&held).map(|(x, h)| (x.as_str(), h.0)));
    t.open_with(&top, &params);
    counters.push((i.clone(), of));
    counters.push((i.clone(), of));
    counters.extend(own.iter().zip(&held).map(|(x, h)| (x.clone(), h.0)));
    let mut all = sum.clone();
    let stores = t.r.chance(35);
    let op = t.r.pick(&["add", "add", "add", "xor", "umax", "smin", "or"]);
    for k in 0..t.r.range(1, 4) {
        let (x, ty) = turned(t, &counters);
        let mut y = (x.clone(), ty);
        if t.r.chance(80) {
            let of = t.r.pick(&["i8", "i8", "i16", "i32", "i32", "i64"]);
            let size = bytes(of);
            let (at, off) = inside(t, &x, ty, size);
            let base = if stores { "v0" } else { t.r.pick(&["v0", "v1"]) };
            let p = t.v(format_args!("addr {base} + {at} * {size}"));
            y = (t.v(format_args!("load.{of} {p} + {off} align {size}")), of);
            if t.r.chance(60) {
                let (z, zt) = turned(t, &counters);
                let z = recast(t, &z, zt, of);
                y.0 = t.v(format_args!("mul {}, {z}", y.0));
            }
        }
        if stores && k == 0 {
            let (z, zt) = turned(t, &counters);
            let of = t.r.pick(&["i8", "i16", "i32", "i64"]);
            let (at, off) = inside(t, &z, zt, bytes(of));
            let v = recast(t, &y.0, y.1, of);
            let p = t.v(format_args!("addr v1 + {at} * {}", bytes(of)));
            t.line(format_args!("store {v}, {p} + {off} align {}", bytes(of)));
            continue;
        }
        let y = recast(t, &y.0, y.1, red);
        let op = if t.r.chance(92) { op } else { "sub" };
        all = t.v(format_args!("{op} {all}, {y}"));
    }
    let mut next = vec![t.v(format_args!("add {i}, {by}")), all.clone()];
    for (x, h) in own.iter().zip(&held) {
        let k = t.int(h.0, h.2);
        next.push(t.v(format_args!("add {x}, {k}")));
    }
    let c = t.v(format_args!("cmp.{cc} {}, {limit}", next[0]));
    t.line(format_args!("br {c}, {top}({}), {out}", next.join(", ")));
    t.open(&out);
    let mut last = all;
    if deep {
        let one = t.i64(1);
        let up = t.add(&o, &one);
        let (w, ty) = counters[0].clone();
        let by = t.r.pick(&[1, 1, 3, -1, 16]);
        let by = t.int(ty, by);
        let w = t.v(format_args!("add {w}, {by}"));
        let c = t.v(format_args!("cmp.ult {up}, v4"));
        t.line(format_args!("br {c}, {around}({up}, {w}, {last}), {after}"));
        t.open(&after);
    } else {
        t.line(format_args!("jump {after}"));
        t.open(&after);
        if t.r.chance(40) {
            let k = t.r.below(next.len());
            let x = next[k].clone();
            let ty = if k == 0 { of } else if k == 1 { red } else { held[k - 2].0 };
            let x = recast(t, &x, ty, red);
            last = t.v(format_args!("add {last}, {x}"));
        }
    }
    let r = t.wide(red, &last);
    t.end(&r);
    t.main("");
    let words = [within(of, start.wrapping_add(step.wrapping_mul(turns))), start, t.r.range(1, 5) as i64];
    let mut sum = call(t, 0, 512, &words);
    if stores {
        for k in 0..64 {
            let x = t.v(format_args!("load.i64 v0 + {} align 8", 512 + k * 8));
            let twice = t.v(format_args!("add {sum}, {sum}"));
            sum = t.v(format_args!("xor {twice}, {x}"));
        }
    }
    t.end(&sum);
}

fn past_a_type(t: &mut Text, narrow: &str, ty: &str) -> i64 {
    let whole = 1i64 << (bits(narrow) % 64);
    let half = whole.wrapping_shr(1);
    let at = t.r.pick(&[whole, whole, whole, half, 0, whole.wrapping_mul(2), whole.wrapping_neg(), half.wrapping_neg(), i64::MIN, i64::MAX]);
    let near = t.r.pick(&[0, 0, 0, 1, -1, -1, 2, -2, 50]);
    within(ty, at.wrapping_add(near))
}

pub fn beyond(t: &mut Text) {
    begin(t, 3);
    let (zero, one) = (t.i64(0), t.i64(1));
    let ty = t.r.pick(&["i8", "i8", "i16", "i16", "i32"]);
    let size = bytes(ty);
    if t.r.chance(85) {
        t.line(format_args!("valid v0, v2 * {size}"));
        t.line(format_args!("valid v1, v2 * {size}"));
    }
    let wide = t.r.pick(if ty == "i32" { &["i64"][..] } else { &["i64", "i64", "i32"] });
    let how = t.r.pick(&["zext", "zext", "sext"]);
    let tests = t.r.pick(&[1, 1, 1, 1, 2, 3]);
    let searches = t.r.chance(70);
    let red = t.r.pick(&["i64", "i32", "i8"]);
    let nothing = t.int(red, 0);
    let limits: Vec<String> = (0..tests)
        .map(|k| {
            if t.r.chance(60) {
                recast(t, if k == 0 { "v3" } else { "v4" }, "i64", wide)
            } else {
                let c = past_a_type(t, ty, wide);
                t.int(wide, c)
            }
        })
        .collect();
    let answers: Vec<String> = (0..4).map(|k| t.i64(k * 7 + 1)).collect();
    let [top, last, out] = t.labels();
    if t.r.chance(85) {
        let c = t.v(format_args!("cmp.ne v2, {zero}"));
        t.line(format_args!("br {c}, {top}({zero}, {nothing}), {out}({})", answers[3]));
    } else {
        t.line(format_args!("jump {top}({zero}, {nothing})"));
    }
    let [i, sum] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&sum, red)]);
    let gives = t.r.below(4);
    let mut all = sum.clone();
    for (k, limit) in limits.iter().enumerate() {
        let base = t.r.pick(&["v0", "v0", "v1"]);
        let p = t.v(format_args!("addr {base} + {i} * {size}"));
        let x = t.v(format_args!("load.{ty} {p} + 0 align {size}"));
        let x = match t.r.below(9) {
            0 => {
                let c = near_a_turn(t, ty);
                let c = t.int(ty, c);
                t.v(format_args!("add {x}, {c}"))
            }
            1 => {
                let c = t.r.pick(&[1, 2, 7]);
                let c = t.int(ty, c);
                t.v(format_args!("lshr {x}, {c}"))
            }
            _ => x,
        };
        let mut w = t.v(format_args!("{how}.{wide} {x}"));
        if t.r.chance(15) {
            let c = t.r.pick(&[1, 2, 255, -1, 3]);
            let c = t.int(wide, c);
            let op = t.r.pick(&["add", "mul", "shl", "and", "sub"]);
            w = t.v(format_args!("{op} {w}, {c}"));
        }
        let cc = t.r.pick(&["ult", "ule", "ugt", "uge", "uge", "slt", "sle", "sgt", "sge", "eq", "ne"]);
        let c = if t.r.chance(75) { t.v(format_args!("cmp.{cc} {w}, {limit}")) } else { t.v(format_args!("cmp.{cc} {limit}, {w}")) };
        if searches {
            let [on] = t.labels();
            let n = match gives {
                0 => answers[k].clone(),
                1 => i.clone(),
                2 => answers[0].clone(),
                _ => t.wide(red, &all),
            };
            let (a, b) = if t.r.chance(65) { (format!("{out}({n})"), on.clone()) } else { (on.clone(), format!("{out}({n})")) };
            t.line(format_args!("br {c}, {a}, {b}"));
            t.open(&on);
            if gives == 3 || t.r.chance(20) {
                let y = recast(t, &w, wide, red);
                all = t.v(format_args!("add {all}, {y}"));
            }
        } else {
            let y = match t.r.below(4) {
                0 => {
                    let n = t.int(red, 1);
                    let up = t.v(format_args!("add {all}, {n}"));
                    all = t.v(format_args!("select {c}, {up}, {all}"));
                    continue;
                }
                1 => {
                    let op = t.r.pick(&["umin", "smin", "umax", "smax"]);
                    t.v(format_args!("{op} {w}, {limit}"))
                }
                2 => t.v(format_args!("select {c}, {w}, {limit}")),
                _ => {
                    let z = if red == "i8" { nothing.clone() } else { t.int(red, 3) };
                    let c = t.v(format_args!("zext.{red} {c}"));
                    all = t.v(format_args!("add {all}, {c}"));
                    all = t.v(format_args!("xor {all}, {z}"));
                    continue;
                }
            };
            let y = recast(t, &y, wide, red);
            all = t.v(format_args!("add {all}, {y}"));
        }
    }
    let next = t.add(&i, &one);
    let c = t.v(format_args!("cmp.ult {next}, v2"));
    t.line(format_args!("br {c}, {top}({next}, {all}), {last}"));
    t.open(&last);
    let r = if searches && gives != 3 { answers[3].clone() } else { t.wide(red, &all) };
    t.line(format_args!("jump {out}({r})"));
    let [r] = t.names();
    t.open_with(&out, &[(&r, "i64")]);
    t.end(&r);
    t.main("");
    let common = t.r.pick(&[0, 1, 5, 0x0101_0101_0101_0101, 0x7f7f_7f7f_7f7f_7f7f, -1]);
    let rare = t.r.pick(&[-1, i64::MIN, 0x7fff_ffff_ffff_ffff, 255, 0x8080_8080_8080_8080_u64 as i64, 0x8000, 0xffff, 127]);
    let spot = if t.r.chance(70) { t.r.below(128) as i64 * 8 } else { -1 };
    let common = t.i64(common);
    let rare = t.i64(rare);
    for at in (0..SIZE as i64).step_by(8) {
        let v = if at == spot || t.r.chance(1) { &rare } else { &common };
        t.line(format_args!("store {v}, v0 + {at} align 8"));
    }
    let n = t.r.pick(&[512 / size, 512 / size, 100 / size + 1, 17, 1]).min(512 / size) as i64;
    let mut sum = t.i64(0);
    for _ in 0..t.r.range(1, 4) {
        let words = [n, past_a_type(t, ty, "i64"), past_a_type(t, ty, "i64")];
        let r = call(t, 0, 512, &words);
        let by = t.i64(37);
        let more = t.v(format_args!("mul {sum}, {by}"));
        sum = t.add(&more, &r);
    }
    t.end(&sum);
}

type Known = Vec<(String, &'static str)>;

fn of_type(t: &mut Text, all: &Known, ty: &str) -> String {
    let same: Vec<usize> = (0..all.len()).filter(|k| all[*k].1 == ty).collect();
    if !same.is_empty() && t.r.chance(85) {
        let near = same.len().min(6);
        let k = if t.r.chance(65) { same[same.len() - 1 - t.r.below(near)] } else { same[t.r.below(same.len())] };
        return all[k].0.clone();
    }
    if !all.is_empty() && t.r.chance(60) {
        let (x, from) = all[t.r.below(all.len())].clone();
        return recast(t, &x, from, ty);
    }
    let c = near_a_turn(t, ty);
    t.int(ty, c)
}

fn made(t: &mut Text, all: &mut Known) {
    let k = t.r.below(all.len());
    let k = if t.r.chance(60) { all.len() - 1 - t.r.below(all.len().min(5)) } else { k };
    let (x, ty) = all[k].clone();
    let by = |t: &mut Text, of: &[i64]| {
        let c = t.r.pick(of);
        t.int(ty, c)
    };
    let v = match t.r.below(16) {
        0 | 1 => {
            let c = near_a_turn(t, ty);
            let c = t.int(ty, c);
            let op = t.r.pick(&["add", "add", "sub"]);
            t.v(format_args!("{op} {x}, {c}"))
        }
        2 => {
            let c = by(t, &[1, -1, 2, -2, 3]);
            t.v(format_args!("add {x}, {c}"))
        }
        3 => {
            let c = by(t, &[1, 1, 2, 3, 7]);
            let op = t.r.pick(&["lshr", "lshr", "ashr", "shl"]);
            t.v(format_args!("{op} {x}, {c}"))
        }
        4 => {
            let c = by(t, &[1, 7, 15, 127, -2, -8, 64, -128]);
            let op = t.r.pick(&["and", "and", "or", "xor"]);
            t.v(format_args!("{op} {x}, {c}"))
        }
        5 => {
            let c = by(t, &[2, 3, 7, 10, 16, 100]);
            let op = t.r.pick(&["udiv", "urem", "sdiv", "srem"]);
            t.v(format_args!("{op} {x}, {c}"))
        }
        6 | 7 => {
            let to = t.r.pick(&WHOLES);
            let v = recast(t, &x, ty, to);
            all.push((v, to));
            return;
        }
        8 | 9 => {
            let y = of_type(t, all, ty);
            let op = t.r.pick(&["add", "sub", "sub", "and", "or", "uaddsat", "usubsat"]);
            t.v(format_args!("{op} {x}, {y}"))
        }
        10 => {
            let y = of_type(t, all, ty);
            let op = t.r.pick(&["umin", "umax", "smin", "smax"]);
            t.v(format_args!("{op} {x}, {y}"))
        }
        11 => {
            let (y, z) = (of_type(t, all, ty), of_type(t, all, ty));
            let cc = t.r.pick(&["ult", "ule", "slt", "sle", "eq", "ugt"]);
            let c = t.v(format_args!("cmp.{cc} {x}, {y}"));
            let other = if t.r.chance(50) { &y } else { &z };
            t.v(format_args!("select {c}, {x}, {other}"))
        }
        12 => {
            let y = of_type(t, all, ty);
            let gap = t.v(format_args!("sub {y}, {x}"));
            let c = by(t, &[1, 1, 1, 2]);
            let half = t.v(format_args!("lshr {gap}, {c}"));
            all.push((half.clone(), ty));
            t.v(format_args!("add {x}, {half}"))
        }
        _ => {
            let y = of_type(t, all, ty);
            all.push((y.clone(), ty));
            let c = by(t, &[-1, 1, 0]);
            t.v(format_args!("add {y}, {c}"))
        }
    };
    all.push((v, ty));
}

fn compared(t: &mut Text, all: &Known) -> String {
    let near = all.len().min(10);
    let k = if t.r.chance(75) { all.len() - 1 - t.r.below(near) } else { t.r.below(all.len()) };
    let (x, ty) = all[k].clone();
    let y = if t.r.chance(35) {
        let c = near_a_turn(t, ty);
        t.int(ty, c)
    } else {
        of_type(t, all, ty)
    };
    let cc = t.r.pick(&["ult", "ult", "ule", "ugt", "uge", "slt", "sle", "sgt", "sge", "eq", "ne"]);
    t.v(format_args!("cmp.{cc} {x}, {y}"))
}

fn asks(t: &mut Text, all: &Known, sum: &str) -> String {
    let c = compared(t, all);
    let [yes, on] = t.labels();
    let twice = t.v(format_args!("add {sum}, {sum}"));
    t.line(format_args!("br {c}, {yes}, {on}({twice})"));
    t.open(&yes);
    let by = t.i64(1);
    let more = t.add(&twice, &by);
    t.line(format_args!("jump {on}({more})"));
    let [s] = t.names();
    t.open_with(&on, &[(&s, "i64")]);
    s
}

fn settled(t: &mut Text, all: &mut Known, mut sum: String, out: &str, steps: usize) -> String {
    for _ in 0..steps {
        match t.r.below(10) {
            0..=4 => made(t, all),
            5 | 6 => {
                let c = compared(t, all);
                if t.r.chance(25) {
                    t.line(format_args!("check.bounds {c}"));
                    continue;
                }
                let [on] = t.labels();
                let (a, b) = if t.r.chance(60) { (on.clone(), format!("{out}({sum})")) } else { (format!("{out}({sum})"), on.clone()) };
                t.line(format_args!("br {c}, {a}, {b}"));
                t.open(&on);
            }
            _ => sum = asks(t, all, &sum),
        }
    }
    sum
}

pub fn known(t: &mut Text) {
    begin(t, 1);
    let mut all: Known = vec![];
    for k in 0..t.r.range(2, 6) {
        let ty = t.r.pick(&WHOLES);
        all.push((t.v(format_args!("load.{ty} v0 + {} align {}", k * 8, bytes(ty))), ty));
    }
    let mut sum = t.i64(1);
    let [out] = t.labels();
    let before = t.r.below(8);
    sum = settled(t, &mut all, sum, &out, before);
    for _ in 0..t.r.below(3) {
        let [top, off] = t.labels();
        let turns = t.r.range(2, 40) as i64;
        let mut params: Vec<(String, &'static str)> = vec![];
        let mut first = vec![];
        for _ in 0..t.r.range(1, 4) {
            let ty = t.r.pick(&WHOLES);
            let v = of_type(t, &all, ty);
            first.push(v);
            let [p] = t.names();
            params.push((p, ty));
        }
        let none = t.i64(0);
        let [i, s] = t.names();
        let mut args = vec![none, sum.clone()];
        args.extend(first);
        t.line(format_args!("jump {top}({})", args.join(", ")));
        let mut list = vec![(i.as_str(), "i64"), (s.as_str(), "i64")];
        list.extend(params.iter().map(|(p, ty)| (p.as_str(), *ty)));
        t.open_with(&top, &list);
        let outer = all.len();
        all.extend(params.iter().cloned());
        let steps = t.r.range(2, 12);
        let inner = settled(t, &mut all, s.clone(), &out, steps);
        let one = t.i64(1);
        let mut next = vec![t.add(&i, &one), inner.clone()];
        for (p, ty) in &params {
            next.push(match t.r.below(6) {
                0..=2 => {
                    let c = t.r.pick(&[1, 1, -1, 2, -2, 7]);
                    let c = t.int(ty, c);
                    t.v(format_args!("add {p}, {c}"))
                }
                3 => p.clone(),
                _ => of_type(t, &all, ty),
            });
        }
        let limit = t.i64(turns);
        let c = t.v(format_args!("cmp.ult {}, {limit}", next[0]));
        let c = if t.r.chance(60) {
            let k = t.r.below(params.len());
            let ty = params[k].1;
            let far = of_type(t, &all, ty);
            let cc = t.r.pick(&["ult", "ne", "ugt", "slt", "sgt", "uge"]);
            let d = t.v(format_args!("cmp.{cc} {}, {far}", next[k + 2]));
            t.v(format_args!("and {c}, {d}"))
        } else {
            c
        };
        t.line(format_args!("br {c}, {top}({}), {off}", next.join(", ")));
        t.open(&off);
        sum = inner;
        if t.r.chance(30) {
            all.truncate(outer);
        }
        let after = t.r.below(8);
        sum = settled(t, &mut all, sum, &out, after);
    }
    let last = t.r.range(4, 14);
    sum = settled(t, &mut all, sum, &out, last);
    t.line(format_args!("jump {out}({sum})"));
    let [r] = t.names();
    t.open_with(&out, &[(&r, "i64")]);
    t.end(&r);
    t.main("");
    let mut total = t.i64(0);
    for k in 0..t.r.range(1, 5) as i64 {
        for w in 0..5 {
            let c = t.r.pick(&WHOLES);
            let c = near_a_turn(t, c);
            let c = t.i64(c);
            t.line(format_args!("store {c}, v0 + {} align 8", w * 8));
        }
        let r = call(t, 0, 512, &[k]);
        let by = t.i64(31);
        let more = t.v(format_args!("mul {total}, {by}"));
        total = t.add(&more, &r);
    }
    t.end(&total);
}

fn edge(t: &mut Text, ty: &str) -> i64 {
    let half = 1i64 << (bits(ty) - 1);
    let at = t.r.pick(&[0, 0, 0, 0, half, half.wrapping_sub(1)]);
    let near: i64 = t.r.pick(&[0, 0, 0, 1, 2, 3, 5, 8, 9, 13, 21, 40, -1, -2, -3, -4, -5, -8, -9, -13, -21, -40]);
    within(ty, near.wrapping_add(at))
}

fn one_of(t: &mut Text, all: &[String]) -> String {
    all[t.r.below(all.len())].clone()
}

fn lasts(t: &mut Text, x: &str, y: &str) -> String {
    if t.r.chance(75) {
        let op = t.r.pick(&["uadd", "uadd", "uadd", "usub", "usub", "sadd", "ssub", "umul", "smul"]);
        let (x, y) = if t.r.chance(50) { (x, y) } else { (y, x) };
        return t.v(format_args!("ck.{op} {x}, {y}"));
    }
    let cc = t.r.pick(&["ult", "ule", "ugt", "uge", "slt", "sle", "sgt", "sge", "ne"]);
    let c = t.v(format_args!("cmp.{cc} {x}, {y}"));
    t.line(format_args!("check.overflow {c}"));
    t.v(format_args!("add {x}, {y}"))
}

pub fn lifted(t: &mut Text) {
    begin(t, 1);
    let of = t.r.pick(&["i64", "i64", "i64", "i64", "i32", "i8"]);
    let one = t.int(of, 1);
    let mut fixed: Vec<String> = vec![];
    for k in 0..t.r.range(2, 5) {
        let v = if t.r.chance(80) {
            t.v(format_args!("load.{of} v0 + {} align {}", k * 8, bytes(of)))
        } else {
            let c = edge(t, of);
            t.int(of, c)
        };
        fixed.push(v);
    }
    let zero = t.i64(0);
    let [out, top, off] = t.labels();
    let (from, by) = (one_of(t, &fixed), one_of(t, &fixed));
    for _ in 0..t.r.range(1, 4) {
        let told = t.r.chance(65);
        let (x, y) = match t.r.chance(50) {
            _ if !told => (one_of(t, &fixed), one_of(t, &fixed)),
            true => (from.clone(), by.clone()),
            false => (by.clone(), from.clone()),
        };
        let other = if t.r.chance(65) {
            let op = t.r.pick(&["add", "add", "add", "sub"]);
            t.v(format_args!("{op} {x}, {y}"))
        } else {
            one_of(t, &fixed)
        };
        let cc = t.r.pick(&["ule", "ule", "ult", "uge", "sle", "slt", "ne"]);
        let c = t.v(format_args!("cmp.{cc} {x}, {other}"));
        let [on] = t.labels();
        t.line(format_args!("br {c}, {on}, {out}({zero})"));
        t.open(&on);
    }
    let many = t.r.range(1, 4);
    let steps: Vec<i64> = (0..many).map(|_| t.r.pick(&[1, 1, 1, 1, -1, -1, 2, 3, -2])).collect();
    let first: Vec<String> = (0..many)
        .map(|k| {
            if k == 0 && t.r.chance(75) {
                from.clone()
            } else if t.r.chance(75) {
                one_of(t, &fixed)
            } else {
                let c = edge(t, of);
                t.int(of, c)
            }
        })
        .collect();
    let turns = t.r.range(1, 40) as i64;
    let limit = if t.r.chance(60) {
        t.i64(turns)
    } else {
        let x = t.v(format_args!("load.i64 v0 + 48 align 8"));
        let m = t.i64(31);
        let x = t.v(format_args!("and {x}, {m}"));
        t.add(&x, &m)
    };
    t.line(format_args!("jump {top}({zero}, {zero}{})", first.iter().map(|v| format!(", {v}")).collect::<String>()));
    let [k, s] = t.names();
    let own: Vec<String> = (0..many).map(|_| t.name()).collect();
    let mut params = vec![(k.as_str(), "i64"), (s.as_str(), "i64")];
    params.extend(own.iter().map(|x| (x.as_str(), of)));
    t.open_with(&top, &params);
    let mut sum = s.clone();
    let mut next: Vec<Option<String>> = vec![None; many];
    let seven = t.i64(7);
    for _ in 0..t.r.range(1, 4) {
        let at = if t.r.chance(50) { 0 } else { t.r.below(many) };
        let x = own[at].clone();
        let y = match t.r.below(12) {
            _ if at == 0 && t.r.chance(50) => by.clone(),
            0 => {
                let c = edge(t, of);
                t.int(of, c)
            }
            1 => own[t.r.below(many)].clone(),
            2 => {
                let w = t.r.below(5) * 8;
                t.v(format_args!("load.{of} v0 + {w} align {}", bytes(of)))
            }
            _ => one_of(t, &fixed),
        };
        let r = lasts(t, &x, &y);
        let r = recast(t, &r, of, "i64");
        let m = t.v(format_args!("mul {sum}, {seven}"));
        sum = t.v(format_args!("xor {m}, {r}"));
    }
    for (at, d) in steps.iter().enumerate() {
        let c = t.int(of, d.abs());
        let op = match (d > &0, t.r.below(6)) {
            (true, 0) => "ck.uadd",
            (false, 0) => "ck.usub",
            (true, 1) => "ck.sadd",
            (false, 1) => "ck.ssub",
            (true, _) => "add",
            _ => "sub",
        };
        next[at] = Some(t.v(format_args!("{op} {}, {c}", own[at])));
    }
    let next: Vec<String> = next.into_iter().flatten().collect();
    let up = t.i64(1);
    let again = t.add(&k, &up);
    let mut c = t.v(format_args!("cmp.ult {again}, {limit}"));
    if t.r.chance(35) {
        let at = t.r.below(many);
        let far = one_of(t, &fixed);
        let from = if t.r.chance(50) { &next[at] } else { &own[at] };
        let cc = t.r.pick(&["ne", "ne", "ult", "ugt", "slt", "ule", "uge"]);
        let d = t.v(format_args!("cmp.{cc} {from}, {far}"));
        if t.r.chance(50) {
            let [on] = t.labels();
            t.line(format_args!("br {d}, {on}, {off}"));
            t.open(&on);
        } else {
            c = t.v(format_args!("and {c}, {d}"));
        }
    }
    t.line(format_args!("br {c}, {top}({again}, {sum}{}), {off}", next.iter().map(|v| format!(", {v}")).collect::<String>()));
    t.open(&off);
    if t.r.chance(40) {
        let x = recast(t, &next[0].clone(), of, "i64");
        let y = recast(t, &one, of, "i64");
        let x = t.v(format_args!("mul {x}, {y}"));
        sum = t.v(format_args!("xor {sum}, {x}"));
    }
    t.line(format_args!("jump {out}({sum})"));
    let [r] = t.names();
    t.open_with(&out, &[(&r, "i64")]);
    t.end(&r);
    t.main("");
    let mut total = t.i64(0);
    for round in 0..t.r.range(1, 5) as i64 {
        for w in 0..7 {
            let c = edge(t, of);
            let c = t.i64(c);
            t.line(format_args!("store {c}, v0 + {} align 8", w * 8));
        }
        let r = call(t, 0, 512, &[round]);
        let by = t.i64(31);
        let more = t.v(format_args!("mul {total}, {by}"));
        total = t.add(&more, &r);
    }
    t.end(&total);
}
