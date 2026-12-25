use super::{Text, bytes};

const TYPES: [&str; 6] = ["i8", "i8", "i16", "i32", "i32", "i64"];
const END: i64 = super::SIZE as i64;

struct Part {
    ty: &'static str,
    size: i64,
}

pub fn ends(t: &mut Text) {
    let ty = t.r.pick(&TYPES);
    let x = Part { ty, size: bytes(ty) as i64 };
    match t.r.below(6) {
        0 | 1 => tests(t, x),
        2 => until(t, x),
        3 => within(t, x),
        4 => groups(t, x),
        _ => pairs(t, x),
    }
}

fn load(t: &mut Text, x: &Part, p: &str, i: &str, by: i64, at: i64) -> String {
    let q = t.v(format_args!("addr {p} + {i} * {}", by * x.size));
    t.v(format_args!("load.{} {q} + {} align {}", x.ty, at * x.size, x.size))
}

fn begin(t: &mut Text) {
    let (a, b, how) = (t.apart(40), t.apart(40), t.callee());
    t.func("f", &[("ptr", a), ("ptr", b), ("i64", String::new()), ("i64", String::new())], "i64", how, "");
}

fn finish(t: &mut Text, a: i64, b: i64, n: i64, m: i64) {
    let (a, b) = (t.v(format_args!("addr v0 + {a}")), t.v(format_args!("addr v0 + {b}")));
    let (n, m) = (t.i64(n), t.i64(m));
    let r = t.v(format_args!("call @f({a}, {b}, {n}, {m})"));
    t.end(&r);
}

fn same(t: &mut Text, x: &Part, a: i64, b: i64, many: i64, differs: i64) {
    for k in 0..many {
        let v = t.r.range(0, 4) as i64 + 1;
        for (p, v) in [(a, v), (b, if k == differs { v + 1 } else { v })] {
            let v = t.int(x.ty, v);
            t.line(format_args!("store {v}, v0 + {} align {}", p + k * x.size, x.size));
        }
    }
}

fn tests(t: &mut Text, x: Part) {
    begin(t);
    let all = t.r.range(2, 9) as i64;
    let held = t.r.range(1, all as usize + 1) as i64;
    let (zero, one) = (t.i64(0), t.i64(1));
    let out = t.labels::<1>()[0].clone();
    let early = t.r.below(3) as i64;
    let mut read = vec![];
    for k in 0..early.min(held) {
        read.push(["v0", "v1"].map(|p| t.v(format_args!("load.{} {p} + {} align {}", x.ty, k * x.size, x.size))));
    }
    let turned = t.r.chance(20);
    for k in 0..all {
        let [p, q] = read.get(k as usize).cloned().unwrap_or_else(|| ["v0", "v1"].map(|p| t.v(format_args!("load.{} {p} + {} align {}", x.ty, k * x.size, x.size))));
        let (p, q) = if turned && k % 2 == 1 { (q, p) } else { (p, q) };
        let [on] = t.labels();
        let cc = t.r.pick(&["eq", "ne"]);
        let c = t.v(format_args!("cmp.{cc} {p}, {q}"));
        let leave = if t.r.chance(8) { &one } else { &zero };
        t.line(if cc == "eq" { format!("br {c}, {on}, {out}({leave})") } else { format!("br {c}, {out}({leave}), {on}") });
        t.open(&on);
    }
    let two = t.i64(2);
    t.line(format_args!("jump {out}({two})"));
    let [found] = t.names();
    t.open_with(&out, &[(&found, "i64")]);
    t.end(&found);
    t.main("");
    let (a, b) = (END - held * x.size, 256);
    let differs = if held == all { t.r.range(0, all as usize + 1) as i64 } else { t.r.range(0, held as usize) as i64 };
    same(t, &x, a, b, held, differs);
    if t.r.chance(50) { finish(t, a, b, 0, 0) } else { finish(t, b, a, 0, 0) }
}

fn until(t: &mut Text, x: Part) {
    begin(t);
    let (zero, one) = (t.i64(0), t.i64(1));
    let [top, on, out] = t.labels();
    let compares = t.r.chance(60);
    t.line(format_args!("jump {top}({zero}, {zero})"));
    let [i, sum] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&sum, "i64")]);
    let p = load(t, &x, "v0", &i, 1, 0);
    let q = if compares { load(t, &x, "v1", &i, 1, 0) } else { t.int(x.ty, 0) };
    let c = t.v(format_args!("cmp.{} {p}, {q}", if compares { "ne" } else { "eq" }));
    t.line(format_args!("br {c}, {out}({i}, {sum}), {on}"));
    t.open(&on);
    let next = t.add(&i, &one);
    let w = t.wide(x.ty, &p);
    let more = if t.r.chance(50) { t.add(&sum, &w) } else { sum.clone() };
    let c = t.v(format_args!("cmp.ult {next}, v2"));
    t.line(format_args!("br {c}, {top}({next}, {more}), {out}({next}, {more})"));
    let [at, all] = t.names();
    t.open_with(&out, &[(&at, "i64"), (&all, "i64")]);
    let r = t.v(format_args!("mul {all}, v2"));
    let r = t.add(&r, &at);
    t.end(&r);
    t.main("");
    let held = t.r.range(1, 41) as i64;
    let (a, b) = (END - held * x.size, 256);
    same(t, &x, a, b, held, if compares { held - 1 } else { held });
    if !compares {
        let zero = t.int(x.ty, 0);
        t.line(format_args!("store {zero}, v0 + {} align {}", END - x.size, x.size));
    }
    let n = held + t.r.pick(&[0, 1, 7, 64, 1000]);
    if compares && t.r.chance(50) { finish(t, b, a, n, 0) } else { finish(t, a, b, n, 0) }
}

fn within(t: &mut Text, x: Part) {
    begin(t);
    let (zero, one) = (t.i64(0), t.i64(1));
    let [top, then, on, out] = t.labels();
    t.line(format_args!("jump {top}({zero}, {zero})"));
    let [i, sum] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&sum, "i64")]);
    let c = t.v(format_args!("cmp.ult {i}, v3"));
    let none = t.int(x.ty, 0);
    t.line(format_args!("br {c}, {then}, {on}({none})"));
    t.open(&then);
    let at = t.r.pick(&["0", "1", "1", "1"]);
    let fixed = at == "0";
    let v = load(t, &x, "v0", if fixed { &zero } else { &i }, 1, 0);
    t.line(format_args!("jump {on}({v})"));
    let [v] = t.names();
    t.open_with(&on, &[(&v, x.ty)]);
    let w = t.wide(x.ty, &v);
    let sum = t.add(&sum, &w);
    if t.r.chance(30) {
        let q = t.v(format_args!("addr v1 + {i} * {}", x.size));
        t.line(format_args!("store {v}, {q} + 0 align {}", x.size));
    }
    let next = t.add(&i, &one);
    let c = t.v(format_args!("cmp.ult {next}, v2"));
    t.line(format_args!("br {c}, {top}({next}, {sum}), {out}"));
    t.open(&out);
    t.end(&sum);
    t.main("");
    let held = t.r.range(0, 34) as i64;
    let n = held.max(1) + t.r.pick(&[0, 1, 5, 16]);
    finish(t, END - if fixed { held.min(1) } else { held } * x.size, 0, n, held);
}

fn groups(t: &mut Text, x: Part) {
    begin(t);
    let (zero, one) = (t.i64(0), t.i64(1));
    let [top, out] = t.labels();
    let wide = t.r.range(2, 9) as i64;
    let mut parts: Vec<i64> = (0..wide).filter(|_| t.r.chance(45)).collect();
    if parts.is_empty() {
        parts.push(0);
    }
    t.line(format_args!("jump {top}({zero}, {zero})"));
    let [i, sum] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&sum, "i64")]);
    let writes = t.r.chance(40);
    let mut all = sum;
    let mut made = None;
    for k in &parts {
        let v = load(t, &x, "v0", &i, wide, *k);
        let c = t.int(x.ty, 3 + k);
        let v = t.v(format_args!("mul {v}, {c}"));
        if !writes {
            let w = t.wide(x.ty, &v);
            all = t.add(&all, &w);
        }
        made = Some(match made {
            Some(m) => t.v(format_args!("xor {m}, {v}")),
            None => v,
        });
    }
    if writes {
        let q = t.v(format_args!("addr v1 + {i} * {}", x.size));
        t.line(format_args!("store {}, {q} + 0 align {}", made.unwrap(), x.size));
    }
    let next = t.add(&i, &one);
    let c = t.v(format_args!("cmp.ult {next}, v2"));
    t.line(format_args!("br {c}, {top}({next}, {all}), {out}"));
    t.open(&out);
    t.end(&all);
    t.main("");
    let n = t.r.range(1, 1 + (600 / (wide * x.size) as usize).min(70)) as i64;
    let held = ((n - 1) * wide + parts.last().unwrap() + 1) * x.size;
    let first = if t.r.chance(50) { END - held } else { (END - held) / 8 * 8 };
    finish(t, first, 0, n, 0);
}

fn pairs(t: &mut Text, x: Part) {
    begin(t);
    let (zero, one) = (t.i64(0), t.i64(1));
    let [top, out] = t.labels();
    let far = t.r.range(1, 4) as i64;
    let asked = t.r.chance(60);
    let c = t.v(format_args!("cmp.ugt v2, {zero}"));
    if asked {
        t.line(format_args!("br {c}, {top}({zero}, {zero}), {out}({zero})"));
    } else {
        t.line(format_args!("jump {top}({zero}, {zero})"));
    }
    let [i, sum] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&sum, "i64")]);
    let mut all = sum;
    if t.r.chance(25) {
        let c = t.v(format_args!("cmp.ult {i}, v2"));
        t.line(format_args!("check.bounds {c}"));
    }
    let old = load(t, &x, "v0", &i, 1, 0);
    let new = if t.r.chance(50) {
        load(t, &x, "v0", &i, 1, far)
    } else {
        let v = t.v(format_args!("add {old}, {old}"));
        let q = t.v(format_args!("addr v0 + {i} * {}", x.size));
        t.line(format_args!("store {v}, {q} + {} align {}", far * x.size, x.size));
        v
    };
    for v in [old, new] {
        let w = t.wide(x.ty, &v);
        let nine = t.i64(9);
        all = t.v(format_args!("mul {all}, {nine}"));
        all = t.add(&all, &w);
    }
    let fixed = t.r.chance(30);
    if fixed {
        let v = load(t, &x, "v1", &zero, 1, 0);
        let w = t.wide(x.ty, &v);
        all = t.add(&all, &w);
    }
    let next = t.add(&i, &one);
    let c = t.v(format_args!("cmp.ult {next}, v2"));
    t.line(format_args!("br {c}, {top}({next}, {all}), {out}({all})"));
    let [r] = t.names();
    t.open_with(&out, &[(&r, "i64")]);
    t.end(&r);
    t.main("");
    let n = if asked { t.r.pick(&[0, 0, 1, 2, 8, 17, 40]) } else { t.r.pick(&[1, 2, 8, 17, 40]) };
    let held = if n == 0 { 0 } else { n + far };
    finish(t, END - held * x.size, if n == 0 { END } else { 8 }, n, 0);
}
