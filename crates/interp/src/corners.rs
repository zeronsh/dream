use crate::fuzz::Case;
use crate::mutate::mutate;
use crate::rng::Rng;
use dream_ir::parse::parse_module;
use std::fmt::Write;

mod ends;
mod learned;
mod reused;
mod ways;

const SIZE: usize = 1024;
const INTS: [&str; 4] = ["i8", "i16", "i32", "i64"];

pub const KINDS: [(&str, fn(&mut Text)); 72] = [
    ("numbers", numbers),
    ("results", results),
    ("places", places),
    ("circles", circles),
    ("more circles", circles),
    ("yet more circles", circles),
    ("last circles", circles),
    ("guards", guards),
    ("tails", tails),
    ("maybe", maybe),
    ("exits", exits),
    ("views", views),
    ("records", records),
    ("truths", truths),
    ("ahead", ahead),
    ("aligned", aligned),
    ("between", between),
    ("rings", rings),
    ("carried", carried),
    ("called", called),
    ("grown", grown),
    ("narrow", narrow),
    ("arms", arms),
    ("fenced", fenced),
    ("stated", stated),
    ("far", far),
    ("waits", waits),
    ("sums", sums),
    ("keys", keys),
    ("falling", falling),
    ("differences", differences),
    ("small slots", small_slots),
    ("forks", forks),
    ("limits", limits),
    ("borrows", borrows),
    ("chosen", chosen),
    ("strides", strides),
    ("alike", alike),
    ("masked", reused::masked),
    ("handed", reused::handed),
    ("handed again", reused::handed),
    ("handed once more", reused::handed),
    ("copied", reused::copied),
    ("published", learned::published),
    ("claimed", learned::claimed),
    ("reloaded", learned::reloaded),
    ("guarded", learned::guarded),
    ("ordered", learned::ordered),
    ("by turns", learned::by_turns),
    ("short words", learned::short_words),
    ("in place", learned::in_place),
    ("rounds", learned::rounds),
    ("in parts", learned::in_parts),
    ("digits", learned::digits),
    ("steered", learned::steered),
    ("ends", ends::ends),
    ("probing", ways::probing),
    ("texts", ways::texts),
    ("products", ways::products),
    ("pairs", ways::pairs),
    ("counted", ways::counted),
    ("doubles", ways::doubles),
    ("taken", ways::taken),
    ("machines", ways::machines),
    ("lent", ways::lent),
    ("crossed", ways::crossed),
    ("turning", ways::turning),
    ("beyond", ways::beyond),
    ("known", ways::known),
    ("lifted", ways::lifted),
    ("dwindling", dwindling),
    ("dwindling again", dwindling),
];

pub fn generate(seed: u64) -> Case {
    let mut r = Rng::new(seed ^ 0x636f_726e);
    let kind = seed as usize % KINDS.len();
    let mut t = Text { r: r.clone(), globals: String::new(), out: String::new(), values: 0, blocks: 0 };
    KINDS[kind].1(&mut t);
    let others = if Rng::new(seed ^ 0x6f74_6865).chance(40) { other_callers(&t.out) } else { String::new() };
    let text = t.globals + &t.out + &others;
    let mut module = parse_module(&text).unwrap_or_else(|e| panic!("{}: {e}\n{text}", KINDS[kind].0));
    module.entry = module.find("main");
    let mut mem = vec![0u8; SIZE];
    let plain = r.below(3);
    for (k, c) in mem.chunks_mut(8).enumerate() {
        let v = match plain {
            0 => k as u64 * 7 % 5,
            1 => r.below(4) as u64 | (r.below(4) as u64) << 32,
            _ => r.int(64),
        };
        c.copy_from_slice(&v.to_le_bytes());
    }
    if r.chance(35) {
        let changes = r.range(1, 3);
        mutate(&mut module, &mut r, changes);
    }
    let entry = module.find("main").unwrap();
    Case { module, entry, mem }
}

pub struct Text {
    r: Rng,
    globals: String,
    out: String,
    values: u32,
    blocks: u32,
}

fn other_callers(text: &str) -> String {
    let mut out = String::new();
    for line in text.lines() {
        let Some((name, (params, rest))) = line.strip_prefix("func @").and_then(|l| l.split_once('(')).and_then(|(n, l)| Some((n, l.split_once(')')?))) else { continue };
        let Some(ret) = rest.strip_prefix(" -> ").and_then(|r| r.split_whitespace().next()) else { continue };
        if name == "main" || rest.contains(" fails ") || ret.ends_with(',') {
            continue;
        }
        let types: Vec<&str> = params.split(", ").filter_map(|p| p.split_once(": ")?.1.split(' ').next()).collect();
        let own: Vec<String> = types.iter().enumerate().map(|(k, ty)| format!("v{k}: {ty}")).collect();
        let args: Vec<String> = (0..types.len()).map(|k| format!("v{k}")).collect();
        let n = types.len();
        writeln!(out, "func @other_{name}({}) -> {ret} export {{\nb0:\n  v{n} = call @{name}({})\n  ret v{n}\n}}", own.join(", "), args.join(", ")).unwrap();
    }
    out
}

fn bytes(ty: &str) -> usize {
    ty[1..].parse::<usize>().unwrap() / 8
}

impl Text {
    fn name(&mut self) -> String {
        self.values += 1;
        format!("v{}", self.values - 1)
    }
    fn names<const N: usize>(&mut self) -> [String; N] {
        std::array::from_fn(|_| self.name())
    }
    fn labels<const N: usize>(&mut self) -> [String; N] {
        std::array::from_fn(|_| {
            self.blocks += 1;
            format!("b{}", self.blocks - 1)
        })
    }
    fn line(&mut self, s: impl std::fmt::Display) {
        writeln!(self.out, "  {s}").unwrap();
    }
    fn v(&mut self, op: impl std::fmt::Display) -> String {
        let v = self.name();
        self.line(format_args!("{v} = {op}"));
        v
    }
    fn int(&mut self, ty: &str, c: i64) -> String {
        self.v(format_args!("iconst.{ty} {c}"))
    }
    fn i64(&mut self, c: i64) -> String {
        self.int("i64", c)
    }
    fn open(&mut self, b: &str) {
        writeln!(self.out, "{b}:").unwrap();
    }
    fn open_with(&mut self, b: &str, params: &[(&str, &str)]) {
        let params: Vec<String> = params.iter().map(|(v, ty)| format!("{v}: {ty}")).collect();
        writeln!(self.out, "{b}({}):", params.join(", ")).unwrap();
    }
    fn func(&mut self, name: &str, params: &[(&str, String)], rets: &str, attrs: &str, slots: &str) {
        (self.values, self.blocks) = (params.len() as u32, 1);
        let params: Vec<String> = params.iter().enumerate().map(|(k, (ty, flags))| format!("v{k}: {ty}{flags}")).collect();
        writeln!(self.out, "func @{name}({}) -> {rets} {attrs} {{\n{slots}b0:", params.join(", ")).unwrap();
    }
    fn main(&mut self, slots: &str) {
        self.func("main", &[("ptr", String::new())], "i64", "export", slots);
    }
    fn end(&mut self, ret: &str) {
        self.line(format_args!("ret {ret}"));
        self.out.push_str("}\n");
    }
    fn end_early(&mut self, ret: &str) {
        self.line(format_args!("ret {ret}"));
    }
    fn apart(&mut self, percent: usize) -> String {
        if self.r.chance(percent) { " noalias".into() } else { String::new() }
    }
    fn callee(&mut self) -> &'static str {
        self.r.pick(&["noinline", "noinline", ""])
    }
    fn flag(&mut self, p: &str) -> String {
        let at = self.r.below(8) * 8;
        let x = self.v(format_args!("load.i64 {p} + {at} align 8"));
        let c = self.r.pick(&[0, 1, 2, 77]);
        let c = self.i64(c);
        let cc = self.r.pick(&["eq", "ne", "ult"]);
        self.v(format_args!("cmp.{cc} {x}, {c}"))
    }
    fn wide(&mut self, ty: &str, v: &str) -> String {
        if ty == "i64" {
            return v.into();
        }
        let op = self.r.pick(&["sext", "zext"]);
        self.v(format_args!("{op}.i64 {v}"))
    }
    fn add(&mut self, a: &str, b: &str) -> String {
        self.v(format_args!("add {a}, {b}"))
    }
    fn hidden(&mut self, v: String, percent: usize) -> String {
        if self.r.chance(percent) { self.v(format_args!("blackbox {v}")) } else { v }
    }
}

fn numbers(t: &mut Text) {
    let looped = t.r.chance(40);
    t.main("  slot s0 256 align 8\n  slot s1 256 align 8\n");
    let turns = if looped { t.r.pick(&[4, 8, 32, 32]) } else { 1 };
    let kinds = t.r.pick(&[(0, 1), (0, 2), (2, 1), (2, 3), (1, 0), (0, 0)]);
    let object = |t: &mut Text, k: usize| match k {
        0 => t.v("slotaddr s0+0"),
        1 => t.v("slotaddr s1+0"),
        2 => t.v("addr v0 + 64"),
        _ => t.v("addr v0 + 512"),
    };
    let (a, b) = (object(t, kinds.0), object(t, kinds.1));
    let (one, two, zero) = (t.i64(5), t.i64(9), t.i64(0));
    let (byte, all) = (t.int("i8", 3), t.i64(8 * turns));
    t.line(format_args!("memset {a}, {byte}, {all} align 8"));
    t.line(format_args!("memset {b}, {byte}, {all} align 8"));
    t.line(format_args!("store {one}, {a} + 0 align 8"));
    t.line(format_args!("store {two}, {b} + 0 align 8"));
    let (x, y) = (t.v(format_args!("ptrtoint.i64 {a}")), t.v(format_args!("ptrtoint.i64 {b}")));
    let y = t.hidden(y, 50);
    let d = t.v(format_args!("sub {y}, {x}"));
    let d = t.hidden(d, 50);
    let eight = t.i64(8);
    let (mut i, mut sum, [top, out]) = (zero.clone(), zero.clone(), t.labels());
    if looped {
        t.line(format_args!("jump {top}({i}, {sum})"));
        [i, sum] = t.names();
        t.open_with(&top, &[(&i, "i64"), (&sum, "i64")]);
    }
    let far = t.v(format_args!("mul {i}, {eight}"));
    let terms = [x, d, far];
    let turn = t.r.below(3);
    let p = t.add(&terms[turn], &terms[(turn + 1) % 3]);
    let p = t.add(&p, &terms[(turn + 2) % 3]);
    let p = t.v(format_args!("inttoptr.ptr {p}"));
    let c = t.v(format_args!("addr {a} + {i} * 8"));
    let e = t.v(format_args!("addr {b} + {i} * 8"));
    let places = [p, c, e];
    let mut found = sum.clone();
    let out_too = t.r.chance(50);
    for k in 0..t.r.range(1, 4) {
        let q = t.r.below(3);
        let q = places[if k == 0 { 0 } else { q }].clone();
        if t.r.chance(50) {
            let v = t.r.pick(&[0, 1]);
            let v = if v == 0 { one.clone() } else { found.clone() };
            t.line(format_args!("store {v}, {q} + 0 align 8"));
        } else {
            let v = t.v(format_args!("load.i64 {q} + 0 align 8"));
            found = t.add(&found, &v);
        }
    }
    if t.r.chance(60) || !looped {
        let last = t.v(format_args!("load.i64 {} + 0 align 8", places[2]));
        found = t.add(&found, &last);
    }
    if looped {
        let (step, most) = (t.i64(1), t.i64(turns));
        let next = t.add(&i, &step);
        let more = t.v(format_args!("cmp.ult {next}, {most}"));
        t.line(format_args!("br {more}, {top}({next}, {found}), {out}"));
        t.open(&out);
        if out_too {
            t.line(format_args!("store {found}, {} + 0 align 8", places[0]));
            let first = t.v(format_args!("load.i64 {b} + {} align 8", 8 * turns - 8));
            found = t.add(&found, &first);
        }
    }
    t.end(&found);
}

fn results(t: &mut Text) {
    let first = t.r.chance(30);
    let attrs = t.r.pick(&["noinline pure", "noinline", "noinline pure"]);
    t.func("next", &[("ptr", String::new()), ("i64", String::new())], if first { "ptr, i64" } else { "i64, ptr" }, attrs, "");
    let one = t.i64(1);
    let scale = t.r.pick(&[8, 8, 0, 16]);
    let p = if scale == 0 { "v0".to_string() } else { t.v(format_args!("addr v0 + v1 * {scale}")) };
    let n = t.add("v1", &one);
    let ret = if first { format!("{p}, {n}") } else { format!("{n}, {p}") };
    t.end(&ret);
    t.main("");
    let (zero, n) = (t.i64(0), t.r.range(1, 8) as i64);
    let n = t.i64(n);
    let [top, out] = t.labels();
    let base = if t.r.chance(50) { "v0".to_string() } else { t.v("addr v0 + 128") };
    t.line(format_args!("jump {top}({zero}, {zero})"));
    let [i, sum, next, p] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&sum, "i64")]);
    let mut found = sum.clone();
    let before = t.r.chance(40);
    if before {
        let x = t.v(format_args!("load.i64 {base} + 8 align 8"));
        found = t.add(&found, &x);
    }
    let rets = if first { format!("{p}, {next}") } else { format!("{next}, {p}") };
    t.line(format_args!("{rets} = call @next({base}, {i})"));
    if t.r.chance(30) {
        let x = t.v(format_args!("load.i64 {p} + 0 align 8"));
        found = t.add(&found, &x);
    }
    if t.r.chance(80) {
        let v = if t.r.chance(50) { &i } else { &found };
        t.line(format_args!("store {v}, {p} + 0 align 8"));
    }
    if t.r.chance(40) {
        let x = t.v(format_args!("load.i64 {base} + 8 align 8"));
        found = t.add(&found, &x);
    }
    let more = t.v(format_args!("cmp.ult {next}, {n}"));
    t.line(format_args!("br {more}, {top}({next}, {found}), {out}"));
    t.open(&out);
    if t.r.chance(70) {
        t.line(format_args!("store {zero}, {p} + 0 align 8"));
    }
    t.end(&found);
}

fn places(t: &mut Text) {
    let local = t.r.chance(40);
    let turns = t.r.chance(30);
    let slots = "  slot s0 64 align 8\n  slot s1 64 align 8\n";
    if local {
        t.main(slots);
    } else {
        let (a, b, how) = (t.apart(70), t.apart(70), t.callee());
        t.func("f", &[("ptr", a), ("ptr", b), ("b1", String::new())], "i64", how, "");
    }
    let (zero, one) = (t.i64(0), t.i64(1));
    let n = t.r.range(2, 24) as i64;
    let n = t.i64(n);
    let (a, b, c) = if local {
        let (a, b) = (t.v("slotaddr s0+0"), t.v("slotaddr s1+0"));
        for k in 0..8 {
            t.line(format_args!("store {one}, {a} + {} align 8", 8 * k));
            t.line(format_args!("store {zero}, {b} + {} align 8", 8 * k));
        }
        let c = t.flag("v0");
        (a, b, c)
    } else {
        ("v0".into(), "v1".into(), "v2".into())
    };
    let [then, other, join, top, out] = t.labels();
    t.line(format_args!("br {c}, {then}, {other}"));
    let effect = |t: &mut Text| {
        if t.r.chance(50) {
            let p = if local { "v0" } else { &a };
            t.line(format_args!("store {zero}, {p} + 8 align 8"));
        }
    };
    t.open(&then);
    effect(t);
    t.line(format_args!("jump {join}({a}, {b})"));
    t.open(&other);
    effect(t);
    let q = if t.r.chance(80) { &a } else { &b };
    t.line(format_args!("jump {join}({b}, {q})"));
    let [p, q, i, sum, r, s] = t.names();
    t.open_with(&join, &[(&p, "ptr"), (&q, "ptr")]);
    t.line(format_args!("jump {top}({zero}, {zero}, {p}, {q})"));
    t.open_with(&top, &[(&i, "i64"), (&sum, "i64"), (&r, "ptr"), (&s, "ptr")]);
    let all = [a, b, p, q, r.clone(), s.clone()];
    let mut found = sum.clone();
    for _ in 0..t.r.range(2, 5) {
        let k = t.r.below(all.len());
        let at = t.r.pick(&[0, 0, 0, 8, 16]);
        if t.r.chance(50) {
            let v = if t.r.chance(60) { &i } else { &found };
            t.line(format_args!("store {v}, {} + {at} align 8", all[k]));
        } else {
            let x = t.v(format_args!("load.i64 {} + {at} align 8", all[k]));
            found = t.add(&found, &x);
        }
    }
    let next = t.add(&i, &one);
    let more = t.v(format_args!("cmp.ult {next}, {n}"));
    let (r, s) = if turns { (s, r) } else { (r, s) };
    t.line(format_args!("br {more}, {top}({next}, {found}, {r}, {s}), {out}"));
    t.open(&out);
    t.end(&found);
    if !local {
        t.main("");
        let far = t.r.pick(&[64, 64, 512, 8]);
        let p = t.v(format_args!("addr v0 + {far}"));
        let c = t.flag("v0");
        let args = if t.r.chance(50) { format!("v0, {p}, {c}") } else { format!("{p}, v0, {c}") };
        let r = t.v(format_args!("call @f({args})"));
        t.end(&r);
    }
}

fn circles(t: &mut Text) {
    let ty = t.r.pick(&["i8", "i8", "i16", "i32", "i64", "i64"]);
    let bits = bytes(ty) as u32 * 8;
    let least = i64::MIN >> (64 - bits);
    let edges = [0, 0, -1, -1, least, !least];
    let theme = t.r.pick(&edges);
    let corner = |t: &mut Text| {
        let c = if t.r.chance(60) { theme } else { t.r.pick(&edges) };
        crate::sem::sx(c.wrapping_add(t.r.pick(&[0, 0, 0, 1, -1, -1, 2, -2, 3, -3])) as u64, bits)
    };
    t.main("");
    let start = corner(t);
    let limit = if t.r.chance(40) { t.r.pick(&[least, !least, !least]) } else { corner(t) };
    let step = t.r.pick(&[1, 1, 1, 1, 2, 3, 7]);
    let down = t.r.chance(35);
    let mut from = t.int(ty, start);
    let near = t.r.chance(35);
    if near {
        let x = t.v(format_args!("load.{ty} v0 + 0 align 1"));
        let m = t.int(ty, -16);
        from = t.v(format_args!("or {x}, {m}"));
        if t.r.chance(35) {
            let m = t.int(ty, least);
            from = t.v(format_args!("xor {from}, {m}"));
        }
    }
    let to = if t.r.chance(if near { 75 } else { 20 }) {
        let d = t.r.pick(&[-1, -1, -1, 1, 1, 0, 2, -2, 5]);
        let d = t.int(ty, d);
        t.add(&from, &d)
    } else {
        t.int(ty, limit)
    };
    let (zero, one, step) = (t.i64(0), t.i64(1), t.int(ty, step));
    let fuel = t.r.pick(&[0, 0, 0, 30, 300]);
    let most = t.i64(fuel);
    let [top, inner, out] = t.labels();
    t.line(format_args!("jump {top}({from}, {zero}, {zero})"));
    let [i, k, sum] = t.names();
    t.open_with(&top, &[(&i, ty), (&k, "i64"), (&sum, "i64")]);
    let next = t.v(format_args!("{} {i}, {step}", if down { "sub" } else { "add" }));
    let mut found = sum.clone();
    for _ in 0..t.r.range(1, 4) {
        let x = if t.r.chance(70) { i.clone() } else { next.clone() };
        let v = match t.r.below(6) {
            0 | 1 => x,
            2 | 3 => {
                let c = t.r.pick(&[1, 1, 1, 2, 2, 2, 3, 8, -1, 100]);
                let c = t.int(ty, c);
                let op = match (t.r.chance(75), down) {
                    (true, false) => t.r.pick(&["uadd", "sadd"]),
                    (true, true) => t.r.pick(&["usub", "ssub"]),
                    _ => t.r.pick(&["uadd", "sadd", "usub", "ssub", "smul", "umul"]),
                };
                t.v(format_args!("ck.{op} {x}, {c}"))
            }
            4 => {
                let c = corner(t);
                let c = t.int(ty, c);
                let cc = t.r.pick(&["eq", "ne", "ult", "ule", "ugt", "uge", "slt", "sle", "sgt", "sge"]);
                let c = t.v(format_args!("cmp.{cc} {x}, {c}"));
                if t.r.chance(50) {
                    t.line(format_args!("check.assert {c}"));
                    x
                } else {
                    t.v(format_args!("select {c}, {x}, {from}"))
                }
            }
            _ => {
                let x = t.wide(ty, &x);
                let m = t.i64(63);
                let x = t.v(format_args!("and {x}, {m}"));
                let p = t.v(format_args!("addr v0 + {x} * 8"));
                let x = t.v(format_args!("load.i64 {p} + 0 align 8"));
                found = t.add(&found, &x);
                continue;
            }
        };
        let v = t.wide(ty, &v);
        found = t.add(&found, &v);
    }
    let x = if t.r.chance(55) { &next } else { &i };
    let cc = match (t.r.chance(80), down) {
        (true, false) => t.r.pick(&["ne", "ne", "ult", "ule", "slt", "sle"]),
        (true, true) => t.r.pick(&["ne", "ne", "ugt", "uge", "sgt", "sge"]),
        _ => t.r.pick(&["ne", "eq", "ult", "ule", "ugt", "uge", "slt", "sle", "sgt", "sge"]),
    };
    let more = t.v(format_args!("cmp.{cc} {x}, {to}"));
    let turn = t.add(&k, &one);
    let (last, go) = if fuel == 0 { (out.clone(), format!("{top}({next}, {turn}, {found})")) } else { (out.clone(), inner.clone()) };
    if t.r.chance(85) {
        t.line(format_args!("br {more}, {go}, {last}"));
    } else {
        t.line(format_args!("br {more}, {last}, {go}"));
    }
    if fuel != 0 {
        t.open(&inner);
        let more = t.v(format_args!("cmp.ult {turn}, {most}"));
        t.line(format_args!("br {more}, {top}({next}, {turn}, {found}), {out}"));
    }
    t.open(&out);
    t.end(&found);
}

fn guards(t: &mut Text) {
    let (a, how) = (t.apart(30), t.callee());
    t.func("f", &[("ptr", a), ("i64", String::new()), ("i64", String::new()), ("i64", String::new())], "i64", how, "");
    let (zero, one) = (t.i64(0), t.i64(1));
    let [top, second, third, full, part, out] = t.labels();
    t.line(format_args!("jump {top}({zero}, {zero}, v3, {zero})"));
    let [i, j, left, sum] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&j, "i64"), (&left, "i64"), (&sum, "i64")]);
    let load = |t: &mut Text, i: &str, percent: usize, found: &mut String| {
        if t.r.chance(percent) {
            let p = t.v(format_args!("addr v0 + {i} * 8"));
            let x = t.v(format_args!("load.i64 {p} + 0 align 8"));
            *found = t.add(found, &x);
        }
    };
    let mut found = sum.clone();
    let c = t.v(format_args!("cmp.ult {i}, v1"));
    t.line(format_args!("br {c}, {second}, {out}"));
    t.open(&second);
    load(t, &i, 70, &mut found);
    let c = t.v(format_args!("cmp.ult {j}, v2"));
    t.line(format_args!("br {c}, {third}, {out}"));
    t.open(&third);
    load(t, &j, 40, &mut found);
    let c = t.v(format_args!("cmp.eq {left}, {zero}"));
    t.line(format_args!("br {c}, {full}, {part}"));
    t.open(&full);
    if t.r.chance(60) {
        t.line(format_args!("store {found}, v0 + 0 align 8"));
    }
    let (x, y) = (t.add(&i, &one), t.add(&j, &one));
    t.line(format_args!("jump {top}({x}, {y}, v3, {found})"));
    t.open(&part);
    let (x, y) = (t.add(&i, &one), t.add(&j, &one));
    let z = t.v(format_args!("sub {left}, {one}"));
    let v = if t.r.chance(50) { &sum } else { &found };
    t.line(format_args!("jump {top}({x}, {y}, {z}, {v})"));
    t.open(&out);
    t.end(&sum);
    t.main("");
    let near = t.r.range(1, 140) as i64;
    let limits = [t.r.pick(&[1000, near, i64::MAX]), t.r.pick(&[20, near, 128])];
    let turn = t.r.below(2);
    let (n, m) = (t.i64(limits[turn]), t.i64(limits[1 - turn]));
    let k = t.r.pick(&[0, 1, 3, 4, 7, 90, 1000]);
    let k = t.i64(k);
    let r = t.v(format_args!("call @f(v0, {n}, {m}, {k})"));
    t.end(&r);
}

fn tails(t: &mut Text) {
    let flags = std::array::from_fn::<String, 3, _>(|_| t.apart(50));
    let how = t.callee();
    t.func("f", &[("ptr", flags[0].clone()), ("ptr", flags[1].clone()), ("ptr", flags[2].clone()), ("i64", String::new())], "i64", how, "");
    let (zero, one) = (t.i64(0), t.i64(1));
    let mut found = "v3".to_string();
    for _ in 0..t.r.range(2, 5) {
        let (k, at) = (t.r.below(3), t.r.pick(&[0, 0, 8]));
        if t.r.chance(50) {
            let x = t.v(format_args!("load.i64 v{k} + {at} align 8"));
            found = t.add(&found, &x);
        } else {
            t.line(format_args!("store {found}, v{k} + {at} align 8"));
        }
    }
    let c = t.v(format_args!("cmp.eq v3, {zero}"));
    let [done, again] = t.labels();
    t.line(format_args!("br {c}, {done}, {again}"));
    t.open(&done);
    t.line(format_args!("ret {found}"));
    t.open(&again);
    let n = t.v(format_args!("sub v3, {one}"));
    let args: Vec<String> = (0..3).map(|_| format!("v{}", t.r.below(3))).collect();
    t.line(format_args!("tailcall @f({}, {n})", args.join(", ")));
    t.out.push_str("}\n");
    t.main("");
    let far = t.v("addr v0 + 64");
    let n = t.r.below(5) as i64;
    let n = t.i64(n);
    let args: Vec<&str> = (0..3).map(|_| if t.r.chance(50) { "v0" } else { &*far }).collect();
    let r = t.v(format_args!("call @f({}, {n})", args.join(", ")));
    t.end(&r);
}

fn maybe(t: &mut Text) {
    let ty = t.r.pick(&["i8", "i16", "i32", "i64", "i32", "i64"]);
    let size = bytes(ty);
    let values: String = (0..256 / size).map(|k| (0..size).map(|b| if b == 0 { format!("{:02x}", k % 100) } else { "00".into() }).collect::<String>()).collect();
    let kept = if t.r.chance(70) { "" } else { " writable" };
    t.globals = format!("global $t0 align 32{kept} x{values}\n");
    let (a, b, how) = (t.apart(60), t.apart(40), t.callee());
    t.func("f", &[("ptr", a), ("ptr", b), (ty, String::new()), ("i64", String::new())], "i64", how, "");
    let (zero, one, none) = (t.i64(0), t.i64(1), t.int(ty, 0));
    let [top, then, join, out] = t.labels();
    let fixed = t.r.chance(35);
    t.line(format_args!("jump {top}({zero}, {none})"));
    let [i, sum] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&sum, ty)]);
    let p = if fixed { "v0".to_string() } else { t.v(format_args!("addr v0 + {i} * {size}")) };
    let q = t.v(format_args!("addr v1 + {i} * {size}"));
    let x = t.v(format_args!("load.{ty} {p} + 0 align {size}"));
    let y = t.v(format_args!("load.{ty} {q} + 0 align {size}"));
    let z = if t.r.chance(50) { x.clone() } else { y };
    let found = t.add(&sum, &z);
    if t.r.chance(40) {
        let v = if t.r.chance(50) { &found } else { &z };
        t.line(format_args!("store {v}, {q} + 0 align {size}"));
    }
    let cc = t.r.pick(&["sgt", "slt", "ugt", "eq"]);
    let c = t.v(format_args!("cmp.{cc} {z}, v2"));
    t.line(format_args!("br {c}, {then}, {join}"));
    t.open(&then);
    let v = [&none, &found, &x][t.r.below(3)].clone();
    let place = if t.r.chance(75) { &p } else { "v0" };
    t.line(format_args!("store {v}, {place} + 0 align {size}"));
    t.line(format_args!("jump {join}"));
    t.open(&join);
    let next = t.add(&i, &one);
    let more = t.v(format_args!("cmp.ult {next}, v3"));
    t.line(format_args!("br {more}, {top}({next}, {found}), {out}"));
    t.open(&out);
    let r = t.wide(ty, &found);
    t.end(&r);
    t.main("");
    let g = t.v("global $t0+0");
    let limit = t.r.pick(&[100, 120, 3, 1]);
    let (limit, n) = (t.int(ty, limit), t.r.range(1, 256 / size.max(4)) as i64);
    let n = t.i64(n);
    let far = t.v("addr v0 + 512");
    let p = if t.r.chance(75) { &*g } else { "v0" };
    let r = t.v(format_args!("call @f({p}, {far}, {limit}, {n})"));
    t.end(&r);
}

fn between(t: &mut Text) {
    let ty = t.r.pick(&["i8", "i16", "i32", "i64", "i32"]);
    let size = bytes(ty) as i64;
    let count = t.r.range(9, 48) as i64;
    let values: String = (0..count).map(|k| (0..size).map(|b| if b == 0 { format!("{:02x}", k * 7 % 100) } else { "00".into() }).collect::<String>()).collect();
    t.globals = format!("global $t0 align 32 x{values}\n");
    let (a, how) = (t.apart(30), t.callee());
    t.func("f", &[("ptr", a), ("ptr", String::new()), ("i64", String::new()), ("i64", String::new())], "i64", how, "");
    let (zero, one, none) = (t.i64(0), t.i64(1), t.int(ty, 0));
    let [top, then, join, out] = t.labels();
    let (from, last) = (t.r.range(0, 3) as i64, t.r.range(0, 3) as i64);
    let middle = t.r.range(0, 6) as i64 - 3 + t.r.pick(&[0, 0, 0, 8]);
    let start = t.i64(from.max(-middle));
    t.line(format_args!("jump {top}({start}, {none})"));
    let [i, sum] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&sum, ty)]);
    let p = t.v(format_args!("addr v0 + {i} * {size}"));
    let x = t.v(format_args!("load.{ty} {p} + {} align {size}", -from * size));
    let y = t.v(format_args!("load.{ty} {p} + {} align {size}", last * size));
    let found = t.add(&sum, &x);
    let found = t.add(&found, &y);
    let c = if t.r.chance(50) {
        t.v(format_args!("cmp.ult {i}, v3"))
    } else {
        let rare = t.r.pick(&[7, 21, 42]);
        let rare = t.int(ty, rare);
        t.v(format_args!("cmp.eq {x}, {rare}"))
    };
    t.line(format_args!("br {c}, {then}, {join}({found})"));
    t.open(&then);
    let z = t.v(format_args!("load.{ty} {p} + {} align {size}", middle * size));
    let more = t.add(&found, &z);
    t.line(format_args!("jump {join}({more})"));
    let [total] = t.names();
    t.open_with(&join, &[(&total, ty)]);
    let q = t.v(format_args!("addr v1 + {i} * {size}"));
    t.line(format_args!("store {total}, {q} + 0 align {size}"));
    let next = t.add(&i, &one);
    let more = t.v(format_args!("cmp.ult {next}, v2"));
    let kept = if t.r.chance(60) { &none } else { &total };
    t.line(format_args!("br {more}, {top}({next}, {kept}), {out}"));
    t.open(&out);
    t.end(&zero);
    t.main("");
    let g = t.v("global $t0+0");
    let (n, limit) = (t.i64((count - last).max(1)), t.i64((count - middle.max(0)).max(0)));
    let r = t.v(format_args!("call @f({g}, v0, {n}, {limit})"));
    t.end(&r);
}

fn carried(t: &mut Text) {
    let ty = t.r.pick(&INTS);
    let size = bytes(ty) as i64;
    let (far, turns) = (t.r.range(1, 4) as i64, t.r.pick(&[1, 1, 2, 3, 5, 9]));
    let back = t.r.chance(25);
    let room = turns + far + t.r.pick(&[-far, -1, 0, 0, 1]);
    let room = room.max(1);
    let values: String = (0..room * size).map(|_| format!("{:02x}", t.r.below(200))).collect();
    t.globals = format!("global $t0 align 32 writable x{values}\n");
    let (a, how) = (t.apart(30), t.callee());
    t.func("f", &[("ptr", a), ("i64", String::new()), ("i64", String::new())], "i64", how, "");
    let (zero, one, known) = (t.i64(0), t.i64(1), t.r.chance(30));
    let end = if known { t.i64(turns) } else { "v1".into() };
    let [top, rest, out] = t.labels();
    t.line(format_args!("jump {top}({zero}, {zero})"));
    let [i, sum] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&sum, "i64")]);
    let step = if back { -size } else { size };
    let first = if back { (room - 1) * size } else { 0 };
    let p = t.v(format_args!("iconst.i64 {step}"));
    let p = t.v(format_args!("mul {i}, {p}"));
    let p = t.v(format_args!("addr v0 + {p} * 1 + {first}"));
    let stops = t.r.below(4);
    let mut found = zero.clone();
    for early in [true, false] {
        if stops == 1 + early as usize {
            let c = t.v(format_args!("cmp.ult {i}, v2"));
            if t.r.chance(50) {
                t.line(format_args!("check.bounds {c}"));
            } else {
                t.line(format_args!("br {c}, {rest}, {out}({sum})"));
                t.open(&rest);
            }
        }
        if early {
            let x = t.v(format_args!("load.{ty} {p} + 0 align {size}"));
            found = t.wide(ty, &x);
            continue;
        }
        let y = t.v(format_args!("load.{ty} {p} + 0 align {size}"));
        let k = t.int(ty, 3);
        let z = t.v(format_args!("mul {y}, {k}"));
        let guard = t.r.chance(25);
        if t.r.chance(25) {
            let near = t.r.range(0, 5) as i64 - 1;
            let fits = near.min(room - turns).max(0);
            t.line(format_args!("store {k}, {p} + {} align {size}", fits * step));
        }
        let at = if guard { far.min(room - turns).max(0) } else { far };
        t.line(format_args!("store {z}, {p} + {} align {size}", at * step));
    }
    let total = t.add(&sum, &found);
    let next = t.add(&i, &one);
    let more = t.v(format_args!("cmp.ult {next}, {end}"));
    t.line(format_args!("br {more}, {top}({next}, {total}), {out}({total})"));
    let [all] = t.names();
    t.open_with(&out, &[(&all, "i64")]);
    t.end(&all);
    t.main("");
    let g = t.v("global $t0+0");
    let limit = t.r.range(0, turns as usize + 1) as i64;
    let (n, limit) = (t.i64(turns), t.i64(limit));
    let (n, limit) = (t.hidden(n, 70), t.hidden(limit, 70));
    let r = t.v(format_args!("call @f({g}, {n}, {limit})"));
    let mut sum = r;
    for k in 0..room.min(12) {
        let x = t.v(format_args!("load.{ty} {g} + {} align {size}", k * size));
        let x = t.wide(ty, &x);
        let twice = t.add(&sum, &sum);
        sum = t.add(&twice, &x);
    }
    t.end(&sum);
}

fn called(t: &mut Text) {
    let many = t.r.range(1, 4);
    let table: String = (0..many).map(|k| format!("{:02x}00000000000000", k * 37 + 5)).collect();
    t.globals = format!("global $t0 align 8 x{table}\n");
    let (reads, how) = (t.r.chance(35), t.r.pick(&["noinline", "noinline", "noinline", ""]));
    let given = t.r.pick(&["", " readonly"]);
    t.func("g", &[("i64", String::new()), ("i64", String::new()), ("ptr", given.into())], "i64", how, "");
    let k = t.r.pick(&[1000, -7, 3]);
    let k = t.i64(k);
    let mut x = match t.r.below(8) {
        0 => t.v(format_args!("udiv {k}, v0")),
        1 => t.v(format_args!("sdiv {k}, v0")),
        2 => t.v(format_args!("urem v1, v0")),
        3 => {
            let p = t.v("global $t0+0");
            let p = t.v(format_args!("addr {p} + v0 * 8 + 0"));
            t.v(format_args!("load.i64 {p} + 0 align 8"))
        }
        4 => {
            let op = t.r.pick(&["usub", "usub", "ssub", "umul"]);
            t.v(format_args!("ck.{op} v0, v1"))
        }
        5 => {
            let c = t.v("cmp.ult v0, v1");
            t.line(format_args!("check.bounds {c}"));
            let op = t.r.pick(&["udiv", "mul"]);
            t.v(format_args!("{op} {k}, v1"))
        }
        6 => {
            let [top, out] = t.labels();
            let (zero, one) = (t.i64(0), t.i64(1));
            t.line(format_args!("jump {top}({zero}, {k})"));
            let [i, sum] = t.names();
            t.open_with(&top, &[(&i, "i64"), (&sum, "i64")]);
            let more = t.v(format_args!("mul {sum}, {k}"));
            let next = t.add(&i, &one);
            let c = t.v(format_args!("cmp.ult {next}, v0"));
            t.line(format_args!("br {c}, {top}({next}, {more}), {out}"));
            t.open(&out);
            more
        }
        _ => t.v("mul v0, v1"),
    };
    if reads {
        let y = t.v("load.i64 v2 + 0 align 8");
        x = t.add(&x, &y);
    }
    t.end(&x);
    let how = t.callee();
    t.func("f", &[("ptr", String::new()), ("i64", String::new()), ("i64", String::new()), ("i64", String::new()), ("ptr", String::new())], "i64", how, "");
    let (zero, one) = (t.i64(0), t.i64(1));
    let [top, out] = t.labels();
    t.line(format_args!("jump {top}({zero}, {zero})"));
    let [i, sum] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&sum, "i64")]);
    let mut found = sum.clone();
    let mut last = None;
    let guarded = t.r.chance(30);
    for k in 0..t.r.range(3, 7) {
        match if guarded { 4 * k.min(1) } else { t.r.below(8) } {
            way @ 0..=2 => {
                let c = match t.r.below(5) {
                    0 => t.v(format_args!("cmp.ne v2, {zero}")),
                    1 => t.v(format_args!("cmp.ult {i}, v2")),
                    2 => t.v("cmp.ult v2, v3"),
                    3 => t.v(format_args!("cmp.ult {i}, v3")),
                    _ => t.v(format_args!("cmp.ult v2, {one}")),
                };
                if way == 0 {
                    let code = t.r.pick(&["bounds", "bounds", "assert"]);
                    t.line(format_args!("check.{code} {c}"));
                } else {
                    let [next] = t.labels();
                    let (yes, no) = (format!("{next}"), format!("{out}({found})"));
                    t.line(if way == 1 { format!("br {c}, {yes}, {no}") } else { format!("br {c}, {no}, {yes}") });
                    t.open(&next);
                }
            }
            3 => {
                let p = t.r.pick(&["v0", "v4"]);
                let p = if t.r.chance(50) { t.v(format_args!("addr {p} + {i} * 8")) } else { p.into() };
                let x = t.r.pick(&[&found, &i]);
                t.line(format_args!("store {x}, {p} + 0 align 8"));
            }
            _ => {
                let args = match last.clone().filter(|_| t.r.chance(50)) {
                    Some(a) => a,
                    None => {
                        let args = [t.r.pick(&["v2", "v2", "v3", "v3", &i]).to_string(), t.r.pick(&["v3", "v3", "v2", &one]).to_string(), t.r.pick(&["v0", "v4"]).to_string()];
                        last = Some(args.clone());
                        args
                    }
                };
                let r = t.v(format_args!("call @g({})", args.join(", ")));
                found = t.add(&found, &r);
            }
        }
    }
    let next = t.add(&i, &one);
    let more = t.v(format_args!("cmp.ult {next}, v1"));
    t.line(format_args!("br {more}, {top}({next}, {found}), {out}({found})"));
    let [all] = t.names();
    t.open_with(&out, &[(&all, "i64")]);
    t.end(&all);
    t.main("");
    let n = t.r.range(1, 7) as i64;
    let n = t.i64(n);
    let [x, y] = [70, 50].map(|percent| {
        let c = t.r.pick(&[0, 0, 1, 1, 2, 3, 4, 9, -1]);
        let c = t.i64(c);
        t.hidden(c, percent)
    });
    let far = t.r.pick(&[0, 8, 64]);
    let p = t.v(format_args!("addr v0 + {far}"));
    let r = t.v(format_args!("call @f(v0, {n}, {x}, {y}, {p})"));
    let z = t.v(format_args!("load.i64 {p} + 0 align 8"));
    let all = t.add(&r, &z);
    t.end(&all);
}

fn grown(t: &mut Text) {
    let ty = t.r.pick(&INTS);
    let size = bytes(ty) as i64;
    let by_two = t.r.chance(25);
    let slots = t.r.range(1, 20) as i64 * if by_two { 2 } else { 1 };
    let held = slots * size;
    let start: String = (1..=held.min(9)).map(|k| format!("{k:02x}")).collect();
    t.globals = format!("global $room align 32 writable x00 zero 65536\nglobal $used align 8 writable x00 zero 8\nglobal $first align 32 writable x{start} zero {}\n", held - held.min(9));
    t.func("grow", &[("ptr", String::new()), ("ptr", String::new()), ("i64", String::new()), ("i64", String::new()), ("i64", String::new())], "ptr, i64, i64", &format!("noinline cold grows {size}"), "");
    let need = t.v("add v2, v4");
    let two = t.i64(2);
    let twice = t.v(format_args!("mul v3, {two}"));
    let cap = t.v(format_args!("umax {need}, {twice}"));
    let used = t.v("global $used+0");
    let at = t.v(format_args!("load.i64 {used} + 0 align 8"));
    let bytes_ = t.v(format_args!("iconst.i64 {size}"));
    let taken = t.v(format_args!("mul {cap}, {bytes_}"));
    let (pad, mask) = (t.i64(31), t.i64(-32));
    let end = t.add(&at, &taken);
    let end = t.add(&end, &pad);
    let end = t.v(format_args!("and {end}, {mask}"));
    let most = t.i64(65536);
    let c = t.v(format_args!("cmp.ule {end}, {most}"));
    t.line(format_args!("check.assert {c}"));
    t.line(format_args!("store {end}, {used} + 0 align 8"));
    let room = t.v("global $room+0");
    let new = t.v(format_args!("addr {room} + {at} * 1"));
    let old = t.v(format_args!("mul v2, {bytes_}"));
    t.line(format_args!("memcopy {new}, v1, {old} align {size}"));
    t.line(format_args!("ret {new}, v2, {cap}"));
    t.out.push_str("}\n");
    let how = t.callee();
    t.func("f", &[("ptr", String::new()), ("ptr", String::new()), ("i64", String::new()), ("i64", String::new()), ("i64", String::new()), ("ptr", String::new())], "i64", how, "");
    let (zero, one) = (t.i64(0), t.i64(1));
    let [top, full, push, join, out, sums, done] = t.labels();
    let zero_of = t.int(ty, 0);
    let start = t.r.pick(&["v1", "v5"]);
    t.line(format_args!("jump {top}({zero}, v1, v2, v3, {start})"));
    let [i, p, len, cap, copy] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&p, "ptr"), (&len, "i64"), (&cap, "i64"), (&copy, "ptr")]);
    let mut value = if ty == "i64" { i.clone() } else { t.v(format_args!("trunc.{ty} {i}")) };
    if t.r.chance(60) {
        let q = t.v(format_args!("addr v5 + {i} * {size}"));
        let x = t.v(format_args!("load.{ty} {q} + 0 align {size}"));
        value = t.add(&value, &x);
    }
    let (reads_back, reads_copy) = (t.r.chance(25), t.r.chance(15));
    if reads_copy {
        let x = t.v(format_args!("load.{ty} {copy} + 0 align {size}"));
        value = t.add(&value, &x);
    }
    if reads_back {
        let x = t.v(format_args!("load.{ty} {p} + 0 align {size}"));
        value = t.add(&value, &x);
    }
    if t.r.chance(15) {
        let c = t.v(format_args!("cmp.ult {i}, v3"));
        t.line(format_args!("check.bounds {c}"));
    }
    if t.r.chance(15) {
        t.line(format_args!("store {value}, {p} + 0 align {size}"));
    }
    let (grow, often) = (t.labels::<1>()[0].clone(), t.r.chance(if by_two { 40 } else { 75 }));
    if often {
        t.line(format_args!("jump {push}"));
    } else {
        let bit = t.v(format_args!("and {i}, {one}"));
        let c = t.v(format_args!("cmp.eq {bit}, {zero}"));
        t.line(format_args!("br {c}, {push}, {join}({p}, {len}, {cap}, {copy})"));
    }
    t.open(&push);
    let c = t.v(format_args!("cmp.eq {len}, {cap}"));
    t.line(format_args!("br {c}, {grow}, {full}({p}, {cap}, {copy}) unlikely"));
    t.open(&grow);
    let more_of = if by_two { t.i64(2) } else { one.clone() };
    let [new, same, more] = t.names();
    t.line(format_args!("{new}, {same}, {more} = call @grow(v0, {p}, {len}, {cap}, {more_of})"));
    t.line(format_args!("jump {full}({new}, {more}, {new})"));
    let [to, room, copied] = t.names();
    t.open_with(&full, &[(&to, "ptr"), (&room, "i64"), (&copied, "ptr")]);
    let q = t.v(format_args!("addr {to} + {len} * {size}"));
    t.line(format_args!("store {value}, {q} + 0 align {size}"));
    let step = if by_two && t.r.chance(50) { t.i64(2) } else { one.clone() };
    if by_two {
        t.line(format_args!("store {value}, {q} + {size} align {size}"));
    }
    let mut longer = t.add(&len, &step);
    let later = by_two && step == one && !often;
    if by_two && step == one && often {
        longer = t.add(&longer, &one);
    }
    t.line(format_args!("jump {join}({to}, {longer}, {room}, {copied})"));
    let [p, len, cap, copy] = t.names();
    t.open_with(&join, &[(&p, "ptr"), (&len, "i64"), (&cap, "i64"), (&copy, "ptr")]);
    let len = if later { t.add(&len, &one) } else { len };
    let next = t.add(&i, &one);
    let c = t.v(format_args!("cmp.ult {next}, v4"));
    t.line(format_args!("br {c}, {top}({next}, {p}, {len}, {cap}, {copy}), {out}({p}, {len})"));
    let [p, len] = t.names();
    t.open_with(&out, &[(&p, "ptr"), (&len, "i64")]);
    let c = t.v(format_args!("cmp.ne {len}, {zero}"));
    t.line(format_args!("br {c}, {sums}({zero}, {zero_of}), {done}({zero_of})"));
    let [k, sum] = t.names();
    t.open_with(&sums, &[(&k, "i64"), (&sum, ty)]);
    let q = t.v(format_args!("addr {p} + {k} * {size}"));
    let x = t.v(format_args!("load.{ty} {q} + 0 align {size}"));
    let three = t.int(ty, 3);
    let y = t.v(format_args!("mul {sum}, {three}"));
    let sum = t.add(&x, &y);
    let next = t.add(&k, &one);
    let c = t.v(format_args!("cmp.ult {next}, {len}"));
    t.line(format_args!("br {c}, {sums}({next}, {sum}), {done}({sum})"));
    let [sum] = t.names();
    t.open_with(&done, &[(&sum, ty)]);
    let sum = t.wide(ty, &sum);
    let sum = t.v(format_args!("xor {sum}, {len}"));
    t.end(&sum);
    t.main("");
    let len = if by_two { slots - 2 * t.r.range(0, (slots / 2) as usize) as i64 } else { t.r.range((reads_back || reads_copy) as usize, slots as usize) as i64 };
    let n = t.r.range(1, 40) as i64;
    let hidden = t.r.pick(&[0, 60, 80]);
    let [len, cap, n] = [len, slots, n].map(|c| {
        let c = t.i64(c);
        t.hidden(c, hidden)
    });
    let far = t.v("addr v0 + 256");
    let first = t.v("global $first+0");
    let r = t.v(format_args!("call @f(v0, {first}, {len}, {cap}, {n}, {far})"));
    t.end(&r);
}

fn rings(t: &mut Text) {
    let ty = t.r.pick(&INTS);
    let bits = 8 * bytes(ty) as u32;
    let (least, most) = (i64::MIN >> (64 - bits), i64::MAX >> (64 - bits));
    let near = t.r.pick(&[0, least, most, 5, -7, 100]);
    let edges: Vec<i64> = [0, least, most, near, near].iter().map(|e| e.wrapping_add(t.r.range(0, 6) as i64 - 3)).map(|e| e << (64 - bits) >> (64 - bits)).collect();
    let how = t.callee();
    t.func("f", &[(ty, String::new())], "i64", how, "");
    let [mut other, mut last] = t.labels();
    for _ in 0..t.r.pick(&[2, 2, 2, 3, 4]) {
        let k = t.r.pick(&edges);
        let k = t.int(ty, k);
        let cc = t.r.pick(&["ult", "ule", "ugt", "uge", "slt", "sle", "sgt", "sge", "eq", "ne"]);
        let c = t.v(format_args!("cmp.{cc} v0, {k}"));
        let [next] = t.labels();
        let (yes, no) = if t.r.chance(50) { (&next, &other) } else { (&other, &next) };
        t.line(format_args!("br {c}, {yes}, {no}"));
        t.open(&next);
    }
    if t.r.chance(50) {
        std::mem::swap(&mut other, &mut last);
        t.line(format_args!("jump {other}"));
        t.open(&last);
    } else {
        t.line(format_args!("jump {last}"));
        t.open(&last);
    }
    let one = t.i64(1);
    t.line(format_args!("ret {one}"));
    t.open(&other);
    let zero = t.i64(0);
    t.end(&zero);
    t.main("");
    let mut all = t.i64(0);
    for _ in 0..20 {
        let x = t.r.pick(&edges).wrapping_add(t.r.range(0, 4) as i64 - 2) << (64 - bits) >> (64 - bits);
        let x = t.int(ty, x);
        let x = t.hidden(x, 80);
        let r = t.v(format_args!("call @f({x})"));
        all = t.add(&all, &all);
        all = t.add(&all, &r);
    }
    t.end(&all);
}

fn exits(t: &mut Text) {
    let ty = t.r.pick(&INTS);
    let size = bytes(ty);
    let (a, how) = (t.apart(30), t.callee());
    t.func("f", &[("ptr", a), (ty, String::new()), ("i64", String::new())], "i64", how, "");
    let (zero, one) = (t.i64(0), t.i64(1));
    let [top, latch, out] = t.labels();
    t.line(format_args!("jump {top}({zero}, {zero})"));
    let [i, sum] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&sum, "i64")]);
    let promise = |t: &mut Text| if t.r.chance(70) { " deref" } else { "" };
    let p = t.v(format_args!("addr v0 + {i} * {size}"));
    let d = promise(t);
    let x = t.v(format_args!("load.{ty} {p} + 0 align {size}{d}"));
    let mut found = sum;
    if t.r.chance(50) {
        let w = t.wide(ty, &x);
        found = t.add(&found, &w);
    }
    let cc = t.r.pick(&["eq", "eq", "ne", "ugt"]);
    let c = t.v(format_args!("cmp.{cc} {x}, v1"));
    t.line(format_args!("br {c}, {out}, {latch}"));
    t.open(&latch);
    if t.r.chance(40) {
        let at = t.r.pick(&[0, size, 2 * size]);
        let d = promise(t);
        let y = t.v(format_args!("load.{ty} {p} + {at} align {size}{d}"));
        let y = t.wide(ty, &y);
        found = t.add(&found, &y);
    }
    let next = t.add(&i, &one);
    let more = t.v(format_args!("cmp.ult {next}, v2"));
    t.line(format_args!("br {more}, {top}({next}, {found}), {out}"));
    t.open(&out);
    let r = if t.r.chance(50) && found != "v2" { t.v(format_args!("mul {i}, {one}")) } else { i };
    t.end(&r);
    t.main("");
    let elements = t.r.range(1, 40);
    let p = t.v(format_args!("addr v0 + {}", SIZE - elements * size));
    let (key, n) = (t.r.pick(&[9, 1, 0, 120]), t.r.pick(&[100, 1000, elements as i64, 64]));
    let (key, n) = (t.int(ty, key), t.i64(n));
    if t.r.chance(80) {
        let at = (elements - 1 - t.r.below(elements.min(3))) * size;
        t.line(format_args!("store {key}, {p} + {at} align {size}"));
    }
    let r = t.v(format_args!("call @f({p}, {key}, {n})"));
    t.end(&r);
}

fn views(t: &mut Text) {
    let ty = t.r.pick(&INTS);
    let size = bytes(ty);
    let (a, how) = (t.apart(30), t.callee());
    t.func("f", &[("ptr", a), ("i64", String::new()), ("i64", String::new()), ("i64", String::new()), ("b1", String::new())], "i64", how, "");
    let (zero, one) = (t.i64(0), t.i64(1));
    if t.r.chance(60) {
        let past = if t.r.chance(60) { t.add("v2", &one) } else { "v2".into() };
        let cc = t.r.pick(&["ule", "ule", "ult"]);
        let c = t.v(format_args!("cmp.{cc} {past}, v1"));
        t.line(format_args!("assume {c}"));
    }
    match t.r.below(4) {
        0 | 1 => t.line(format_args!("valid v0, v1 * {size}")),
        2 => {
            let k = t.i64(size as i64);
            let n = t.v(format_args!("mul v1, {k}"));
            t.line(format_args!("valid v0, {n}"));
        }
        _ => t.line("valid v0, v3 * 1"),
    }
    let [top, body, then, join, out] = t.labels();
    t.line(format_args!("jump {top}({zero}, {zero})"));
    let [i, sum, x] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&sum, "i64")]);
    let end = t.r.pick(&["v1", "v3", "v3"]);
    let c = t.v(format_args!("cmp.ult {i}, {end}"));
    t.line(format_args!("br {c}, {body}, {out}"));
    t.open(&body);
    let seek = t.r.chance(50);
    let mut found = sum.clone();
    if seek {
        let p = t.v(format_args!("addr v0 + {i} * {size}"));
        let y = t.v(format_args!("load.{ty} {p} + 0 align {size}"));
        let y = t.wide(ty, &y);
        found = t.add(&found, &y);
        let hit = t.v(format_args!("cmp.eq {y}, {one}"));
        t.line(format_args!("br {hit}, {out}, {then}"));
    } else {
        t.line(format_args!("br v4, {then}, {join}({zero})"));
    }
    t.open(&then);
    if seek {
        t.line(format_args!("jump {join}({one})"));
    } else {
        let at = t.r.pick(&["v2", "v2", &i]).to_string();
        let p = t.v(format_args!("addr v0 + {at} * {size}"));
        let y = t.v(format_args!("load.{ty} {p} + 0 align {size}"));
        let y = t.wide(ty, &y);
        t.line(format_args!("jump {join}({y})"));
    }
    t.open_with(&join, &[(&x, "i64")]);
    let (next, found) = (t.add(&i, &one), t.add(&found, &x));
    t.line(format_args!("jump {top}({next}, {found})"));
    t.open(&out);
    t.end(&sum);
    t.main("");
    let elements = t.r.range(1, 30);
    let huge = t.r.chance(40);
    let n = if huge { ((1u64 << 63) / size as u64).wrapping_mul(2).wrapping_add(t.r.range(1, 5) as u64) as i64 } else { elements as i64 };
    let first = if huge { SIZE - 8 * size.min(2) } else { t.r.pick(&[0, 0, SIZE - elements * size]) };
    let p = t.v(format_args!("addr v0 + {first}"));
    if huge || t.r.chance(30) {
        let v = t.int(ty, 1);
        t.line(format_args!("store {v}, {p} + 0 align {size}"));
    }
    let at = t.r.pick(&[-1, 0, 1, -2, elements as i64]);
    let turns = t.r.range(1, 9) as i64;
    let (n, at, turns, c) = (t.i64(n), t.i64(at), t.i64(turns), t.flag("v0"));
    let r = t.v(format_args!("call @f({p}, {n}, {at}, {turns}, {c})"));
    t.end(&r);
}

fn records(t: &mut Text) {
    let ty = t.r.pick(&["i32", "i32", "i64"]);
    let size = bytes(ty);
    let (a, how) = (t.apart(70), t.callee());
    let depth = t.r.pick(&[1, 1, 1, 0]);
    t.func("f", &[("ptr", a), ("ptr", String::new()), ("i64", String::new())], "i64", how, &format!("  alias a0 domain 1 class 0 depth {depth}\n  alias a1 domain 1 class 1 depth {depth}\n"));
    let (zero, one, least) = (t.i64(0), t.i64(1), t.r.pick(&[0, -1, 5]));
    let least = t.int(ty, least);
    let [top, out] = t.labels();
    t.line(format_args!("jump {top}({zero}, {least}, {zero})"));
    let [i, best, at] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&best, ty), (&at, "i64")]);
    let (p, q) = (t.v(format_args!("addr v0 + {i} * {size}")), t.v(format_args!("addr v1 + {i} * {size}")));
    let x = t.v(format_args!("load.{ty} {p} + 0 align {size}"));
    let y = t.v(format_args!("load.{ty} {q} + 0 align {size} alias a0"));
    let z = t.add(&x, &y);
    if t.r.chance(85) {
        let (far, claim) = (t.r.pick(&[1, 1, 2, 0, 4]) * size, t.r.pick(&[" alias a1", " alias a1", ""]));
        t.line(format_args!("store {z}, {q} + {far} align {size}{claim}"));
    }
    let key = if t.r.chance(75) { &x } else { &y };
    let cc = t.r.pick(&["sgt", "sge", "slt", "ugt"]);
    let c = t.v(format_args!("cmp.{cc} {key}, {best}"));
    let b = t.v(format_args!("select {c}, {key}, {best}"));
    let w = t.v(format_args!("select {c}, {i}, {at}"));
    let next = t.add(&i, &one);
    let more = t.v(format_args!("cmp.ult {next}, v2"));
    t.line(format_args!("br {more}, {top}({next}, {b}, {w}), {out}"));
    t.open(&out);
    let b = t.wide(ty, &b);
    let r = t.add(&b, &w);
    t.end(&r);
    t.main("  slot s0 4096 align 32\n  slot s1 4160 align 32\n");
    let (a, b, zero, one) = (t.v("slotaddr s0+0"), t.v("slotaddr s1+0"), t.i64(0), t.i64(1));
    let n = t.r.pick(&[512, 512, 300, 511, 257, 40]);
    let (all, n, mask) = (t.i64(4096 / size as i64), t.i64(n), t.r.pick(&[7, 1, 255]));
    let mask = t.i64(mask);
    let [top, out] = t.labels();
    t.line(format_args!("jump {top}({zero})"));
    let [i] = t.names();
    t.open_with(&top, &[(&i, "i64")]);
    let (p, q) = (t.v(format_args!("addr {a} + {i} * {size}")), t.v(format_args!("addr {b} + {i} * {size}")));
    let x = t.v(format_args!("and {i}, {mask}"));
    let x = if size == 8 { x } else { t.v(format_args!("trunc.{ty} {x}")) };
    t.line(format_args!("store {x}, {p} + 0 align {size}"));
    t.line(format_args!("store {x}, {q} + 0 align {size}"));
    let next = t.add(&i, &one);
    let more = t.v(format_args!("cmp.ult {next}, {all}"));
    t.line(format_args!("br {more}, {top}({next}), {out}"));
    t.open(&out);
    let r = t.v(format_args!("call @f({a}, {b}, {n})"));
    let last = t.r.pick(&[0, 1024, 2044, 2048]) / size * size;
    let x = t.v(format_args!("load.{ty} {b} + {last} align {size}"));
    let x = t.wide(ty, &x);
    let r = t.add(&r, &x);
    t.end(&r);
}

fn truths(t: &mut Text) {
    t.main("  slot s0 64 align 32\n");
    let local = t.v("slotaddr s0+0");
    let p = if t.r.chance(50) { local } else { "v0".into() };
    let zero = t.i64(0);
    let zeros = t.v("splat.i64x4 v".to_string() + &zero[1..]);
    t.line(format_args!("store {zeros}, {p} + 0 align 8"));
    t.line(format_args!("store {zeros}, {p} + 32 align 8"));
    let mut found = zero;
    for _ in 0..t.r.range(2, 6) {
        let lanes = t.r.pick(&[8, 16, 32]);
        let at = t.r.pick(&[0, 0, 0, 8, 1, 16]);
        match t.r.below(5) {
            0 | 1 => {
                let from = t.r.below(16) * 8;
                let x = t.v(format_args!("load.i8x{lanes} v0 + {from} align 1"));
                let x = t.v(format_args!("trunc.b1x{lanes} {x}"));
                t.line(format_args!("store {x}, {p} + {at} align 1"));
            }
            2 => {
                let x = t.flag("v0");
                let one = t.int("b1", 1);
                let x = if t.r.chance(50) { x } else { one };
                t.line(format_args!("store {x}, {p} + {at} align 1"));
            }
            3 => {
                let x = t.v(format_args!("load.i8x{lanes} {p} + {at} align 1"));
                let x = t.v(format_args!("reduce.add {x}"));
                let x = t.v(format_args!("zext.i64 {x}"));
                found = t.add(&found, &x);
            }
            _ => {
                let ty = t.r.pick(&["b1", "i8", "i16", "i32", "i64"]);
                let x = t.v(format_args!("load.{ty} {p} + {at} align 1"));
                let x = if ty == "i64" { x } else { t.v(format_args!("zext.i64 {x}")) };
                found = t.add(&found, &x);
            }
        }
    }
    let x = t.v(format_args!("load.i64 {p} + 0 align 1"));
    let r = t.add(&found, &x);
    t.end(&r);
}

fn ahead(t: &mut Text) {
    let promise = t.r.pick(&[" readonly", " readonly", " noalias", " noalias readonly", " ctx deref 24", ""]);
    let (b, how) = (t.apart(20), t.callee());
    t.func("f", &[("ptr", promise.into()), ("ptr", b), ("i64", String::new()), ("b1", String::new())], "i64", how, "");
    let (zero, one) = (t.i64(0), t.i64(1));
    let mut seen = zero.clone();
    match t.r.below(4) {
        0 | 1 => t.line(format_args!("valid v0, {one} * 24")),
        2 => seen = t.v("load.i64 v0 + 0 align 8"),
        _ => {}
    }
    let [top, then, other, join, out] = t.labels();
    let c = if t.r.chance(75) { "v3".to_string() } else { t.v(format_args!("cmp.eq {seen}, {one}")) };
    t.line(format_args!("jump {top}({zero}, {zero})"));
    let [i, sum, x] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&sum, "i64")]);
    let own = t.r.pick(&[0, 0, 8, 16]);
    t.line(format_args!("br {c}, {then}, {other}"));
    t.open(&then);
    let y = t.v(format_args!("load.i64 v0 + {own} align 8"));
    t.line(format_args!("jump {join}({y})"));
    t.open(&other);
    t.line(format_args!("jump {join}({one})"));
    t.open_with(&join, &[(&x, "i64")]);
    let mut found = t.add(&sum, &x);
    let q = if t.r.chance(70) { t.v(format_args!("addr v1 + {i} * 8")) } else { "v1".into() };
    if t.r.chance(70) {
        let y = t.v(format_args!("load.i64 {q} + 0 align 8"));
        found = t.add(&found, &y);
    }
    if t.r.chance(85) {
        let v = if t.r.chance(60) { &found } else { &i };
        let apart = if promise.contains("ctx") && t.r.chance(60) { " apart" } else { "" };
        t.line(format_args!("store {v}, {q} + 0 align 8{apart}"));
    }
    let next = t.add(&i, &one);
    let more = t.v(format_args!("cmp.ult {next}, v2"));
    t.line(format_args!("br {more}, {top}({next}, {found}), {out}"));
    t.open(&out);
    let after = t.r.chance(40);
    if after {
        let y = t.v("load.i64 v1 + 0 align 8");
        found = t.add(&found, &y);
    }
    t.end(&found);
    t.main("");
    let far = t.r.pick(&[0, 0, 0, 8, 24, 128]);
    let (n, p) = (t.r.range(1, 12) as i64, t.v(format_args!("addr v0 + {far}")));
    let (n, c) = (t.i64(n), t.flag("v0"));
    let r = t.v(format_args!("call @f(v0, {p}, {n}, {c})"));
    t.end(&r);
}

fn aligned(t: &mut Text) {
    let wide = t.r.pick(&["i64", "i32", "i32x4", "i8x32"]);
    let size = match wide {
        "i64" => 8,
        "i32" => 4,
        "i32x4" => 16,
        _ => 32,
    };
    let how = t.callee();
    t.func("f", &[("ptr", String::new()), ("b1", String::new())], "i64", how, "");
    let (x, mask, zero) = (t.v("ptrtoint.i64 v0"), t.i64(size - 1), t.i64(0));
    let low = t.v(format_args!("and {x}, {mask}"));
    let c = t.v(format_args!("cmp.eq {low}, {zero}"));
    let [then, other, join, good, bad] = t.labels();
    let load = |t: &mut Text, align: i64| {
        let v = t.v(format_args!("load.{wide} v0 + 0 align {align}"));
        let v = if size > 8 { t.v(format_args!("reduce.xor {v}")) } else { v };
        if size == 8 { v } else { t.v(format_args!("zext.i64 {v}")) }
    };
    t.line(format_args!("br v1, {then}, {other}"));
    t.open(&then);
    let y = load(t, 1);
    t.line(format_args!("jump {join}({y})"));
    t.open(&other);
    if t.r.chance(50) {
        t.line(format_args!("store {x}, v0 + 0 align 1"));
    }
    t.line(format_args!("jump {join}({zero})"));
    let [y] = t.names();
    t.open_with(&join, &[(&y, "i64")]);
    t.line(format_args!("br {c}, {good}, {bad}"));
    t.open(&good);
    let z = load(t, size);
    let z = t.add(&y, &z);
    t.line(format_args!("ret {z}"));
    t.open(&bad);
    let z = if t.r.chance(50) { load(t, 1) } else { y.clone() };
    t.end(&z);
    t.main("");
    let c = t.flag("v0");
    let mut sum = t.i64(0);
    for _ in 0..2 {
        let at = t.r.pick(&[0, 1, 4, 8, 64, 65]);
        let p = t.v(format_args!("addr v0 + {at}"));
        let y = t.v(format_args!("call @f({p}, {c})"));
        sum = t.add(&sum, &y);
    }
    t.end(&sum);
}

fn narrow(t: &mut Text) {
    let ty = t.r.pick(&["i32", "i32", "i64"]);
    let below = |t: &mut Text, least: usize| if ty == "i64" { t.r.pick(&["i8", "i16", "i32"][least..]) } else { t.r.pick(&["i8", "i16"][least..]) };
    let (from, by, to, also) = (below(t, 0), below(t, 0), below(t, 0), below(t, 0));
    let squeezes = t.r.chance(35);
    let (by, to) = if squeezes { (from, from) } else { (by, to) };
    let (a, how) = (t.apart(80), t.callee());
    t.func("f", &[("ptr", a), ("ptr", String::new()), ("ptr", String::new()), ("i64", String::new()), ("i64", String::new())], "i64", how, "");
    let (zero, one) = (t.i64(0), t.i64(1));
    let given = if ty == "i64" { "v4".to_string() } else { t.v("trunc.i32 v4") };
    let [top, out] = t.labels();
    t.line(format_args!("jump {top}({zero})"));
    let [i] = t.names();
    t.open_with(&top, &[(&i, "i64")]);
    let mut pool = vec![given];
    pool.push(if ty == "i64" { i.clone() } else { t.v(format_args!("trunc.i32 {i}")) });
    for (p, from) in [("v1", from), ("v2", by)] {
        let q = t.v(format_args!("addr {p} + {i} * {}", bytes(from)));
        let x = t.v(format_args!("load.{from} {q} + 0 align {}", bytes(from)));
        let op = if squeezes && t.r.chance(90) { "zext" } else { t.r.pick(&["sext", "zext"]) };
        pool.push(t.v(format_args!("{op}.{ty} {x}")));
    }
    let steps = if squeezes { t.r.below(3) } else { t.r.range(1, 6) };
    for _ in 0..steps {
        let near = pool.len().min(3);
        let near = pool[pool.len() - near..].to_vec();
        let (x, y) = (near[t.r.below(near.len())].clone(), pool[t.r.below(pool.len())].clone());
        let constant = t.r.pick(&[1, 2, 3, 5, 7, 10, 16, 100, 127, 255, 256, 1000, 32767, 65535]);
        let y = if t.r.chance(25) { t.int(ty, constant) } else { y };
        let next = match t.r.below(18) {
            14..=17 => {
                let loaded = pool[2..4].to_vec();
                let [x, y] = [0, 1].map(|k| if t.r.chance(80) { loaded[if t.r.chance(85) { k } else { 1 - k }].clone() } else { pool[t.r.below(pool.len())].clone() });
                squeezed(t, ty, &x, &y)
            }
            0..=3 => {
                let op = t.r.pick(&["add", "sub", "mul", "mul", "and", "or", "xor"]);
                t.v(format_args!("{op} {x}, {y}"))
            }
            4 | 5 => {
                let op = t.r.pick(&["smin", "smax", "umin", "umax"]);
                t.v(format_args!("{op} {x}, {y}"))
            }
            6 | 7 => {
                let by = t.r.pick(&[1, 2, 4, 7, 8, 9, 15, 16, 20]);
                let by = t.int(ty, by);
                let op = t.r.pick(&["shl", "lshr", "ashr"]);
                t.v(format_args!("{op} {x}, {by}"))
            }
            8 => {
                let by = t.int(ty, constant);
                let op = t.r.pick(&["udiv", "urem", "sdiv", "srem"]);
                t.v(format_args!("{op} {x}, {by}"))
            }
            9 | 10 => {
                let op = t.r.pick(&["abs", "abs", "neg", "not"]);
                t.v(format_args!("{op} {x}"))
            }
            11 | 12 => {
                let (scale, by) = (t.r.pick(&[31, 200, 1000, 4000]), t.r.pick(&[3, 4, 7, 8, 12]));
                let (scale, by) = (t.int(ty, scale), t.int(ty, by));
                let x = t.v(format_args!("mul {x}, {scale}"));
                let op = t.r.pick(&["lshr", "ashr"]);
                let x = t.v(format_args!("{op} {x}, {by}"));
                let op = t.r.pick(&["smin", "smax", "umin", "umax"]);
                t.v(format_args!("{op} {x}, {y}"))
            }
            _ => {
                let cc = t.r.pick(&["ult", "slt", "eq", "sgt", "ugt"]);
                let z = pool[t.r.below(pool.len())].clone();
                let c = t.v(format_args!("cmp.{cc} {x}, {y}"));
                t.v(format_args!("select {c}, {x}, {z}"))
            }
        };
        pool.push(next);
    }
    if squeezes {
        let (x, y) = (pool[2].clone(), pool[3].clone());
        let last = squeezed(t, ty, &x, &y);
        pool.push(last);
    }
    let store = |t: &mut Text, x: &str, to: &str, at: usize| {
        let cut = t.v(format_args!("trunc.{to} {x}"));
        let q = t.v(format_args!("addr v0 + {i} * {} + {at}", bytes(to)));
        t.line(format_args!("store {cut}, {q} + 0 align {}", bytes(to)));
    };
    store(t, &pool[pool.len() - 1], to, 0);
    if t.r.chance(30) {
        let x = pool[t.r.below(pool.len())].clone();
        store(t, &x, also, 256);
    }
    let next = t.add(&i, &one);
    let c = t.v(format_args!("cmp.ult {next}, v3"));
    t.line(format_args!("br {c}, {top}({next}), {out}"));
    t.open(&out);
    t.end(&zero);
    t.main("");
    let n = t.r.range(1, 60) as i64;
    let n = t.i64(n);
    let k = t.r.pick(&[0, 1, -1, 100, 200, 40000, 1 << 33]);
    let (n, k) = (t.hidden(n, 50), t.i64(k));
    let k = t.hidden(k, 70);
    let [b, dst] = [256, 512].map(|at| t.v(format_args!("addr v0 + {at}")));
    let r = t.v(format_args!("call @f({dst}, v0, {b}, {n}, {k})"));
    t.end(&r);
}

fn squeezed(t: &mut Text, ty: &str, x: &str, y: &str) -> String {
    let either = |t: &mut Text, a: &str, b: &str| if t.r.chance(50) { format!("{a}, {b}") } else { format!("{b}, {a}") };
    match t.r.below(3) {
        0 => {
            let one = t.r.pick(&[1, 1, 1, 1, 1, 0, 2, -1]);
            let one = t.int(ty, one);
            let mut parts = [x.to_string(), y.to_string(), one];
            let first = t.r.below(3);
            parts.swap(0, first);
            let sum = either(t, &parts[1], &parts[2]);
            let sum = t.v(format_args!("add {sum}"));
            let sum = either(t, &sum, &parts[0]);
            let sum = t.v(format_args!("add {sum}"));
            let (op, by) = t.r.pick(&[("lshr", 1), ("lshr", 1), ("ashr", 1), ("sdiv", 2), ("udiv", 2), ("lshr", 2)]);
            let by = t.int(ty, by);
            t.v(format_args!("{op} {sum}, {by}"))
        }
        1 => {
            let sum = either(t, x, y);
            let sum = t.v(format_args!("add {sum}"));
            let top = t.r.pick(&[255, 255, 255, 65535, 65535, 254, 127, 32767]);
            let top = t.int(ty, top);
            let op = t.r.pick(&["umin", "smin", "smin", "umax"]);
            let ends = either(t, &sum, &top);
            t.v(format_args!("{op} {ends}"))
        }
        _ => {
            let left = t.v(format_args!("sub {x}, {y}"));
            let least = t.r.pick(&[0, 0, 0, 0, 1, -1]);
            let least = t.int(ty, least);
            let op = t.r.pick(&["smax", "smax", "smax", "umax", "smin"]);
            let ends = either(t, &left, &least);
            t.v(format_args!("{op} {ends}"))
        }
    }
}

fn arms(t: &mut Text) {
    let how = t.callee();
    t.func("f", &[("ptr", String::new()), ("ptr", String::new()), ("i64", String::new())], "i64", how, "");
    let (zero, one) = (t.i64(0), t.i64(1));
    let [top, latch, out] = t.labels();
    t.line(format_args!("jump {top}({zero}, {zero})"));
    let [i, sum] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&sum, "i64")]);
    let mut pool = vec![i.clone(), sum.clone()];
    for _ in 0..t.r.range(2, 7) {
        let x = pool[t.r.below(pool.len())].clone();
        let at = 8 * t.r.below(3);
        let p = t.r.pick(&["v0", "v1"]);
        match t.r.below(6) {
            0 | 1 => pool.push(t.v(format_args!("load.i64 {p} + {at} align 8"))),
            2 => t.line(format_args!("store {x}, {p} + {at} align 8")),
            3 => {
                let k = t.r.range(1, 9) as i64;
                let k = t.i64(k);
                let op = t.r.pick(&["and", "add", "mul", "lshr", "shl"]);
                pool.push(t.v(format_args!("{op} {x}, {k}")));
            }
            4 => {
                let y = pool[t.r.below(pool.len())].clone();
                pool.push(t.v(format_args!("xor {x}, {y}")));
            }
            _ => {
                let q = t.v(format_args!("addr v1 + {i} * 8"));
                pool.push(t.v(format_args!("load.i64 {q} + 0 align 8")));
            }
        }
    }
    let cases = t.r.range(3, 8);
    let mask = t.i64(7);
    let chosen = pool[t.r.below(pool.len())].clone();
    let chosen = t.v(format_args!("and {chosen}, {mask}"));
    let blocks: Vec<String> = (0..cases).map(|_| t.labels::<1>()[0].clone()).collect();
    let other = if t.r.chance(50) { format!("{latch}({sum})") } else { blocks[0].clone() };
    let list: Vec<String> = blocks.iter().enumerate().map(|(k, b)| format!("{k}: {b}")).collect();
    t.line(format_args!("switch {chosen} [{}, else {other}]", list.join(", ")));
    for b in &blocks {
        t.open(b);
        let mut found = sum.clone();
        for _ in 0..t.r.below(3) {
            let x = pool[t.r.below(pool.len())].clone();
            if t.r.chance(25) {
                let (p, at) = (t.r.pick(&["v0", "v1"]), 8 * t.r.below(3));
                t.line(format_args!("store {x}, {p} + {at} align 8"));
            }
            let op = t.r.pick(&["add", "xor", "sub"]);
            found = t.v(format_args!("{op} {found}, {x}"));
        }
        t.line(format_args!("jump {latch}({found})"));
    }
    let [all] = t.names();
    t.open_with(&latch, &[(&all, "i64")]);
    let next = t.add(&i, &one);
    let c = t.v(format_args!("cmp.ult {next}, v2"));
    t.line(format_args!("br {c}, {top}({next}, {all}), {out}"));
    t.open(&out);
    t.end(&all);
    t.main("");
    let n = t.r.range(1, 30) as i64;
    let n = t.i64(n);
    let n = t.hidden(n, 50);
    let far = t.r.pick(&[0, 8, 256]);
    let p = t.v(format_args!("addr v0 + {far}"));
    let r = t.v(format_args!("call @f(v0, {p}, {n})"));
    t.end(&r);
}

fn fenced(t: &mut Text) {
    let ty = t.r.pick(&INTS);
    let bits = 8 * bytes(ty) as u32;
    let narrow = |v: i64| v << (64 - bits) >> (64 - bits);
    let near = t.r.pick(&[0, 10, 10, 100, i64::MIN >> (64 - bits), i64::MAX >> (64 - bits)]);
    let close = |t: &mut Text| narrow(near.wrapping_add(t.r.range(0, 12) as i64 - 6));
    let how = t.callee();
    t.func("f", &[("ptr", String::new()), (ty, String::new()), (ty, String::new())], "i64", how, "");
    let mut last = "v1".to_string();
    for _ in 0..t.r.range(2, 7) {
        let moved = match t.r.below(3) {
            0 => "v1".to_string(),
            1 => last.clone(),
            _ => {
                let by = t.r.range(0, 9) as i64 - 4;
                let by = t.int(ty, by);
                t.v(format_args!("add v1, {by}"))
            }
        };
        let k = close(t);
        let k = t.int(ty, k);
        match t.r.below(13) {
            12 => {
                let by = t.r.pick(&[1, 2, 3, -1, -4]);
                let (step, less) = (t.int(ty, by), t.int(ty, narrow(-by)));
                last = t.add(&moved, &step);
                let cc = t.r.pick(&["ne", "ne", "ne", "eq"]);
                let c = t.v(format_args!("cmp.{cc} {moved}, {less}"));
                t.line(format_args!("check.assert {c}"));
            }
            0..=3 => {
                let cc = t.r.pick(&["ult", "ult", "ule", "ugt", "uge", "slt", "sle", "sgt", "sge", "eq", "ne"]);
                let c = if t.r.chance(70) { format!("cmp.{cc} {moved}, {k}") } else { format!("cmp.{cc} {k}, {moved}") };
                let c = t.v(c);
                let code = t.r.pick(&["bounds", "assert"]);
                t.line(format_args!("check.{code} {c}"));
            }
            4..=6 => {
                let op = t.r.pick(&["uadd", "usub", "sadd", "ssub"]);
                let by = t.r.pick(&[1, 1, 2, 7, -1, -3]);
                let by = t.int(ty, by);
                last = t.v(format_args!("ck.{op} {moved}, {by}"));
            }
            7 | 8 => {
                let c = if t.r.chance(70) { format!("cmp.ult {moved}, v2") } else { format!("cmp.ugt v2, {moved}") };
                let c = t.v(c);
                t.line(format_args!("check.bounds {c}"));
            }
            9 | 10 => {
                let cc = t.r.pick(&["ule", "ule", "ult"]);
                let c = t.v(format_args!("cmp.{cc} v2, {k}"));
                t.line(format_args!("assume {c}"));
            }
            _ => t.line(format_args!("store {moved}, v0 + 0 align 8")),
        }
    }
    if t.r.chance(30) {
        let one = t.int(ty, 1);
        let less = t.v(format_args!("ck.usub v1, {one}"));
        let c = t.v(format_args!("cmp.ult {less}, v2"));
        t.line(format_args!("check.bounds {c}"));
        let k = close(t);
        let k = t.int(ty, k);
        let cc = t.r.pick(&["sle", "ule", "sge", "ugt"]);
        let c = t.v(format_args!("cmp.{cc} v1, {k}"));
        t.line(format_args!("check.bounds {c}"));
        let c = t.v("cmp.ult v1, v2");
        t.line(format_args!("check.bounds {c}"));
        let by = t.r.pick(&[0, 0, 1, -1]);
        let by = t.int(ty, by);
        let most = t.add(&k, &by);
        let c = t.v(format_args!("cmp.ule v2, {most}"));
        t.line(format_args!("assume {c}"));
    }
    let all = t.wide(ty, &last);
    t.end(&all);
    t.main("");
    let [x, n] = [0, 1].map(|_| {
        let c = if t.r.chance(60) { close(t) } else { narrow(t.r.pick(&[0, 1, 50, 1000, -1, i64::MIN, i64::MAX])) };
        let c = t.int(ty, c);
        t.hidden(c, 90)
    });
    let r = t.v(format_args!("call @f(v0, {x}, {n})"));
    t.end(&r);
}

fn stated(t: &mut Text) {
    let ty = t.r.pick(&["i8", "i32", "i64"]);
    let (inner, how) = (t.r.range(2, 5) as i64, t.callee());
    let a = t.apart(50);
    t.func("f", &[("ptr", a), ("i64", String::new()), ("i64", String::new())], "i64", how, "");
    let (zero, one, turns) = (t.i64(0), t.i64(1), t.i64(inner));
    let states: Vec<String> = (0..4).map(|k| t.int(ty, k)).collect();
    let state = |t: &mut Text| states[t.r.below(4)].clone();
    let [outer, body, chosen, yes, latch, next, out] = t.labels();
    let [i, sum, j, s, found, z, last, kept] = t.names();
    let first = state(t);
    t.line(format_args!("jump {outer}({zero}, {zero})"));
    t.open_with(&outer, &[(&i, "i64"), (&sum, "i64")]);
    let row = t.v(format_args!("mul {i}, {turns}"));
    t.line(format_args!("jump {body}({zero}, {first}, {sum})"));
    t.open_with(&body, &[(&j, "i64"), (&s, ty), (&found, "i64")]);
    let at = t.add(&row, &j);
    let p = t.v(format_args!("addr v0 + {at} * 8"));
    let x = t.v(format_args!("load.i64 {p} + 0 align 8"));
    let k = t.r.pick(&[1, 2, 3]);
    let k = t.i64(k);
    let side = if t.r.chance(70) { &x } else { &j };
    let cc = t.r.pick(&["ult", "eq", "ne", "ugt"]);
    let c = t.v(format_args!("cmp.{cc} {side}, {k}"));
    let ways: [String; 3] = std::array::from_fn(|_| if t.r.chance(30) { s.clone() } else { state(t) });
    match t.r.below(3) {
        0 | 1 => t.line(format_args!("br {c}, {chosen}({}), {chosen}({})", ways[0], ways[1])),
        _ => t.line(format_args!("switch {side} [0: {chosen}({}), 2: {chosen}({}), else {chosen}({})]", ways[0], ways[1], ways[2])),
    }
    t.open_with(&chosen, &[(&z, ty)]);
    let k = state(t);
    let cc = t.r.pick(&["eq", "ne", "ult", "ugt", "sge"]);
    let c = t.v(format_args!("cmp.{cc} {z}, {k}"));
    let by = if t.r.chance(70) { &x } else { &one };
    let more = t.add(&found, by);
    if t.r.chance(50) {
        t.line(format_args!("br {c}, {yes}, {latch}({found})"));
        t.open(&yes);
        if t.r.chance(30) {
            t.line(format_args!("store {more}, {p} + 0 align 8"));
        }
        t.line(format_args!("jump {latch}({more})"));
    } else {
        let v = t.v(format_args!("select {c}, {more}, {found}"));
        t.line(format_args!("jump {latch}({v})"));
    }
    t.open_with(&latch, &[(&kept, "i64")]);
    let j = t.add(&j, &one);
    let c = t.v(format_args!("cmp.ult {j}, {turns}"));
    let then = if t.r.chance(60) { z.clone() } else { state(t) };
    t.line(format_args!("br {c}, {body}({j}, {then}, {kept}), {next}"));
    t.open(&next);
    let i = t.add(&i, &one);
    let c = t.v(format_args!("cmp.ult {i}, v1"));
    t.line(format_args!("br {c}, {outer}({i}, {kept}), {out}({kept})"));
    t.open_with(&out, &[(&last, "i64")]);
    t.end(&last);
    t.main("");
    let n = t.r.pick(&[1, 5, 8, 16, 20]);
    let n = t.i64(n);
    let n = t.hidden(n, 80);
    let r = t.v(format_args!("call @f(v0, {n}, {n})"));
    t.end(&r);
}

fn far(t: &mut Text) {
    let round = t.r.chance(50);
    let near = |t: &mut Text| {
        let by = t.r.range(0, 6) as i64 - 3;
        if round {
            return i64::MAX - by.abs();
        }
        t.r.pick(&[0, i64::MAX, i64::MAX / 2, i64::MAX / 4]).wrapping_add(by)
    };
    let how = t.callee();
    let size = t.r.pick(&[1, 1, 2, 8]);
    t.func("f", &[("ptr", String::new()), ("i64", String::new()), ("i64", String::new())], "i64", how, "");
    if t.r.chance(85) {
        t.line(format_args!("valid v0, v1 * {size}"));
    }
    let (zero, one, more, step) = (t.i64(0), t.i64(1), near(t), near(t));
    let (more, step) = (t.i64(more), t.i64(step));
    let limit = t.add("v1", &more);
    let first = if t.r.chance(50) { "v2".to_string() } else { t.r.pick(&[&zero, &one]).clone() };
    let [top, out] = t.labels();
    let [i, sum, k, last] = t.names();
    let most = t.r.pick(&[7, 20, 40]);
    let most = t.i64(most);
    t.line(format_args!("jump {top}({first}, {zero}, {zero})"));
    t.open_with(&top, &[(&i, "i64"), (&sum, "i64"), (&k, "i64")]);
    let found = match t.r.below(4) {
        0 => t.add(&sum, &one),
        1 | 2 => t.add(&sum, &i),
        _ => {
            let mixed = t.v(format_args!("xor {sum}, {i}"));
            t.add(&mixed, &one)
        }
    };
    let next = t.add(&i, &step);
    let turns = t.add(&k, &one);
    let cc = if round { "ult" } else { t.r.pick(&["ult", "ult", "ule", "ugt", "slt", "ne"]) };
    let c = t.v(format_args!("cmp.{cc} {next}, {limit}"));
    let c = if t.r.chance(if round { 90 } else { 60 }) {
        c
    } else {
        let d = t.v(format_args!("cmp.ult {turns}, {most}"));
        t.v(format_args!("and {c}, {d}"))
    };
    t.line(format_args!("br {c}, {top}({next}, {found}, {turns}), {out}({found})"));
    t.open_with(&out, &[(&last, "i64")]);
    let all = t.add(&last, &turns);
    t.end(&all);
    t.main("");
    let n = t.r.pick(&[0, 1, 3, 10, 100, 128]);
    let from = if round { t.r.range(0, 12) as i64 } else { near(t) };
    let (n, from) = (t.i64(n), t.i64(from));
    let (n, from) = (t.hidden(n, 90), t.hidden(from, 80));
    let r = t.v(format_args!("call @f(v0, {n}, {from})"));
    t.end(&r);
}

fn waits(t: &mut Text) {
    let how = t.callee();
    t.func("f", &[("ptr", String::new()), ("i64", String::new()), ("i64", String::new())], "i64", how, "");
    let one = t.i64(1);
    let slow = |t: &mut Text, x: &str| {
        let x = if t.r.chance(50) {
            t.v(format_args!("uitofp.f64 {x}"))
        } else {
            let mask = t.i64(0x3fff_ffff_ffff_ffff);
            let x = t.v(format_args!("and {x}, {mask}"));
            t.v(format_args!("bitcast.f64 {x}"))
        };
        let y = if t.r.chance(60) { t.v(format_args!("fsqrt {x}")) } else { t.v(format_args!("fdiv {x}, {x}")) };
        t.v(format_args!("fptosi.i64 {y}"))
    };
    let start = t.v("load.i64 v0 + 8 align 8");
    let mut sum = slow(t, &start);
    let mut last = start.clone();
    let parts = t.r.range(2, 5);
    for _ in 0..parts {
        for _ in 0..t.r.range(20, 60) {
            let op = t.r.pick(&["add", "xor", "mul", "sub"]);
            let with = t.r.pick(&["v1", "v2", &*one, &*start]).to_string();
            last = t.v(format_args!("{op} {last}, {with}"));
        }
        if t.r.chance(40) {
            let at = t.r.below(8) * 8;
            t.line(format_args!("store {last}, v0 + {at} align 8"));
        }
        let limit = t.r.pick(&[1, 16, 64, 128]);
        let limit = t.i64(limit);
        let by = t.r.pick(&["v1", "v2"]);
        let found = if t.r.chance(50) {
            let c = t.v(format_args!("cmp.ult {by}, {limit}"));
            t.line(format_args!("check.bounds {c}"));
            let p = t.v(format_args!("addr v0 + {by} * 8"));
            t.v(format_args!("load.i64 {p} + 0 align 8"))
        } else {
            let zero = t.i64(0);
            let c = t.v(format_args!("cmp.ne {by}, {zero}"));
            t.line(format_args!("check.bounds {c}"));
            let op = t.r.pick(&["udiv", "urem"]);
            t.v(format_args!("{op} {last}, {by}"))
        };
        let found = if t.r.chance(75) { slow(t, &found) } else { found };
        sum = t.add(&sum, &found);
    }
    let all = t.v(format_args!("xor {sum}, {last}"));
    t.end(&all);
    t.main("");
    let args = [0, 1].map(|_| {
        let v = t.r.pick(&[0, 0, 1, 3, 15, 100, 127, 128, 1 << 40, -1]);
        let v = t.i64(v);
        t.hidden(v, 90)
    });
    let r = t.v(format_args!("call @f(v0, {}, {})", args[0], args[1]));
    t.end(&r);
}

fn sums(t: &mut Text) {
    let ty = t.r.pick(&INTS);
    let bits = bytes(ty) * 8;
    let slots = if t.r.chance(30) { "  slot s0 16 align 8\n" } else { "" };
    t.func("f", &[("ptr", String::new()), ("i64", String::new()), (ty, String::new())], ty, "noinline", slots);
    let ops = ["ck.uadd", "ck.uadd", "ck.uadd", "ck.sadd", "add", "mul", "and", "or", "xor", "umin", "umax", "smin", "smax", "usubsat", "uaddsat"];
    let op = t.r.pick(&ops);
    let [end, more] = t.labels();
    let zero = t.i64(0);
    let done = t.v(format_args!("cmp.eq v1, {zero}"));
    let slot = (!slots.is_empty()).then(|| t.v("slotaddr s0+0"));
    if let Some(s) = &slot {
        t.line(format_args!("store v2, {s} + 0 align 1"));
    }
    t.line(format_args!("br {done}, {end}, {more}"));
    t.open(&end);
    let last = match t.r.below(4) {
        0 => t.int(ty, 0),
        1 => t.int(ty, -1),
        2 => t.v(format_args!("load.{ty} v0 + 8 align 1")),
        _ => "v2".into(),
    };
    t.line(format_args!("ret {last}"));
    t.open(&more);
    let ways = t.r.range(1, 3);
    for way in 0..ways {
        let [this, other] = t.labels();
        if way + 1 < ways {
            let two = t.i64(2 + way as i64);
            let rest = t.v(format_args!("urem v1, {two}"));
            let c = t.v(format_args!("cmp.eq {rest}, {zero}"));
            t.line(format_args!("br {c}, {this}, {other}"));
            t.open(&this);
        }
        let one = t.i64(1);
        let less = t.v(format_args!("sub v1, {one}"));
        let mask = t.i64(7);
        let at = t.v(format_args!("and v1, {mask}"));
        let p = t.v(format_args!("addr v0 + {at} * {}", bits / 8));
        let mut own = match t.r.below(3) {
            0 => t.v(format_args!("load.{ty} {p} + 0 align 1")),
            1 => "v2".into(),
            _ => {
                let c = t.r.pick(&[1, 3, 100, -1]);
                t.int(ty, c)
            }
        };
        if let Some(s) = slot.as_ref().filter(|_| t.r.chance(50)) {
            own = t.v(format_args!("load.{ty} {s} + 0 align 1"));
        }
        let effect = |t: &mut Text, percent: usize| {
            if t.r.chance(percent) {
                let to = t.r.pick(&[p.as_str(), "v0"]).to_string();
                t.line(format_args!("store {own}, {to} + 0 align 1"));
            }
            if t.r.chance(percent) {
                let c = t.v(format_args!("cmp.ne {own}, v2"));
                t.line(format_args!("check.bounds {c}"));
            }
        };
        effect(t, 25);
        let next = if t.r.chance(50) {
            "v2".into()
        } else {
            let by = t.r.pick(&["add", "xor", "mul"]);
            t.v(format_args!("{by} v2, {own}"))
        };
        let r = t.v(format_args!("call @f(v0, {less}, {next})"));
        effect(t, 7);
        let mut with = own.clone();
        if t.r.chance(30) {
            with = t.v(format_args!("xor {own}, v2"));
        }
        if t.r.chance(8) {
            with = t.v(format_args!("load.{ty} {p} + 0 align 1"));
        }
        if t.r.chance(4) {
            with = r.clone();
        }
        let op = if t.r.chance(85) { op } else { t.r.pick(&ops) };
        let all = match t.r.below(6) {
            0 => r,
            1 | 2 => t.v(format_args!("{op} {with}, {r}")),
            _ => t.v(format_args!("{op} {r}, {with}")),
        };
        if t.r.chance(70) || way + 1 < ways {
            t.line(format_args!("ret {all}"));
        } else {
            let [out] = t.labels();
            let got = t.name();
            t.line(format_args!("jump {out}({all})"));
            t.open_with(&out, &[(&got, ty)]);
            t.line(format_args!("ret {got}"));
        }
        if way + 1 < ways {
            t.open(&other);
        } else {
            t.out.push_str("}\n\n");
        }
    }
    t.main("");
    let n = t.r.pick(&[0, 1, 2, 3, 7, 20, 40]);
    let n = t.i64(n);
    let n = t.hidden(n, 90);
    let x = t.r.pick(&[0, 1, 2, 5, 60, 127, -1]);
    let x = t.int(ty, x);
    let x = t.hidden(x, 80);
    let r = t.v(format_args!("call @f(v0, {n}, {x})"));
    let r = t.wide(ty, &r);
    t.end(&r);
}

fn keys(t: &mut Text) {
    let looped = t.r.chance(40);
    let how = t.callee();
    t.func("f", &[("ptr", String::new()), ("ptr", String::new()), ("i64", String::new())], "i64", how, "");
    let (zero, one) = (t.i64(0), t.i64(1));
    let [top, yes, no, all, out] = t.labels();
    let [k, sum] = t.names();
    let [mut x, mut y] = ["v0", "v1"].map(String::from);
    if looped {
        t.line(format_args!("jump {top}({zero}, {zero})"));
        t.open_with(&top, &[(&k, "i64"), (&sum, "i64")]);
        let mask = t.i64(15);
        let at = t.v(format_args!("and {k}, {mask}"));
        [x, y] = [x, y].map(|p| t.v(format_args!("addr {p} + {at} * 8")));
    } else {
        t.line(format_args!("jump {top}({zero}, v2)"));
        t.open_with(&top, &[(&k, "i64"), (&sum, "i64")]);
    }
    let parts = t.r.range(1, 4);
    let mut pairs: Vec<(String, String, bool)> = vec![];
    let mut place = 0;
    for _ in 0..parts {
        let ty = t.r.pick(&INTS);
        let size = bytes(ty);
        place = (place as usize).next_multiple_of(size) as i64;
        let [a, b] = [&x, &y].map(|p| t.v(format_args!("load.{ty} {p} + {place} align {size}")));
        place += size as i64;
        pairs.push((a, b, t.r.chance(50)));
    }
    let flag = t.v(format_args!("cmp.ult {sum}, v2"));
    let carried = t.v(format_args!("xor {k}, {sum}"));
    let mut extra = carried.clone();
    for (n, (a, b, signed)) in pairs.into_iter().enumerate() {
        let [equal, differ] = t.labels();
        let odd = t.r.chance(6);
        let cc = |t: &mut Text, c: &str| match c {
            "eq" | "ne" => c.to_string(),
            _ => format!("{}{c}", if signed != (odd && t.r.chance(50)) { "s" } else { "u" }),
        };
        let (mut first, mut second) = ((&yes, "7"), (&no, "9"));
        if t.r.chance(30) {
            (first, second) = (second, first);
        }
        let [less, more] = [first, second].map(|(b, _)| {
            let v = if t.r.chance(85) { carried.clone() } else { extra.clone() };
            format!("{b}({v})")
        });
        let swap = t.r.chance(25);
        let compared = |t: &mut Text, c: &str| {
            let cc = cc(t, c);
            let v = if swap {
                let turned = cc.replace('l', "_").replace('g', "l").replace('_', "g");
                format!("cmp.{} {b}, {a}", if c == "eq" || c == "ne" { cc } else { turned })
            } else {
                format!("cmp.{cc} {a}, {b}")
            };
            t.v(v)
        };
        match t.r.below(5) {
            0 | 1 => {
                let c = compared(t, "lt");
                t.line(format_args!("br {c}, {less}, {differ}"));
                t.open(&differ);
                if t.r.chance(30) {
                    extra = t.v(format_args!("add {carried}, {one}"));
                }
                let kind = t.r.pick(&["gt", "ne"]);
                let c = compared(t, kind);
                t.line(format_args!("br {c}, {more}, {equal}"));
            }
            2 => {
                let c = compared(t, "ne");
                t.line(format_args!("br {c}, {differ}, {equal}"));
                t.open(&differ);
                let kind = t.r.pick(&["lt", "le"]);
                let c = compared(t, kind);
                t.line(format_args!("br {c}, {less}, {more}"));
            }
            3 => {
                let c = compared(t, "eq");
                t.line(format_args!("br {c}, {equal}, {differ}"));
                t.open(&differ);
                let c = compared(t, "gt");
                t.line(format_args!("br {c}, {more}, {less}"));
            }
            _ => {
                let [low, high, met] = t.labels();
                let way = t.name();
                let [minus, none, plus] = [-1, 0, 1].map(|c| t.int("i8", c));
                let c = compared(t, "lt");
                t.line(format_args!("br {c}, {met}({minus}), {low}"));
                t.open(&low);
                let c = compared(t, "gt");
                let r = t.v(format_args!("select {c}, {plus}, {none}"));
                t.line(format_args!("jump {met}({r})"));
                t.open_with(&met, &[(&way, "i8")]);
                let c = t.v(format_args!("cmp.slt {way}, {none}"));
                t.line(format_args!("br {c}, {less}, {high}"));
                t.open(&high);
                let c = t.v(format_args!("cmp.eq {way}, {none}"));
                t.line(format_args!("br {c}, {equal}, {more}"));
            }
        }
        t.open(&equal);
        if t.r.chance(20) {
            extra = t.v(format_args!("sub {carried}, {one}"));
        }
        if t.r.chance(8) {
            t.line(format_args!("store {carried}, v0 + {} align 8", 8 * n));
        }
    }
    match t.r.below(3) {
        0 => t.line(format_args!("br {flag}, {yes}({carried}), {no}({carried})")),
        1 => t.line(format_args!("jump {yes}({carried})")),
        _ => t.line(format_args!("jump {no}({carried})")),
    }
    for (label, by) in [(&yes, 3), (&no, 1000)] {
        let got = t.name();
        t.open_with(label, &[(&got, "i64")]);
        let by = t.i64(by);
        let v = t.v(format_args!("add {got}, {by}"));
        if t.r.chance(20) {
            t.line(format_args!("store {v}, v1 + 256 align 8"));
        }
        t.line(format_args!("jump {all}({v})"));
    }
    let got = t.name();
    t.open_with(&all, &[(&got, "i64")]);
    let next = t.add(&k, &one);
    let c = t.v(format_args!("cmp.ult {next}, v2"));
    if looped {
        t.line(format_args!("br {c}, {top}({next}, {got}), {out}"));
    } else {
        t.line(format_args!("jump {out}"));
    }
    t.open(&out);
    t.end(&got);
    t.main("");
    let far = t.r.pick(&[8, 16, 256, 300]);
    let far = t.v(format_args!("addr v0 + {far}"));
    let n = t.r.pick(&[0, 1, 2, 17, 60]);
    let n = t.i64(n);
    let n = t.hidden(n, 90);
    let r = t.v(format_args!("call @f(v0, {far}, {n})"));
    t.end(&r);
}

fn falling(t: &mut Text) {
    let how = t.callee();
    t.func("f", &[("ptr", String::new()), ("i64", String::new()), ("i64", String::new()), ("i64", String::new())], "i64", how, "");
    let (zero, one) = (t.i64(0), t.i64(1));
    if t.r.chance(75) {
        t.line("valid v0, v1 * 8");
    }
    let step = t.r.pick(&[1, 1, 1, 2, 3]);
    let step = t.i64(step);
    let ahead = t.r.chance(35);
    let [top, out] = t.labels();
    let [i, j, sum, last] = t.names();
    let start = if t.r.chance(30) { t.v(format_args!("sub v3, {one}")) } else { "v3".into() };
    match t.r.below(4) {
        0 => {
            let least = t.r.pick(&["v2", &*zero]).to_string();
            let c = t.v(format_args!("cmp.ult {least}, {start}"));
            t.line(format_args!("br {c}, {top}(v2, {start}, {zero}), {out}({zero})"));
        }
        1 => {
            let c = t.v(format_args!("cmp.ne {start}, {zero}"));
            t.line(format_args!("br {c}, {top}(v2, {start}, {zero}), {out}({zero})"));
        }
        _ => t.line(format_args!("jump {top}(v2, {start}, {zero})")),
    }
    t.open_with(&top, &[(&i, "i64"), (&j, "i64"), (&sum, "i64")]);
    let down = |t: &mut Text| {
        let op = t.r.pick(&["sub", "sub", "ck.usub"]);
        t.v(format_args!("{op} {j}, {step}"))
    };
    let mut lower = if ahead { down(t) } else { j.clone() };
    let mut total = sum.clone();
    let mut places = vec![];
    for at in [lower.clone(), i.clone()] {
        if t.r.chance(if places.is_empty() { 90 } else { 60 }) {
            let cc = t.r.pick(&["ult", "ult", "ult", "ule", "ugt"]);
            let c = if cc == "ugt" { format!("cmp.ugt v1, {at}") } else { format!("cmp.{cc} {at}, v1") };
            let c = t.v(c);
            t.line(format_args!("check.bounds {c}"));
            let p = t.v(format_args!("addr v0 + {at} * 8"));
            let v = t.v(format_args!("load.i64 {p} + 0 align 8"));
            total = t.add(&total, &v);
            places.push((p, v));
        }
    }
    if let [(p, x), (q, y)] = &places[..]
        && t.r.chance(60)
    {
        t.line(format_args!("store {y}, {p} + 0 align 8"));
        t.line(format_args!("store {x}, {q} + 0 align 8"));
    }
    let up = t.add(&i, &one);
    if !ahead {
        lower = down(t);
    }
    let bound = t.r.pick(&[up.as_str(), &up, &up, &i, "v2", &zero, &one]).to_string();
    let c = match t.r.below(8) {
        0..=3 => t.v(format_args!("cmp.ult {bound}, {lower}")),
        4 | 5 => t.v(format_args!("cmp.ugt {lower}, {bound}")),
        6 => t.v(format_args!("cmp.ule {bound}, {lower}")),
        _ => t.v(format_args!("cmp.ne {lower}, {bound}")),
    };
    t.line(format_args!("br {c}, {top}({up}, {lower}, {total}), {out}({total})"));
    t.open_with(&out, &[(&last, "i64")]);
    t.end(&last);
    t.main("");
    let args = [0, 1, 2].map(|k| {
        let v = match k {
            0 => t.r.pick(&[0, 1, 5, 64, 127, 128]),
            1 => t.r.pick(&[0, 0, 1, 3, 60]),
            _ => t.r.pick(&[0, 0, 1, 2, 4, 5, 6, 64, 127, 128, 129, -1]),
        };
        let v = t.i64(v);
        t.hidden(v, 90)
    });
    let r = t.v(format_args!("call @f(v0, {}, {}, {})", args[0], args[1], args[2]));
    t.end(&r);
}

fn near_the_ends(r: &mut Rng, bits: u32) -> i64 {
    let most = u64::MAX >> (64 - bits);
    let v = match r.below(9) {
        0 | 1 => r.below(5) as u64,
        2 | 3 => most - r.below(5) as u64,
        5..=7 => r.pick(&[0, 1, most, most, most - 1]),
        4 => (most / 2).wrapping_add(r.below(4) as u64).wrapping_sub(1),
        _ => r.int(64) as u64 & most,
    };
    (v << (64 - bits)) as i64 >> (64 - bits)
}

fn dwindling(t: &mut Text) {
    let ty = t.r.pick(&["i8", "i16", "i32", "i32", "i64"]);
    let bits = 8 * bytes(ty) as u32;
    let how = t.callee();
    t.func("f", &[(ty, String::new()), (ty, String::new())], "i64", how, "");
    let (most, first) = match t.r.below(3) {
        0 => (u64::MAX >> (64 - bits), "v0".to_string()),
        1 => {
            let k = t.r.pick(&[1u64, 9, 99, 100, 101, 127]);
            let c = t.int(ty, k as i64);
            (k, t.v(format_args!("umin v0, {c}")))
        }
        _ => {
            let n = t.r.range(1, bits as usize - 1) as i64;
            let c = t.int(ty, n);
            (u64::MAX >> (64 - bits) >> n, t.v(format_args!("lshr v0, {c}")))
        }
    };
    let by = t.r.pick(&[1u64, 2, 3, 7, 10, 10, 16, 100, 100]);
    let shift = t.r.chance(35);
    let (by, op, k) = if shift { (by.next_power_of_two(), "lshr", by.next_power_of_two().trailing_zeros() as i64) } else { (by, "udiv", by as i64) };
    let least = t.r.pick(&[1, 1, by, by, by + 1, 2 * by]).min(120);
    let (mut left, mut turns) = (most, 0i64);
    while by > 1 && left >= least {
        left /= by;
        turns += 1;
    }
    let wide = t.r.pick(&["i64", "i64", "i32", "i8"]);
    let step = t.r.pick(&[1i64, 1, 2, 3]);
    let falls = t.r.chance(50);
    let extra = t.r.pick(&[-1i64, 0, 0, 0, 1, 2]);
    let start = if falls { (turns * step + extra).max(0) } else { t.r.pick(&[0, 0, 1, 5]) };
    let (k, start, step, least) = (t.int(ty, k), t.int(wide, start), t.int(wide, step), t.int(ty, least as i64));
    let end = if falls { extra } else { turns + extra };
    let (zero, one) = (t.i64(0), t.i64(1));
    let asked_last = t.r.chance(40);
    let twice = t.r.chance(15);
    let [top, body, out] = t.labels();
    let [x, at, sum] = t.names();
    t.line(format_args!("jump {top}({first}, {start}, {zero})"));
    t.open_with(&top, &[(&x, ty), (&at, wide), (&sum, "i64")]);
    if !asked_last {
        let c = t.v(format_args!("cmp.ult {x}, {least}"));
        t.line(format_args!("br {c}, {out}({at}, {sum}), {body}"));
        t.open(&body);
    }
    let moved = |t: &mut Text, from: &str| {
        let op = match (falls, t.r.below(3)) {
            (true, 0) => "sub",
            (true, 1) => "ck.ssub",
            (true, _) => "ck.usub",
            (false, 0) => "add",
            (false, 1) => "ck.sadd",
            (false, _) => "ck.uadd",
        };
        t.v(format_args!("{op} {from}, {step}"))
    };
    let mut total = sum.clone();
    let mut next = if t.r.chance(20) {
        let bit = t.v(format_args!("trunc.b1 {x}"));
        let [some, both] = t.labels();
        let joined = t.name();
        t.line(format_args!("br {bit}, {some}, {both}({at})"));
        t.open(&some);
        let n = moved(t, &at);
        t.line(format_args!("jump {both}({n})"));
        t.open_with(&both, &[(&joined, wide)]);
        joined
    } else {
        moved(t, &at)
    };
    if twice {
        next = moved(t, &next);
    }
    for _ in 0..t.r.range(1, 3) {
        let what = if t.r.chance(50) { &at } else { &next }.clone();
        let near = end + t.r.range(0, 4) as i64 - 2;
        let near = t.int(wide, near);
        let cc = t.r.pick(&["ult", "ule", "slt", "sle", "ugt", "uge", "sgt", "sge", "eq", "ne"]);
        let c = t.v(format_args!("cmp.{cc} {what}, {near}"));
        if t.r.chance(30) {
            t.line(format_args!("check.bounds {c}"));
        }
        let seen = t.v(format_args!("zext.i64 {c}"));
        let two = t.v(format_args!("shl {total}, {one}"));
        total = t.add(&two, &seen);
    }
    let mut less = t.v(format_args!("{op} {x}, {k}"));
    if t.r.chance(15) {
        let c = t.v(format_args!("cmp.ult v1, {less}"));
        less = t.v(format_args!("select {c}, {less}, {x}"));
    } else if t.r.chance(15) {
        less = t.v(format_args!("{op} {less}, {k}"));
    }
    if t.r.chance(15) {
        let [on] = t.labels();
        let c = t.v(format_args!("cmp.eq {less}, v1"));
        t.line(format_args!("br {c}, {out}({next}, {total}), {on}"));
        t.open(&on);
    }
    if asked_last {
        let c = t.v(format_args!("cmp.ult {less}, {least}"));
        t.line(format_args!("br {c}, {out}({next}, {total}), {top}({less}, {next}, {total})"));
    } else {
        t.line(format_args!("jump {top}({less}, {next}, {total})"));
    }
    let [last, seen] = t.names();
    t.open_with(&out, &[(&last, wide), (&seen, "i64")]);
    let last = if wide == "i64" { last } else { t.v(format_args!("sext.i64 {last}")) };
    let five = t.i64(5);
    let far = t.v(format_args!("shl {last}, {five}"));
    let all = t.v(format_args!("xor {seen}, {far}"));
    t.end(&all);
    t.main("");
    let mut sum = t.i64(0);
    for k in 0..t.r.range(2, 6) {
        let (x, y) = if t.r.chance(40) {
            let (a, b) = (near_the_ends(&mut t.r, bits), t.r.below(120) as i64);
            (t.int(ty, a), t.int(ty, b))
        } else {
            (t.v(format_args!("load.{ty} v0 + {} align {}", 16 * k, bytes(ty))), t.v(format_args!("load.{ty} v0 + {} align {}", 16 * k + 8, bytes(ty))))
        };
        let r = t.v(format_args!("call @f({x}, {y})"));
        sum = t.add(&sum, &r);
    }
    t.end(&sum);
}

fn differences(t: &mut Text) {
    let ty = t.r.pick(&["i8", "i16", "i32", "i32", "i64"]);
    let bits = 8 * bytes(ty) as u32;
    let how = t.callee();
    t.func("f", &[(ty, String::new()), (ty, String::new())], "i64", how, "");
    let (none, one) = (t.i64(0), t.i64(1));
    let mut parts = ["v0".to_string(), "v1".to_string()];
    for x in &mut parts {
        if t.r.chance(45) {
            let k = t.r.pick(&[1, 1, 3, 7, 15, 63]);
            let k = t.int(ty, k);
            *x = t.v(format_args!("and {x}, {k}"));
        }
    }
    let mut known = parts.to_vec();
    for _ in 0..t.r.range(1, 3) {
        let op = t.r.pick(&["ck.usub", "ck.usub", "ck.uadd", "sub", "add"]);
        let is_plain = t.r.chance(60);
        let a = known[if is_plain { 0 } else { t.r.below(known.len()) }].clone();
        let b = if is_plain {
            known[1].clone()
        } else if t.r.chance(25) {
            let k = t.r.range(1, 5) as i64;
            t.int(ty, k)
        } else {
            known[t.r.below(known.len())].clone()
        };
        known.push(t.v(format_args!("{op} {a}, {b}")));
    }
    let [out] = t.labels();
    let mut sum = none.clone();
    for turn in 0..t.r.range(1, 4) {
        let [near] = t.labels();
        let x = if turn == 0 { known.last().unwrap() } else { &known[t.r.below(known.len())] }.clone();
        let cc = t.r.pick(&["uge", "ugt", "ult", "ule", "eq", "ne", "sge", "slt"]);
        let k = if t.r.chance(50) { t.r.below(6) as i64 } else { near_the_ends(&mut t.r, bits) };
        let k = t.int(ty, k);
        let c = t.v(format_args!("cmp.{cc} {x}, {k}"));
        if t.r.chance(50) {
            t.line(format_args!("br {c}, {near}, {out}({sum})"));
        } else {
            t.line(format_args!("br {c}, {out}({sum}), {near}"));
        }
        t.open(&near);
        sum = t.add(&sum, &one);
        for x in &known {
            if t.r.chance(60) {
                let cc = t.r.pick(&["uge", "ugt", "ult", "ule", "eq", "ne", "sge", "slt"]);
                let k = near_the_ends(&mut t.r, bits);
                let k = t.int(ty, k);
                let c = t.v(format_args!("cmp.{cc} {x}, {k}"));
                let more = t.v(format_args!("add {sum}, {sum}"));
                sum = t.v(format_args!("select {c}, {more}, {sum}"));
                sum = t.add(&sum, &one);
            }
        }
    }
    t.line(format_args!("jump {out}({sum})"));
    let [last] = t.names();
    t.open_with(&out, &[(&last, "i64")]);
    t.end(&last);
    t.main("");
    let mut all = t.i64(0);
    let three = t.i64(3);
    for _ in 0..t.r.range(2, 6) {
        let [a, b] = [0, 1].map(|_| near_the_ends(&mut t.r, bits));
        let most = u64::MAX >> (64 - bits);
        let (a, b) = if t.r.chance(85) && a as u64 & most < b as u64 & most { (b, a) } else { (a, b) };
        let [a, b] = [a, b].map(|v| {
            let v = t.int(ty, v);
            t.hidden(v, 90)
        });
        let r = t.v(format_args!("call @f({a}, {b})"));
        all = t.v(format_args!("mul {all}, {three}"));
        all = t.add(&all, &r);
    }
    t.end(&all);
}

fn small_slots(t: &mut Text) {
    let ty = t.r.pick(&["i8", "i16", "i32", "i64", "i64"]);
    let size = bytes(ty) as i64;
    let room = t.r.pick(&[4, 8, 16, 24, 32]).max(size);
    let count = room / size;
    t.main(&format!("  slot s0 {room} align 8\n"));
    let (zero, one, none) = (t.i64(0), t.i64(1), t.int(ty, 0));
    let slot = t.v("slotaddr s0+0");
    if t.r.chance(85) {
        for k in 0..count {
            t.line(format_args!("store {none}, {slot} + {} align {size}", k * size));
        }
    }
    let n = (count + t.r.range(0, 4) as i64 - 2).max(1);
    let n = t.i64(n);
    let n = t.hidden(n, 95);
    let limit = t.i64(count);
    let from = t.r.pick(&[0, 0, 0, 0, 1]);
    let from = t.i64(from);
    let [top, out] = t.labels();
    t.line(format_args!("jump {top}({from}, {zero})"));
    let [i, sum] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&sum, "i64")]);
    let mut found = sum.clone();
    let mut is_written = false;
    let mut is_safe = false;
    for _ in 0..t.r.range(2, 5) {
        match t.r.below(6) {
            0 => {
                let c = t.v(format_args!("cmp.ult {i}, {limit}"));
                t.line(format_args!("check.bounds {c}"));
                is_safe = true;
            }
            1 => {
                let p = t.v(format_args!("addr v0 + {i} * 8"));
                let x = t.v(format_args!("load.i64 {p} + 0 align 8"));
                let k = t.r.range(0, 4) as i64;
                let k = t.i64(k);
                let c = t.v(format_args!("cmp.eq {x}, {k}"));
                let [next] = t.labels();
                t.line(format_args!("br {c}, {out}({found}), {next}"));
                t.open(&next);
                found = t.add(&found, &x);
            }
            2 => {
                let p = t.v(format_args!("addr v0 + {i} * 8"));
                t.line(format_args!("store {found}, {p} + 512 align 8"));
            }
            3 => {
                let c = t.v(format_args!("cmp.uge {i}, {limit}"));
                let [next] = t.labels();
                t.line(format_args!("br {c}, {out}({found}), {next}"));
                t.open(&next);
                is_safe = true;
            }
            _ => {
                let p = t.v(format_args!("addr {slot} + {i} * {size}"));
                if t.r.chance(70) {
                    let v = if size == 8 { found.clone() } else { t.v(format_args!("trunc.{ty} {found}")) };
                    t.line(format_args!("store {v}, {p} + 0 align {size}"));
                } else {
                    let x = t.v(format_args!("load.{ty} {p} + 0 align {size}"));
                    let x = t.wide(ty, &x);
                    found = t.add(&found, &x);
                }
                is_written = true;
            }
        }
    }
    if !is_written {
        if !is_safe {
            let c = t.v(format_args!("cmp.ult {i}, {limit}"));
            t.line(format_args!("check.bounds {c}"));
        }
        let p = t.v(format_args!("addr {slot} + {i} * {size}"));
        t.line(format_args!("store {none}, {p} + 0 align {size}"));
    }
    found = t.add(&found, &one);
    let next = t.add(&i, &one);
    let c = t.v(format_args!("cmp.ult {next}, {n}"));
    t.line(format_args!("br {c}, {top}({next}, {found}), {out}({found})"));
    let [last] = t.names();
    t.open_with(&out, &[(&last, "i64")]);
    let mut all = last;
    for k in 0..count {
        let x = t.v(format_args!("load.{ty} {slot} + {} align {size}", k * size));
        let x = t.wide(ty, &x);
        let x = t.v(format_args!("xor {x}, {all}"));
        all = t.add(&x, &all);
    }
    t.end(&all);
}

fn fork(t: &mut Text, known: &[String], read: Option<(String, String)>, depth: usize, join: &str) {
    let mut known = known.to_vec();
    for _ in 0..t.r.range(0, 4) {
        let at = t.r.below(4) * 8;
        let p = t.r.pick(&["v0", "v0", "v1"]);
        match t.r.below(5) {
            0 | 1 => known.push(t.v(format_args!("load.i64 {p} + {at} align 8"))),
            2 | 3 => {
                let v = &known[t.r.below(known.len())];
                t.line(format_args!("store {v}, {p} + {at} align 8"));
            }
            _ => {
                let (a, b) = (t.r.below(known.len()), t.r.below(known.len()));
                let op = t.r.pick(&["add", "xor", "sub", "and"]);
                known.push(t.v(format_args!("{op} {}, {}", known[a], known[b])));
            }
        }
    }
    let recent = known.clone();
    let one = |t: &mut Text| recent[recent.len() - 1 - t.r.below(recent.len().min(4))].clone();
    if depth == 0 || t.r.chance(15) {
        let (a, b) = (one(t), one(t));
        let v = t.v(format_args!("add {a}, {b}"));
        return t.line(format_args!("jump {join}({v})"));
    }
    let [then, other] = t.labels();
    let x = match read {
        Some((x, place)) => {
            if t.r.chance(75) {
                let v = one(t);
                t.line(format_args!("store {v}, {place}"));
            }
            known.push(x.clone());
            x
        }
        None => one(t),
    };
    let read = t.r.chance(50).then(|| {
        let place = format!("v0 + {} align 8", t.r.below(4) * 8);
        (t.v(format_args!("load.i64 {place}")), place)
    });
    let k = t.r.pick(&[0, 0, 0, 0, 1]);
    let k = t.i64(k);
    let cc = t.r.pick(&["eq", "ne", "ne", "ult", "sgt"]);
    let c = t.v(format_args!("cmp.{cc} {x}, {k}"));
    if t.r.chance(20) {
        let v = one(t);
        t.line(format_args!("br {c}, {then}, {join}({v})"));
    } else {
        t.line(format_args!("br {c}, {then}, {other}"));
        t.open(&other);
        fork(t, &known, None, depth - 1, join);
    }
    t.open(&then);
    fork(t, &known, read, depth - 1, join);
}

fn forks(t: &mut Text) {
    let (a, how) = (t.apart(20), t.callee());
    t.func("f", &[("ptr", a), ("ptr", String::new()), ("i64", String::new())], "i64", how, "");
    let (zero, one) = (t.i64(0), t.i64(1));
    let [top, join, out] = t.labels();
    let looped = t.r.chance(35);
    t.line(format_args!("jump {top}({zero}, {zero})"));
    let [i, sum, got] = t.names();
    t.open_with(&top, &[(&i, "i64"), (&sum, "i64")]);
    let depth = t.r.range(2, 5);
    fork(t, &["v2".into(), sum], None, depth, &join);
    t.open_with(&join, &[(&got, "i64")]);
    let next = t.add(&i, &one);
    if looped {
        let turns = t.r.range(2, 5) as i64;
        let turns = t.i64(turns);
        let c = t.v(format_args!("cmp.ult {next}, {turns}"));
        t.line(format_args!("br {c}, {top}({next}, {got}), {out}"));
    } else {
        t.line(format_args!("jump {out}"));
    }
    t.open(&out);
    t.end(&got);
    t.main("");
    let far = t.r.pick(&[0, 8, 16, 256]);
    let far = t.v(format_args!("addr v0 + {far}"));
    let v = t.r.range(0, 3) as i64;
    let v = t.i64(v);
    let v = t.hidden(v, 90);
    let r = t.v(format_args!("call @f(v0, {far}, {v})"));
    let mut all = r;
    for k in 0..6 {
        let x = t.v(format_args!("load.i64 v0 + {} align 8", 8 * k));
        let x = t.v(format_args!("xor {x}, {all}"));
        all = t.add(&x, &all);
    }
    t.end(&all);
}

fn limits(t: &mut Text) {
    let how = t.callee();
    t.func("f", &[("ptr", String::new()), ("i64", String::new()), ("i64", String::new())], "i64", how, "");
    let (zero, one, most) = (t.i64(0), t.i64(1), t.i64(40));
    let (more, less) = (t.r.range(0, 9) as i64 - 4, t.r.range(0, 9) as i64 - 4);
    let least = more - less + t.r.pick(&[0, 0, 0, -1, -1, 1, 2]);
    let shifted = |t: &mut Text, by: i64| if by == 0 && t.r.chance(80) { "v1".to_string() } else {
        let by = t.i64(by);
        t.add("v1", &by)
    };
    let (whole, m) = (shifted(t, more), shifted(t, less));
    let known = if t.r.chance(65) {
        let k = t.i64(least);
        let cc = t.r.pick(&["ugt", "uge", "ult", "ule", "uge", "ugt"]);
        t.v(format_args!("cmp.{cc} {whole}, {k}"))
    } else {
        t.v(format_args!("cmp.ne v2, {zero}"))
    };
    let [outer, top, first, second, body, off, out] = t.labels();
    let nested = t.r.chance(30);
    let [j, before, i, sum, late] = t.names();
    t.line(format_args!("jump {outer}({zero}, {zero})"));
    t.open_with(&outer, &[(&j, "i64"), (&before, "i64")]);
    let start = if t.r.chance(25) { &j } else { &zero };
    t.line(format_args!("jump {top}({start}, {before})"));
    t.open_with(&top, &[(&i, "i64"), (&sum, "i64")]);
    let c = t.v(format_args!("cmp.ult {i}, {most}"));
    t.line(format_args!("br {c}, {first}, {off}({sum})"));
    t.open(&first);
    let left = if t.r.chance(85) { &sum } else { &i }.clone();
    if t.r.chance(70) {
        t.line(format_args!("br {known}, {second}, {off}({left})"));
    } else {
        t.line(format_args!("br {known}, {off}({left}), {second}"));
    }
    t.open(&second);
    let x = if t.r.chance(25) { t.add(&i, &one) } else { i.clone() };
    let cc = t.r.pick(&["ult", "ule", "ule", "ugt", "uge", "ult"]);
    let limit = if t.r.chance(75) { &m } else { &whole };
    let c = if t.r.chance(65) { t.v(format_args!("cmp.{cc} {x}, {limit}")) } else { t.v(format_args!("cmp.{cc} {limit}, {x}")) };
    let kept = if t.r.chance(90) { left } else { x };
    if t.r.chance(60) {
        t.line(format_args!("br {c}, {body}, {off}({kept})"));
    } else {
        t.line(format_args!("br {c}, {off}({kept}), {body}"));
    }
    t.open(&body);
    let place = t.v(format_args!("addr v0 + {i} * 8"));
    let v = t.v(format_args!("load.i64 {place} + 0 align 8"));
    let mut found = t.v(format_args!("xor {sum}, {v}"));
    if t.r.chance(30) {
        let v = t.v(format_args!("select {c}, {one}, {zero}"));
        found = t.add(&found, &v);
    }
    let by = if t.r.chance(50) { t.v(format_args!("and {v}, {one}")) } else { zero.clone() };
    let next = t.add(&i, &one);
    let next = t.add(&next, &by);
    let found = t.add(&found, &one);
    t.line(format_args!("jump {top}({next}, {found})"));
    t.open_with(&off, &[(&late, "i64")]);
    let turn = t.add(&j, &one);
    let turns = t.i64(if nested { 3 } else { 1 });
    let c = t.v(format_args!("cmp.ult {turn}, {turns}"));
    t.line(format_args!("br {c}, {outer}({turn}, {late}), {out}"));
    t.open(&out);
    t.end(&late);
    t.main("");
    let mut all = t.i64(0);
    let three = t.i64(3);
    for _ in 0..t.r.range(2, 6) {
        let n = t.r.range(0, 16) as i64 - 5;
        let (n, asked) = (t.i64(n), t.r.below(2) as i64);
        let asked = t.i64(asked);
        let (n, asked) = (t.hidden(n, 90), t.hidden(asked, 90));
        let r = t.v(format_args!("call @f(v0, {n}, {asked})"));
        all = t.v(format_args!("mul {all}, {three}"));
        all = t.add(&all, &r);
    }
    t.end(&all);
}

fn borrows(t: &mut Text) {
    let how = t.callee();
    t.func("f", &[("ptr", String::new()), ("ptr", String::new())], "i64", how, "");
    let words = t.r.range(2, 5);
    let read = |t: &mut Text, p: &str| -> Vec<String> { (0..words).map(|k| t.v(format_args!("load.i64 {p} + {} align 8", 8 * k))).collect() };
    let (a, b) = (read(t, "v0"), read(t, "v1"));
    let mut sum = t.i64(0);
    let three = t.i64(3);
    let mut carry: Option<String> = None;
    let less = t.r.chance(65);
    let [out] = t.labels();
    let asked = |t: &mut Text, x: &str, y: &str| if t.r.chance(70) { t.v(format_args!("cmp.ult {x}, {y}")) } else { t.v(format_args!("cmp.ugt {y}, {x}")) };
    for k in 0..words {
        let is_early = less && t.r.chance(50);
        let mut flag = if is_early { asked(t, &a[k], &b[k]) } else { String::new() };
        for _ in 0..t.r.range(0, 3) {
            let seen = if is_early && t.r.chance(70) { Some(flag.clone()) } else { carry.clone() };
            let Some(seen) = seen else { continue };
            if t.r.chance(50) {
                let [next] = t.labels();
                let way = if t.r.chance(50) { format!("br {seen}, {next}, {out}({sum})") } else { format!("br {seen}, {out}({sum}), {next}") };
                t.line(way);
                t.open(&next);
            } else {
                let v = t.v(format_args!("select {seen}, {three}, {}", a[k]));
                sum = t.v(format_args!("xor {sum}, {v}"));
            }
        }
        let op = if less { "sub" } else { "add" };
        let part = t.v(format_args!("{op} {}, {}", a[k], b[k]));
        if !is_early {
            flag = if less { asked(t, &a[k], &b[k]) } else { asked(t, &part, &a[k]) };
        }
        let mut word = part.clone();
        if let Some(c) = &carry {
            let one = t.v(format_args!("zext.i64 {c}"));
            word = t.v(format_args!("{op} {part}, {one}"));
            let more = if less { asked(t, &part, &one) } else { asked(t, &word, &one) };
            flag = if t.r.chance(50) { t.v(format_args!("or {flag}, {more}")) } else { t.v(format_args!("or {more}, {flag}")) };
        }
        carry = Some(flag);
        let v = t.v(format_args!("mul {sum}, {three}"));
        sum = t.v(format_args!("xor {v}, {word}"));
    }
    let last = t.v(format_args!("zext.i64 {}", carry.unwrap()));
    let last = t.add(&sum, &last);
    t.line(format_args!("jump {out}({last})"));
    let [got] = t.names();
    t.open_with(&out, &[(&got, "i64")]);
    t.end(&got);
    t.main("");
    let mut all = t.i64(0);
    let three = t.i64(3);
    for _ in 0..t.r.range(2, 6) {
        let [p, q] = [0, 1].map(|_| {
            let at = t.r.below(64) * 8;
            t.v(format_args!("addr v0 + {at}"))
        });
        let r = t.v(format_args!("call @f({p}, {q})"));
        all = t.v(format_args!("mul {all}, {three}"));
        all = t.add(&all, &r);
    }
    t.end(&all);
}

fn may_fail(t: &mut Text) {
    let how = t.callee();
    t.func("w", &[("ptr", String::new()), ("i64", String::new())], "i64 fails i64", how, "");
    let k = t.r.below(4) * 8;
    if t.r.chance(80) {
        t.line(format_args!("store v1, v0 + {k} align 8"));
    }
    let bit = 1 << t.r.below(3);
    let bit = t.i64(bit);
    let low = t.v(format_args!("and v1, {bit}"));
    let zero = t.i64(0);
    let odd = t.v(format_args!("cmp.ne {low}, {zero}"));
    let [bad, good] = t.labels();
    t.line(format_args!("br {odd}, {bad}, {good}"));
    t.open(&bad);
    t.line("fail v1");
    t.open(&good);
    t.end("v1");
}

fn chosen(t: &mut Text) {
    may_fail(t);
    let how = t.callee();
    t.func("f", &[("ptr", String::new()), ("ptr", String::new()), ("i64", String::new())], "i64", how, "");
    let ty = t.r.pick(&["i64", "i64", "i32"]);
    let (size, step) = (bytes(ty) as i64, 1 << t.r.below(2));
    let seven = t.i64(7);
    let one = t.i64(step);
    let at = t.v(format_args!("and v2, {seven}"));
    let first = t.v(format_args!("addr v0 + {at} * {size}"));
    let a = t.v(format_args!("load.{ty} {first} + 0 align {size}"));
    let b = t.v(format_args!("load.{ty} {first} + {} align {size}", step * size));
    let cc = t.r.pick(&["ult", "slt", "eq", "ugt"]);
    let less = t.v(format_args!("cmp.{cc} {b}, {a}"));
    let next = match t.r.below(4) {
        0 => {
            let y = t.add(&at, &one);
            t.v(format_args!("select {less}, {y}, {at}"))
        }
        1 => {
            let m = t.v(format_args!("sext.i64 {less}"));
            let m = t.v(format_args!("and {m}, {one}"));
            t.add(&at, &m)
        }
        _ => {
            let m = t.v(format_args!("zext.i64 {less}"));
            let m = t.v(format_args!("mul {m}, {one}"));
            t.add(&at, &m)
        }
    };
    let [out] = t.labels();
    let mut sum = next.clone();
    for _ in 0..t.r.range(1, 4) {
        let place = t.v(format_args!("addr v0 + {next} * {size}"));
        let x = t.v(format_args!("load.{ty} {place} + 0 align {size}"));
        let x = if ty == "i64" { x } else { t.v(format_args!("zext.i64 {x}")) };
        let three = t.i64(3);
        sum = t.v(format_args!("mul {sum}, {three}"));
        sum = t.v(format_args!("xor {sum}, {x}"));
        let [then] = t.labels();
        match t.r.below(6) {
            0 | 1 => {
                let to = t.r.pick(&["v0", "v1", place.as_str()]).to_string();
                let [got, bad] = t.names();
                let [err] = t.labels();
                t.line(format_args!("invoke @w({to}, {sum}) ok {then} err {err}"));
                t.open_with(&err, &[(&bad, "i64")]);
                if t.r.chance(50) {
                    t.line(format_args!("jump {out}({bad})"));
                } else {
                    let again = t.v(format_args!("load.{ty} {place} + 0 align {size}"));
                    let again = if ty == "i64" { again } else { t.v(format_args!("zext.i64 {again}")) };
                    t.line(format_args!("jump {out}({again})"));
                }
                t.open_with(&then, &[(&got, "i64")]);
            }
            2 => {
                let at = t.r.below(9) * 8;
                t.line(format_args!("store {sum}, v1 + {at} align 1"));
            }
            3 => {
                t.line(format_args!("br {less}, {then}, {out}({sum})"));
                t.open(&then);
            }
            4 => {
                t.line(format_args!("jump {then}"));
                t.open(&then);
            }
            _ => {}
        }
    }
    t.line(format_args!("jump {out}({sum})"));
    let [got] = t.names();
    t.open_with(&out, &[(&got, "i64")]);
    t.end(&got);
    t.main("");
    let mut all = t.i64(0);
    for _ in 0..t.r.range(2, 6) {
        let [p, q] = [0, 1].map(|_| {
            let at = t.r.below(16) * 8;
            t.v(format_args!("addr v0 + {at}"))
        });
        let at = t.r.below(64) * 8;
        let k = t.v(format_args!("load.i64 v0 + {at} align 8"));
        let r = t.v(format_args!("call @f({p}, {q}, {k})"));
        let three = t.i64(3);
        all = t.v(format_args!("mul {all}, {three}"));
        all = t.add(&all, &r);
    }
    t.end(&all);
}

fn strides(t: &mut Text) {
    let how = t.callee();
    t.func("f", &[("ptr", String::new()), ("i64", String::new())], "i64", how, "");
    let far = t.r.pick(&[0, 0, 0, 0, i32::MIN as i64, i32::MIN as i64 + 8, i32::MAX as i64 - 63, i32::MAX as i64 - 31, -4096, 32760]);
    let step = t.r.pick(&[1, 4, 8, 8, 16, 16, 32, 64]);
    let counts = t.r.chance(50);
    let base = t.v(format_args!("ptrtoint.i64 v0"));
    let away = t.i64(far);
    let base = t.v(format_args!("sub {base}, {away}"));
    let base = t.v(format_args!("inttoptr.ptr {base}"));
    let (zero, one) = (t.i64(0), t.i64(1));
    let none = t.v(format_args!("splat.i64x2 {zero}"));
    let scale = if counts && step % 8 == 0 { 8 } else { 1 };
    let by = t.i64(step / scale);
    let end = t.v(format_args!("mul v1, {by}"));
    let [turn, out] = t.labels();
    let [p, k, sum, lanes] = t.names();
    let start = if counts { zero.clone() } else { base.clone() };
    t.line(format_args!("jump {turn}({start}, v1, {zero}, {none})"));
    t.open_with(&turn, &[(&p, if counts { "i64" } else { "ptr" }), (&k, "i64"), (&sum, "i64"), (&lanes, "i64x2")]);
    let (mut new, mut rows) = (sum.clone(), lanes.clone());
    let place = |t: &mut Text| if counts { t.v(format_args!("addr {base} + {p} * {scale}")) } else { p.clone() };
    for _ in 0..t.r.range(1, 5) {
        let off = far + t.r.pick(&[0, 0, 0, 8, 16, 24]);
        let at = place(t);
        match t.r.below(8) {
            0 | 1 => {
                let x = t.v(format_args!("load.i64 {at} + {off} align 1"));
                new = t.v(format_args!("xor {new}, {x}"));
            }
            2 => {
                let x = t.v(format_args!("load.i32 {at} + {off} align 1"));
                let x = t.v(format_args!("zext.i64 {x}"));
                new = t.add(&new, &x);
            }
            3 => t.line(format_args!("store {new}, {at} + {off} align 1")),
            4 | 5 => {
                let ahead = if far == 0 && t.r.chance(70) { at } else { t.v(format_args!("addr {at} + {off}")) };
                t.line(format_args!("prefetch {ahead}"));
            }
            6 => {
                let [x, y] = [0, 16].map(|more| t.v(format_args!("load.i8x16 {at} + {} align 1", far + more)));
                let first = t.r.below(17) as u8;
                let window: String = (first..first + 8).map(|k| format!("{k:02x}")).collect();
                let half = t.v(format_args!("shuffle {x}, {y}, x{window}"));
                let wide = t.v(format_args!("zext.i16x8 {half}"));
                let other = t.v(format_args!("bitcast.i16x8 {y}"));
                for _ in 0..t.r.range(1, 3) {
                    let first = t.r.pick(&[0u8, 4, 8, 12, 2, 6]);
                    let window: String = (first..first + 4).map(|k| format!("{k:02x}")).collect();
                    let part = t.v(format_args!("shuffle {wide}, {other}, x{window}"));
                    let grows = t.r.pick(&["zext", "zext", "sext"]);
                    let part = t.v(format_args!("{grows}.i32x4 {part}"));
                    let part = t.v(format_args!("bitcast.i64x2 {part}"));
                    rows = t.v(format_args!("xor {rows}, {part}"));
                }
            }
            _ => {
                let mut row = String::new();
                for k in 0..4 {
                    let from = far + t.r.below(8) as i64 * 4;
                    let x = t.v(format_args!("load.i32 {at} + {from} align 1"));
                    row = if k == 0 { t.v(format_args!("splat.i32x4 {x}")) } else { t.v(format_args!("insert {row}, {x}, {k}")) };
                }
                t.line(format_args!("store {row}, {at} + {off} align 1"));
            }
        }
    }
    let next = if counts {
        t.add(&p, &by)
    } else {
        t.v(format_args!("addr {p} + {step}"))
    };
    let fewer = t.v(format_args!("sub {k}, {one}"));
    let more = if counts && t.r.chance(80) { t.v(format_args!("cmp.ne {next}, {end}")) } else { t.v(format_args!("cmp.ne {fewer}, {zero}")) };
    let [got, last] = t.names();
    t.line(format_args!("br {more}, {turn}({next}, {fewer}, {new}, {rows}), {out}({new}, {rows})"));
    t.open_with(&out, &[(&got, "i64"), (&last, "i64x2")]);
    let [x, y] = [0, 1].map(|k| t.v(format_args!("extract {last}, {k}")));
    let x = t.v(format_args!("xor {x}, {got}"));
    let y = t.add(&x, &y);
    t.end(&y);
    t.main("");
    let mut all = t.i64(0);
    for _ in 0..t.r.range(1, 4) {
        let (at, k) = (t.r.below(16) * 8, t.r.range(1, 9) as i64);
        let q = t.v(format_args!("addr v0 + {at}"));
        let k = t.i64(k);
        let r = t.v(format_args!("call @f({q}, {k})"));
        let three = t.i64(3);
        all = t.v(format_args!("mul {all}, {three}"));
        all = t.add(&all, &r);
    }
    t.end(&all);
}

fn alike(t: &mut Text) {
    may_fail(t);
    let how = t.callee();
    let given = if t.r.chance(50) { " deref 32" } else { "" };
    t.func("f", &[("ptr", given.into()), ("ptr", given.into()), ("ptr", String::new()), ("i64", String::new())], "i64", how, "");
    if t.r.chance(40) {
        let one = t.i64(1);
        t.line(format_args!("valid v0, {one} * 32"));
        t.line(format_args!("valid v1, {one} * 32"));
    }
    let mut fields = vec![];
    let mut at = t.r.below(2) * 8;
    while at < 32 && fields.len() < 8 {
        let ty = t.r.pick(&["i8", "i16", "i32", "i32", "i64"]);
        at = at.next_multiple_of(bytes(ty));
        if at + bytes(ty) > 32 {
            break;
        }
        fields.push((ty, at));
        at += bytes(ty);
    }
    if t.r.chance(30) {
        let (a, b) = (t.r.below(fields.len()), t.r.below(fields.len()));
        fields.swap(a, b);
    }
    let read = |t: &mut Text, (ty, at): (&str, usize)| ["v0", "v1"].map(|p| t.v(format_args!("load.{ty} {p} + {at} align {}", bytes(ty))));
    let mut early: Vec<Option<[String; 2]>> = vec![];
    for field in &fields {
        early.push(if t.r.chance(50) { Some(read(t, *field)) } else { None });
    }
    let [no] = t.labels();
    let quiet = t.r.chance(30);
    for (k, field) in fields.iter().enumerate() {
        let [then] = t.labels();
        match t.r.below(if quiet { 1 } else { 12 }) {
            0..=6 => {}
            7 => t.line(format_args!("store v3, v2 + {} align 1", k * 4)),
            8 => {
                t.line(format_args!("jump {then}"));
                t.open(&then);
            }
            _ => {
                let [got, bad] = t.names();
                let [err] = t.labels();
                t.line(format_args!("invoke @w(v2, v3) ok {then} err {err}"));
                t.open_with(&err, &[(&bad, "i64")]);
                t.line(format_args!("jump {no}"));
                t.open_with(&then, &[(&got, "i64")]);
            }
        }
        let [x, y] = match early[k].take() {
            Some(sides) => sides,
            None => read(t, *field),
        };
        let [next] = t.labels();
        if t.r.chance(75) {
            let same = t.v(format_args!("cmp.eq {x}, {y}"));
            t.line(format_args!("br {same}, {next}, {no}"));
        } else {
            let apart = t.v(format_args!("cmp.ne {x}, {y}"));
            t.line(format_args!("br {apart}, {no}, {next}"));
        }
        t.open(&next);
    }
    let one = t.i64(1);
    t.line(format_args!("ret {one}"));
    t.open(&no);
    let two = t.i64(2);
    t.end(&two);
    t.main("");
    let mut all = t.i64(0);
    let size = t.i64(32);
    for _ in 0..t.r.range(2, 6) {
        let [p, q] = [0, 1].map(|k| {
            let at = t.r.below(4) * 32 + k * 128;
            t.v(format_args!("addr v0 + {at}"))
        });
        t.line(format_args!("memcopy {q}, {p}, {size} align 8"));
        if t.r.chance(60) {
            let (side, at) = (t.r.pick(&[&p, &q]).clone(), t.r.below(32));
            let odd = t.int("i8", 77);
            t.line(format_args!("store {odd}, {side} + {at} align 1"));
        }
        let (by, at) = (t.r.below(4) * 8, t.r.below(64) * 8);
        let to = t.r.pick(&[&p, &q]).clone();
        let to = t.v(format_args!("addr {to} + {by}"));
        let k = t.v(format_args!("load.i64 v0 + {at} align 8"));
        let r = t.v(format_args!("call @f({p}, {q}, {to}, {k})"));
        let three = t.i64(3);
        all = t.v(format_args!("mul {all}, {three}"));
        all = t.add(&all, &r);
    }
    t.end(&all);
}
