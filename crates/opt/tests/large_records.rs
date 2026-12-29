use dream_cpu::CpuName;
use dream_interp::diff::val_refines;
use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{parse::parse_module, verify};
use dream_opt::{Opts, optimize, optimize_with, pass_named};
use std::fmt::Write;

const TURNS: usize = 3;

struct Made {
    text: String,
    next: usize,
}
impl Made {
    fn put(&mut self, op: String) -> usize {
        self.next += 1;
        writeln!(self.text, " v{} = {op}", self.next - 1).unwrap();
        self.next - 1
    }
    fn line(&mut self, what: String) {
        writeln!(self.text, " {what}").unwrap();
    }
}

fn fields(r: &mut Rng, size: usize) -> Vec<(usize, usize)> {
    let mut all = vec![];
    let mut at = 0;
    while at + 16 <= size {
        let n = [1, 2, 4, 8, 8, 8, 8, 16][r.below(8)];
        at = at.next_multiple_of(n.min(8));
        all.push((at, n));
        at += n + if r.below(10) == 0 { r.below(3) * 8 } else { 0 };
    }
    for i in (1..all.len()).rev() {
        if r.below(3) == 0 {
            all.swap(i, r.below(i + 1));
        }
    }
    all
}

fn record(r: &mut Rng) -> String {
    let size = 8 * (8 + r.below(62));
    let all = fields(r, size);
    let room = size.next_multiple_of(16);
    let from = if r.below(6) == 0 { 8 * r.below(4) } else { 0 };
    let len = size - from - if r.below(6) == 0 { 8 * r.below(4) } else { 0 };
    let mut m = Made { text: String::new(), next: 5 };
    writeln!(m.text, "func @look(v0: ptr) -> i64 noinline {{\nb0:\n v1 = load.i8 v0 + 0 align 1\n v2 = zext.i64 v1\n ret v2\n}}").unwrap();
    writeln!(m.text, "func @f(v0: ptr, v1: i64, v2: i32, v3: b1) noinline {{\n slot s0 {room} align 16\nb0:\n v4 = iconst.i64 0\n jump b1(v4)").unwrap();
    let i = m.next;
    m.next += 1;
    writeln!(m.text, "b1(v{i}: i64):").unwrap();
    let p = m.put("slotaddr s0+0".into());
    let one = m.put("iconst.i64 1".into());
    let mixed = m.put(format!("add v1, v{i}"));
    let whole = m.put(format!("iconst.i64 {room}"));
    let off = m.put(format!("mul v{i}, v{whole}"));
    let to = m.put(format!("addr v0 + v{off} * 1 + 0"));
    let mut block = 2;
    let (odd, twice) = (r.below(all.len() * 5), r.below(all.len() * 5));
    let narrow = [1, 2, 4].map(|n| m.put(format!("trunc.i{} v{mixed}", n * 8)));
    let vector = m.put(format!("splat.i64x2 v{mixed}"));
    for (k, &(at, n)) in all.iter().enumerate() {
        let v = match n {
            1 => narrow[0],
            2 => narrow[1],
            4 => [narrow[2], 2][r.below(2)],
            8 => [mixed, 1, i][r.below(3)],
            _ => vector,
        };
        let store = format!("store v{v}, v{p} + {at} align {}", n.min(8));
        if k == odd {
            writeln!(m.text, " br v3, b{block}, b{}\nb{block}:\n {store}\n jump b{}\nb{}:", block + 1, block + 1, block + 1).unwrap();
            block += 2;
            continue;
        }
        m.line(store);
        if k == twice {
            m.line(format!("store v{}, v{p} + {at} align 1", narrow[0]));
        }
        if r.below(60) == 0 {
            m.line(format!("store v{}, v{to} + {} align 1", narrow[0], r.below(size)));
        }
    }
    let seen = all[r.below(all.len())].0;
    match r.below(12) {
        0 => {
            let x = m.put(format!("load.i8 v{p} + {seen} align 1"));
            m.line(format!("store v{x}, v{to} + 0 align 1"));
        }
        1 => {
            m.put(format!("call @look(v{p})"));
        }
        2 => m.line(format!("store v4, v{p} + {} align 8", 8 * r.below(size / 8))),
        _ => {}
    }
    let (n, s) = (m.put(format!("iconst.i64 {len}")), m.put(format!("addr v{p} + {from}")));
    m.line(format!("{} v{to}, v{s}, v{n} align 8", ["memcopy", "memmove"][r.below(2)]));
    if r.below(12) == 0 {
        let half = m.put("iconst.i64 64".into());
        m.line(format!("memcopy v{to}, v{p}, v{half} align 8"));
    }
    let (next, end) = (m.put(format!("add v{i}, v{one}")), m.put(format!("iconst.i64 {TURNS}")));
    let goes_on = m.put(format!("cmp.ult v{next}, v{end}"));
    writeln!(m.text, " br v{goes_on}, b1(v{next}), b{block}\nb{block}:\n ret\n}}").unwrap();

    let area = room * TURNS;
    writeln!(m.text, "func @start(v0: i64, v1: i32, v2: b1, v3: i64) -> i64 export {{\n slot s0 {area} align 16\nb0:\n v4 = slotaddr s0+0\n v5 = iconst.i8 90\n v6 = iconst.i64 {area}\n memset v4, v5, v6 align 16\n call @f(v4, v0, v1, v2)\n v7 = addr v4 + v3 * 1 + 0\n v8 = load.i8 v7 + 0 align 1\n v9 = zext.i64 v8\n ret v9\n}}").unwrap();
    m.text
}

#[test]
fn a_large_record_arrives_as_it_was_written() {
    let setting = |name: &str, usual: u64| std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(usual);
    let (first, count) = (setting("DREAM_FUZZ_FIRST", 0), setting("DREAM_FUZZ", 200));
    let promote = pass_named("promote").unwrap();
    let (mut in_place, mut compared) = (0, 0);
    for seed in first..first + count {
        let text = record(&mut Rng::new(seed));
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&m).unwrap();
        let (mut promoted, mut whole) = (m.clone(), m.clone());
        optimize_with(&mut promoted, &Opts { verify: true, ..Opts::default() }, &[promote]);
        optimize(&mut whole, &Opts { verify: true, ..Opts::default() });
        let copies = |m: &str| m.matches("memcopy").count() + m.matches("memmove").count();
        in_place += (copies(&promoted.to_string()) < copies(&text)) as u64;
        let f = m.find("start").unwrap();
        let area: i64 = text.rsplit_once(" slot s0 ").unwrap().1.split(' ').next().unwrap().parse().unwrap();
        for flag in [false, true] {
            for at in (seed as i64 % 3..area).step_by(3) {
                let run = |m| Machine::new(m).call(f, &[Val::i64(0x1122_3344_5566_7788), Val::i32(0x99aa_bbccu32 as i32), Val::b1(flag), Val::i64(at)]);
                let before = run(&m);
                if matches!(before, Outcome::UndefinedBehaviour(_)) {
                    continue;
                }
                for (after, what) in [(&promoted, "promote"), (&whole, "all passes")] {
                    let same = matches!((&before, run(after)), (Outcome::Returned(a), Outcome::Returned(b)) if a.iter().zip(&b).all(|(a, b)| val_refines(a, b)));
                    assert!(same, "seed {seed}, {what}: byte {at} differs with {flag}\n{text}\n{after}");
                }
                compared += 1;
            }
        }
    }
    assert!(in_place * 4 > count && compared > count * 100, "{in_place} of {count} are written in place, {compared} bytes compared");
}

const AREA: usize = 1024;

fn lent(r: &mut Rng) -> String {
    let size = 8 * (2 + r.below(100));
    let mut m = Made { text: String::new(), next: 4 };
    writeln!(m.text, "func @look(v0: ptr) -> i64 noinline {{\nb0:\n v1 = load.i64 v0 + 8 align 1\n ret v1\n}}").unwrap();
    writeln!(m.text, "func @f(v0: ptr, v1: i64, v2: b1) -> i64 noinline {{\n slot s0 {size} align 16\n slot s1 {size} align 16\nb0:\n v3 = iconst.i64 0\n jump b1(v3, v1)").unwrap();
    let (turn, so_far) = (m.next, m.next + 1);
    m.next += 2;
    writeln!(m.text, "b1(v{turn}: i64, v{so_far}: i64):").unwrap();
    let (p, q) = (m.put("slotaddr s0+0".into()), m.put("slotaddr s1+0".into()));
    let (one, eight) = (m.put("iconst.i64 1".into()), m.put("iconst.i64 8".into()));
    let ahead = m.put(format!("mul v{turn}, v{eight}"));
    let from = m.put(format!("addr v0 + v{ahead} * 1 + 0"));
    let whole = m.put(format!("iconst.i64 {size}"));
    let narrow = [1, 2, 4].map(|n| m.put(format!("trunc.i{} v{so_far}", n * 8)));
    let mut known: Vec<(usize, usize)> = vec![];
    let mut all = so_far;
    let mut block = 2;
    let field = |r: &mut Rng| {
        let n = [1, 2, 4, 8, 8][r.below(5)];
        (r.below((size - n) / n + 1) * n, n)
    };
    let few: Vec<(usize, usize)> = (0..1 + r.below(12)).map(|_| field(r)).collect();
    let mut store = |m: &mut Made, r: &mut Rng, to: usize, (at, n): (usize, usize)| {
        let v = [narrow[0], narrow[1], narrow[2], so_far][n.trailing_zeros() as usize];
        let line = format!("store v{v}, v{to} + {at} align {n}");
        if r.below(5) > 0 {
            m.line(line);
            return true;
        }
        writeln!(m.text, " br v2, b{block}, b{}\nb{block}:\n {line}\n jump b{}\nb{}:", block + 1, block + 1, block + 1).unwrap();
        block += 2;
        false
    };
    for _ in 0..1 + r.below(2) {
        match r.below(5) {
            0 | 1 => {
                for &f in &few {
                    if r.below(4) > 0 && store(&mut m, r, q, f) {
                        known.push(f);
                    }
                }
                m.line(format!("memcopy v{p}, v{q}, v{whole} align 8"));
            }
            2 => {
                let len = m.put(format!("iconst.i64 {}", size - 8));
                m.line(format!("memcopy v{p}, v{from}, v{len} align 8"));
                known.extend(few.iter().filter(|f| f.0 + f.1 <= size - 8));
            }
            _ => {
                m.line(format!("{} v{p}, v{from}, v{whole} align 8", ["memcopy", "memmove"][r.below(2)]));
                known.extend(&few);
            }
        }
        for _ in 0..r.below(3) {
            let to = [p, from][r.below(2)];
            let f = few[r.below(few.len())];
            if store(&mut m, r, to, f) && to == p {
                known.push(f);
            }
        }
        if r.below(8) == 0 {
            m.line(format!("memcopy v{from}, v{p}, v{whole} align 8"));
        }
        if r.below(12) == 0 {
            m.put(format!("call @look(v{p})"));
        }
        for _ in 0..r.below(8) {
            let Some(&(at, n)) = known.get(r.below(known.len().max(1))) else { break };
            let mut v = m.put(format!("load.i{} v{p} + {at} align {n}", n * 8));
            if n < 8 {
                v = m.put(format!("zext.i64 v{v}"));
            }
            let mixed = m.put(format!("mul v{all}, v{eight}"));
            let more = m.put(format!("add v{mixed}, v{one}"));
            all = m.put(format!("xor v{more}, v{v}"));
        }
    }
    let (next, end) = (m.put(format!("add v{turn}, v{one}")), m.put(format!("iconst.i64 {TURNS}")));
    let goes_on = m.put(format!("cmp.ult v{next}, v{end}"));
    writeln!(m.text, " br v{goes_on}, b1(v{next}, v{all}), b{block}\nb{block}:\n ret v{all}\n}}").unwrap();
    let mut s = Made { text: String::new(), next: 2 };
    writeln!(s.text, "func @start(v0: i64, v1: b1) -> i64, i64 export {{\n slot s0 {AREA} align 16\nb0:").unwrap();
    let area = s.put("slotaddr s0+0".into());
    for at in (0..AREA).step_by(8) {
        let v = s.put(format!("iconst.i64 {}", (at as i64 + 1).wrapping_mul(0x1357_9bdf_0246_8ace)));
        s.line(format!("store v{v}, v{area} + {at} align 8"));
    }
    let given = s.put(format!("call @f(v{area}, v0, v1)"));
    let seen = s.put(format!("load.i64 v{area} + {} align 8", 8 * r.below(size / 8)));
    s.line(format!("ret v{given}, v{seen}"));
    m.text + &s.text + "}\n"
}

#[test]
fn what_is_read_of_a_copied_record_is_what_stood_there_when_it_was_copied() {
    let setting = |name: &str, usual: u64| std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(usual);
    let (first, count) = (setting("DREAM_FUZZ_FIRST", 0), setting("DREAM_FUZZ", 1000));
    let promote = pass_named("promote").unwrap();
    let (mut in_parts, mut compared) = (0, 0);
    for seed in first..first + count {
        let text = lent(&mut Rng::new(seed));
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&m).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
        let (mut promoted, mut whole) = (m.clone(), m.clone());
        optimize_with(&mut promoted, &Opts { verify: true, ..Opts::default() }, &[promote]);
        optimize(&mut whole, &Opts { verify: true, ..Opts::default() });
        in_parts += !promoted.to_string().contains("mem") as u64;
        let f = m.find("start").unwrap();
        for flag in [false, true] {
            let run = |m| Machine::new(m).call(f, &[Val::i64(0x1122_3344_5566_7788 ^ seed as i64), Val::b1(flag)]);
            let before = run(&m);
            if matches!(before, Outcome::UndefinedBehaviour(_)) {
                continue;
            }
            for (after, what) in [(&promoted, "promote"), (&whole, "all passes")] {
                let same = matches!((&before, run(after)), (Outcome::Returned(a), Outcome::Returned(b)) if a.iter().zip(&b).all(|(a, b)| val_refines(a, b)));
                assert!(same, "seed {seed}, {what}: differs with {flag}\n{text}\n{after}");
            }
            compared += 1;
        }
    }
    assert!(in_parts * 4 > count && compared > count, "{in_parts} of {count} lose their copy, {compared} compared");
}

#[test]
fn a_long_record_of_which_two_fields_are_read_is_not_copied() {
    let text = "func @f(v0: ptr) -> i64 {
 slot s0 744 align 16
b0:
 v1 = slotaddr s0+0
 v2 = iconst.i64 744
 memcopy v1, v0, v2 align 8
 v3 = load.i64 v1 + 8 align 8
 v4 = load.i64 v1 + 640 align 8
 v5 = add v3, v4
 ret v5
}
";
    let mut m = parse_module(text).unwrap();
    optimize_with(&mut m, &Opts { verify: true, ..Opts::default() }, &[pass_named("promote").unwrap()]);
    let after = m.to_string();
    assert!(!after.contains("memcopy") && after.matches("load").count() == 2, "{after}");
}

#[test]
fn what_was_never_written_is_not_written_by_a_copy() {
    let text = "func @f(v0: ptr, v1: i64) {
 slot s0 48 align 16
 slot s1 48 align 16
b0:
 v2 = slotaddr s0+0
 v3 = slotaddr s1+0
 v4 = iconst.i64 48
 store v1, v2 + 8 align 8
 memcopy v3, v2, v4 align 8
 memcopy v0, v3, v4 align 8
 ret
}
";
    let mut m = parse_module(text).unwrap();
    optimize_with(&mut m, &Opts { verify: true, ..Opts::default() }, &[pass_named("promote").unwrap()]);
    let after = m.to_string();
    assert!(!after.contains("memcopy") && after.matches("store").count() == 1, "{after}");
}

fn short(r: &mut Rng) -> String {
    let size = 8 * (1 + r.below(8));
    let mut m = Made { text: String::new(), next: 4 };
    writeln!(m.text, "func @look(v0: ptr) -> i64 noinline {{\nb0:\n v1 = load.i8 v0 + 0 align 1\n v2 = zext.i64 v1\n ret v2\n}}").unwrap();
    writeln!(m.text, "func @f(v0: ptr, v1: i64, v2: i32, v3: b1) noinline {{\n slot s0 {size} align 16\nb0:").unwrap();
    let p = m.put("slotaddr s0+0".into());
    let narrow = [1, 2, 4].map(|n| m.put(format!("trunc.i{} v1", n * 8)));
    let vector = m.put("splat.i64x2 v1".into());
    let mut parts = vec![];
    let mut at = 0;
    while at < size {
        let n = [1, 2, 4, 4, 4, 8, 8, 16][r.below(8)];
        if at % n == 0 && at + n <= size {
            parts.push((at, n));
            at += n;
        }
    }
    for i in (1..parts.len()).rev() {
        if r.below(3) == 0 {
            parts.swap(i, r.below(i + 1));
        }
    }
    if r.below(5) == 0 {
        parts.remove(r.below(parts.len()));
    }
    if r.below(5) == 0 {
        parts.push((r.below(size / 4) * 4, 4));
    }
    let mut block = 1;
    for (at, n) in parts {
        let v = match n {
            1 => narrow[0],
            2 => narrow[1],
            4 => [narrow[2], 2][r.below(2)],
            8 => 1,
            _ => vector,
        };
        match r.below(12) {
            0 => {
                writeln!(m.text, " br v3, b{block}, b{}\nb{block}:\n store v{v}, v{p} + {at} align {}\n jump b{}\nb{}:", block + 1, n.min(8), block + 1, block + 1).unwrap();
                block += 2;
                continue;
            }
            1 => {
                writeln!(m.text, " br v3, b{block}, b{}\nb{}:\n v{} = call @look(v{p})\n ret\nb{block}:", block + 1, block + 1, m.next).unwrap();
                m.next += 1;
                block += 2;
            }
            2 => m.line(format!("store v{}, v0 + {} align 1", narrow[0], r.below(size))),
            _ => {}
        }
        m.line(format!("store v{v}, v{p} + {at} align {}", n.min(8)));
    }
    let from = if r.below(4) == 0 { r.below(size / 8) * 8 } else { 0 };
    let len = m.put(format!("iconst.i64 {}", if r.below(6) == 0 { 1 + r.below(size - from) } else { size - from }));
    let source = if from == 0 { p } else { m.put(format!("addr v{p} + {from}")) };
    let to = m.put("addr v0 + 8".into());
    m.line(format!("memcopy v{to}, v{source}, v{len} align {}", [1, 4, 8][r.below(3)]));
    m.put(format!("call @look(v{p})"));
    writeln!(m.text, " ret\n}}").unwrap();
    let area = size + 16;
    writeln!(m.text, "func @start(v0: i64, v1: i32, v2: b1, v3: i64) -> i64 export {{\n slot s0 {area} align 16\nb0:\n v4 = slotaddr s0+0\n v5 = iconst.i8 90\n v6 = iconst.i64 {area}\n memset v4, v5, v6 align 16\n call @f(v4, v0, v1, v2)\n v7 = addr v4 + v3 * 1 + 0\n v8 = load.i8 v7 + 0 align 1\n v9 = zext.i64 v8\n ret v9\n}}").unwrap();
    m.text
}

#[test]
fn a_short_record_written_in_parts_is_copied_in_these_parts() {
    let setting = |name: &str, usual: u64| std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(usual);
    let (first, count) = (setting("DREAM_FUZZ_FIRST", 0), setting("DREAM_FUZZ", 600));
    let pass = pass_named("copy-apiece").unwrap();
    let cpus = [CpuName::BASELINE, CpuName::ARMV8, CpuName::RV64GC, CpuName::RVA23, CpuName::WASM].map(CpuName::get);
    let (mut apiece, mut compared) = (0, 0);
    for seed in first..first + count {
        let text = short(&mut Rng::new(seed));
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&m).unwrap();
        let (mut alone, mut whole) = (m.clone(), m.clone());
        let cpu = cpus[seed as usize % cpus.len()];
        optimize_with(&mut alone, &Opts { verify: true, cpu, ..Opts::default() }, &[pass]);
        optimize(&mut whole, &Opts { verify: true, cpu, ..Opts::default() });
        apiece += !alone.to_string().contains("memcopy") as u64;
        let f = m.find("start").unwrap();
        let area: i64 = text.rsplit_once(" slot s0 ").unwrap().1.split(' ').next().unwrap().parse().unwrap();
        for (flag, at) in (0..2 * area).map(|k| (k >= area, k % area)) {
            let run = |m| Machine::new(m).call(f, &[Val::i64(0x1122_3344_5566_7788), Val::i32(0x99aa_bbccu32 as i32), Val::b1(flag), Val::i64(at)]);
            let before = run(&m);
            if matches!(before, Outcome::UndefinedBehaviour(_)) {
                continue;
            }
            for (after, what) in [(&alone, "copy-apiece"), (&whole, "all passes")] {
                let same = matches!((&before, run(after)), (Outcome::Returned(a), Outcome::Returned(b)) if a.iter().zip(&b).all(|(a, b)| val_refines(a, b)));
                assert!(same, "seed {seed}, {what}, {}: byte {at} differs with {flag}\n{text}\n{after}", cpu.name);
            }
            compared += 1;
        }
    }
    assert!(apiece * 4 > count && compared > count * 20, "{apiece} of {count} are copied in parts, {compared} bytes compared");
}
