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
