use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{parse::parse_module, verify};
use dream_opt::{Opts, fields::JOIN_FIELDS, optimize_with};
use std::fmt::Write;

fn chain(r: &mut Rng) -> String {
    let size = 12 + r.below(29);
    let mut text = format!("func @f(v0: i64, v1: i8, v2: i8) -> i64 {{\n slot s0 {size} align 8\n slot s1 {size} align 8\nb0:\n");
    let mut next = 3;
    let mut put = |text: &mut String, op: String| {
        next += 1;
        writeln!(text, " v{} = {op}", next - 1).unwrap();
        next - 1
    };
    let (p, q) = (put(&mut text, "slotaddr s0+0".into()), put(&mut text, "slotaddr s1+0".into()));
    let (fill, all, one) = (put(&mut text, "iconst.i8 7".into()), put(&mut text, format!("iconst.i64 {size}")), put(&mut text, "iconst.i64 1".into()));
    writeln!(text, " memset v{p}, v{fill}, v{all} align 1\n memset v{q}, v{fill}, v{all} align 1").unwrap();
    let (x, y) = (put(&mut text, format!("addr v{p} + v0 * 1 + 0")), put(&mut text, format!("addr v{q} + v0 * 1 + 0")));
    writeln!(text, " store v1, v{x} + 0 align 1\n store v2, v{y} + 0 align 1").unwrap();
    if r.below(4) != 0 {
        let valid = if r.below(3) == 0 { 1 + r.below(size) } else { size };
        writeln!(text, " valid v{p}, v{one} * {valid}\n valid v{q}, v{one} * {}", if r.below(6) == 0 { valid.div_ceil(2) } else { valid }).unwrap();
    }
    let mut fields = vec![];
    let mut at = r.below(3) * 4;
    let end = if r.below(4) == 0 { size + 4 } else { size };
    while fields.len() < 12 {
        let n = [1, 1, 1, 2, 2, 4, 4, 8, 8, 12][r.below(10)];
        if at + n > end {
            break;
        }
        fields.push((at, n));
        at += n + (r.below(12) == 0) as usize * 4;
    }
    if r.below(2) == 0 {
        for i in (1..fields.len()).rev() {
            fields.swap(i, r.below(i + 1));
        }
    }
    if fields.is_empty() {
        fields.push((0, 4));
    }
    let (count, out) = (fields.len(), fields.len() + 1);
    writeln!(text, " jump b1").unwrap();
    for (k, (at, n)) in fields.into_iter().enumerate() {
        writeln!(text, "b{}:", k + 1).unwrap();
        if r.below(16) == 0 {
            writeln!(text, " store v{fill}, v{} + {} align 1", [p, q][r.below(2)], r.below(size)).unwrap();
        }
        let sides = if r.below(4) == 0 { [q, p] } else { [p, q] };
        let (c, turned) = if n <= 8 {
            let [a, b] = sides.map(|s| put(&mut text, format!("load.i{} v{s} + {at} align 1", n * 8)));
            let turned = r.below(4) == 0;
            (put(&mut text, format!("cmp.{} v{a}, v{b}", if turned { "ne" } else { "eq" })), turned)
        } else {
            let [a, b] = sides.map(|s| put(&mut text, format!("addr v{s} + {at}")));
            let n = put(&mut text, format!("iconst.i64 {n}"));
            (put(&mut text, format!("memeq v{a}, v{b}, v{n}")), false)
        };
        let (same, other) = (format!("b{}", k + 2), if r.below(10) == 0 { format!("b{}(v{all})", count + 2) } else { format!("b{}", count + 3) });
        writeln!(text, " br v{c}, {}, {}", if turned { &other } else { &same }, if turned { &same } else { &other }).unwrap();
    }
    let last = put(&mut text, String::from("iconst.i64 -1")) + 1;
    let head = text.rfind(" v").unwrap();
    text.insert_str(head, &format!("b{out}:\n"));
    write!(text, " jump b{}(v{})\nb{}(v{last}: i64):\n ret v{last}\nb{}:\n jump b{}(v{one})\n}}", count + 2, last - 1, count + 2, count + 3, count + 2).unwrap();
    text
}

#[test]
fn fields_compared_at_once_are_equal_when_each_of_them_is() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(3000);
    let (mut joined, mut compared) = (0, 0);
    for seed in 0..count {
        let text = chain(&mut Rng::new(seed));
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&m).unwrap();
        let mut after = m.clone();
        optimize_with(&mut after, &Opts { verify: true, ..Opts::default() }, &[JOIN_FIELDS]);
        if after.to_string() == m.to_string() {
            continue;
        }
        joined += 1;
        let f = m.find("f").unwrap();
        for at in 0..40 {
            for (a, b) in [(7, 7), (7, 8), (9, 7), (3, 3)] {
                let run = |m| Machine::new(m).call(f, &[Val::i64(at), Val::i8(a), Val::i8(b)]);
                let same = match (run(&m), run(&after)) {
                    (Outcome::UndefinedBehaviour(_), _) => continue,
                    (Outcome::Returned(a), Outcome::Returned(b)) => a == b,
                    _ => false,
                };
                assert!(same, "seed {seed}, a difference at {at}: {a} and {b}\n{text}\n{after}");
                compared += 1;
            }
        }
    }
    assert!(joined * 4 > count && compared > joined * 20, "only {joined} of {count} were joined, {compared} runs compared");
}
