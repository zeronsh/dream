use dream_cpu::Cpu;
use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{Module, parse::parse_module, verify};
use std::fmt::Write;

const ROOM: usize = 4096;
const CPUS: [&str; 4] = ["znver4", "znver5", "cascadelake", "x86-64-v3"];
const KINDS: [(&str, &str, usize); 5] = [("i8", "i16", 1), ("i16", "i32", 2), ("i32", "i64", 4), ("i8", "i32", 1), ("i16", "i64", 2)];

fn summed(r: &mut Rng) -> (String, usize) {
    let (small, big, size) = KINDS[r.below(KINDS.len())];
    let mut t = format!("func @f(v0: ptr nonnull, v1: ptr nonnull, v2: i64, v3: {small}) -> {big} {{\nb0:\n  v4 = iconst.i64 0\n  v5 = iconst.i64 1\n  v6 = iconst.{big} {}\n", r.below(9));
    for k in 0..6 {
        writeln!(t, "  v{} = iconst.{small} {}", 10 + k, [1, 2, 5, 31, 100, 127][k]).unwrap();
    }
    writeln!(t, "  jump b1(v4, v6)\nb1(v20: i64, v21: {big}):").unwrap();
    let slowly = r.below(3) == 0;
    if slowly {
        writeln!(t, "  v18 = iconst.i64 {}\n  v19 = lshr v20, v18", 3 + r.below(4)).unwrap();
    }
    let at = if slowly { 19 } else { 20 };
    writeln!(t, "  v22 = addr v0 + v20 * {size} + 0\n  v23 = load.{small} v22 + 0 align {size}\n  v24 = addr v1 + v{at} * {size} + 0\n  v25 = load.{small} v24 + 0 align {size}").unwrap();
    let mut next = 30;
    let mut of = |t: &mut String, op: String| {
        writeln!(t, "  v{next} = {op}").unwrap();
        next += 1;
        next - 1
    };
    let mut last = 23;
    for _ in 0..r.below(4) {
        let other = [3, 25, 10 + r.below(6), last][r.below(4)];
        let op = ["and", "or", "xor", "add", "sub", "umin", "smax"][r.below(7)];
        last = match r.below(4) {
            0 if small == "i32" => of(&mut t, format!("clz v{last}")),
            _ => of(&mut t, format!("{op} v{last}, v{other}")),
        };
    }
    let extend = ["zext", "sext"][r.below(2)];
    let term = of(&mut t, format!("{extend}.{big} v{last}"));
    let chosen = if r.below(2) == 0 {
        let of_one = [last, 23, 25][r.below(3)];
        let bit = of(&mut t, format!("and v{of_one}, v10"));
        let zero = of(&mut t, format!("iconst.{small} 0"));
        let cc = ["eq", "ne", "slt", "ult"][r.below(4)];
        let test = if cc.len() == 2 { of(&mut t, format!("cmp.{cc} v{bit}, v{zero}")) } else { of(&mut t, format!("cmp.{cc} v{of_one}, v{}", [3, 14][r.below(2)])) };
        let none = of(&mut t, format!("iconst.{big} 0"));
        of(&mut t, format!("select v{test}, v{term}, v{none}"))
    } else {
        term
    };
    let sum = of(&mut t, format!("add v21, v{chosen}"));
    let also = if r.below(5) == 0 { of(&mut t, format!("sext.{big} v23")) } else { sum };
    let sum = if also == sum { sum } else { of(&mut t, format!("xor v{sum}, v{also}")) };
    let after = of(&mut t, "add v20, v5".into());
    let again = of(&mut t, format!("cmp.ult v{after}, v2"));
    write!(t, "  br v{again}, b1(v{after}, v{sum}), b2\nb2:\n  ret v{sum}\n}}").unwrap();
    (t, size)
}

fn wide(m: &Module, name: &str) -> Module {
    let id = m.find("f").unwrap();
    let mut after = m.clone();
    let mut f = after.bodies[id].take().unwrap();
    dream_opt::loops::optimize_for(&mut f, m, Cpu::named(name).unwrap());
    f.compact();
    verify::function(m, &f).unwrap_or_else(|e| panic!("{name}: {e}\n{m}"));
    after.bodies[id] = Some(f);
    after
}

fn run(m: &Module, turns: usize, size: usize, seed: u64) -> Vec<Val> {
    let r = &mut Rng::new(seed);
    let data: Vec<u8> = (0..ROOM).map(|_| r.below(256) as u8).collect();
    let mut k = Machine::new(m);
    let [p, q] = [0, 1].map(|half| k.buffer(&data[half * ROOM / 2..][..turns * size], 64).unwrap());
    let known = match size {
        1 => Val::i8(r.below(256) as i8),
        2 => Val::i16(r.below(65536) as i16),
        _ => Val::i32(r.below(1 << 30) as i32),
    };
    match k.call(m.find("f").unwrap(), &[p, q, Val::i64(turns as i64), known]) {
        Outcome::Returned(v) => v,
        o => panic!("{o:?}\n{m}"),
    }
}

#[test]
fn numbers_that_are_widened_are_the_same_however_they_are_split() {
    let setting = |name: &str, usual: u64| std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(usual);
    let (first, count) = (setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 400));
    for seed in first..first + count {
        let (text, size) = summed(&mut Rng::new(seed));
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&m).unwrap();
        for name in CPUS {
            let after = wide(&m, name);
            for turns in [1, 33, 130, 256, 509] {
                assert!(run(&m, turns, size, seed) == run(&after, turns, size, seed), "seed {seed}, {turns} turns, {name}\n{text}\n{after}");
            }
        }
    }
}

const ZEROS: &str = "func @f(v0: ptr nonnull, v1: i64) -> i64 {
b0:
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jump b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = addr v0 + v4 * 4 + 0
  v7 = load.i32 v6 + 0 align 4
  v8 = clz v7
  v9 = zext.i64 v8
  v10 = add v5, v9
  v11 = add v4, v3
  v12 = cmp.ult v11, v1
  br v12, b1(v11, v10), b2
b2:
  ret v10
}";

#[test]
fn a_result_that_is_widened_is_made_in_halves_where_512_bits_are_two_of_256() {
    let m = parse_module(ZEROS).unwrap();
    let taken_apart = |name: &str| {
        let text = wide(&m, name).to_string();
        let turn = text.split("\nb").filter(|b| b.contains("clz")).max_by_key(|b| b.matches("clz").count()).unwrap().to_string();
        (turn.matches("clz").count(), turn.contains("shuffle"))
    };
    let (halves, whole) = (taken_apart("znver4"), taken_apart("cascadelake"));
    assert!(halves.0 >= 4 && !halves.1, "{halves:?}\n{}", wide(&m, "znver4"));
    assert!(whole.1, "{whole:?}\n{}", wide(&m, "cascadelake"));
}
