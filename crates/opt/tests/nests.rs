use dream_cpu::Cpu;
use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{Module, parse::parse_module, verify};
use dream_opt::{Opts, loops, optimize_with};
use std::fmt::Write;

const ROOM: i64 = 4096;

struct Cell {
    base: i64,
    steps: [i64; 4],
}

fn reach(steps: &[i64; 4], most: &[i64; 4]) -> (i64, i64) {
    let each = steps.iter().zip(most).map(|(s, m)| s * m);
    (each.clone().map(|x| x.min(0)).sum(), each.map(|x| x.max(0)).sum())
}

fn place(r: &mut Rng, size: i64, most: &[i64; 4], before: &[Cell]) -> Cell {
    loop {
        let inner = [size, size, size, 0, 0, -size, 2 * size][r.below(7)];
        let mut outer = || [0, size, size, 2 * size, 17 * size, 34 * size, -9 * size][r.below(7)];
        let steps = [outer(), outer(), inner, if outer() == size { size } else { 0 }];
        let (low, high) = reach(&steps, most);
        let near = [-2 * size, -size, -size, 0, 0, 0, size, 5 * size][r.below(8)];
        let base = match before.len() {
            0 => r.below((ROOM / size) as usize) as i64 * size,
            n => {
                let other = &before[r.below(n)];
                let (from, to) = reach(&other.steps, most);
                match r.below(4) {
                    0 => r.below((ROOM / size) as usize) as i64 * size,
                    1 => other.base + from - size - near - high,
                    _ => other.base + to + size + near - low,
                }
            }
        };
        if base + low >= 0 && base + high + size <= ROOM {
            return Cell { base, steps };
        }
    }
}

fn nest(r: &mut Rng) -> (String, i64) {
    let size = [1, 2, 4, 4, 8, 8][r.below(6)];
    let ty = format!("i{}", size * 8);
    let turns = [1 + r.below(5) as i64, 1 + r.below(8) as i64, 4 + r.below(37) as i64];
    let asked = r.below(3) == 0;
    let most = [turns[0] - 1, turns[1] - 1, turns[2] - 1, 7];
    let mut cells = vec![];
    for _ in 0..2 + r.below(3) {
        cells.push(place(r, size, &most, &cells));
    }
    let mut t = format!("func @f(v0: ptr nonnull, v1: i64) -> i64 {{\nb0:\n v2 = iconst.i64 0\n v3 = iconst.i64 1\n v4 = iconst.i64 7\n v5 = and v1, v4\n v6 = iconst.i64 {}\n v7 = iconst.i64 {}\n v8 = iconst.i64 {}\n v9 = trunc.{ty} v1\n", turns[0], turns[1], turns[2]);
    if size == 8 {
        t = t.replace("trunc.i64 v1", "add v1, v3");
    }
    let limit = if asked { "v12" } else { "v8" };
    writeln!(t, " v10 = lshr v1, v4\n v11 = urem v10, v8\n v12 = add v11, v3\n jump b1(v2, v2)\nb1(v20: i64, v23: i64):\n jump b2(v2, v23)\nb2(v21: i64, v24: i64):\n jump b3(v2, v24)\nb3(v22: i64, v25: i64):").unwrap();
    let mut next = 100;
    let mut put = |t: &mut String, op: String| {
        writeln!(t, " v{next} = {op}").unwrap();
        next += 1;
        next - 1
    };
    let mut held = vec![9];
    for k in 0..cells.len() + r.below(3) {
        let c = &cells[if k < cells.len() { k } else { r.below(cells.len()) }];
        let mut at = put(&mut t, format!("iconst.i64 {}", c.base));
        for (v, step) in [20, 21, 22, 5].into_iter().zip(c.steps).filter(|x| x.1 != 0) {
            let by = put(&mut t, format!("iconst.i64 {step}"));
            let far = put(&mut t, format!("mul v{v}, v{by}"));
            at = put(&mut t, format!("add v{at}, v{far}"));
        }
        let to = put(&mut t, format!("addr v0 + v{at} * 1 + 0"));
        let kind = r.below(5);
        if kind > 0 {
            held.push(put(&mut t, format!("load.{ty} v{to} + 0 align {size}")));
        }
        if kind == 1 {
            continue;
        }
        let (a, b) = (held[held.len() - 1], held[r.below(held.len())]);
        let op = ["add", "xor", "or", "and", "sub"][r.below(5)];
        let made = put(&mut t, format!("{op} v{a}, v{b}"));
        writeln!(t, " store v{made}, v{to} + 0 align {size}").unwrap();
        held.push(made);
    }
    let last = held[held.len() - 1];
    let whole = if size == 8 { put(&mut t, format!("add v{last}, v2")) } else { put(&mut t, format!("zext.i64 v{last}")) };
    let sum = put(&mut t, format!("add v25, v{whole}"));
    writeln!(t, " v30 = add v22, v3\n v31 = cmp.ult v30, {limit}\n br v31, b3(v30, v{sum}), b4\nb4:\n v32 = add v21, v3\n v33 = cmp.ult v32, v7\n br v33, b2(v32, v{sum}), b5\nb5:\n v34 = add v20, v3\n v35 = cmp.ult v34, v6\n br v35, b1(v34, v{sum}), b6\nb6:\n ret v{sum}\n}}").unwrap();
    (t, size)
}

fn run(m: &Module, given: i64, seed: u64) -> (Vec<Val>, (Vec<u8>, Vec<u8>)) {
    let mut r = Rng::new(seed ^ 77);
    let data: Vec<u8> = (0..ROOM).map(|_| r.below(256) as u8).collect();
    let mut machine = Machine::new(m);
    let p = machine.buffer(&data, 64).unwrap();
    match machine.call(m.find("f").unwrap(), &[p, Val::i64(given)]) {
        Outcome::Returned(v) => (v, machine.read(p, ROOM as u64).unwrap()),
        o => panic!("{o:?}\n{m}"),
    }
}

#[test]
fn places_that_ranges_keep_apart_never_meet() {
    let setting = |name: &str, usual: u64| std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(usual);
    let (first, count) = (setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 1500));
    let mut wide = 0;
    for seed in first..first + count {
        let r = &mut Rng::new(seed);
        let (text, _) = nest(r);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&m).unwrap();
        let given: Vec<i64> = (0..3).map(|_| r.below(1 << 16) as i64).collect();
        let before: Vec<_> = given.iter().map(|x| run(&m, *x, seed)).collect();
        for cpu in ["x86-64-v3", "znver5"] {
            let mut after = m.clone();
            optimize_with(&mut after, &Opts { verify: true, cpu: Cpu::named(cpu).unwrap(), ..Opts::default() }, &[loops::EARLY, loops::MAIN]);
            wide += after.bodies[after.find("f").unwrap()].as_ref().unwrap().values.iter().any(|v| v.ty.is_vector()) as u64;
            for (x, before) in given.iter().zip(&before) {
                assert!(run(&after, *x, seed) == *before, "seed {seed}, {x}, {cpu}\n{text}\n{after}");
            }
        }
    }
    assert!(wide * 4 > count, "only {wide} of {} are done in vectors", 2 * count);
}

const COLUMNS: &str = "func @f(v0: ptr nonnull, v1: i64) -> i64 {
b0:
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  v4 = iconst.i64 32
  jump b1(v2)
b1(v5: i64):
  jump b2(v2)
b2(v6: i64):
  v7 = addr v0 + v5 * 8 + 0
  v8 = load.i64 v7 + 0 align 8
  v9 = xor v8, v6
  store v9, v7 + 0 align 8
  v10 = addr v0 + v6 * 8 + 0
  v11 = load.i64 v10 + 256 align 8
  v12 = or v11, v1
  store v12, v10 + 256 align 8
  v13 = add v6, v3
  v14 = cmp.ult v13, v4
  br v14, b2(v13), b3
b3:
  v15 = add v5, v3
  v16 = cmp.ult v15, v4
  br v16, b1(v15), b4
b4:
  ret v2
}";

#[test]
fn what_one_column_adds_up_is_kept_while_another_is_written() {
    let wide = |text: &str| {
        let mut m = parse_module(text).unwrap();
        optimize_with(&mut m, &Opts { verify: true, ..Opts::default() }, &[loops::EARLY, loops::MAIN]);
        m.bodies[m.find("f").unwrap()].as_ref().unwrap().values.iter().any(|v| v.ty.is_vector())
    };
    assert!(wide(COLUMNS) && !wide(&COLUMNS.replace("+ 256", "+ 248")));
}
