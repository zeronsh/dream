use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{parse::parse_module, verify};
use dream_opt::{Opts, moves::JOIN_MOVES, optimize_with};
use std::fmt::Write;

const ROOM: usize = 48;

struct Text {
    text: String,
    next: usize,
}
impl Text {
    fn put(&mut self, op: String) -> usize {
        self.next += 1;
        writeln!(self.text, " v{} = {op}", self.next - 1).unwrap();
        self.next - 1
    }
}

fn moving(r: &mut Rng) -> String {
    let mut t = Text { text: format!("func @f(v0: i64, v1: b1, v2: b1) -> i64 {{\n slot s0 {ROOM} align 8\nb0:\n"), next: 3 };
    let place = t.put("slotaddr s0+0".into());
    let far = t.put(format!("addr v{place} + v0 * 8 + 0"));
    for k in 0..ROOM / 8 {
        let x = t.put(format!("iconst.i64 {}", (k as i64 + 3).wrapping_mul(0x0123_4567_89ab_cdef)));
        writeln!(t.text, " store v{x}, v{place} + {} align 8", k * 8).unwrap();
    }
    let layouts: [&[(&str, usize)]; 7] = [
        &[("i32", 4), ("i32", 4)],
        &[("i32", 4), ("f32", 4)],
        &[("i16", 2), ("i16", 2)],
        &[("i32", 4), ("i16", 2), ("i8", 1), ("i8", 1)],
        &[("i8", 1); 8],
        &[("i16", 2), ("i8", 1), ("i32", 4)],
        &[("i16", 2), ("i16", 2), ("i32", 4), ("i32", 4)],
    ];
    let layout = layouts[r.below(layouts.len())];
    let size: usize = layout.iter().map(|x| x.1).sum();
    let mut held: Vec<Vec<usize>> = vec![];
    let mut blocks = 1;
    for _ in 0..4 + r.below(12) {
        let base = if r.below(3) == 0 { far } else { place };
        let mut at = r.below(if base == far { ROOM / 2 } else { ROOM } - size + 1);
        match r.below(8) {
            0..3 => {
                let mut one = vec![];
                for (ty, n) in layout {
                    one.push(t.put(format!("load.{ty} v{base} + {at} align 1")));
                    at += n;
                    if r.below(24) == 0 {
                        writeln!(t.text, " store v{}, v{place} + {} align 1", one[0], r.below(ROOM - 4)).unwrap();
                    }
                }
                held.push(one);
            }
            3 if held.len() > 1 => {
                let (a, b) = (held[r.below(held.len())].clone(), held[r.below(held.len())].clone());
                let c = 1 + r.below(2);
                let odd = r.below(8) == 0;
                let asked = if r.below(2) == 0 { t.put(format!("cmp.ult v{}, v{}", a[0], b[0])) } else { c };
                let mut chosen = vec![];
                for (k, (ty, _)) in layout.iter().enumerate() {
                    let c = if odd && k == 1 { 3 - c } else { asked };
                    chosen.push(if *ty == "f32" && r.below(3) > 0 {
                        let (x, y) = (t.put(format!("bitcast.i32 v{}", a[k])), t.put(format!("bitcast.i32 v{}", b[k])));
                        let one = t.put(format!("select v{c}, v{x}, v{y}"));
                        t.put(format!("bitcast.f32 v{one}"))
                    } else {
                        t.put(format!("select v{c}, v{}, v{}", a[k], b[k]))
                    });
                }
                held.push(chosen);
            }
            4 => {
                writeln!(t.text, " br v{}, b{blocks}, b{}\nb{blocks}:", 1 + r.below(2), blocks + 1).unwrap();
                writeln!(t.text, " store v0, v{place} + {} align 8\n jump b{}\nb{}:", r.below(ROOM / 8) * 8, blocks + 1, blocks + 1).unwrap();
                blocks += 2;
            }
            _ if !held.is_empty() => {
                let mut one = held[held.len() - 1 - r.below(held.len().min(3))].clone();
                if r.below(8) == 0 {
                    let other = &held[r.below(held.len())];
                    let k = r.below(one.len());
                    one[k] = other[k];
                }
                for ((_, n), v) in layout.iter().zip(one) {
                    writeln!(t.text, " store v{v}, v{base} + {at} align 1").unwrap();
                    at += n;
                }
            }
            _ => {}
        }
    }
    let mut sum = 0;
    for k in 0..ROOM / 8 {
        let x = t.put(format!("load.i64 v{place} + {} align 8", k * 8));
        let c = t.put("iconst.i64 6364136223846793005".into());
        let m = t.put(format!("mul v{sum}, v{c}"));
        sum = t.put(format!("add v{m}, v{x}"));
    }
    write!(t.text, " ret v{sum}\n}}").unwrap();
    t.text
}

#[test]
fn what_moves_side_by_side_arrives_unchanged() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(4000);
    let mut joined = [0; 2];
    for seed in 0..count {
        let text = moving(&mut Rng::new(seed));
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&m).unwrap();
        let f = m.find("f").unwrap();
        for small in [true, false] {
            let mut after = m.clone();
            optimize_with(&mut after, &Opts { verify: true, small, ..Opts::default() }, &[JOIN_MOVES]);
            joined[small as usize] += (after.to_string().matches("store").count() < text.matches("store").count()) as u64;
            for (far, a, b) in [(0, false, true), (1, true, false), (2, true, true), (3, false, false)] {
                let run = |m| match Machine::new(m).call(f, &[Val::i64(far), Val::b1(a), Val::b1(b)]) {
                    Outcome::Returned(v) => v[0].w[0],
                    o => panic!("seed {seed}: {o:?}\n{text}"),
                };
                assert_eq!(run(&m), run(&after), "seed {seed}\n{text}\n{after}");
            }
        }
    }
    let [fast, small] = joined;
    assert!(small * 3 > count, "only {small} of {count} programs have moves to join");
    assert!(fast * 4 > count && fast < small, "{fast} of {count} programs have moves that are joined for speed, {small} for size");
}

const EXCHANGED: &str = "func @f(v0: ptr nonnull) -> i64 {
b0:
  v1 = load.f32 v0 + 0 align 4
  v2 = load.i32 v0 + 4 align 4
  v3 = load.f32 v0 + 8 align 4
  v4 = load.i32 v0 + 12 align 4
  v5 = bitcast.i32 v1
  v6 = bitcast.i32 v3
  v7 = cmp.slt v6, v5
  v8 = select v7, v6, v5
  v9 = select v7, v5, v6
  v10 = bitcast.f32 v8
  v11 = bitcast.f32 v9
  v12 = select v7, v4, v2
  v13 = select v7, v2, v4
  store v10, v0 + 0 align 4
  store v12, v0 + 4 align 4
  store v11, v0 + 8 align 4
  store v13, v0 + 12 align 4
  v14 = iconst.i64 0
  ret v14
}";

#[test]
fn records_that_change_places_do_so_as_a_whole() {
    let mut m = parse_module(EXCHANGED).unwrap();
    optimize_with(&mut m, &Opts { verify: true, ..Opts::default() }, &[JOIN_MOVES, dream_opt::dce::DCE]);
    let text = m.to_string();
    assert_eq!((text.matches("store").count(), text.matches("select").count(), text.matches("load.i64").count()), (2, 2, 2), "{text}");
}
