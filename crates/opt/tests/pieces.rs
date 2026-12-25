use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{parse::parse_module, verify};
use dream_opt::{Opts, optimize_with, pieces::JOIN_CONSTANTS, pieces::JOIN_PIECES, pieces::JOIN_ZEROS};
use std::fmt::Write;

const ROOM: usize = 40;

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
    fn one_step(&mut self, r: &mut Rng, (v, size): (usize, usize)) -> (usize, usize) {
        let ty = format!("i{}", size * 8);
        let by = r.below(size) * 8 + if r.below(12) == 0 { 4 } else { 0 };
        match r.below(8) {
            0 if size < 8 => (self.put(format!("{}.i{} v{v}", ["zext", "sext"][r.below(2)], size * 16)), size * 2),
            1 if size > 1 => (self.put(format!("trunc.i{} v{v}", size * 4)), size / 2),
            2 if size > 1 => (self.put(format!("bswap v{v}")), size),
            3 => {
                let mask = (0..size).fold(0u64, |m, k| m | [0u64, 0xff, 0xff, 0xf0][r.below(4)] << (8 * k));
                let mask = ((mask << (64 - 8 * size)) as i64) >> (64 - 8 * size);
                let c = self.put(format!("iconst.{ty} {mask}"));
                (self.put(format!("and v{v}, v{c}")), size)
            }
            _ => {
                let c = self.put(format!("iconst.{ty} {by}"));
                (self.put(format!("{} v{v}, v{c}", ["lshr", "ashr", "shl"][r.below(3)])), size)
            }
        }
    }
    fn piece(&mut self, (v, size): (usize, usize), at: usize, part: usize) -> usize {
        let mut v = v;
        if at > 0 {
            let c = self.put(format!("iconst.i{} {}", size * 8, at * 8));
            v = self.put(format!("lshr v{v}, v{c}"));
        }
        if part < size { self.put(format!("trunc.i{} v{v}", part * 8)) } else { v }
    }
}

fn clearing(r: &mut Rng) -> String {
    let mut t = Text { text: format!("func @f(v0: i64, v1: i64, v2: i32, v3: i16) -> i64 small {{\n slot s0 {ROOM} align 8\nb0:\n"), next: 4 };
    let place = t.put("slotaddr s0+0".into());
    let far = t.put(format!("addr v{place} + v0 * 4 + 0"));
    for k in 0..ROOM / 8 {
        let x = t.put(format!("iconst.i64 {}", (k as i64 + 3).wrapping_mul(0x0123_4567_89ab_cdef)));
        writeln!(t.text, " store v{x}, v{place} + {} align 8", k * 8).unwrap();
        writeln!(t.text, " v{} = load.i8 v{place} + 0 align 1", t.next).unwrap();
        t.next += 1;
    }
    for _ in 0..1 + r.below(4) {
        let base = if r.below(3) == 0 { far } else { place };
        let end = if base == far { ROOM / 2 } else { ROOM };
        let mut stores = vec![];
        let mut at = r.below(3) * 4;
        while at < end {
            let size = [8, 8, 4, 2, 1][r.below(5)].min(1 << (end - at).trailing_zeros().min(3));
            let v = match r.below(12) {
                0 if size == 8 => 1,
                1 if size == 4 => 2,
                2 if size == 2 => 3,
                3 => t.put(format!("iconst.i{} {}", size * 8, 1 + r.below(99))),
                _ => t.put(format!("iconst.i{} 0", size * 8)),
            };
            if r.below(16) != 0 {
                stores.push((v, at));
            }
            at += size;
        }
        for k in (1..stores.len()).rev().filter(|_| r.below(2) == 0).collect::<Vec<_>>() {
            stores.swap(k, r.below(k + 1));
        }
        for (v, at) in stores {
            writeln!(t.text, " store v{v}, v{base} + {at} align 1").unwrap();
            if r.below(24) == 0 {
                let x = t.put(format!("load.i64 v{place} + {} align 1", r.below(ROOM - 8)));
                writeln!(t.text, " store v{x}, v{place} + {} align 1", r.below(ROOM - 8)).unwrap();
            }
        }
    }
    ending(t)
}

fn cutting(r: &mut Rng) -> String {
    let mut t = Text { text: format!("func @f(v0: i64, v1: i64, v2: i32, v3: i16) -> i64 {{\n slot s0 {ROOM} align 8\nb0:\n"), next: 4 };
    let place = t.put("slotaddr s0+0".into());
    let far = t.put(format!("addr v{place} + v0 * 4 + 0"));
    for k in 0..ROOM / 8 {
        let x = t.put(format!("iconst.i64 {}", (k as i64 + 3).wrapping_mul(0x0123_4567_89ab_cdef)));
        writeln!(t.text, " store v{x}, v{place} + {} align 8", k * 8).unwrap();
    }
    let mut words = vec![(1, 8), (2, 4), (3, 2)];
    for _ in 0..3 + r.below(8) {
        for _ in 0..r.below(3) {
            let w = words[r.below(words.len())];
            words.push(t.one_step(r, w));
        }
        let word = words[words.len() - 1 - r.below(words.len().min(4))];
        let base = if r.below(3) == 0 { far } else { place };
        let part = 1 << r.below(word.1.trailing_zeros() as usize + 1);
        let turned = part == 1 && r.below(2) == 0;
        let start = r.below(if base == far { ROOM / 2 } else { ROOM } - 8);
        let mut stores = vec![];
        for k in 0..word.1 / part {
            let from = if turned { word.1 / part - 1 - k } else { k };
            let mut v = t.piece(word, from * part, part);
            if r.below(16) == 0 {
                v = t.put(format!("iconst.i{} {}", part * 8, r.below(2) * 77));
            }
            stores.push((v, start + k * part + (r.below(40) == 0) as usize));
        }
        while start + (stores.len() + 1) * part < ROOM / 2 && r.below(3) == 0 {
            let v = t.put(format!("iconst.i{} {}", part * 8, [0, 0, 5][r.below(3)]));
            stores.push((v, start + stores.len() * part));
        }
        if r.below(3) == 0 {
            for k in (1..stores.len()).rev() {
                stores.swap(k, r.below(k + 1));
            }
        }
        for (v, at) in stores {
            writeln!(t.text, " store v{v}, v{base} + {at} align 1").unwrap();
            if r.below(40) == 0 {
                let x = t.put(format!("load.i8 v{place} + {} align 1", r.below(ROOM)));
                words.push((x, 1));
            }
        }
    }
    ending(t)
}

fn ending(mut t: Text) -> String {
    let place = 4;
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

fn arrive(make: fn(&mut Rng) -> String, passes: &[dream_opt::Pass]) {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(4000);
    let mut joined = 0;
    for seed in 0..count {
        let text = make(&mut Rng::new(seed));
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&m).unwrap_or_else(|e| panic!("{e}\n{text}"));
        let f = m.find("f").unwrap();
        let mut better = false;
        for pass in passes {
            let mut after = m.clone();
            optimize_with(&mut after, &Opts { verify: true, ..Opts::default() }, &[*pass]);
            better |= after.to_string().matches("store").count() < text.matches("store").count();
            for (far, a, b, c) in [(0, 0x1122_3344_5566_7788, 0x99aa_bbcc_u32 as i32, 0x7def), (1, -0x0f1e_2d3c_4b5a_6978, 0x1234_5678, -2), (2, 0x80, -0x7f80, 0x80)] {
                let run = |m| match Machine::new(m).call(f, &[Val::i64(far), Val::i64(a), Val::i32(b), Val::i16(c)]) {
                    Outcome::Returned(v) => v[0].w[0],
                    o => panic!("seed {seed}: {o:?}\n{text}"),
                };
                assert_eq!(run(&m), run(&after), "seed {seed}\n{text}\n{after}");
            }
        }
        joined += better as u64;
    }
    assert!(joined * 2 > count, "only {joined} of {count} programs have something to join");
}

#[test]
fn pieces_of_a_word_arrive_where_they_were_stored() {
    arrive(cutting, &[JOIN_PIECES, JOIN_CONSTANTS]);
}

#[test]
fn rows_of_zeros_arrive_where_they_were_stored() {
    arrive(clearing, &[JOIN_ZEROS]);
}

#[test]
fn a_word_across_the_end_of_all_offsets_stays_behind_the_bytes_it_covers() {
    let text = "func @f(v0: i64, v1: i32) -> i64 export {
  slot s0 16 align 8
b0:
  v2 = slotaddr s0+0
  v3 = iconst.i64 0
  store v3, v2 + 0 align 8
  store v3, v2 + 8 align 8
  v4 = iconst.i64 9223372036854775800
  v5 = add v0, v4
  v6 = addr v2 + v5 * 1 + 0
  v7 = iconst.i8 17
  v8 = iconst.i8 34
  store v7, v6 + 8 align 1
  store v8, v6 + 9 align 1
  store v1, v6 + 6 align 1
  v9 = load.i64 v2 + 6 align 1
  ret v9
}
";
    let m = parse_module(text).unwrap();
    verify::module(&m).unwrap();
    let f = m.find("f").unwrap();
    for pass in [JOIN_PIECES, JOIN_CONSTANTS, JOIN_ZEROS] {
        let mut after = m.clone();
        optimize_with(&mut after, &Opts { verify: true, ..Opts::default() }, &[pass]);
        for m in [&m, &after] {
            match Machine::new(m).call(f, &[Val::i64(i64::MIN + 8), Val::i32(0x5566_7788)]) {
                Outcome::Returned(v) => assert_eq!(v[0].w[0], 0x5566_7788, "{m}"),
                o => panic!("{o:?}\n{m}"),
            }
        }
    }
}
