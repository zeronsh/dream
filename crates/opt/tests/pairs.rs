use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{parse::parse_module, verify};
use dream_opt::{Opts, optimize_with, pack::PACK};
use std::fmt::Write;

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

fn turning(r: &mut Rng) -> (String, &'static str) {
    let (ty, lanes) = [("f64", 2), ("f64", 2), ("f32", 4)][r.below(3)];
    let size = if ty == "f64" { 8 } else { 4 };
    let groups = 1 + r.below(4);
    let count = groups * lanes;
    let mut t = Text { text: format!("func @f(v0: i64, v1: {ty}, v2: {ty}) -> {ty} {{\n slot s0 64 align 16\nb0:\n"), next: 3 };
    let place = t.put("slotaddr s0+0".into());
    let mut at_first = vec![];
    for k in 0..count.max(64 / size) {
        let x = r.below(9) as f64 + 0.5;
        let c = t.put(format!("fconst.{ty} {:#x}", if size == 8 { x.to_bits() } else { (x as f32).to_bits() as u64 }));
        let v = match r.below(4) {
            0 => c,
            1 => 1 + r.below(2),
            _ => t.put(format!("fadd v{}, v{c}", 1 + r.below(2))),
        };
        if k * size < 64 {
            writeln!(t.text, " store v{v}, v{place} + {} align {size}", k * size).unwrap();
        }
        at_first.push(v);
    }
    let first: Vec<String> = at_first[..count].iter().map(|v| format!("v{v}")).collect();
    let zero = t.put("iconst.i64 0".into());
    writeln!(t.text, " jump b1(v{zero}, {})", first.join(", ")).unwrap();
    let turn = t.next;
    let params: Vec<usize> = (turn + 1..turn + 1 + count).collect();
    t.next += 1 + count;
    writeln!(t.text, "b1(v{turn}: i64, {}):", params.iter().map(|p| format!("v{p}: {ty}")).collect::<Vec<_>>().join(", ")).unwrap();
    let mut order: Vec<usize> = (0..count).collect();
    if r.below(3) == 0 {
        order.rotate_left(1 + r.below(count - 1));
    }
    let mut packs: Vec<Vec<usize>> = order.chunks(lanes).map(|c| c.iter().map(|k| params[*k]).collect()).collect();
    let mut all = params.clone();
    let steps = if r.below(3) == 0 { 60 } else { 2 + r.below(12) };
    for _ in 0..steps {
        let one = |r: &mut Rng, all: &[usize]| vec![all[all.len() - 1 - r.below(all.len().min(30))]; lanes];
        let a = packs[packs.len() - 1 - r.below(packs.len().min(groups * 2))].clone();
        let b = if r.below(3) == 0 { one(r, &all) } else { packs[r.below(packs.len())].clone() };
        let op = ["fadd", "fsub", "fmul", "fmul", "fdiv", "fsqrt", "load", "store"][r.below(8)];
        let from = (r.below(64 / size / lanes + 1) * lanes).min(64 / size - lanes);
        let mut made = vec![];
        for n in 0..lanes {
            let (mut x, mut y) = (a[n], b[n]);
            if r.below(4) == 0 {
                (x, y) = (y, x);
            }
            match op {
                "store" => writeln!(t.text, " store v{x}, v{place} + {} align {size}", (from + n) * size).unwrap(),
                "load" => made.push(t.put(format!("load.{ty} v{place} + {} align {size}", (from + n) * size))),
                "fsqrt" => {
                    let square = t.put(format!("fmul v{x}, v{x}"));
                    made.push(t.put(format!("fsqrt v{square}")));
                }
                _ => {
                    let odd = r.below(40) == 0;
                    made.push(t.put(format!("{} v{x}, v{y}", if odd { "fsub" } else { op })));
                }
            }
        }
        if made.len() == lanes {
            all.extend(&made);
            packs.push(made);
        }
    }
    let one = t.put("iconst.i64 1".into());
    let next = t.put(format!("add v{turn}, v{one}"));
    let more = t.put(format!("cmp.slt v{next}, v0"));
    let mut again = vec![0; count];
    let mut last: Vec<Vec<usize>> = packs.iter().rev().take(groups).cloned().collect();
    last.resize(groups, packs[0].clone());
    for (k, v) in order.iter().zip(last.concat()) {
        again[*k] = v;
    }
    let args: Vec<String> = again.iter().map(|v| format!("v{v}")).collect();
    writeln!(t.text, " br v{more}, b1(v{next}, {}), b2\nb2:", args.join(", ")).unwrap();
    let mut sum = t.put(format!("load.{ty} v{place} + {} align {size}", r.below(64 / size) * size));
    for _ in 0..3 {
        let x = all[r.below(all.len())];
        sum = t.put(format!("fsub v{sum}, v{x}"));
    }
    write!(t.text, " ret v{sum}\n}}").unwrap();
    (t.text, ty)
}

#[test]
fn values_that_go_round_in_pairs_stay_what_they_are() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(1500);
    let mut packed = 0;
    for seed in 0..count {
        let (text, ty) = turning(&mut Rng::new(seed));
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&m).unwrap();
        let mut after = m.clone();
        optimize_with(&mut after, &Opts { verify: true, ..Opts::default() }, &[PACK]);
        packed += after.to_string().lines().any(|l| l.starts_with("b1(") && l.contains(&format!("{ty}x"))) as u64;
        let f = m.find("f").unwrap();
        for (turns, a, b) in [(1, 0.5, 2.0), (2, 1.25, -3.0), (5, 1.0, 1.0)] {
            let make = |x: f64| if ty == "f64" { Val::f64(x) } else { Val::f32(x as f32) };
            let run = |m| match Machine::new(m).call(f, &[Val::i64(turns), make(a), make(b)]) {
                Outcome::Returned(v) if ty == "f64" => f64::from_bits(v[0].w[0]),
                Outcome::Returned(v) => f32::from_bits(v[0].w[0] as u32) as f64,
                o => panic!("seed {seed}: {o:?}\n{text}"),
            };
            let (x, y) = (run(&m), run(&after));
            assert!(x.to_bits() == y.to_bits() || x.is_nan() && y.is_nan(), "seed {seed}: {x} {y}\n{text}\n{after}");
        }
    }
    assert!(packed * 5 > count, "only {packed} of {count} loops carry pairs");
}

#[test]
fn roots_are_taken_before_the_work_that_waits_for_them() {
    let mut t = Text { text: "func @f(v0: ptr, v1: f64) -> f64 {\nb0:\n".into(), next: 2 };
    let mut sum = 1;
    for k in 0..8 {
        let x = t.put(format!("load.f64 v0 + {} align 8", k * 24));
        let mut y = t.put(format!("fsqrt v{x}"));
        for _ in 0..30 {
            y = t.put(format!("fsub v{y}, v{x}"));
        }
        sum = t.put(format!("fsub v{sum}, v{y}"));
    }
    write!(t.text, " ret v{sum}\n}}").unwrap();
    let mut m = parse_module(&t.text).unwrap();
    optimize_with(&mut m, &Opts { verify: true, ..Opts::default() }, &[PACK]);
    let after = m.to_string();
    assert!(after.rfind("fsqrt").unwrap() < after.find("fsub").unwrap(), "{after}");
}
