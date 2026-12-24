use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{parse::parse_module, verify};
use dream_opt::{Opts, memory::MEMORY, optimize_with};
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

const TESTS: [&str; 10] = ["eq", "ne", "ult", "ule", "ugt", "uge", "slt", "sle", "sgt", "sge"];

fn guarded(r: &mut Rng) -> String {
    let mut t = Text { text: "func @f(v0: i8, v1: i8, v2: i64) -> i64 {\n slot s0 1024 align 16\nb0:\n".into(), next: 3 };
    let base = t.put("slotaddr s0+256".into());
    let zero = t.put("iconst.i64 0".into());
    let start = t.put("slotaddr s0+0".into());
    let fill = t.put("iconst.i8 7".into());

    let all = t.put("iconst.i64 1024".into());
    writeln!(t.text, " memset v{start}, v{fill}, v{all} align 1").unwrap();
    let wide = [t.put("zext.i64 v0".into()), t.put("zext.i64 v1".into())];
    let turning = r.below(2) == 0;
    let scale = [1, 1, 2][r.below(3)];
    let (mut index, narrow, mut sum) = (wide[0], r.below(2), zero);
    let mut turn = 0;
    if turning {
        let first = t.put(format!("iconst.i64 {}", r.below(4)));
        let known = r.below(3) == 0;
        writeln!(t.text, " jump b1(v{zero}, v{}, v{zero})\nb1(v{}: i64, v{}: i64, v{}: i64):", if known { first } else { wide[narrow] }, t.next, t.next + 1, t.next + 2).unwrap();
        (turn, index, sum) = (t.next, t.next + 1, t.next + 2);
        t.next += 3;
    } else {
        writeln!(t.text, " jump b1\nb1:").unwrap();
    }
    let place = t.put(format!("addr v{base} + v{index} * {scale} + 0"));
    let blocks = 2 + r.below(5);
    for b in 2..2 + blocks {
        for _ in 0..1 + r.below(4) {
            let (at, off) = if r.below(2) == 0 { (place, r.below(12) as i64 - 8) } else { (base, r.below(10) as i64 - 2) };
            if r.below(2) == 0 {
                let what = [0, 1, fill][r.below(3)];
                writeln!(t.text, " store v{what}, v{at} + {off} align 1").unwrap();
            } else {
                let x = t.put(format!("load.i8 v{at} + {off} align 1"));
                let x = t.put(format!("zext.i64 v{x}"));
                let twice = t.put(format!("add v{sum}, v{sum}"));
                sum = t.put(format!("add v{twice}, v{x}"));
            }
        }
        let small = r.below(4) == 0;
        let k = if small { r.below(4) as i64 } else { r.below(14) as i64 - 3 };
        let k = t.put(format!("iconst.{} {k}", if small { "i8" } else { "i64" }));
        let x = match r.below(3) {
            _ if small => narrow,
            0 => index,
            _ => {
                let by = t.put(format!("iconst.i64 {}", r.below(14) as i64 - 10));
                t.put(format!("add v{index}, v{by}"))
            }
        };
        let c = t.put(format!("cmp.{} v{x}, v{k}", TESTS[r.below(10)]));
        let out = blocks + 2;
        let (yes, no) = if r.below(2) == 0 { (format!("b{b}"), format!("b{out}(v{sum})")) } else { (format!("b{out}(v{sum})"), format!("b{b}")) };
        writeln!(t.text, " br v{c}, {yes}, {no}\nb{b}:").unwrap();
    }
    let x = t.put(format!("load.i8 v{base} + {} align 1", r.below(6)));
    let x = t.put(format!("zext.i64 v{x}"));
    let last = t.put(format!("add v{sum}, v{x}"));
    writeln!(t.text, " jump b{}(v{last})\nb{}(v{}: i64):", blocks + 2, blocks + 2, t.next).unwrap();
    let mut total = t.next;
    t.next += 1;
    if turning {
        let one = t.put("iconst.i64 1".into());
        let next = t.put(format!("add v{turn}, v{one}"));
        let small = t.put(format!("load.i8 v{base} + {} align 1", r.below(6)));
        let other = t.put(format!("zext.i64 v{small}"));
        let more = t.put(format!("cmp.ult v{next}, v2"));
        let seen = t.put(format!("add v{total}, v{other}"));
        writeln!(t.text, " br v{more}, b1(v{next}, v{other}, v{seen}), b{}\nb{}:", blocks + 3, blocks + 3).unwrap();
        total = seen;
    }
    for k in 0..32 {
        let x = t.put(format!("load.i64 v{start} + {} align 1", 240 + k * 8));
        let by = t.put(format!("iconst.i64 {}", 2 * k + 1));
        let x = t.put(format!("mul v{x}, v{by}"));
        total = t.put(format!("add v{total}, v{x}"));
    }
    write!(t.text, " ret v{total}\n}}").unwrap();
    t.text
}

#[test]
fn what_guards_say_about_an_index_holds_where_it_is_used() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(3000);
    let mut changed = 0;
    for seed in 0..count {
        let text = guarded(&mut Rng::new(seed));
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&m).unwrap();
        let mut after = m.clone();
        optimize_with(&mut after, &Opts { verify: true, ..Opts::default() }, &[MEMORY]);
        changed += (after.to_string() != m.to_string()) as u64;
        let f = m.find("f").unwrap();
        let mut r = Rng::new(seed ^ 5);
        for _ in 0..12 {
            let args = [Val::i8(r.below(16) as i8), Val::i8(r.below(12) as i8 - 1), Val::i64(1 + r.below(4) as i64)];
            let run = |m| match Machine::new(m).call(f, &args) {
                Outcome::Returned(v) => v[0].w[0],
                o => panic!("seed {seed}: {o:?}\n{text}"),
            };
            let (x, y) = (run(&m), run(&after));
            assert!(x == y, "seed {seed} with {args:?}: {x:x} {y:x}\n{text}\n{after}");
        }
    }
    assert!(changed * 2 > count, "only {changed} of {count} were changed");
}

#[test]
fn filling_no_bytes_in_the_middle_of_a_number_leaves_it() {
    let text = "func @f(v0: ptr, v1: b1) -> i64 {
 slot s0 16 align 16
b0:
 v2 = slotaddr s0+0
 v3 = iconst.i64 16
 memcopy v2, v0, v3 align 8
 v4 = addr v2 + 1
 v5 = iconst.i8 -8
 v6 = iconst.i64 0
 memset v4, v5, v6 align 1
 br v1, b1, b2
b1:
 store v6, v2 + 0 align 8
 jump b2
b2:
 v7 = load.i64 v2 + 0 align 8
 ret v7
}
";
    let mut m = parse_module(text).unwrap();
    optimize_with(&mut m, &Opts { verify: true, ..Opts::default() }, &[dream_opt::promote::PROMOTE]);
    assert!(m.to_string().contains("ret v"), "{m}");
}
