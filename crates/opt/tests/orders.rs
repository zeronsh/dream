use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{Type, parse::parse_module, verify};
use dream_opt::{Opts, optimize_with, orders::JOIN_ORDERS};
use std::fmt::Write;

const ORDERS: [&str; 8] = ["ult", "ult", "ule", "ugt", "uge", "eq", "eq", "ne"];
const PARAMS: usize = 8;

struct Made {
    text: String,
    next: usize,
}
impl Made {
    fn line(&mut self, op: String) -> usize {
        self.next += 1;
        writeln!(self.text, "  v{} = {op}", self.next - 1).unwrap();
        self.next - 1
    }
}

fn decided(r: &mut Rng) -> String {
    let count = 4 + r.below(10);
    let pairs: Vec<(usize, usize, bool)> = (0..1 + r.below(3)).map(|k| (2 * k, 2 * k + 1, r.below(4) == 0)).collect();
    let mut m = Made { text: format!("func @f({}) -> i8 export {{\n", (0..PARAMS).map(|k| format!("v{k}: i8")).collect::<Vec<_>>().join(", ")), next: PARAMS };
    let mut above: Vec<Option<usize>> = vec![None; count];
    above[0] = Some(0);
    let takes: Vec<bool> = (0..count).map(|k| k > 0 && r.below(3) == 0).collect();
    let mut defined: Vec<Vec<usize>> = vec![vec![]; count];
    let exits = 1 + r.below(3);
    let straight = r.below(4) != 0;
    let mut flip = r.below(2);
    let up = |above: &[Option<usize>], a: usize, b: usize| {
        let (mut a, mut b) = (a, b);
        while a != b {
            if a > b { a = above[a].unwrap() } else { b = above[b].unwrap() }
        }
        a
    };
    for k in 0..count {
        writeln!(m.text, "b{k}{}:", if takes[k] { format!("(v{}: i8)", m.next) } else { String::new() }).unwrap();
        if takes[k] {
            defined[k].push(m.next);
            m.next += 1;
        }
        if k > 0 && above[k].is_none() {
            m.text += "  unreachable\n";
            continue;
        }
        let mut seen: Vec<usize> = (0..PARAMS).collect();
        let mut at = k;
        loop {
            seen.extend(&defined[at]);
            if at == 0 {
                break;
            }
            at = above[at].unwrap();
        }
        for _ in 0..r.below(3) {
            let one = |r: &mut Rng| seen[seen.len() - 1 - r.below(seen.len().min(6))];
            let op = match r.below(3) {
                0 => format!("iconst.i8 {}", r.below(3)),
                1 => format!("add v{}, v{}", one(r), one(r)),
                _ => format!("xor v{}, v{}", one(r), one(r)),
            };
            let v = m.line(op);
            defined[k].push(v);
            seen.push(v);
        }
        if k + exits >= count {
            let mut sum = m.line(format!("iconst.i8 {k}"));
            for _ in 0..3 {
                let x = seen[r.below(seen.len())];
                let (three, twice) = (m.line("iconst.i8 3".into()), m.next + 1);
                m.line(format!("mul v{sum}, v{three}"));
                sum = twice - 1;
                sum = m.line(format!("add v{sum}, v{x}"));
            }
            writeln!(m.text, "  ret v{sum}").unwrap();
            continue;
        }
        let mut target = |r: &mut Rng, wanted: Option<usize>| {
            let last = r.below(2) == 0;
            let to = if let Some(to) = wanted {
                to
            } else if last { count - 1 - r.below(exits) } else { k + 1 + r.below((count - k - 1).min(3)) };
            above[to] = Some(above[to].map_or(k, |a| up(&above, a, k)));
            let small: Vec<usize> = seen.iter().rev().take(4).copied().collect();
            if takes[to] { format!("b{to}(v{})", small[r.below(small.len())]) } else { format!("b{to}") }
        };
        if r.below(if straight { 25 } else { 5 }) == 0 {
            let to = target(r, None);
            writeln!(m.text, "  jump {to}").unwrap();
            continue;
        }
        let level = straight && k / 2 < pairs.len() && r.below(12) != 0;
        let (yes, no) = (count - 1, count - 1 - (exits > 1) as usize);
        let wanted = match (level, k % 2) {
            (false, _) => (None, None),
            (true, 0) => (Some([yes, no][flip]), Some(k + 1)),
            _ => (Some(k + 1), Some([no, yes][flip])),
        };
        let (then, els) = (target(r, wanted.0), target(r, wanted.1));
        let on_params = !level && takes[k] && r.below(2) == 0;
        let (a, b, signed) = pairs[if level { k / 2 } else { r.below(pairs.len()) }];
        let turned = if level { flip == 1 } else { r.below(3) == 0 };
        let (a, b) = if turned { (b, a) } else { (a, b) };
        let cc = if level { ["ult", "eq"][k % 2] } else { ORDERS[r.below(ORDERS.len())] };
        if r.below(20) == 0 {
            flip ^= 1;
        }
        let cc = if signed { cc.replace('u', "s") } else { cc.into() };
        let c = if on_params {
            let known = m.line(format!("iconst.i8 {}", r.below(3)));
            m.line(format!("cmp.eq v{}, v{known}", defined[k][0]))
        } else {
            m.line(format!("cmp.{cc} v{a}, v{b}"))
        };
        writeln!(m.text, "  br v{c}, {then}, {els}").unwrap();
    }
    m.text + "}\n"
}

#[test]
fn a_joined_decision_is_the_one_that_was_taken_in_steps() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(6000);
    let mut joined = 0;
    for seed in 0..count {
        let r = &mut Rng::new(seed);
        let text = decided(r);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        verify::module(&m).unwrap();
        let mut after = m.clone();
        optimize_with(&mut after, &Opts { verify: true, ..Opts::default() }, &[JOIN_ORDERS]);
        let ors = |m: &dream_ir::Module| m.to_string().matches(" = or ").count() + m.to_string().matches(" = and ").count();
        joined += (ors(&after) > ors(&m)) as u64;
        let f = m.find("f").unwrap();
        for _ in 0..12 {
            let args: Vec<Val> = (0..PARAMS).map(|_| Val::new(Type::I8, [0, 1, 255][r.below(3)])).collect();
            let run = |m| match Machine::new(m).call(f, &args) {
                Outcome::Returned(v) => v[0].w[0],
                o => panic!("seed {seed}: {o:?}\n{text}"),
            };
            let (x, y) = (run(&m), run(&after));
            assert_eq!(x, y, "seed {seed}: {:?}\n{text}\n{after}", args.iter().map(|a| a.w[0]).collect::<Vec<_>>());
        }
    }
    assert!(joined * 30 > count, "only {joined} of {count} decisions were joined");
}
