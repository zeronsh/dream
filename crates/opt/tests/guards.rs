use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{parse::parse_module, verify};
use dream_opt::{Opts, guards::JOIN_GUARDS, optimize_with};
use std::fmt::Write;

fn sequence(r: &mut Rng, ty: &str) -> String {
    let mut text = format!("func @f(v0: {ty}, v1: {ty}) -> {ty} {{\nb0:\n");
    let mut next = 2;
    let mut name = || {
        next += 1;
        next - 1
    };
    let near = [0, 1, 2, 3, 5, 8, 100, 126, 127, -1, -2, -5, -127, -128];
    if r.below(2) == 0 {
        let (k, c) = (name(), name());
        writeln!(text, " v{k} = iconst.{ty} {}\n v{c} = cmp.ule v1, v{k}\n assume v{c}", near[r.below(9)]).unwrap();
    }
    let mut values = vec![0];
    for _ in 0..2 + r.below(5) {
        let x = values[values.len() - 1 - r.below(values.len().min(3))];
        let k = name();
        writeln!(text, " v{k} = iconst.{ty} {}", near[r.below(near.len())]).unwrap();
        match r.below(8) {
            0..4 => {
                let (v, op) = (name(), ["ck.usub", "ck.uadd", "ck.sadd", "ck.ssub", "add", "sub"][r.below(6)]);
                writeln!(text, " v{v} = {op} v{x}, v{k}").unwrap();
                values.push(v);
            }
            n => {
                let (c, code) = (name(), ["bounds", "overflow", "assert"][r.below(3)]);
                let cc = ["ult", "ult", "ule", "ugt", "uge", "slt", "sle", "sgt", "sge", "ne", "eq"][r.below(11)];
                let test = match n {
                    4 | 5 => format!("cmp.ult v{x}, v1"),
                    6 => format!("cmp.{cc} v{k}, v{x}"),
                    _ => format!("cmp.{cc} v{x}, v{k}"),
                };
                writeln!(text, " v{c} = {test}\n check.{code} v{c}").unwrap();
            }
        }
    }
    write!(text, " ret v{}\n}}", values.last().unwrap()).unwrap();
    text
}

#[test]
fn joined_guards_trap_like_each_of_them() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(500);
    let (mut joined, mut compared) = (0, 0);
    for seed in 0..count {
        let mut r = Rng::new(seed);
        let ty = ["i8", "i8", "i16", "i64"][r.below(4)];
        let text = sequence(&mut r, ty);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&m).unwrap();
        let mut after = m.clone();
        optimize_with(&mut after, &Opts { verify: true, ..Opts::default() }, &[JOIN_GUARDS]);
        if after.bodies.iter().flatten().all(|f| f.blocks.len() == 1) {
            continue;
        }
        joined += 1;
        let make = |x: i64| match ty {
            "i8" => Val::i8(x as i8),
            "i16" => Val::i16(x as i16),
            _ => Val::i64(x),
        };
        let edge = if ty == "i16" { 1i64 << 15 } else { i64::MIN };
        let inputs: Vec<i64> = if ty == "i8" { (-128..128).collect() } else { (-140i64..140).flat_map(|x| [x, x.wrapping_add(edge)]).collect() };
        let f = m.find("f").unwrap();
        for n in [0, 1, 2, 3, 8, 64, 100, 126, 127, -1, -2, -128] {
            for &x in &inputs {
                let run = |m| Machine::new(m).call(f, &[make(x), make(n)]);
                let same = match (run(&m), run(&after)) {
                    (Outcome::UndefinedBehaviour(_), _) => true,
                    (Outcome::Returned(a), Outcome::Returned(b)) => a == b,
                    (Outcome::Trapped(a, _), Outcome::Trapped(b, _)) => a == b,
                    _ => false,
                };
                assert!(same, "seed {seed}, x = {x}, n = {n}\n{text}\n{after}");
                compared += 1;
            }
        }
    }
    assert!(joined * 4 > count && compared > 0, "only {joined} of {count} sequences were joined");
}
