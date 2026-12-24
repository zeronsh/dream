use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_base::Span;
use dream_ir::{Module, parse::parse_module, verify};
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

fn neighbours(r: &mut Rng, ty: &str) -> String {
    let mut text = format!("global $cell align 8 writable x0000000000000000\n\nfunc @f(v0: {ty}, v1: {ty}, v2: {ty}) -> {ty} {{\nb0:\n v3 = global $cell\n");
    let mut next = 4;
    let mut name = || {
        next += 1;
        next - 1
    };
    let mut roots = vec![0];
    for _ in 0..1 + r.below(2) {
        let (k, v) = (name(), name());
        let (op, by) = [("and", 31), ("and", 7), ("and", 127), ("and", -2), ("lshr", 1), ("lshr", 3), ("ashr", 2), ("urem", 11)][r.below(8)];
        writeln!(text, " v{k} = iconst.{ty} {by}\n v{v} = {op} v0, v{k}").unwrap();
        roots.push(v);
    }
    for n in [1, 2] {
        if r.below(2) == 0 {
            let (k, c) = (name(), name());
            writeln!(text, " v{k} = iconst.{ty} {}\n v{c} = cmp.ule v{n}, v{k}\n assume v{c}", [127, 126, 40, -9][r.below(4)]).unwrap();
        }
    }
    let mut last = 0;
    for _ in 0..3 + r.below(8) {
        let root = roots[if r.below(4) == 0 { r.below(roots.len()) } else { roots.len() - 1 }];
        let (k, v) = (name(), name());
        let op = if r.below(6) == 0 { "ck.uadd" } else { "add" };
        writeln!(text, " v{k} = iconst.{ty} {}\n v{v} = {op} v{root}, v{k}", [0, 1, 2, 3, 4, 7, -1, -2, -4, 120][r.below(10)]).unwrap();
        last = v;
        match r.below(12) {
            0 | 1 => writeln!(text, " store v{v}, v3 + {} align 1", r.below(3) * 2).unwrap(),
            2 => {
                let l = name();
                writeln!(text, " v{l} = load.{ty} v3 + {} align 1", r.below(3) * 2).unwrap();
                roots.push(l);
            }
            _ => {
                let c = name();
                let n = 1 + (r.below(4) == 0) as usize;
                let test = ["cmp.ult v{v}, v{n}", "cmp.ult v{v}, v{n}", "cmp.ule v{v}, v{n}", "cmp.ugt v{n}, v{v}", "cmp.uge v{n}, v{v}"][r.below(5)];
                let test = test.replace("{v}", &v.to_string()).replace("{n}", &n.to_string());
                writeln!(text, " v{c} = {test}\n check.{} v{c}", ["bounds", "bounds", "overflow"][r.below(3)]).unwrap();
            }
        }
    }
    write!(text, " ret v{last}\n}}").unwrap();
    text
}

fn with_positions(mut m: Module) -> Module {
    for f in m.bodies.iter_mut().flatten() {
        for (k, span) in f.spans.iter_mut().enumerate() {
            *span = Span::new(k as u32 + 1, k as u32 + 2);
        }
    }
    m
}

#[test]
fn joined_neighbours_stop_at_the_same_check_with_the_same_memory() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(400);
    let first = std::env::var("DREAM_FUZZ_FROM").ok().and_then(|s| s.parse().ok()).unwrap_or(0);
    let (mut joined, mut stopped) = (0, 0);
    for seed in first..first + count {
        let mut r = Rng::new(seed);
        let ty = ["i8", "i8", "i16", "i64"][r.below(4)];
        let text = neighbours(&mut r, ty);
        let m = with_positions(parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}")));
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
        let inputs: Vec<i64> = if ty == "i8" { (-128..128).collect() } else { (-20i64..40).flat_map(|x| [x, x.wrapping_add(edge)]).collect() };
        let f = m.find("f").unwrap();
        let cell = m.globals.ids().next().unwrap();
        for n in [0, 1, 2, 3, 5, 7, 9, 32, 34, 40, 126, 127, -1, -2, -9] {
            for other in [n, 4, 33, -1] {
                for &x in &inputs {
                    let run = |m| {
                        let mut machine = Machine::new(m);
                        let end = machine.call(f, &[make(x), make(n), make(other)]);
                        let left = machine.read(machine.global(cell), 8).map(|x| x.0).ok();
                        (end, left)
                    };
                    let ((a, before), (b, now)) = (run(&m), run(&after));
                    let same = match (a, b) {
                        (Outcome::UndefinedBehaviour(_), _) => true,
                        (Outcome::Returned(a), Outcome::Returned(b)) => a == b && before == now,
                        (Outcome::Trapped(a, at), Outcome::Trapped(b, there)) => {
                            stopped += 1;
                            a == b && at == there && before == now
                        }
                        _ => false,
                    };
                    assert!(same, "seed {seed}, x = {x}, n = {n}, other = {other}\n{text}\n{after}");
                }
            }
        }
    }
    assert!(joined * 6 > count && stopped > 0, "only {joined} of {count} sequences were joined");
}
