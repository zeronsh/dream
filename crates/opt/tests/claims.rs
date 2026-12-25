use dream_base::Span;
use dream_ir::claims::Claims;
use dream_ir::*;
use dream_opt::{Opts, optimize};
use std::path::{Path, PathBuf};

const SHAPED_BY_CLAIMS: [&str; 10] = [
    "a_length_read_on_two_ways_is_one_limit",
    "apart-after-one-way",
    "counters",
    "few_turns",
    "load-between-two-guards-of-a-countdown",
    "load-of-a-later-turn-that-never-comes",
    "order-that-a-way-joined-before-has-gone-past",
    "outer",
    "way_of_arms",
    "ways",
];
const ODD: i64 = 0x5851_f42d_4c95_7f2d;

fn modules(folder: &Path, found: &mut Vec<PathBuf>) {
    for path in std::fs::read_dir(folder).unwrap().map(|e| e.unwrap().path()) {
        if path.is_dir() {
            modules(&path, found);
        } else if path.extension().is_some_and(|e| e == "ir") {
            found.push(path);
        }
    }
}

fn claim_what_says_nothing(f: &mut Function, times: usize) -> usize {
    let mut said = 0;
    for b in 0..f.blocks.len() {
        let b = Block(b as u32);
        let known: Vec<Value> = f.blocks[b].params.iter().copied().filter(|p| f.ty(*p) == Type::I64).collect();
        let mut made = vec![];
        for (_, &x) in (0..times).zip(known.iter().cycle()) {
            let mut add = |op: Inst, ty: &[Type]| {
                let i = f.make_inst(op, ty, Span::NONE);
                made.push(i);
                f.insts[i].first
            };
            let odd = add(Inst::Iconst(Type::I64, ODD), &[Type::I64]);
            let other = add(Inst::Bin(BinOp::Add, x, odd), &[Type::I64]);
            let even = add(Inst::Bin(BinOp::Mul, x, other), &[Type::I64]);
            let holds = add(Inst::Cmp(Cc::Ne, even, odd), &[Type::B1]);
            add(Inst::Assume(holds), &[]);
            said += 1;
        }
        f.blocks[b].insts.splice(0..0, made);
    }
    said
}

fn work(module: &str) -> Vec<&str> {
    let mut found: Vec<&str> = module.lines().map(|l| l.trim().split_once(" = ").map_or(l.trim(), |x| x.1)).map(|l| if l.starts_with("func") { l } else { l.split([' ', '(']).next().unwrap() }).map(|l| if l.starts_with('b') && l[1..].starts_with(|c: char| c.is_ascii_digit()) { "block" } else { l }).collect();
    found.sort_unstable();
    found
}

#[test]
fn a_claim_that_says_nothing_changes_nothing() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut found = vec![];
    modules(&root.join("tests"), &mut found);
    modules(&root.join("../../tests/ir"), &mut found);
    found.sort();
    let (mut said, mut same, mut other) = (0, 0, vec![]);
    for path in &found {
        let Ok(plain) = parse::parse_module(&std::fs::read_to_string(path).unwrap()) else { continue };
        let done = |times: usize| {
            let mut m = plain.clone();
            let mut said = 0;
            for f in m.bodies.iter_mut().flatten() {
                let live = f.live_insts();
                said += claim_what_says_nothing(f, times);
                assert_eq!(f.live_insts(), live);
                assert!(Claims::of(f).live(f) == live);
            }
            optimize(&mut m, &Opts::default());
            m.bodies.iter_mut().flatten().for_each(|f| f.compact());
            (m.to_string(), said)
        };
        let (with, n) = done(12);
        said += n;
        match work(&with) == work(&done(0).0) {
            true => same += 1,
            false => other.push(path.file_stem().unwrap().to_str().unwrap().to_owned()),
        }
    }
    println!("{same} of {} modules are the same with {said} claims more", found.len());
    other.retain(|o| !SHAPED_BY_CLAIMS.contains(&o.as_str()));
    assert!(other.is_empty() && said > 10_000, "{} claims, {} differ:\n{}", said, other.len(), other.join("\n"));
}
