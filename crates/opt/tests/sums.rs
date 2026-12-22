use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{Type, parse::parse_module, verify};
use dream_opt::{Opts, ipo::tail::TAIL_RECURSION, optimize_with};

const OPS: [&str; 12] = ["ck.uadd", "ck.uadd", "ck.uadd", "ck.sadd", "add", "mul", "and", "or", "xor", "umin", "smax", "smin"];

fn recursive(r: &mut Rng, ty: &str, bits: u32) -> String {
    let op = OPS[r.below(OPS.len())];
    let other = if r.below(8) == 0 { OPS[r.below(OPS.len())] } else { op };
    let small = r.below(bits as usize);
    let combined = |r: &mut Rng, op: &str, a: usize, b: usize| if r.below(2) == 0 { format!("{op} v{a}, v{b}") } else { format!("{op} v{b}, v{a}") };
    let plain = r.below(4) == 0;
    let first = if plain { " ret v31".into() } else { format!(" v32 = {}\n ret v32", combined(r, op, 31, 11)) };
    let between = if r.below(2) == 0 { " v42 = xor v11, v5\n" } else { "" };
    let with = if between.is_empty() { 11 } else { 42 };
    let second = combined(r, other, 41, with);
    let base = [3, 11, 13][r.below(3)];
    format!(
        "func @f(v0: i64, v1: {ty}) -> {ty} export {{
b0:
 v2 = iconst.i64 0
 v3 = iconst.{ty} {}
 v4 = iconst.{ty} {small}
 v5 = iconst.{ty} {}
 v6 = cmp.eq v0, v2
 v10 = mul v1, v3
 v11 = lshr v10, v4
 v12 = add v10, v5
 v13 = xor v11, v12
 br v6, b1, b2
b1:
 ret v{base}
b2:
 v20 = iconst.{ty} {}
 v21 = cmp.ne v12, v20
 check.assert v21
 v22 = iconst.i64 1
 v23 = sub v0, v22
 v24 = cmp.slt v12, v5
 br v24, b3, b4
b3:
 v31 = call @f(v23, v12)
{first}
b4:
 v41 = call @f(v23, v12)
{between} v43 = {second}
 jump b5(v43)
b5(v50: {ty}):
 ret v50
}}",
        r.below(1 << 30) | 1,
        r.below(1 << 30),
        r.below(100),
    )
}

#[test]
fn sums_of_recursive_calls_stay_what_they_are() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(3000);
    let (mut looped, mut returned, mut overflowed) = (0, 0, 0);
    for seed in 0..count {
        let r = &mut Rng::new(seed);
        let (bits, ty) = [(8, Type::I8), (16, Type::I16), (32, Type::I32), (64, Type::I64)][r.below(4)];
        let text = recursive(r, &format!("i{bits}"), bits);
        let text = fitting(&text, bits);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&m).unwrap();
        let mut after = m.clone();
        optimize_with(&mut after, &Opts { verify: true, ..Opts::default() }, &[TAIL_RECURSION]);
        looped += (after.to_string() != m.to_string()) as u64;
        let f = m.find("f").unwrap();
        for deep in [0, 1, 2, 3, 6, 40] {
            let start = Val::new(ty, r.int(bits));
            let run = |m| match Machine::new(m).call(f, &[Val::i64(deep), start]) {
                Outcome::Returned(v) => format!("{:#x}", v[0].w[0]),
                Outcome::Trapped(t, _) => format!("{t:?}"),
                o => panic!("seed {seed}: {o:?}\n{text}"),
            };
            let (x, y) = (run(&m), run(&after));
            assert_eq!(x, y, "seed {seed}, {deep} deep\n{text}\n{after}");
            returned += x.starts_with("0x") as u64;
            overflowed += x.contains("Overflow") as u64;
        }
    }
    assert!(looped * 2 > count && returned > count && overflowed * 4 > count, "{looped} loops, {returned} results, {overflowed} overflows of {count}");
}

fn fitting(text: &str, bits: u32) -> String {
    let mask = u64::MAX >> (64 - bits);
    let line = |l: &str| match l.split_once(&format!("iconst.i{bits} ")) {
        Some((a, n)) => format!("{a}iconst.i{bits} {}", ((n.parse::<u64>().unwrap() & mask) << (64 - bits)) as i64 >> (64 - bits)),
        None => l.to_string(),
    };
    text.lines().map(line).collect::<Vec<_>>().join("\n")
}
