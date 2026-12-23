use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{Type, parse::parse_module, verify};
use dream_opt::{Opts, balance::{BALANCE, RESIDUES}, optimize_with, simplify::{SIMPLIFY, SIMPLIFY_LATE}};

const MODULI: [u64; 12] = [3, 7, 10, 97, 1000, 65521, 139_968, 1_000_003, 1_000_000_007, 2_147_483_647, 4_294_967_291, 641];
const FACTORS: [u64; 8] = [2, 3, 31, 257, 3877, 16807, 1 << 20, 4_294_967_295];

fn chain(r: &mut Rng, bits: u32) -> (String, u64) {
    let ty = format!("i{bits}");
    let modulus = if r.below(4) == 0 { 3 + r.below(1 << 31) as u64 } else { MODULI[r.below(MODULI.len())] };
    let factor = if r.below(3) == 0 { 1 + r.below(1 << 16) as u64 } else { FACTORS[r.below(FACTORS.len())] };
    let far = [2, 256, 1 << 20, 1 << 31][r.below(4)];
    let more = r.below(far) as u64;
    let checked = |r: &mut Rng, op: &str| if r.below(2) == 0 { format!("ck.u{op}") } else { op.to_string() };
    let signed = |k: u64| if bits == 32 { k as u32 as i32 as i64 } else { k as i64 };
    let (first, second, third) = (checked(r, "mul"), checked(r, "add"), checked(r, "add"));
    let first = [format!("{first} v11, v3"), format!("{second} v11, v4"), format!("{first} v11, v11")][[0, 0, 0, 1, 2][r.below(5)]].clone();
    let fed = ["v21", "v20", "v17"][r.below(3)];
    let read = [format!("load.{ty} v14 + 0 align 4"), format!("and v18, v5")][r.below(2)].clone();
    let text = format!(
        "func @f(v0: ptr, v1: i64, v2: {ty}) -> {ty} export {{
b0:
 v3 = iconst.{ty} {}
 v4 = iconst.{ty} {}
 v5 = iconst.{ty} 255
 v6 = iconst.{ty} {}
 v7 = iconst.i64 0
 v8 = iconst.i64 1
 v9 = iconst.{ty} 1
 v26 = urem v2, v6
 v27 = cmp.ne v1, v7
 check.assert v27
 jump b1(v7, v{})
b1(v10: i64, v11: {ty}):
 v14 = addr v0 + v10 * 8 + 0
 v18 = load.{ty} v14 + 0 align 4
 v15 = {read}
 v16 = {first}
 v17 = {second} v16, v{}
 v20 = {third} v17, v{}
 v21 = urem {}, v6
 v22 = add v10, v8
 v23 = cmp.ult v22, v1
 br v23, b1(v22, v21), b2
b2:
 ret v21
}}",
        signed(factor),
        signed(more),
        signed(modulus),
        [2, 26, 26, 26][r.below(4)],
        [4, 4, 15][r.below(3)],
        [9, 4, 15][r.below(3)],
        if fed == "v21" { "v20" } else { fed },
    );
    (text, modulus)
}

#[test]
fn remainders_that_feed_themselves_stay_what_they_are() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(3000);
    let mut hastened = 0;
    for seed in 0..count {
        let r = &mut Rng::new(seed);
        let (bits, ty) = [(32, Type::I32), (64, Type::I64)][r.below(2)];
        let (text, modulus) = chain(r, bits);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&m).unwrap();
        let opts = Opts { verify: true, ..Opts::default() };
        let mut first = m.clone();
        optimize_with(&mut first, &opts, &[RESIDUES]);
        hastened += (first.to_string() != m.to_string()) as u64;
        let mut after = m.clone();
        optimize_with(&mut after, &opts, &[RESIDUES, SIMPLIFY, SIMPLIFY_LATE, BALANCE]);
        let f = m.find("f").unwrap();
        for _ in 0..6 {
            let start = Val::new(ty, if r.below(2) == 0 { r.int(bits) } else { r.below(modulus as usize) as u64 });
            let turns = 1 + r.below(12) as u64;
            let cells: Vec<u8> = (0..96).map(|k| if r.below(2) == 0 || k % 8 < 2 { r.int(8) as u8 } else { 0 }).collect();
            let run = |m| {
                let mut x = Machine::new(m);
                let at = x.buffer(&cells, 8).unwrap();
                match x.call(f, &[at.clone(), Val::i64(turns as i64), start.clone()]) {
                    Outcome::Returned(v) => format!("{:#x}", v[0].w[0]),
                    Outcome::Trapped(t, _) => format!("{t:?}"),
                    o => panic!("seed {seed}: {o:?}\n{text}"),
                }
            };
            let was = run(&m);
            assert_eq!(was, run(&first), "seed {seed}\n{text}\n{first}");
            assert_eq!(was, run(&after), "seed {seed}\n{text}\n{after}");
        }
    }
    assert!(hastened * 6 > count, "{hastened} of {count}");
}
