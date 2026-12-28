use super::last::Text;
use super::slices::{Kernel, Use, kernel};
use dream_interp::rng::Rng;

const EDGES: [u32; 12] = [0, 1, 2, 7, 1 << 31, u32::MAX, u32::MAX - 1, u32::MAX / 3, u32::MAX / 3 + 1, 1 << 16, 3 << 16, (1 << 31) + 1];
const TIMES: [u32; 12] = [0, 1, 2, 3, 5, 7, 8, 16, 1 << 16, 1 << 31, u32::MAX / 2, u32::MAX];
const EACH: u32 = 4;
const TABLE: u32 = 8;

pub fn is_plain(seed: u64) -> bool {
    seed % 2 == 0
}

fn given(t: &mut Text, r: &mut Rng, plain: bool, k: u32) -> String {
    let each = t.whole(EACH);
    let first = t.line(format!("mul v0, {each}"));
    let more = t.whole(k);
    let at = t.line(format!("add {first}, {more}"));
    let place = t.place("v3", &at);
    let kind = if plain { 0 } else { r.below(12) };
    let part = r.below(4);
    match kind {
        5 | 6 => {
            let x = t.line(format!("load.i8 {place} + {part} align 1"));
            t.line(format!("{}.i32 {x}", if kind == 5 { "zext" } else { "sext" }))
        }
        7 | 8 => {
            let x = t.line(format!("load.i16 {place} + {} align 2", part & 2));
            t.line(format!("{}.i32 {x}", if kind == 7 { "zext" } else { "sext" }))
        }
        9 => t.whole(r.pick(&EDGES)),
        10 => r.pick(&["v10", "v11"]).to_string(),
        11 => {
            let x = t.line(format!("load.i32 {place} + 0 align 4"));
            t.line(format!("sub {x}, v10"))
        }
        _ => t.line(format!("load.i32 {place} + 0 align 4")),
    }
}

fn product(t: &mut Text, r: &mut Rng, plain: bool, a: &str) -> String {
    let k = match r.below(3) {
        0 => r.pick(&["v10", "v11"]).to_string(),
        _ => t.whole(if plain { r.pick(&[3, 5, 7, 8, 16]) } else { r.pick(&TIMES) }),
    };
    match if plain { 0 } else { r.below(10) } {
        7 => {
            let k = t.whole(r.pick(&[2, 3, 1 << 16, 1 << 31, u32::MAX]));
            t.line(format!("mul {a}, {k}"))
        }
        8 => t.line(format!("ck.smul {a}, {k}")),
        9 => {
            let by = r.pick(&[0, 1, 2, 3, 16, 31]);
            let most = t.whole(if r.chance(50) { u32::MAX >> by } else { r.pick(&[0, 1, 2, u32::MAX / 3, u32::MAX >> (by / 2)]) });
            let fits = t.line(format!("cmp.ule {a}, {most}"));
            t.put(&format!("  check.bounds {fits}"));
            let by = t.whole(by);
            t.line(format!("shl {a}, {by}"))
        }
        _ => t.line(format!("ck.umul {a}, {k}")),
    }
}

fn long(t: &mut Text, r: &mut Rng, a: &str, j: &str, end: &str) -> String {
    let k = if r.chance(50) { "v10".to_string() } else { t.whole(r.pick(&TIMES)) };
    let [a, k, j, end] = [a, &k, j, end].map(|v| t.line(format!("zext.i64 {v}")));
    let all = t.line(format!("mul {a}, {k}"));
    let all = t.line(format!("add {all}, {j}"));
    let fits = t.line(format!("cmp.ult {all}, {end}"));
    t.put(&format!("  check.bounds {fits}"));
    t.line(format!("trunc.i32 {all}"))
}

pub fn generate(seed: u64) -> Kernel {
    let mut r = Rng::new(seed ^ 0x7265_6163);
    let plain = is_plain(seed);
    let runs = r.range(1, 8) as u32;
    let mut t = Text { text: String::new(), next: 100 };
    let mut sums: Vec<String> = vec![];
    let own = t.whole(2);
    let own = t.line(format!("mul v0, {own}"));
    let own = t.place("v2", &own);
    for turn in 0..if plain { 1 } else { r.range(1, 3) } {
        let end = match if plain { r.below(2) } else { r.below(6) } {
            0 | 2 => "v9".to_string(),
            1 | 3 => "v12".to_string(),
            4 => t.whole(r.pick(&[7, 1 << 31, u32::MAX, u32::MAX - 1])),
            _ => "v11".to_string(),
        };
        let a = given(&mut t, &mut r, plain, 0);
        let sum = if !plain && r.chance(15) {
            let j = given(&mut t, &mut r, plain, 1);
            long(&mut t, &mut r, &a, &j, &end)
        } else {
            let mut sum = if r.chance(75) { product(&mut t, &mut r, plain, &a) } else { a };
            for k in 1..r.range(2, if plain { 3 } else { 4 }) as u32 {
                let mut more = given(&mut t, &mut r, plain, k);
                if r.chance(20) {
                    more = product(&mut t, &mut r, plain, &more);
                }
                let how = if plain { "ck.uadd" } else { r.pick(&["ck.uadd", "ck.uadd", "ck.uadd", "ck.uadd", "ck.uadd", "add", "ck.sadd"]) };
                let (a, b) = if r.chance(50) { (&sum, &more) } else { (&more, &sum) };
                sum = t.line(format!("{how} {a}, {b}"));
                if !plain && r.chance(12) {
                    let is = t.line(format!("cmp.ult {sum}, {end}"));
                    let x = t.line(format!("select {is}, {sum}, {more}"));
                    sums.push(x);
                }
            }
            if !plain && r.chance(10) {
                let seven = t.whole(TABLE - 1);
                let at = t.line(format!("and {sum}, {seven}"));
                sums.push(t.load("v4", &at));
            }
            if !plain && r.chance(8) {
                t.put(&format!("  store {sum}, {own} + 4 align 4"));
            }
            let how = if plain { "ult" } else { r.pick(&["ult", "ult", "ult", "ule"]) };
            let fits = if r.chance(30) { t.line(format!("cmp.{} {end}, {sum}", if how == "ult" { "ugt" } else { "uge" })) } else { t.line(format!("cmp.{how} {sum}, {end}")) };
            t.put(&format!("  check.bounds {fits}"));
            sum
        };
        let seven = t.whole(TABLE - 1);
        let at = if end == "v9" && turn == 0 { t.line(format!("umin {sum}, {seven}")) } else { t.line(format!("and {sum}, {seven}")) };
        sums.push(t.load("v4", &at));
        sums.push(sum);
    }
    let all = sums.into_iter().reduce(|a, b| t.line(format!("xor {a}, {b}"))).unwrap();
    t.put(&format!("  store {all}, {own} + 0 align 4"));
    let whole = format!(
        "func @shader(v0: i32, v1: ptr noalias nonnull, v2: ptr noalias nonnull align 4, v3: ptr noalias nonnull align 4, v4: ptr noalias nonnull align 4) {{
b0:
  v6 = load.i32 v1 + 0 align 4
  v7 = cmp.ult v0, v6
  br v7, b1, b2
b1:
  v9 = load.i32 v1 + 12 align 4
  v10 = load.i32 v1 + 16 align 4
  v11 = load.i32 v1 + 20 align 4
  v12 = load.i32 v1 + 24 align 4
{}  jump b2
b2:
  ret
}}",
        t.text
    );
    let bad = r.pick(&[0, 0, 5, 20, 40, 70]);
    let word = |r: &mut Rng, most: usize| if r.chance(bad) { if r.chance(70) { r.pick(&EDGES) } else { r.next() as u32 } } else { r.below(most) as u32 };
    let list: Vec<u32> = (0..runs * EACH).map(|_| word(&mut r, 3)).collect();
    let table: Vec<u32> = (0..TABLE).map(|_| r.next() as u32).collect();
    let values = [word(&mut r, 4), word(&mut r, 6), if r.chance(50) { r.range(10, 200) as u32 } else { r.pick(&[u32::MAX, u32::MAX - 1, 1 << 31, 0, 1]) }];
    let bytes = |all: &[u32]| all.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
    let mut k = kernel(&whole, runs, 1, &[(Use::Own, 8, &vec![0; runs as usize * 8]), (Use::Read, 4, &bytes(&list)), (Use::Read, 4, &bytes(&table))], &values);
    k.turns = false;
    k
}
