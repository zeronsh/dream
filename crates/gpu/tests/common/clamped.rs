use super::last::Text;
use super::slices::{Kernel, Use, kernel};
use dream_interp::rng::Rng;

const EDGES: [u32; 12] = [0, 1, 2, 3, 4, 5, 7, 1 << 31, u32::MAX, u32::MAX - 1, u32::MAX - 4, u32::MAX - 5];
const TABLE: u32 = 8;

pub fn is_plain(seed: u64) -> bool {
    seed % 2 == 0
}

fn above(t: &mut Text, r: &mut Rng, plain: bool, from: &str, k: &str) -> String {
    let turned = r.chance(50);
    let both = |a: &str, b: &str| if turned { format!("{b}, {a}") } else { format!("{a}, {b}") };
    match r.below(3) {
        0 => {
            let least = t.line(format!("umin {}", both(from, k)));
            t.line(format!("sub {from}, {least}"))
        }
        1 => {
            let other = if !plain && r.chance(30) { t.whole(r.pick(&EDGES)) } else { k.to_string() };
            let most = t.line(format!("umax {}", both(from, &other)));
            t.line(format!("sub {most}, {k}"))
        }
        _ => {
            let is_less = t.line(format!("cmp.ult {from}, {k}"));
            let most = t.line(format!("select {is_less}, {k}, {from}"));
            t.line(format!("sub {most}, {k}"))
        }
    }
}

pub fn generate(seed: u64) -> Kernel {
    let mut r = Rng::new(seed ^ 0x636c_616d);
    let plain = is_plain(seed);
    let runs = r.range(1, 8) as u32;
    let mut t = Text { text: String::new(), next: 100 };
    let turns = t.whole(r.range(1, 12) as u32);
    let (none, one) = (t.whole(0), t.whole(1));
    let x = t.load("v3", "v0");
    let (head, body, out) = (t.block(), t.block(), t.block());
    let (i, held) = (t.block(), t.block());
    let row = if r.chance(50) { t.line("mul v0, v11".into()) } else { x.clone() };
    let own = if r.chance(20) { t.whole(r.pick(&EDGES)) } else { "v10".into() };
    let seven = t.whole(TABLE - 1);
    t.put(&format!("  jump b{head}({none}, {none})\nb{head}(v{i}: i32, v{held}: i32):"));
    let goes = t.line(format!("cmp.ult v{i}, {turns}"));
    t.put(&format!("  br {goes}, b{body}, b{out}\nb{body}:"));
    let mut sum = format!("v{held}");
    for _ in 0..r.range(1, 3) {
        let from = t.line(format!("add {x}, v{i}"));
        let k = t.whole(if plain { r.range(1, 6) as u32 } else { r.pick(&EDGES) });
        let part = above(&mut t, &mut r, plain, &from, &k);
        let most = if !plain && r.chance(20) { t.line(format!("add {own}, v{i}")) } else { own.clone() };
        let mut at = t.line(if r.chance(50) { format!("umin {part}, {most}") } else { format!("umin {most}, {part}") });
        let held = at.clone();
        if r.chance(40) {
            let by = if !plain && r.chance(20) { format!("v{i}") } else { "v11".into() };
            at = t.line(if r.chance(50) { format!("mul {at}, {by}") } else { format!("mul {by}, {at}") });
        }
        let base = if !plain && r.chance(20) { from.clone() } else { row.clone() };
        let at = t.line(if r.chance(50) { format!("add {at}, {base}") } else { format!("add {base}, {at}") });
        let small = t.line(format!("and {at}, {seven}"));
        let got = t.load("v4", &small);
        let mixed = t.line(format!("xor {got}, {at}"));
        sum = t.line(format!("add {sum}, {mixed}"));
        if !plain && r.chance(20) {
            let more = r.pick(&[&held, &part]).clone();
            sum = t.line(format!("xor {sum}, {more}"));
        }
        let three = t.whole(3);
        sum = t.line(format!("mul {sum}, {three}"));
    }
    let next = t.line(format!("add v{i}, {one}"));
    t.put(&format!("  jump b{head}({next}, {sum})\nb{out}:"));
    let own = t.place("v2", "v0");
    t.put(&format!("  store v{held}, {own} + 0 align 4"));
    let whole = format!(
        "func @shader(v0: i32, v1: ptr noalias nonnull, v2: ptr noalias nonnull align 4, v3: ptr noalias nonnull align 4, v4: ptr noalias nonnull align 4) {{
b0:
  v6 = load.i32 v1 + 0 align 4
  v7 = cmp.ult v0, v6
  br v7, b1, b2
b1:
  v10 = load.i32 v1 + 16 align 4
  v11 = load.i32 v1 + 20 align 4
{}  jump b2
b2:
  ret
}}",
        t.text
    );
    let word = |r: &mut Rng| if r.chance(50) { r.pick(&EDGES) } else if r.chance(50) { r.below(12) as u32 } else { r.next() as u32 };
    let list: Vec<u32> = (0..runs).map(|_| word(&mut r)).collect();
    let table: Vec<u32> = (0..TABLE).map(|_| r.next() as u32).collect();
    let values = [word(&mut r), word(&mut r)];
    let bytes = |all: &[u32]| all.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
    let mut k = kernel(&whole, runs, 1, &[(Use::Own, 4, &vec![0; runs as usize * 4]), (Use::Read, 4, &bytes(&list)), (Use::Read, 4, &bytes(&table))], &values);
    k.turns = false;
    k
}
