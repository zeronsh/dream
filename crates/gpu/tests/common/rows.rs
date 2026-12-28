use super::slices::{Kernel, Use, kernel};
use dream_interp::rng::Rng;

pub fn generate(seed: u64) -> Kernel {
    let mut r = Rng::new(seed ^ 0x726f_7773);
    let (mut text, mut next) = (String::new(), 100);
    let mut line = |t: String| {
        next += 1;
        text += &format!("  v{next} = {t}\n");
        format!("v{next}")
    };
    let runs = r.range(1, 5) as u32;
    let zeros = r.range(1, 5) as u32;
    let whole = |line: &mut dyn FnMut(String) -> String, k: u32| line(format!("iconst.i32 {}", k as i32));
    let x = line("add v0, v11".into());
    let by = whole(&mut line, zeros);
    let times = whole(&mut line, 1 << zeros);
    let mask = whole(&mut line, u32::MAX << zeros);
    let base = match r.below(6) {
        0 => line(format!("mul {x}, {times}")),
        1 => {
            let three = whole(&mut line, 3 << (zeros - 1));
            line(format!("mul {x}, {three}"))
        }
        2 => line(format!("and {x}, {mask}")),
        3 => {
            let a = line(format!("shl {x}, {by}"));
            let more = whole(&mut line, 1 << r.range(zeros as usize - 1, 5));
            line(format!("add {a}, {more}"))
        }
        4 => {
            let a = line(format!("shl {x}, {by}"));
            let b = line(format!("and v12, {mask}"));
            line(format!("{} {a}, {b}", r.pick(&["add", "xor", "or", "umin", "umax"])))
        }
        _ => line(format!("shl {x}, {by}")),
    };
    let reach = if r.chance(50) { 1 << zeros } else { (1 << zeros) + r.range(1, 7) };
    let mut sum = line("add v0, v12".into());
    let places: Vec<u32> = (0..r.range(2, 6)).map(|_| r.below(reach) as u32).collect();
    let indexes: Vec<String> = places
        .iter()
        .map(|k| {
            let more = whole(&mut line, *k);
            line(format!("{} {base}, {more}", if r.chance(80) { "add" } else { "or" }))
        })
        .collect();
    let len = r.pick(&[1u32 << zeros, 2 << zeros, 40]) + r.below(4) as u32;
    let len = len.saturating_sub(r.below(3) as u32);
    let first = match r.below(8) {
        0..4 => (u32::MAX >> zeros).wrapping_sub(r.below(4) as u32),
        4 => (u32::MAX - (len / 2)).wrapping_add(r.below(8) as u32),
        5 => (1 << (32 - zeros)) + r.below(3) as u32,
        _ => r.below(3) as u32,
    };
    for (n, i) in indexes.iter().enumerate() {
        line(format!("cmp.ult {i}, v8"));
        let wide = line(format!("zext.i64 {i}"));
        let at = line(format!("addr v3 + {wide} * 4 + 0"));
        let v = line(format!("load.i32 {at} + 0 align 4"));
        sum = line(format!("{} {sum}, {v}", if n % 2 == 0 { "xor" } else { "add" }));
    }
    let mut body = String::new();
    for l in text.lines() {
        if let Some((v, _)) = l.split_once(" = zext.i64 ") {
            let n: u32 = v.trim().trim_start_matches('v').parse().unwrap();
            body += &format!("  check.bounds v{}\n", n - 1);
        }
        body += l;
        body += "\n";
    }
    let whole = format!(
        "func @shader(v0: i32, v1: ptr noalias nonnull, v2: ptr noalias nonnull align 4, v3: ptr noalias nonnull align 4) {{
b0:
  v6 = load.i32 v1 + 0 align 4
  v7 = cmp.ult v0, v6
  br v7, b1, b2
b1:
  v8 = load.i32 v1 + 8 align 4
  v11 = load.i32 v1 + 12 align 4
  v12 = load.i32 v1 + 16 align 4
{body}  v13 = zext.i64 v0
  v14 = addr v2 + v13 * 4 + 0
  store {sum}, v14 + 0 align 4
  jump b2
b2:
  ret
}}"
    );
    let list: Vec<u8> = (0..len).flat_map(|_| (r.next() as u32).to_le_bytes()).collect();
    let other = r.pick(&[0, r.clone().next() as u32, u32::MAX, u32::MAX, 7]);
    let mut k = kernel(&whole, runs, 1, &[(Use::Own, 4, &vec![0; runs as usize * 4]), (Use::Read, 4, &list)], &[first, other]);
    k.turns = false;
    k
}
