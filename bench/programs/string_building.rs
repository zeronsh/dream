use std::fmt::Write;

fn page(rows: usize, seed: u64) -> String {
    let mut state = seed;
    let mut out = String::new();
    out.push_str("<table>\n");
    for i in 0..rows {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let kind = if state >> 40 & 1 == 0 { "even" } else { "odd" };
        write!(out, "<tr class=\"{kind}\"><td>{i}</td><td>{}</td><td>", state >> 33).unwrap();
        for k in 0..4 {
            if k > 0 {
                out.push(',');
            }
            write!(out, "{:02x}", state >> (k * 8) & 255).unwrap();
        }
        out.push_str("</td></tr>\n");
    }
    out.push_str("</table>\n");
    out
}

fn main() {
    let rows = std::env::args().nth(1).map_or(200000, |a| a.parse::<usize>().unwrap());
    let (mut length, mut commas, mut h) = (0, 0, 0u64);
    for seed in 1..=10 {
        let text = page(rows, seed);
        length += text.len();
        for b in text.bytes() {
            if b == b',' {
                commas += 1;
            }
            h = h.wrapping_mul(31).wrapping_add(b as u64);
        }
    }
    println!("{length} {commas} {h}");
}
