use crate::compress::{expand, is_short};
use crate::imm::{branch_distance, jump_distance, store_distance};
use crate::op::{FORMS, Form};

const ROUNDINGS: [&str; 8] = ["rne", "rtz", "rdn", "rup", "rmm", "", "", "dyn"];
const CONTROLS: [(u32, &str); 6] = [(0xc00, "cycle"), (0xc01, "time"), (0xc02, "instret"), (0x001, "fflags"), (0x002, "frm"), (0x003, "fcsr")];

pub fn find(w: u32) -> Option<&'static Form> {
    FORMS.iter().filter(|f| w & f.mask == f.bits & f.mask).max_by_key(|f| f.mask.count_ones())
}

pub fn decode(w: u32, at: u64) -> Option<String> {
    let form = find(w)?;
    let x = |at: u32| format!("x{}", w >> at & 31);
    let f = |at: u32| format!("f{}", w >> at & 31);
    let v = |at: u32| format!("v{}", w >> at & 31);
    let to = |d: i32| format!("{:#x}", at.wrapping_add(d as i64 as u64));
    let mut name = form.name.to_owned();
    if w & 0x7f == 0x2f {
        name.push_str(["", ".rl", ".aq", ".aqrl"][(w >> 25 & 3) as usize]);
    }
    let mut args = vec![];
    for c in form.args.bytes() {
        args.push(match c {
            b',' => continue,
            b'd' => x(7),
            b's' => x(15),
            b't' => x(20),
            b'D' => f(7),
            b'S' => f(15),
            b'T' => f(20),
            b'R' => f(27),
            b'i' => (w as i32 >> 20).to_string(),
            b'6' => (w >> 20 & 63).to_string(),
            b'5' => (w >> 20 & 31).to_string(),
            b'o' => format!("{}({})", w as i32 >> 20, x(15)),
            b'q' => format!("{}({})", store_distance(w), x(15)),
            b'b' => format!("({})", x(15)),
            b'p' => to(branch_distance(w)),
            b'a' => to(jump_distance(w)),
            b'u' => (w >> 12).to_string(),
            b'm' if w >> 12 & 7 == 7 => continue,
            b'm' => ROUNDINGS[(w >> 12 & 7) as usize].into(),
            b'f' => format!("{}, {}", ordering(w >> 24), ordering(w >> 20)),
            b'v' => v(7),
            b'w' => v(20),
            b'x' => v(15),
            b'y' => ((w >> 15 << 27) as i32 >> 27).to_string(),
            b'z' => (w >> 15 & 31).to_string(),
            b'r' => (w >> 15 & 31 | w >> 21 & 32).to_string(),
            b'M' if w >> 25 & 1 != 0 => continue,
            b'M' => "v0.t".into(),
            b'N' => "v0".into(),
            b'k' => shape(w >> 20 & 0x3ff),
            b'c' => CONTROLS.iter().find(|c| c.0 == w >> 20).map_or_else(|| (w >> 20).to_string(), |c| c.1.into()),
            c => unreachable!("no operand is written {}", c as char),
        });
    }
    Some(if args.is_empty() { name } else { format!("{name} {}", args.join(", ")) })
}
fn shape(kind: u32) -> String {
    let parts = ["m1", "m2", "m4", "m8", "", "mf8", "mf4", "mf2"][(kind & 7) as usize];
    format!("e{}, {parts}, {}, {}", 8 << (kind >> 3 & 7), if kind & 64 != 0 { "ta" } else { "tu" }, if kind & 128 != 0 { "ma" } else { "mu" })
}
fn ordering(bits: u32) -> String {
    ['w', 'r', 'o', 'i'].iter().enumerate().rev().filter(|(k, _)| bits >> k & 1 != 0).map(|(_, c)| c).collect()
}

pub struct Instructions<'a> {
    bytes: &'a [u8],
    at: usize,
}
pub fn instructions(bytes: &[u8]) -> Instructions<'_> {
    Instructions { bytes, at: 0 }
}
impl Iterator for Instructions<'_> {
    type Item = (u32, u32, u32);
    fn next(&mut self) -> Option<(u32, u32, u32)> {
        let left = &self.bytes[self.at..];
        let at = self.at as u32;
        if left.len() < 2 {
            return None;
        }
        if is_short(left[0]) || left.len() < 4 {
            self.at += 2;
            return Some((at, u16::from_le_bytes([left[0], left[1]]) as u32, 2));
        }
        self.at += 4;
        Some((at, u32::from_le_bytes([left[0], left[1], left[2], left[3]]), 4))
    }
}

pub fn disassemble(bytes: &[u8]) -> Vec<(u32, String)> {
    let text = |(at, w, size): (u32, u32, u32)| {
        let whole = if size == 2 { expand(w as u16) } else { Some(w) };
        let line = match whole {
            None if w == 0 => "unimp".into(),
            None => format!(".half {w:#06x}"),
            Some(w) => decode(w, at as u64).unwrap_or_else(|| format!(".word {w:#010x}")),
        };
        (at, line)
    };
    instructions(bytes).map(text).collect()
}
