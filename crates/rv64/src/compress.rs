use crate::imm::{branch_distance, fits, jump_distance, store_distance};

const fn bits(v: u32, at: u32, len: u32) -> u32 {
    v >> at & ((1 << len) - 1)
}
const fn near(r: u32) -> bool {
    r >= 8 && r < 16
}
fn load_or_store(kind: u32, wide: bool, r: u32, base: u32, off: u32) -> Option<u16> {
    let scale = if wide { 7 } else { 3 };
    if off & scale != 0 {
        return None;
    }
    let is_store = kind & 4 != 0;
    if base == 2 && off < if wide { 512 } else { 256 } {
        let field = match (is_store, wide) {
            (true, true) => bits(off, 3, 3) << 10 | bits(off, 6, 3) << 7,
            (true, false) => bits(off, 2, 4) << 9 | bits(off, 6, 2) << 7,
            (false, true) => bits(off, 5, 1) << 12 | bits(off, 3, 2) << 5 | bits(off, 6, 3) << 2,
            (false, false) => bits(off, 5, 1) << 12 | bits(off, 2, 3) << 4 | bits(off, 6, 2) << 2,
        };
        return Some((kind << 13 | field | if is_store { r << 2 } else { r << 7 } | 2) as u16);
    }
    if !near(r) || !near(base) || off >= if wide { 256 } else { 128 } {
        return None;
    }
    let field = if wide { bits(off, 6, 2) << 5 } else { bits(off, 2, 1) << 6 | bits(off, 6, 1) << 5 };
    Some((kind << 13 | bits(off, 3, 3) << 10 | field | (base & 7) << 7 | (r & 7) << 2) as u16)
}
fn small(kind: u32, d: u32, v: i32) -> Option<u16> {
    let v = v as u32;
    Some((kind << 13 | bits(v, 5, 1) << 12 | d << 7 | bits(v, 0, 5) << 2 | 1) as u16)
}

pub fn jump(distance: i32) -> Option<u16> {
    let v = distance as u32;
    fits(distance as i64, 12).then(|| {
        let field = bits(v, 11, 1) << 12 | bits(v, 4, 1) << 11 | bits(v, 8, 2) << 9 | bits(v, 10, 1) << 8 | bits(v, 6, 1) << 7 | bits(v, 7, 1) << 6 | bits(v, 1, 3) << 3 | bits(v, 5, 1) << 2;
        (0xa001 | field) as u16
    })
}
pub fn is_near_branch(w: u32) -> bool {
    bits(w, 0, 7) == 0x63 && bits(w, 13, 2) == 0 && bits(w, 20, 5) == 0 && near(bits(w, 15, 5))
}
pub fn branch(w: u32, distance: i32) -> Option<u16> {
    let v = distance as u32;
    (is_near_branch(w) && fits(distance as i64, 9)).then(|| {
        let field = bits(v, 8, 1) << 12 | bits(v, 3, 2) << 10 | bits(v, 6, 2) << 5 | bits(v, 1, 2) << 3 | bits(v, 5, 1) << 2;
        ((6 | bits(w, 12, 1)) << 13 | (bits(w, 15, 5) & 7) << 7 | field | 1) as u16
    })
}

pub fn compress(w: u32, more: bool) -> Option<u16> {
    let (op, d, f3, s, t) = (bits(w, 0, 7), bits(w, 7, 5), bits(w, 12, 3), bits(w, 15, 5), bits(w, 20, 5));
    let imm = w as i32 >> 20;
    let six = fits(imm as i64, 6);
    let pair = |form: u32, r: u32| Some((form | (d & 7) << 7 | (r & 7) << 2) as u16);
    match (op, f3) {
        (0x13, 0) if imm == 0 && d != 0 && s != 0 => Some((0x8002 | d << 7 | s << 2) as u16),
        (0x13, 0) if w == 0x13 => Some(1),
        (0x13, 0) if d == 0 => None,
        (0x13, 0) if s == 0 && six => small(2, d, imm),
        (0x13, 0) if s == d && six => small(0, d, imm),
        (0x13, 0) if s == 2 && d == 2 && imm & 15 == 0 && fits(imm as i64, 10) => {
            let v = imm as u32;
            Some((0x6101 | bits(v, 9, 1) << 12 | bits(v, 4, 1) << 6 | bits(v, 6, 1) << 5 | bits(v, 7, 2) << 3 | bits(v, 5, 1) << 2) as u16)
        }
        (0x13, 0) if s == 2 && near(d) && imm > 0 && imm & 3 == 0 && imm < 1024 => {
            let v = imm as u32;
            Some((bits(v, 4, 2) << 11 | bits(v, 6, 4) << 7 | bits(v, 2, 1) << 6 | bits(v, 3, 1) << 5 | (d & 7) << 2) as u16)
        }
        (0x1b, 0) if s == d && d != 0 && six => small(1, d, imm),
        (0x13, 1) if w >> 26 == 0 && s == d && d != 0 && imm != 0 => small(0, d, imm).map(|c| c & !3 | 2),
        (0x13, 5) if w >> 26 & !16 == 0 && s == d && near(d) && imm & 63 != 0 => {
            let v = imm as u32;
            Some((0x8001 | bits(v, 5, 1) << 12 | bits(w, 30, 1) << 10 | (d & 7) << 7 | bits(v, 0, 5) << 2) as u16)
        }
        (0x13, 7) if s == d && near(d) && six => {
            let v = imm as u32;
            Some((0x8801 | bits(v, 5, 1) << 12 | (d & 7) << 7 | bits(v, 0, 5) << 2) as u16)
        }
        (0x13, 7) if more && s == d && near(d) && imm == 255 => pair(0x9c61, 0),
        (0x13, 4) if more && s == d && near(d) && imm == -1 => pair(0x9c61, 5),
        (0x13, 1) if more && s == d && near(d) && w >> 20 == 0x604 => pair(0x9c61, 1),
        (0x13, 1) if more && s == d && near(d) && w >> 20 == 0x605 => pair(0x9c61, 3),
        (0x3b, 4) if more && s == d && near(d) && w >> 20 == 0x080 => pair(0x9c61, 2),
        (0x3b, 0) if more && s == d && near(d) && w >> 20 == 0x080 => pair(0x9c61, 4),
        (0x37, _) if d != 0 && d != 2 && w >> 12 != 0 && fits((w as i32 >> 12) as i64, 6) => small(3, d, w as i32 >> 12),
        (0x33, 0) if w >> 25 == 0 && d != 0 && t != 0 && s == 0 => Some((0x8002 | d << 7 | t << 2) as u16),
        (0x33, 0) if w >> 25 == 0 && d != 0 && t != 0 && s == d => Some((0x9002 | d << 7 | t << 2) as u16),
        (0x33, 0) if w >> 25 == 0 && d != 0 && s != 0 && t == d => Some((0x9002 | d << 7 | s << 2) as u16),
        (0x33 | 0x3b, _) if near(d) && near(s) && near(t) => {
            let (form, commutes) = match (op, f3, w >> 25) {
                (0x33, 0, 0x20) => (0x8c01, false),
                (0x33, 4, 0) => (0x8c21, true),
                (0x33, 6, 0) => (0x8c41, true),
                (0x33, 7, 0) => (0x8c61, true),
                (0x3b, 0, 0x20) => (0x9c01, false),
                (0x3b, 0, 0) => (0x9c21, true),
                (0x33, 0, 1) if more => (0x9c41, true),
                _ => return None,
            };
            match () {
                () if s == d => pair(form, t),
                () if t == d && commutes => pair(form, s),
                () => None,
            }
        }
        (0x67, 0) if imm == 0 && s != 0 && d < 2 => Some((0x8002 | d << 12 | s << 7) as u16),
        (0x03, 2 | 3) if imm >= 0 && (d != 0 || s != 2) => load_or_store(f3, f3 == 3, d, s, imm as u32),
        (0x07, 3) if imm >= 0 => load_or_store(1, true, d, s, imm as u32),
        (0x23 | 0x27, _) if store_distance(w) >= 0 => {
            let off = store_distance(w) as u32;
            match (op, f3) {
                (0x23, 2) => load_or_store(6, false, t, s, off),
                (0x23, 3) => load_or_store(7, true, t, s, off),
                (0x27, 3) => load_or_store(5, true, t, s, off),
                (0x23, 0) if more && near(s) && near(t) && off < 4 => Some((0x8800 | (s & 7) << 7 | (off & 1) << 6 | (off >> 1) << 5 | (t & 7) << 2) as u16),
                (0x23, 1) if more && near(s) && near(t) && off & !2 == 0 => Some((0x8c00 | (s & 7) << 7 | (off >> 1) << 5 | (t & 7) << 2) as u16),
                _ => None,
            }
        }
        (0x03, 4) if more && near(d) && near(s) && (0..4).contains(&imm) => Some((0x8000 | (s & 7) << 7 | (imm as u32 & 1) << 6 | (imm as u32 >> 1) << 5 | (d & 7) << 2) as u16),
        (0x03, 1 | 5) if more && near(d) && near(s) && imm & !2 == 0 => Some((0x8400 | (s & 7) << 7 | ((f3 == 1) as u32) << 6 | (imm as u32 >> 1) << 5 | (d & 7) << 2) as u16),
        (0x73, 0) if w == 0x0010_0073 => Some(0x9002),
        _ => None,
    }
}

pub fn expand(c: u16) -> Option<u32> {
    let c = c as u32;
    let sign = |v: u32, len: u32| ((v << (32 - len)) as i32 >> (32 - len)) as u32;
    let (d, t) = (bits(c, 7, 5), bits(c, 2, 5));
    let (near_d, near_t) = (bits(c, 7, 3) + 8, bits(c, 2, 3) + 8);
    let six = sign(bits(c, 12, 1) << 5 | t, 6);
    let i = |op: u32, d: u32, s: u32, v: u32| Some(op | d << 7 | s << 15 | v << 20);
    let r = |op: u32, d: u32, s: u32, t: u32| Some(op | d << 7 | s << 15 | t << 20);
    let store = |op: u32, t: u32, s: u32, v: u32| Some(op | t << 20 | s << 15 | crate::imm::store_field(v as i32));
    let wide = bits(c, 10, 3) << 3 | bits(c, 5, 2) << 6;
    let narrow = bits(c, 10, 3) << 3 | bits(c, 6, 1) << 2 | bits(c, 5, 1) << 6;
    match (c & 3, c >> 13) {
        (0, 0) => {
            let v = bits(c, 11, 2) << 4 | bits(c, 7, 4) << 6 | bits(c, 6, 1) << 2 | bits(c, 5, 1) << 3;
            if v == 0 { None } else { i(0x13, near_t, 2, v) }
        }
        (0, 1) => i(0x3007, near_t, near_d, wide),
        (0, 2) => i(0x2003, near_t, near_d, narrow),
        (0, 3) => i(0x3003, near_t, near_d, wide),
        (0, 4) => {
            let byte = bits(c, 6, 1) | bits(c, 5, 1) << 1;
            match bits(c, 10, 3) {
                0 => i(0x4003, near_t, near_d, byte),
                1 => i(if byte & 1 != 0 { 0x1003 } else { 0x5003 }, near_t, near_d, byte & 2),
                2 => store(0x23, near_t, near_d, byte),
                3 if byte & 1 == 0 => store(0x1023, near_t, near_d, byte),
                _ => None,
            }
        }
        (0, 5) => store(0x3027, near_t, near_d, wide),
        (0, 6) => store(0x2023, near_t, near_d, narrow),
        (0, 7) => store(0x3023, near_t, near_d, wide),
        (1, 0) => i(0x13, d, d, six),
        (1, 1) if d != 0 => i(0x1b, d, d, six),
        (1, 2) => i(0x13, d, 0, six),
        (1, 3) if d == 2 => {
            let v = bits(c, 12, 1) << 9 | bits(c, 6, 1) << 4 | bits(c, 5, 1) << 6 | bits(c, 3, 2) << 7 | bits(c, 2, 1) << 5;
            if v == 0 { None } else { i(0x13, 2, 2, sign(v, 10)) }
        }
        (1, 3) if six != 0 => Some(0x37 | d << 7 | six << 12),
        (1, 4) => match (bits(c, 10, 2), bits(c, 12, 1), bits(c, 5, 2)) {
            (0, ..) => i(0x5013, near_d, near_d, six & 63),
            (1, ..) => i(0x5013, near_d, near_d, six & 63 | 0x400),
            (2, ..) => i(0x7013, near_d, near_d, six),
            (_, 0, 0) => r(0x4000_0033, near_d, near_d, near_t),
            (_, 0, 1) => r(0x4033, near_d, near_d, near_t),
            (_, 0, 2) => r(0x6033, near_d, near_d, near_t),
            (_, 0, _) => r(0x7033, near_d, near_d, near_t),
            (_, _, 0) => r(0x4000_003b, near_d, near_d, near_t),
            (_, _, 1) => r(0x3b, near_d, near_d, near_t),
            (_, _, 2) => r(0x0200_0033, near_d, near_d, near_t),
            _ => match bits(c, 2, 3) {
                0 => i(0x7013, near_d, near_d, 255),
                1 => i(0x1013, near_d, near_d, 0x604),
                2 => i(0x403b, near_d, near_d, 0x080),
                3 => i(0x1013, near_d, near_d, 0x605),
                4 => i(0x3b, near_d, near_d, 0x080),
                5 => i(0x4013, near_d, near_d, 0xfff),
                _ => None,
            },
        },
        (1, 5) => Some(0x6f | crate::imm::jump_field(jump_target(c))),
        (1, 6 | 7) => Some(0x63 | (c >> 13 & 1) << 12 | near_d << 15 | crate::imm::branch_field(branch_target(c))),
        (2, 0) => i(0x1013, d, d, six & 63),
        (2, 1 | 3) => i(if c >> 13 == 1 { 0x3007 } else { 0x3003 }, d, 2, bits(c, 12, 1) << 5 | bits(c, 5, 2) << 3 | bits(c, 2, 3) << 6),
        (2, 2) => i(0x2003, d, 2, bits(c, 12, 1) << 5 | bits(c, 4, 3) << 2 | bits(c, 2, 2) << 6),
        (2, 4) => match (bits(c, 12, 1), d, t) {
            (0, 0, 0) => None,
            (link, d, 0) if d != 0 => i(0x67, link, d, 0),
            (1, 0, 0) => Some(0x0010_0073),
            (0, d, t) => i(0x13, d, t, 0),
            (_, d, t) => r(0x33, d, d, t),
        },
        (2, 5 | 7) => store(if c >> 13 == 5 { 0x3027 } else { 0x3023 }, t, 2, bits(c, 10, 3) << 3 | bits(c, 7, 3) << 6),
        (2, 6) => store(0x2023, t, 2, bits(c, 9, 4) << 2 | bits(c, 7, 2) << 6),
        _ => None,
    }
}
fn jump_target(c: u32) -> i32 {
    let v = bits(c, 12, 1) << 11 | bits(c, 11, 1) << 4 | bits(c, 9, 2) << 8 | bits(c, 8, 1) << 10 | bits(c, 7, 1) << 6 | bits(c, 6, 1) << 7 | bits(c, 3, 3) << 1 | bits(c, 2, 1) << 5;
    (v << 20) as i32 >> 20
}
fn branch_target(c: u32) -> i32 {
    let v = bits(c, 12, 1) << 8 | bits(c, 10, 2) << 3 | bits(c, 5, 2) << 6 | bits(c, 3, 2) << 1 | bits(c, 2, 1) << 5;
    (v << 23) as i32 >> 23
}

pub const fn is_short(low: u8) -> bool {
    low & 3 != 3
}
pub fn distance_of(w: u32) -> Option<i32> {
    match w & 0x7f {
        0x63 => Some(branch_distance(w)),
        0x6f => Some(jump_distance(w)),
        _ => None,
    }
}
