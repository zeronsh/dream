use crate::pure::active_lanes;
use crate::val::Val;
use dream_ir::{DigestOp, ShaOp, Type};

fn clmul(a: u64, b: u64) -> [u64; 2] {
    let r = (0..64).filter(|k| b >> k & 1 != 0).fold(0u128, |r, k| r ^ (a as u128) << k);
    [r as u64, (r >> 64) as u64]
}

fn crc32c(crc: u64, data: u64) -> u64 {
    let step = |c: u32, _| c >> 1 ^ 0x82f6_3b78 & 0u32.wrapping_sub(c & 1);
    data.to_le_bytes().iter().fold(crc as u32, |c, b| (0..8).fold(c ^ *b as u32, step)) as u64
}

fn words(x: [u64; 2]) -> [u32; 4] {
    [x[0] as u32, (x[0] >> 32) as u32, x[1] as u32, (x[1] >> 32) as u32]
}
fn pair(w: [u32; 4]) -> [u64; 2] {
    [w[0] as u64 | (w[1] as u64) << 32, w[2] as u64 | (w[3] as u64) << 32]
}

fn sha_message(first: bool, a: [u32; 4], b: [u32; 4]) -> [u32; 4] {
    if first {
        let s = |x: u32| x.rotate_right(7) ^ x.rotate_right(18) ^ x >> 3;
        return [a[0].wrapping_add(s(a[1])), a[1].wrapping_add(s(a[2])), a[2].wrapping_add(s(a[3])), a[3].wrapping_add(s(b[0]))];
    }
    let s = |x: u32| x.rotate_right(17) ^ x.rotate_right(19) ^ x >> 10;
    let (x, y) = (a[0].wrapping_add(s(b[2])), a[1].wrapping_add(s(b[3])));
    [x, y, a[2].wrapping_add(s(x)), a[3].wrapping_add(s(y))]
}

fn hashed([mut a, mut b, mut c, mut d]: [u32; 4], [mut e, mut f, mut g, mut h]: [u32; 4], wk: &[u32]) -> [[u32; 4]; 2] {
    for k in wk {
        let s = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let t = h.wrapping_add(s).wrapping_add(e & f ^ !e & g).wrapping_add(*k);
        let u = (a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22)).wrapping_add(a & b ^ a & c ^ b & c);
        (h, g, f, e, d, c, b, a) = (g, f, e, d.wrapping_add(t), c, b, a, t.wrapping_add(u));
    }
    [[a, b, c, d], [e, f, g, h]]
}
fn sha_rounds(cdgh: [u32; 4], abef: [u32; 4], wk: [u32; 4]) -> [u32; 4] {
    let ([f, e, b, a], [h, g, d, c]) = (abef, cdgh);
    let [[a, b, ..], [e, f, ..]] = hashed([a, b, c, d], [e, f, g, h], &wk[..2]);
    [f, e, b, a]
}

fn sha_512(op: ShaOp, a: [u64; 2], b: [u64; 2], c: [u64; 2]) -> [u64; 2] {
    let chosen = |e: u64, f: u64, g: u64| (e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41)).wrapping_add(e & f ^ !e & g);
    let most = |a: u64, b: u64, c: u64| (a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39)).wrapping_add(a & b ^ a & c ^ b & c);
    match op {
        ShaOp::Hash512 => {
            let first = a[1].wrapping_add(chosen(c[1], b[0], b[1]));
            [a[0].wrapping_add(chosen(first.wrapping_add(c[0]), c[1], b[0])), first]
        }
        ShaOp::HashSecond512 => {
            let first = a[1].wrapping_add(most(c[0], c[1], b[0]));
            [a[0].wrapping_add(most(first, c[0], c[1])), first]
        }
        _ => [0, 1].map(|k| a[k].wrapping_add(b[k].rotate_right(19) ^ b[k].rotate_right(61) ^ b[k] >> 6).wrapping_add(c[k])),
    }
}
fn sha_512_first(a: [u64; 2], b: [u64; 2]) -> [u64; 2] {
    let s = |x: u64| x.rotate_right(1) ^ x.rotate_right(8) ^ x >> 7;
    [a[0].wrapping_add(s(a[1])), a[1].wrapping_add(s(b[0]))]
}

const fn times(mut a: u8, mut b: u8) -> u8 {
    let mut r = 0;
    while b != 0 {
        r ^= a & 0u8.wrapping_sub(b & 1);
        a = a << 1 ^ 0x1b & 0u8.wrapping_sub(a >> 7);
        b >>= 1;
    }
    r
}
const fn substitute(x: u8) -> u8 {
    let square = times(x, x);
    let (mut inverse, mut power, mut k) = (1, square, 0);
    while k < 7 {
        inverse = times(inverse, power);
        power = times(power, power);
        k += 1;
    }
    inverse ^ inverse.rotate_left(1) ^ inverse.rotate_left(2) ^ inverse.rotate_left(3) ^ inverse.rotate_left(4) ^ 0x63
}
const fn tables() -> [[u8; 256]; 2] {
    let mut all = [[0; 256]; 2];
    let mut x = 0;
    while x < 256 {
        let y = substitute(x as u8);
        all[0][x] = y;
        all[1][y as usize] = x as u8;
        x += 1;
    }
    all
}
static TABLES: [[u8; 256]; 2] = tables();

fn aes_round(op: DigestOp, state: [u8; 16], key: [u8; 16]) -> [u8; 16] {
    use DigestOp::*;
    let backwards = matches!(op, AesDec | AesDecLast | AesUnkeyed | AesUnkeyedLast);
    let last = matches!(op, AesEncLast | AesDecLast | AesKeyedLast | AesUnkeyedLast);
    let before = matches!(op, AesKeyed | AesKeyedLast | AesUnkeyed | AesUnkeyedLast);
    let moved: [u8; 16] = std::array::from_fn(|i| {
        let (column, row) = (i / 4, i % 4);
        let from = if backwards { column + 4 - row } else { column + row } % 4;
        let x = state[from * 4 + row] ^ if before { key[from * 4 + row] } else { 0 };
        TABLES[backwards as usize][x as usize]
    });
    let by = if backwards { [14, 11, 13, 9] } else { [2, 3, 1, 1] };
    std::array::from_fn(|i| {
        let mixed = if last { moved[i] } else { (0..4).fold(0, |r, k| r ^ times(moved[i / 4 * 4 + (i + k) % 4], by[k])) };
        mixed ^ if before { 0 } else { key[i] }
    })
}

fn extract_bits(x: u64, mask: u64) -> u64 {
    (0..64).filter(|k| mask >> k & 1 != 0).enumerate().fold(0, |r, (n, k)| r | (x >> k & 1) << n)
}
fn deposit_bits(x: u64, mask: u64) -> u64 {
    (0..64).filter(|k| mask >> k & 1 != 0).enumerate().fold(0, |r, (n, k)| r | (x >> n & 1) << k)
}

fn bytes(x: [u64; 2]) -> [u8; 16] {
    (x[0] as u128 | (x[1] as u128) << 64).to_le_bytes()
}

fn block(op: DigestOp, a: [u64; 2], b: [u64; 2]) -> [u64; 2] {
    match op {
        DigestOp::ClmulLow => clmul(a[0], b[0]),
        DigestOp::ClmulHigh => clmul(a[1], b[1]),
        DigestOp::MulLow52 | DigestOp::MulHigh52 => [0, 1].map(|k| {
            const ALL: u64 = (1 << 52) - 1;
            let whole = (a[k] & ALL) as u128 * (b[k] & ALL) as u128;
            if op == DigestOp::MulLow52 { whole as u64 & ALL } else { (whole >> 52) as u64 }
        }),
        DigestOp::Crc32c => [crc32c(a[0], b[0]), 0],
        DigestOp::ExtractBits => [extract_bits(a[0], b[0]), 0],
        DigestOp::DepositBits => [deposit_bits(a[0], b[0]), 0],
        DigestOp::ShaMsg1 | DigestOp::ShaMsg2 => pair(sha_message(op == DigestOp::ShaMsg1, words(a), words(b))),
        DigestOp::Sha512Msg1 => sha_512_first(a, b),
        DigestOp::PackLanes => unreachable!(),
        _ => {
            let r = u128::from_le_bytes(aes_round(op, bytes(a), bytes(b)));
            [r as u64, (r >> 64) as u64]
        }
    }
}

fn packed_lanes(a: Val, chosen: Val) -> Val {
    let Ok(active) = active_lanes(&chosen) else { return Val::uninit(a.ty) };
    let mut kept = (0..a.ty.lanes()).filter(|k| active >> k & 1 != 0);
    Val::build(a.ty, |_| kept.next().map_or((0, 0), |k| (a.lane(k), a.lane_undef(k))))
}

pub fn digest(op: DigestOp, a: Val, b: Val) -> Val {
    if op == DigestOp::PackLanes {
        return packed_lanes(a, b);
    }
    if a.is_undef() || b.is_undef() {
        return Val::uninit(a.ty);
    }
    let mut out = Val::new(a.ty, 0);
    for k in (0..(a.ty.bytes() as usize).div_ceil(8)).step_by(2) {
        let r = block(op, [a.w[k], a.w[k + 1]], [b.w[k], b.w[k + 1]]);
        out.w[k..k + 2].copy_from_slice(&r);
    }
    out
}

pub fn sha(op: ShaOp, a: Val, b: Val, c: Val) -> Val {
    let mut out = Val::new(op.words(), 0);
    if a.is_undef() || b.is_undef() || if op == ShaOp::Rounds { c.lane_undef(0) | c.lane_undef(1) != 0 } else { c.is_undef() } {
        return Val::uninit(out.ty);
    }
    if op.words() == Type::I64.vec(2) {
        let [a, b, c] = [a, b, c].map(|v| [v.w[0], v.w[1]]);
        out.w[..2].copy_from_slice(&sha_512(op, a, b, c));
        return out;
    }
    let [a, b, c] = [a, b, c].map(|v| words([v.w[0], v.w[1]]));
    let r = match op {
        ShaOp::Rounds => sha_rounds(a, b, c),
        ShaOp::Hash => hashed(a, b, &c)[0],
        ShaOp::HashSecond => hashed(b, a, &c)[1],
        _ => sha_message(false, std::array::from_fn(|k| a[k].wrapping_add(if k < 3 { b[k + 1] } else { c[0] })), c),
    };
    out.w[..2].copy_from_slice(&pair(r));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn agrees_with_published_values() {
        assert_eq!(!(0..4).fold(!0u32 as u64, |c, _| crc32c(c, 0)) as u32, 0x8a91_36aa);
        let slow = |x: u8| {
            let inverse = (0..254).fold(1, |r, _| times(r, x));
            (1..5).fold(inverse, |r, k| r ^ inverse.rotate_left(k)) ^ 0x63
        };
        assert!((0..=255).all(|x| TABLES[0][x as usize] == slow(x) && TABLES[1][slow(x) as usize] == x));
        assert_eq!((TABLES[0][0], TABLES[0][0x53], TABLES[1][0xed]), (0x63, 0xed, 0x53));
        assert_eq!(clmul(3, 3), [5, 0]);
        assert_eq!(clmul(1 << 63, 2), [0, 1]);
        let state = u128::from_be_bytes(*b"\x19\x3d\xe3\xbe\xa0\xf4\xe2\x2b\x9a\xc6\x8d\x2a\xe9\xf8\x48\x08").to_be_bytes();
        let key = *b"\xa0\xfa\xfe\x17\x88\x54\x2c\xb1\x23\xa3\x39\x39\x2a\x6c\x76\x05";
        assert_eq!(aes_round(DigestOp::AesEnc, state, key), *b"\xa4\x9c\x7f\xf2\x68\x9f\x35\x2b\x6b\x5b\xea\x43\x02\x6a\x50\x49");
    }
}
