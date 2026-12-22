mod common;

#[inline(never)]
fn count_spaces(a: &[u8]) -> usize {
    a.iter().filter(|x| matches!(x, b' ' | b'\n' | b'\t')).count()
}

#[inline(never)]
fn is_ascii(a: &[u8]) -> bool {
    a.iter().fold(0, |x, y| x | y) < 128
}

#[inline(never)]
fn to_upper(a: &[u8], b: &mut [u8]) {
    for (a, b) in a.iter().zip(b) {
        *b = if a.is_ascii_lowercase() { a - 32 } else { *a };
    }
}

#[inline(never)]
fn count_words(a: &[u8]) -> usize {
    let (mut c, mut inside) = (0, false);
    for x in a {
        let letter = (x | 32).is_ascii_lowercase();
        c += (letter && !inside) as usize;
        inside = letter;
    }
    c
}

#[inline(never)]
fn hex_encode(a: &[u8], b: &mut [u8]) {
    let digits = b"0123456789abcdef";
    for (a, b) in a.iter().zip(b.chunks_exact_mut(2)) {
        b[0] = digits[(a >> 4) as usize];
        b[1] = digits[(a & 15) as usize];
    }
}

const ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

#[inline(never)]
fn base64_encode(a: &[u8], b: &mut [u8]) -> usize {
    let mut o = 0;
    for (a, b) in a.chunks_exact(3).zip(b.chunks_exact_mut(4)) {
        let x = (a[0] as u32) << 16 | (a[1] as u32) << 8 | a[2] as u32;
        b[0] = ALPHABET[(x >> 18) as usize & 63];
        b[1] = ALPHABET[(x >> 12) as usize & 63];
        b[2] = ALPHABET[(x >> 6) as usize & 63];
        b[3] = ALPHABET[x as usize & 63];
        o += 4;
    }
    o
}

#[inline(never)]
fn base64_decode(a: &[u8], b: &mut [u8]) -> usize {
    let mut value = [64u8; 256];
    for (i, x) in ALPHABET.iter().enumerate() {
        value[*x as usize] = i as u8;
    }
    let mut o = 0;
    for (a, b) in a.chunks_exact(4).zip(b.chunks_exact_mut(3)) {
        let v = |i: usize| (value[a[i] as usize] & 63) as u32;
        let x = v(0) << 18 | v(1) << 12 | v(2) << 6 | v(3);
        b[0] = (x >> 16) as u8;
        b[1] = (x >> 8) as u8;
        b[2] = x as u8;
        o += 3;
    }
    o
}

#[inline(never)]
fn utf8_count(a: &[u8]) -> usize {
    a.iter().filter(|x| **x & 0xc0 != 0x80).count()
}

#[inline(never)]
fn utf8_valid(a: &[u8]) -> bool {
    let mut i = 0;
    while i < a.len() {
        let extra = match a[i] {
            0..0x80 => {
                i += 1;
                continue;
            }
            0xc2..0xe0 => 1,
            0xe0..0xf0 => 2,
            0xf0..0xf5 => 3,
            _ => return false,
        };
        if i + extra >= a.len() {
            return false;
        }
        for k in 1..=extra {
            if a[i + k] & 0xc0 != 0x80 {
                return false;
            }
        }
        i += extra + 1;
    }
    true
}

#[inline(never)]
fn parse_numbers(a: &[u8]) -> u64 {
    let (mut sum, mut x) = (0u64, 0u64);
    for c in a {
        if c.is_ascii_digit() {
            x = x.wrapping_mul(10).wrapping_add((c - b'0') as u64);
        } else {
            sum = sum.wrapping_add(x);
            x = 0;
        }
    }
    sum.wrapping_add(x)
}

#[inline(never)]
fn reverse_u8(a: &[u8], b: &mut [u8]) {
    for (a, b) in a.iter().rev().zip(b) {
        *b = *a;
    }
}

#[inline(never)]
fn swap_case(a: &mut [u8]) {
    for x in a {
        if x.is_ascii_lowercase() {
            *x -= 32;
        } else if x.is_ascii_uppercase() {
            *x += 32;
        }
    }
}

cases! { d, n, side, r;
    value "count_spaces" count_spaces(&d.text);
    value "is_ascii" is_ascii(&d.text);
    effect "to_upper" to_upper(&d.text, &mut d.b3);
    value "count_words" count_words(&d.text);
    effect "hex_encode" hex_encode(&d.b1, &mut d.b3);
    value "base64_encode" base64_encode(&d.b1, &mut d.b3);
    value "base64_decode" base64_decode(&d.text, &mut d.b3);
    value "utf8_count" utf8_count(&d.b1);
    value "utf8_valid" utf8_valid(&d.text);
    value "parse_numbers" parse_numbers(&d.text);
    effect "reverse_u8" reverse_u8(&d.b1, &mut d.b3);
    effect "swap_case" { d.b3[..n].copy_from_slice(&d.text); swap_case(&mut d.b3[..n]); };
}
