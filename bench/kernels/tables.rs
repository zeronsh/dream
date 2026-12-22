mod common;

#[inline(never)]
fn histogram(a: &[u8]) -> u32 {
    let mut count = [0u32; 256];
    for x in a {
        count[*x as usize] += 1;
    }
    count.iter().fold(0, |m, x| m.max(*x))
}

#[inline(never)]
fn histogram4(a: &[u8]) -> u32 {
    let mut count = [[0u32; 256]; 4];
    for c in a.chunks_exact(4) {
        for k in 0..4 {
            count[k][c[k] as usize] += 1;
        }
    }
    (0..256).fold(0, |m, i| m.max(count[0][i] + count[1][i] + count[2][i] + count[3][i]))
}

#[inline(never)]
fn radix_pass(a: &[u32], b: &mut [i32], shift: u32) {
    let mut start = [0u32; 256];
    for x in a {
        start[(x >> (shift & 31) & 255) as usize] += 1;
    }
    let mut sum = 0;
    for s in &mut start {
        sum += std::mem::replace(s, sum);
    }
    for x in a {
        let s = &mut start[(x >> (shift & 31) & 255) as usize];
        b[*s as usize] = *x as i32;
        *s += 1;
    }
}

#[inline(never)]
fn gather_f32(a: &[f32], at: &[u32], b: &mut [f32]) {
    for (at, b) in at.iter().zip(b) {
        *b = a[*at as usize];
    }
}

#[inline(never)]
fn translate_u8(a: &[u8], table: &[u8; 256], b: &mut [u8]) -> u8 {
    for (a, b) in a.iter().zip(&mut *b) {
        *b = table[*a as usize];
    }
    b[0]
}

#[inline(never)]
fn prefix_sum(a: &[i32], b: &mut [i32]) {
    let mut s = 0i32;
    for (a, b) in a.iter().zip(b) {
        s = s.wrapping_add(*a);
        *b = s;
    }
}

#[inline(never)]
fn running_max(a: &[i32], b: &mut [i32]) {
    let mut m = i32::MIN;
    for (a, b) in a.iter().zip(b) {
        m = m.max(*a);
        *b = m;
    }
}

#[inline(never)]
fn delta_encode(a: &[i32], b: &mut [i32]) {
    let mut last = 0;
    for (a, b) in a.iter().zip(b) {
        *b = a.wrapping_sub(last);
        last = *a;
    }
}

#[inline(never)]
fn fnv1a(a: &[u8]) -> u32 {
    a.iter().fold(2166136261, |h, x| (h ^ *x as u32).wrapping_mul(16777619))
}

const CRC: [u32; 256] = {
    let mut t = [0; 256];
    let mut i = 0;
    while i < 256 {
        let mut x = i as u32;
        let mut k = 0;
        while k < 8 {
            x = if x & 1 == 1 { 0xedb88320 ^ x >> 1 } else { x >> 1 };
            k += 1;
        }
        t[i] = x;
        i += 1;
    }
    t
};

#[inline(never)]
fn crc32_bytes(a: &[u8]) -> u32 {
    !a.iter().fold(!0u32, |c, x| CRC[((c ^ *x as u32) & 255) as usize] ^ c >> 8)
}

#[inline(never)]
fn adler32(data: &[u8]) -> u32 {
    let (mut a, mut b) = (1u32, 0u32);
    for c in data.chunks(4096) {
        for x in c {
            a = a.wrapping_add(*x as u32);
            b = b.wrapping_add(a);
        }
        a %= 65521;
        b %= 65521;
    }
    b << 16 | a
}

#[inline(never)]
fn hash_words(a: &[u64]) -> u64 {
    let mut h = 0u64;
    for x in a {
        let mut x = x.wrapping_mul(0x9e3779b97f4a7c15);
        x ^= x >> 32;
        h = (h ^ x).wrapping_mul(0xbf58476d1ce4e5b9).rotate_left(27);
    }
    h
}

cases! { d, n, side, r;
    value "histogram" histogram(&d.b1);
    value "histogram4" histogram4(&d.b1);
    effect "radix_pass" radix_pass(&d.u2, &mut d.i3, 8);
    effect "gather_f32" gather_f32(&d.f1, &d.u1, &mut d.f3);
    value "translate_u8" translate_u8(&d.text, d.b2.first_chunk().unwrap(), &mut d.b3);
    effect "prefix_sum" prefix_sum(&d.i1, &mut d.i3);
    effect "running_max" running_max(&d.i1, &mut d.i3);
    effect "delta_encode" delta_encode(&d.i1, &mut d.i3);
    value "fnv1a" fnv1a(&d.b1);
    value "crc32_bytes" crc32_bytes(&d.b1);
    value "adler32" adler32(&d.b1);
    value "hash_words" hash_words(&d.w1);
}
