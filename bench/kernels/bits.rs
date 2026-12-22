mod common;

#[inline(never)]
fn popcount_u64(a: &[u64]) -> u64 {
    a.iter().map(|x| x.count_ones() as u64).sum()
}

#[inline(never)]
fn hamming(a: &[u64], b: &[u64]) -> u64 {
    a.iter().zip(b).map(|(x, y)| (x ^ y).count_ones() as u64).sum()
}

#[inline(never)]
fn reverse_bits(a: &[u32], b: &mut [i32]) {
    for (x, b) in a.iter().zip(b) {
        let mut x = *x;
        x = (x >> 1 & 0x55555555) | (x & 0x55555555) << 1;
        x = (x >> 2 & 0x33333333) | (x & 0x33333333) << 2;
        x = (x >> 4 & 0x0f0f0f0f) | (x & 0x0f0f0f0f) << 4;
        x = (x >> 8 & 0x00ff00ff) | (x & 0x00ff00ff) << 8;
        *b = (x >> 16 | x << 16) as i32;
    }
}

fn spread(v: u32) -> u64 {
    let mut x = v as u64;
    x = (x | x << 16) & 0x0000ffff0000ffff;
    x = (x | x << 8) & 0x00ff00ff00ff00ff;
    x = (x | x << 4) & 0x0f0f0f0f0f0f0f0f;
    x = (x | x << 2) & 0x3333333333333333;
    (x | x << 1) & 0x5555555555555555
}

#[inline(never)]
fn morton(a: &[u32], b: &[u32], c: &mut [u64]) {
    for ((a, b), c) in a.iter().zip(b).zip(c) {
        *c = spread(*a) | spread(*b) << 1;
    }
}

#[inline(never)]
fn leading_zeros(a: &[u32]) -> u64 {
    a.iter().map(|x| x.leading_zeros() as u64).sum()
}

#[inline(never)]
fn set_bits(a: &[u64]) -> u64 {
    let mut s = 0;
    for (i, x) in a.iter().enumerate() {
        let mut x = *x;
        while x != 0 {
            s += i as u64 * 64 + x.trailing_zeros() as u64;
            x &= x - 1;
        }
    }
    s
}

#[inline(never)]
fn rotate_mix(a: &[u32], b: &mut [i32]) {
    for (x, b) in a.iter().zip(b) {
        *b = (x.rotate_left(7) ^ x.rotate_left(18) ^ x >> 3).wrapping_add(*x) as i32;
    }
}

#[inline(never)]
fn byte_swap(a: &[u32], b: &mut [i32]) {
    for (x, b) in a.iter().zip(b) {
        *b = x.swap_bytes() as i32;
    }
}

#[inline(never)]
fn xorshift(mut s: u64, n: usize) -> u64 {
    let mut t = 0u64;
    for _ in 0..n {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        t = t.wrapping_add(s);
    }
    t
}

#[inline(never)]
fn pack_flags(a: &[i32], b: &mut [u8]) -> usize {
    let mut o = 0;
    for (a, b) in a.chunks_exact(8).zip(b) {
        let mut x = 0;
        for (j, a) in a.iter().enumerate() {
            x |= ((*a < 0) as u8) << j;
        }
        *b = x;
        o += 1;
    }
    o
}

cases! { d, n, side, r;
    value "popcount_u64" popcount_u64(&d.w1);
    value "hamming" hamming(&d.w1, &d.w2);
    effect "reverse_bits" reverse_bits(&d.u2, &mut d.i3);
    effect "morton" morton(&d.u1, &d.u2, &mut d.w3);
    value "leading_zeros" leading_zeros(&d.u2);
    value "set_bits" set_bits(&d.w1);
    effect "rotate_mix" rotate_mix(&d.u2, &mut d.i3);
    effect "byte_swap" byte_swap(&d.u2, &mut d.i3);
    value "xorshift" xorshift(r as u64 + 1, n);
    value "pack_flags" pack_flags(&d.i1, &mut d.b3);
}
