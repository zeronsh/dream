mod common;

#[inline(never)]
fn highest_first(a: &[f32], k: f32, b: &mut [u8]) {
    for (x, out) in a.chunks_exact(8).zip(b) {
        let mut m = 0u8;
        for y in x {
            m = m << 1 | (*y > k) as u8;
        }
        *out = m;
    }
}

#[inline(never)]
fn lowest_first(a: &[u8], k: u8, b: &mut [u64]) {
    for (x, out) in a.chunks_exact(64).zip(b) {
        let mut m = 0u64;
        for (i, y) in x.iter().enumerate() {
            m |= ((*y == k) as u64) << i;
        }
        *out = m;
    }
}

#[inline(never)]
fn moving_bit(a: &[i16], b: &[i16], o: &mut [i32]) {
    for ((x, y), out) in a.chunks_exact(32).zip(b.chunks_exact(32)).zip(o) {
        let (mut m, mut bit) = (0u32, 1u32);
        for i in 0..32 {
            if x[i] < y[i] {
                m |= bit;
            }
            bit <<= 1;
        }
        *out = m as i32;
    }
}

#[inline(never)]
fn bits_to_bytes(a: &[u64], b: &mut [u8]) {
    for i in 0..b.len().min(a.len()) {
        b[i] = (a[i / 64] >> (i % 64) & 1) as u8;
    }
}

#[inline(never)]
fn flags_of_order(a: &[f64], b: &[f64], o: &mut [u8]) {
    for ((x, y), o) in a.iter().zip(b).zip(o) {
        *o = (x < y) as u8 | ((x == y) as u8) << 1 | ((x > y) as u8) << 2;
    }
}

#[inline(never)]
fn any_and_all(a: &[f32]) -> u32 {
    let (mut any, mut all) = (false, true);
    for x in a {
        any |= *x > 127.0;
        all &= *x >= 0.0;
    }
    any as u32 * 2 + all as u32
}

cases! { d, n, side, r;
    effect "highest_first" highest_first(&d.f1, 60.0, &mut d.b3);
    effect "lowest_first" lowest_first(&d.text, b' ', &mut d.w3);
    effect "moving_bit" moving_bit(&d.s1, &d.s2, &mut d.i3);
    effect "bits_to_bytes" bits_to_bytes(&d.w1, &mut d.b3);
    effect "flags_of_order" flags_of_order(&d.d1, &d.d2, &mut d.b3);
    value "any_and_all" any_and_all(&d.f1);
}
