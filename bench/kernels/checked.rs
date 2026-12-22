mod common;

#[inline(never)]
fn checked_sum(a: &[i32]) -> i32 {
    a.iter().fold(0i32, |s, x| s.checked_add(*x).unwrap())
}

#[inline(never)]
fn checked_dot(a: &[i32], b: &[i32]) -> i64 {
    a.iter().zip(b).fold(0i64, |s, (x, y)| s.checked_add((*x as i64).checked_mul(*y as i64).unwrap()).unwrap())
}

#[inline(never)]
fn checked_add(a: &[i32], b: &[i32], c: &mut [i32]) {
    for ((a, b), c) in a.iter().zip(b).zip(c) {
        *c = a.checked_add(*b).unwrap();
    }
}

#[inline(never)]
fn checked_scale(a: &[i32], k: i32, c: &mut [i32]) {
    for (a, c) in a.iter().zip(c) {
        *c = a.checked_mul(k).unwrap();
    }
}

#[inline(never)]
fn checked_index(at: &[u32], a: &[i32]) -> u64 {
    at.iter().map(|i| a[*i as usize] as u32 as u64).sum()
}

#[inline(never)]
fn checked_horner(a: &[u8]) -> i32 {
    a.iter().fold(0i32, |s, x| (s % 1000).checked_mul(31).unwrap().checked_add(*x as i32).unwrap())
}

#[inline(never)]
fn checked_sum64(a: &[i32]) -> i64 {
    a.iter().fold(0i64, |s, x| s.checked_add(*x as i64).unwrap())
}

cases! { d, n, side, r;
    value "checked_sum" checked_sum(&d.i1) as u32;
    value "checked_dot" checked_dot(&d.i1, &d.i2);
    effect "checked_add" checked_add(&d.i1, &d.i2, &mut d.i3);
    effect "checked_scale" checked_scale(&d.i1, (r % 100) as i32, &mut d.i3);
    value "checked_index" checked_index(&d.u1, &d.i1);
    value "checked_horner" checked_horner(&d.b1) as u32;
    value "checked_sum64" checked_sum64(&d.i1);
}
