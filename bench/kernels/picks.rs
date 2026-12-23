mod common;

#[inline(never)]
fn argmax_f32(a: &[f32]) -> usize {
    let mut at = 0;
    for i in 1..a.len() {
        if a[i] > a[at] {
            at = i;
        }
    }
    at
}

#[inline(never)]
fn last_min(a: &[i32]) -> usize {
    let (mut least, mut at) = (i32::MAX, 0);
    for (i, x) in a.iter().enumerate() {
        if *x <= least {
            least = *x;
            at = i;
        }
    }
    at
}

#[inline(never)]
fn min_and_max(a: &[f64]) -> f64 {
    let (mut lo, mut hi) = (a[0], a[0]);
    for x in a {
        if *x < lo {
            lo = *x;
        }
        if *x > hi {
            hi = *x;
        }
    }
    hi - lo
}

#[inline(never)]
fn max_where(a: &[i32], b: &[u8], k: u8) -> i32 {
    let mut m = i32::MIN;
    for (x, y) in a.iter().zip(b) {
        if *y < k && *x > m {
            m = *x;
        }
    }
    m
}

#[inline(never)]
fn first_above(a: &[f64], k: f64) -> usize {
    a.iter().position(|x| *x > k).unwrap_or(a.len())
}

#[inline(never)]
fn last_index_of(a: &[i32], x: i32) -> usize {
    a.iter().rposition(|y| *y == x).unwrap_or(a.len())
}

#[inline(never)]
fn is_sorted(a: &[i32]) -> bool {
    for i in 1..a.len() {
        if a[i - 1] > a[i] {
            return false;
        }
    }
    true
}

#[inline(never)]
fn nearly_equal(a: &[f64], b: &[f64], e: f64) -> bool {
    a.iter().zip(b).all(|(x, y)| (x - y).abs() <= e)
}

#[inline(never)]
fn places_above(a: &[i32], k: i32, b: &mut [i32]) -> usize {
    let mut c = 0;
    for (i, x) in a.iter().enumerate() {
        if *x > k {
            b[c] = i as i32;
            c += 1;
        }
    }
    c
}

#[inline(never)]
fn without_spaces(a: &[u8], b: &mut [u8]) -> usize {
    let mut c = 0;
    for x in a {
        if *x != b' ' {
            b[c] = *x;
            c += 1;
        }
    }
    c
}

#[inline(never)]
fn clamp_f32(a: &[f32], b: &mut [f32], lo: f32, hi: f32) {
    for (x, y) in a.iter().zip(b) {
        *y = if *x < lo {
            lo
        } else if *x > hi {
            hi
        } else {
            *x
        };
    }
}

#[inline(never)]
fn clip_in_place(a: &mut [i16], k: i16) {
    for x in a {
        if *x > k {
            *x = k;
        } else if *x < -k {
            *x = -k;
        }
    }
}

#[inline(never)]
fn choose_by_flag(c: &[u8], a: &[f32], b: &[f32], o: &mut [f32]) {
    for (((o, c), a), b) in o.iter_mut().zip(c).zip(a).zip(b) {
        *o = if *c & 1 != 0 { *a } else { *b };
    }
}

#[inline(never)]
fn four_classes(a: &[u8]) -> u64 {
    let (mut letters, mut digits, mut spaces, mut others) = (0u64, 0u64, 0u64, 0u64);
    for x in a {
        match x {
            b'a'..=b'z' | b'A'..=b'Z' => letters += 1,
            b'0'..=b'9' => digits += 1,
            b' ' | b'\n' => spaces += 1,
            _ => others += 1,
        }
    }
    letters * 1000003 + digits * 10007 + spaces * 101 + others
}

cases! { d, n, side, r;
    value "argmax_f32" argmax_f32(&d.f1);
    value "last_min" last_min(&d.i2);
    value "min_and_max" min_and_max(&d.d1).to_bits();
    value "max_where" max_where(&d.i1, &d.b1, 40);
    value "first_above" first_above(&d.d1, 1000.0);
    value "last_index_of" last_index_of(&d.sorted, -1);
    value "is_sorted" is_sorted(&d.sorted);
    value "nearly_equal" nearly_equal(&d.d1, &d.d2, 1000.0);
    value "places_above" places_above(&d.i1, 1000, &mut d.i3);
    value "without_spaces" without_spaces(&d.text, &mut d.b3);
    effect "clamp_f32" clamp_f32(&d.f1, &mut d.f3, 10.0, 90.0);
    effect "clip_in_place" { d.s3.copy_from_slice(&d.s1); clip_in_place(&mut d.s3, 9000); };
    effect "choose_by_flag" choose_by_flag(&d.b1, &d.f1, &d.f2, &mut d.f3);
    value "four_classes" four_classes(&d.text);
}
