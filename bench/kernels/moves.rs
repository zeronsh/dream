mod common;

#[inline(never)]
fn interleave_f32(a: &[f32], b: &[f32], o: &mut [f32]) {
    for ((o, a), b) in o.chunks_exact_mut(2).zip(a).zip(b) {
        o[0] = *a;
        o[1] = *b;
    }
}

#[inline(never)]
fn stereo_to_mono(a: &[i16], b: &mut [i16]) {
    for (a, b) in a.chunks_exact(2).zip(b) {
        *b = ((a[0] as i32 + a[1] as i32) / 2) as i16;
    }
}

#[inline(never)]
fn reverse_copy(a: &[i32], b: &mut [i32]) {
    for (x, y) in a.iter().rev().zip(b) {
        *y = *x;
    }
}

#[inline(never)]
fn reverse_in_place(a: &mut [f64]) {
    let (mut i, mut j) = (0, a.len());
    while i + 1 < j {
        j -= 1;
        a.swap(i, j);
        i += 1;
    }
}

#[inline(never)]
fn every_third(a: &[i32], b: &mut [i32]) {
    for (x, y) in a.chunks_exact(3).zip(b) {
        *y = x[0];
    }
}

#[inline(never)]
fn spread_by_four(a: &[i32], b: &mut [i32]) {
    for (x, y) in a.iter().zip(b.chunks_exact_mut(4)) {
        y[0] = *x;
    }
}

#[inline(never)]
fn make_room(a: &mut [i32], at: usize, x: i32) {
    for i in (at + 1..a.len()).rev() {
        a[i] = a[i - 1];
    }
    a[at] = x;
}

#[inline(never)]
fn swap_neighbours(a: &[u8], b: &mut [u8]) {
    for (x, y) in a.chunks_exact(2).zip(b.chunks_exact_mut(2)) {
        y[0] = x[1];
        y[1] = x[0];
    }
}

#[inline(never)]
fn fill_places(a: &mut [f64], k: f64) {
    for (i, x) in a.iter_mut().enumerate() {
        *x = i as f64 * k;
    }
}

#[inline(never)]
fn sum_from_behind(a: &[f64], b: &mut [f64]) {
    let mut s = 0.0;
    for (x, y) in a.iter().zip(b).rev() {
        s += x;
        *y = s;
    }
}

#[inline(never)]
fn words_to_f64(a: &[u64], b: &mut [f64]) {
    for (x, y) in a.iter().zip(b) {
        *y = *x as f64;
    }
}

#[inline(never)]
fn u32_to_f32(a: &[u32], b: &mut [f32]) {
    for (x, y) in a.iter().zip(b) {
        *y = *x as f32;
    }
}

#[inline(never)]
fn unit_to_byte(a: &[f32], b: &mut [u8]) {
    for (x, y) in a.iter().zip(b) {
        let x = x * 2.0 + 0.5;
        *y = (if x < 0.0 {
            0.0
        } else if x > 255.0 {
            255.0
        } else {
            x
        }) as i32 as u8;
    }
}

#[inline(never)]
fn split_colors(a: &[u32], b: &mut [u8]) {
    for (x, y) in a.iter().zip(b.chunks_exact_mut(4)) {
        y[0] = *x as u8;
        y[1] = (*x >> 8) as u8;
        y[2] = (*x >> 16) as u8;
        y[3] = (*x >> 24) as u8;
    }
}

#[inline(never)]
fn join_planes(r: &[u8], g: &[u8], o: &mut [u8]) {
    for ((r, g), o) in r.iter().zip(g).zip(o.chunks_exact_mut(4)) {
        o[0] = *r;
        o[1] = *g;
        o[2] = *r ^ *g;
        o[3] = 255;
    }
}

cases! { d, n, side, r;
    effect "interleave_f32" interleave_f32(&d.f1[..n / 2], &d.f2[..n / 2], &mut d.f3);
    effect "stereo_to_mono" stereo_to_mono(&d.s1, &mut d.s3[..n / 2]);
    effect "reverse_copy" reverse_copy(&d.i1, &mut d.i3);
    effect "reverse_in_place" { d.d3.copy_from_slice(&d.d1); reverse_in_place(&mut d.d3); };
    effect "every_third" every_third(&d.i1, &mut d.i3);
    effect "spread_by_four" spread_by_four(&d.i1, &mut d.i3);
    effect "make_room" make_room(&mut d.i3, r % 16, r as i32);
    effect "swap_neighbours" swap_neighbours(&d.b1, &mut d.b3);
    effect "fill_places" fill_places(&mut d.d3, 0.25);
    effect "sum_from_behind" sum_from_behind(&d.d1, &mut d.d3);
    effect "words_to_f64" words_to_f64(&d.w1, &mut d.d3);
    effect "u32_to_f32" u32_to_f32(&d.u2, &mut d.f3);
    effect "unit_to_byte" unit_to_byte(&d.f1, &mut d.b3);
    effect "split_colors" split_colors(&d.u2[..n / 4], &mut d.b3);
    effect "join_planes" join_planes(&d.b1[..n / 4], &d.b2[..n / 4], &mut d.b3);
}
