mod common;

#[inline(never)]
fn sub_saturate(a: &[u8], b: &[u8], o: &mut [u8]) {
    for ((x, y), o) in a.iter().zip(b).zip(o) {
        *o = if x > y { x - y } else { 0 };
    }
}

#[inline(never)]
fn distance_u8(a: &[u8], b: &[u8], o: &mut [u8]) {
    for ((x, y), o) in a.iter().zip(b).zip(o) {
        *o = if x > y { x - y } else { y - x };
    }
}

#[inline(never)]
fn add_saturate_i32(a: &[i32], b: &[i32], o: &mut [i32]) {
    for ((x, y), o) in a.iter().zip(b).zip(o) {
        let s = *x as i64 * 65536 + *y as i64 * 65536;
        *o = if s > i32::MAX as i64 {
            i32::MAX
        } else if s < i32::MIN as i64 {
            i32::MIN
        } else {
            s as i32
        };
    }
}

#[inline(never)]
fn scale_q15(a: &[i16], k: i16, o: &mut [i16]) {
    for (x, o) in a.iter().zip(o) {
        *o = ((*x as i32 * k as i32 + 16384) >> 15) as i16;
    }
}

#[inline(never)]
fn bounce_back(v: &[i32], x: &mut [i32], limit: i32) -> usize {
    let mut turned = 0;
    for (v, x) in v.iter().zip(x) {
        let mut y = x.checked_add(*v).unwrap();
        if y > limit {
            y = limit - (y - limit) / 4;
            turned += 1;
        }
        if y < 0 {
            y = y.checked_neg().unwrap();
            turned += 1;
        }
        *x = y;
    }
    turned
}

#[inline(never)]
fn raise_where(a: &mut [i32], b: &[u8], k: u8) {
    for (x, y) in a.iter_mut().zip(b) {
        if *y > k {
            *x = x.checked_add(1).unwrap();
        }
    }
}

#[inline(never)]
fn buckets_f32(a: &[f32], b: &mut [i32]) {
    b[..64].fill(0);
    for x in a {
        let k = (x * 0.5) as i32;
        b[k.clamp(0, 63) as usize] += 1;
    }
}

#[inline(never)]
fn weigh_buckets(a: &[u8], w: &[f32], b: &mut [f32]) {
    b[..256].fill(0.0);
    for (x, w) in a.iter().zip(w) {
        b[*x as usize] += w;
    }
}

#[inline(never)]
fn running_count(a: &[u8], k: u8, b: &mut [i32]) {
    let mut c = 0;
    for (x, y) in a.iter().zip(b) {
        c += (*x == k) as i32;
        *y = c;
    }
}

#[inline(never)]
fn mean_of_three(a: &[i16], b: &mut [i16]) {
    for (w, y) in a.windows(3).zip(&mut b[1..]) {
        *y = ((w[0] as u16 as u32 + w[1] as u16 as u32 + w[2] as u16 as u32) / 3) as i16;
    }
}

cases! { d, n, side, r;
    effect "sub_saturate" sub_saturate(&d.b1, &d.b2, &mut d.b3);
    effect "distance_u8" distance_u8(&d.b1, &d.b2, &mut d.b3);
    effect "add_saturate_i32" add_saturate_i32(&d.i1, &d.i2, &mut d.i3);
    effect "scale_q15" scale_q15(&d.s1, 20000, &mut d.s3);
    value "bounce_back" bounce_back(&d.i1, &mut d.i3, 1000000);
    effect "raise_where" raise_where(&mut d.i3, &d.b1, 128);
    effect "buckets_f32" buckets_f32(&d.f1, &mut d.i3);
    effect "weigh_buckets" weigh_buckets(&d.b1, &d.f1, &mut d.f3);
    effect "running_count" running_count(&d.text, b' ', &mut d.i3);
    effect "mean_of_three" mean_of_three(&d.s1, &mut d.s3);
}
