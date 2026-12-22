mod common;

#[inline(never)]
fn compare_bytes(a: &[u8], b: &[u8]) -> i32 {
    for (x, y) in a.iter().zip(b) {
        if x != y {
            return if x < y { -1 } else { 1 };
        }
    }
    0
}

#[inline(never)]
fn equal_i32(a: &[i32], b: &[i32]) -> bool {
    a.iter().zip(b).all(|(x, y)| x == y)
}

#[inline(never)]
fn equal_ignore_case(a: &[u8], b: &[u8]) -> bool {
    a.iter().zip(b).all(|(x, y)| x.to_ascii_lowercase() == y.to_ascii_lowercase())
}

fn order2(v: &mut [i32; 4], i: usize, j: usize) {
    let (x, y) = (v[i], v[j]);
    v[i] = x.min(y);
    v[j] = x.max(y);
}

#[inline(never)]
fn sort4_blocks(a: &[i32], b: &mut [i32]) {
    for (a, b) in a.chunks_exact(4).zip(b.chunks_exact_mut(4)) {
        let mut v = [a[0], a[1], a[2], a[3]];
        order2(&mut v, 0, 1);
        order2(&mut v, 2, 3);
        order2(&mut v, 0, 2);
        order2(&mut v, 1, 3);
        order2(&mut v, 1, 2);
        b.copy_from_slice(&v);
    }
}

#[inline(never)]
fn sort_columns(a: &mut [i32], row: usize) {
    let (p, rest) = a.split_at_mut(row);
    let (q, rest) = rest.split_at_mut(row);
    let (r, rest) = rest.split_at_mut(row);
    let s = &mut rest[..row];
    for i in 0..row {
        let mut v = [p[i], q[i], r[i], s[i]];
        order2(&mut v, 0, 1);
        order2(&mut v, 2, 3);
        order2(&mut v, 0, 2);
        order2(&mut v, 1, 3);
        order2(&mut v, 1, 2);
        p[i] = v[0];
        q[i] = v[1];
        r[i] = v[2];
        s[i] = v[3];
    }
}

#[inline(never)]
fn insertion_sort(from: &[i32], a: &mut [i32]) {
    for (from, a) in from.chunks_exact(16).zip(a.chunks_exact_mut(16)) {
        for i in 0..16 {
            let x = from[i];
            let mut j = i;
            while j > 0 && a[j - 1] > x {
                a[j] = a[j - 1];
                j -= 1;
            }
            a[j] = x;
        }
    }
}

#[inline(never)]
fn filter_positive(a: &[i32], b: &mut [i32]) -> usize {
    let mut o = 0;
    for x in a {
        b[o] = *x;
        o += (*x > 0) as usize;
    }
    o
}

#[inline(never)]
fn partition_i32(a: &[i32], b: &mut [i32], pivot: i32) -> usize {
    let (mut lo, mut hi) = (0, a.len());
    for x in a {
        if *x < pivot {
            b[lo] = *x;
            lo += 1;
        } else {
            hi -= 1;
            b[hi] = *x;
        }
    }
    lo
}

#[inline(never)]
fn dedup_sorted(a: &[i32], b: &mut [i32]) -> usize {
    if a.is_empty() {
        return 0;
    }
    let mut o = 1;
    b[0] = a[0];
    for i in 1..a.len() {
        if a[i] != a[i - 1] {
            b[o] = a[i];
            o += 1;
        }
    }
    o
}

#[inline(never)]
fn merge_sorted(a: &[i32], b: &[i32], c: &mut [i32]) {
    let (mut i, mut j) = (0, 0);
    for c in &mut c[..a.len() + b.len()] {
        if j >= b.len() || (i < a.len() && a[i] <= b[j]) {
            *c = a[i];
            i += 1;
        } else {
            *c = b[j];
            j += 1;
        }
    }
}

#[inline(never)]
fn intersect_sorted(a: &[i32], b: &[i32]) -> usize {
    let (mut i, mut j, mut c) = (0, 0, 0);
    while i < a.len() && j < b.len() {
        if a[i] == b[j] {
            c += 1;
            i += 1;
            j += 1;
        } else if a[i] < b[j] {
            i += 1;
        } else {
            j += 1;
        }
    }
    c
}

cases! { d, n, side, r;
    value "compare_bytes" 2 + compare_bytes(&d.text, &d.text) + compare_bytes(&d.text, &d.b1);
    value "equal_i32" equal_i32(&d.i1, &d.i1);
    value "equal_ignore_case" equal_ignore_case(&d.text, &d.text);
    effect "sort4_blocks" sort4_blocks(&d.i1, &mut d.i3);
    effect "sort_columns" { d.i3.copy_from_slice(&d.i1); sort_columns(&mut d.i3, n / 4); };
    effect "insertion_sort" insertion_sort(&d.i1, &mut d.i3);
    value "filter_positive" filter_positive(&d.i1, &mut d.i3);
    value "partition_i32" partition_i32(&d.i1, &mut d.i3, 0);
    value "dedup_sorted" dedup_sorted(&d.sorted, &mut d.i3);
    effect "merge_sorted" merge_sorted(&d.sorted[..n / 2], &d.sorted[n / 2..], &mut d.i3);
    value "intersect_mingled" intersect_sorted(&d.mingled[..n * 16], &d.mingled[n * 16..]);
    value "intersect_sorted" intersect_sorted(&d.sorted[..n / 2], &d.sorted[n / 4..n / 4 + n / 2]);
}
