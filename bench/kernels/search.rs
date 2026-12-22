mod common;

#[inline(never)]
fn find_byte(a: &[u8], x: u8) -> usize {
    a.iter().position(|y| *y == x).unwrap_or(a.len())
}

#[inline(never)]
fn find_i32(a: &[i32], x: i32) -> usize {
    a.iter().position(|y| *y == x).unwrap_or(a.len())
}

#[inline(never)]
fn lower_bound(a: &[i32], x: i32) -> usize {
    let (mut lo, mut hi) = (0, a.len());
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if a[mid] < x {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

#[inline(never)]
fn lookup_all(sorted: &[i32], keys: &[u32]) -> u64 {
    keys.iter().map(|k| lower_bound(sorted, *k as i32) as u64).sum()
}

#[inline(never)]
fn all_below(a: &[i32], limit: i32) -> bool {
    a.iter().all(|x| *x < limit)
}

#[inline(never)]
fn mismatch(a: &[u8], b: &[u8]) -> usize {
    a.iter().zip(b).position(|(x, y)| x != y).unwrap_or(a.len())
}

#[inline(never)]
fn find_pair(a: &[u8], x: u8, y: u8) -> usize {
    a.windows(2).position(|w| w[0] == x && w[1] == y).unwrap_or(a.len())
}

#[inline(never)]
fn find_word(a: &[u8], w: &[u8]) -> usize {
    for i in 0..a.len() + 1 - w.len() {
        let mut j = 0;
        while j < w.len() && a[i + j] == w[j] {
            j += 1;
        }
        if j == w.len() {
            return i;
        }
    }
    a.len()
}

#[inline(never)]
fn rfind_byte(a: &[u8], x: u8) -> usize {
    a.iter().rposition(|y| *y == x).unwrap_or(a.len())
}

#[inline(never)]
fn next_line(a: &[u8], from: usize) -> usize {
    a[from..].iter().position(|x| *x == b'\n').map_or(a.len(), |i| from + i)
}

#[inline(never)]
fn walk_lines(a: &[u8]) -> u64 {
    let (mut s, mut i) = (0u64, 0);
    while i < a.len() {
        let e = next_line(a, i);
        s = s.wrapping_mul(31).wrapping_add((e - i) as u64);
        i = e + 1;
    }
    s
}

cases! { d, n, side, r;
    value "find_byte" find_byte(&d.text, b'#');
    value "find_i32" find_i32(&d.i1, 100000);
    value "lookup_all" lookup_all(&d.sorted, &d.u1);
    value "all_below" all_below(&d.i1, 40000);
    value "mismatch" mismatch(&d.b1[..n / 2], &d.b1[n / 2..]) + mismatch(&d.text, &d.text);
    value "find_pair" find_pair(&d.text, b'}', b'#');
    value "find_word" find_word(&d.text, b"the lazy");
    value "rfind_byte" rfind_byte(&d.text, b'#');
    value "walk_lines" walk_lines(&d.text);
}
