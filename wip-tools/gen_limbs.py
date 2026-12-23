import re,sys
out='''use std.alloc.Alloc
use std.intrinsics.{add_carry, mul_wide, sub_borrow}
use std.transform

const KARATSUBA: usize = 28
const KARATSUBA_SQUARE: usize = 44
const TRANSFORM: usize = 240
const TRANSFORM_SQUARE: usize = 300
const DIVIDE_IN_HALVES: usize = 50

@inline
fn step(a: u64, f: u64, high: u64, c: bool) -> (u64, u64, bool) {
    let (low, up) = mul_wide(a, f)
    let (x, d) = add_carry(low, high, c)
    (x, up, d)
}

pub fn significant(a: [u64]) -> usize
    ensures result <= a.len
{
    var n = a.len
    while n > 0 && a[n - 1] == 0 { n -= 1 }
    n
}

pub fn compare(a: [u64], b: [u64]) -> Ordering {
    if a.len != b.len {
        let (n, m) = (significant(a), significant(b))
        if n != m { return n.cmp(m) }
        return compare(a[..n], b[..n])
    }
    var i = a.len
    while i > 0 {
        i -= 1
        if a[i] != b[i] { return a[i].cmp(b[i]) }
    }
    Equal
}
'''
def long_loop(nm,args,blk,extra='',big=8):
    s=''
    if big==16:
        s+=f'''    while i + 16 <= n {{
        c = {nm}_block<16>({args})
        i += 16
    }}
    if i + 8 <= n {{
        c = {nm}_block<8>({args})
        i += 8
    }}
'''
    return s
for nm,op,doc in [("add","add_carry",0),("sub","sub_borrow",0)]:
    out+=f'''
@inline
fn {nm}_block<const N: usize>(mut r: [u64], a: [u64], b: [u64], at: usize, start: bool) -> bool
    requires a.len == r.len && b.len == r.len && at + N <= r.len
{{
    var c = start
    for k in 0..N {{
        let (x, d) = {op}(a[at + k], b[at + k], c)
        r[at + k] = x
        c = d
    }}
    c
}}

@noinline
pub fn {nm}(mut r: [u64], a: [u64], b: [u64], start: bool = false) -> bool
    requires a.len == r.len && b.len == r.len
{{
    let n = r.len
    var c = start
    var i = 0
    while i + 16 <= n {{
        c = {nm}_block<16>(mut r, a, b, i, c)
        i += 16
    }}
    if n & 8 != 0 && i + 8 <= n {{
        c = {nm}_block<8>(mut r, a, b, i, c)
        i += 8
    }}
    if n & 4 != 0 && i + 4 <= n {{
        c = {nm}_block<4>(mut r, a, b, i, c)
        i += 4
    }}
    while i < n {{
        c = {nm}_block<1>(mut r, a, b, i, c)
        i += 1
    }}
    c
}}
'''
for nm,op,one in [("add_to","add_carry","carry_on"),("sub_from","sub_borrow","borrow_on")]:
    out+=f'''
@inline
fn {nm}_block<const N: usize>(mut r: [u64], a: [u64], at: usize, start: bool) -> bool
    requires at + N <= r.len && at + N <= a.len
{{
    var c = start
    for k in 0..N {{
        let (x, d) = {op}(r[at + k], a[at + k], c)
        r[at + k] = x
        c = d
    }}
    c
}}

pub fn {one}(mut r: [u64], from: usize, start: bool) -> bool {{
    var c = start
    var i = from
    while c && i < r.len {{
        let (x, d) = {op}(r[i], 0, true)
        r[i] = x
        c = d
        i += 1
    }}
    c
}}

@noinline
pub fn {nm}(mut r: [u64], a: [u64], start: bool = false) -> bool
    requires a.len <= r.len
{{
    let n = a.len
    var c = start
    var i = 0
    while i + 16 <= n {{
        c = {nm}_block<16>(mut r, a, i, c)
        i += 16
    }}
    if n & 8 != 0 && i + 8 <= n {{
        c = {nm}_block<8>(mut r, a, i, c)
        i += 8
    }}
    if n & 4 != 0 && i + 4 <= n {{
        c = {nm}_block<4>(mut r, a, i, c)
        i += 4
    }}
    while i < n {{
        c = {nm}_block<1>(mut r, a, i, c)
        i += 1
    }}
    {one}(mut r, n, c)
}}
'''
for nm,op in [("times",None),("scale",0),("add_times","add_carry"),("sub_times","sub_borrow")]:
    inplace = op==0
    A='' if inplace else ', a: [u64]'
    a_='' if inplace else ', a'
    S='r' if inplace else 'a'
    req='at + N <= r.len' if inplace else 'a.len == r.len && at + N <= r.len'
    req2='' if inplace else '    requires a.len == r.len\n'
    if not op:
        body=f'''    var high = start
    var c = false
    for k in 0..N {{
        let (x, h, d) = step({S}[at + k], f, high, c)
        r[at + k] = x
        high = h
        c = d
    }}
    high +% c as u64
'''
    else:
        body=f'''    var x = [0u64; N]
    var high = start
    var c = false
    for k in 0..N {{
        let (y, h, d) = step(a[at + k], f, high, c)
        x[k] = y
        high = h
        c = d
    }}
    high = high +% c as u64
    c = false
    for k in 0..N {{
        let (y, d) = {op}(r[at + k], x[k], c)
        r[at + k] = y
        c = d
    }}
    high +% c as u64
'''
    out+=f'''
@inline
fn {nm}_block<const N: usize>(mut r: [u64]{A}, at: usize, f: u64, start: u64) -> u64
    requires {req}
{{
{body}}}

@noinline
pub fn {nm}(mut r: [u64]{A}, f: u64, start: u64 = 0) -> u64
{req2}{{
    let n = r.len
    var high = start
    var i = 0
    while i + 8 <= n {{
        high = {nm}_block<8>(mut r{a_}, i, f, high)
        i += 8
    }}
    if n & 4 != 0 && i + 4 <= n {{
        high = {nm}_block<4>(mut r{a_}, i, f, high)
        i += 4
    }}
    while i < n {{
        high = {nm}_block<1>(mut r{a_}, i, f, high)
        i += 1
    }}
    high
}}
'''
out+='''
pub fn shift_up(mut r: [u64], a: [u64], by: u32) -> u64
    requires r.len == a.len && by > 0 && by < 64
{
    if a.len == 0 { return 0 }
    r[0] = a[0] << by
    for i in 1..a.len { r[i] = a[i] << by | a[i - 1] >> 64 - by }
    a[a.len - 1] >> 64 - by
}

pub fn shift_down(mut r: [u64], a: [u64], by: u32) -> u64
    requires r.len == a.len && by > 0 && by < 64
{
    if a.len == 0 { return 0 }
    for i in 0..a.len - 1 { r[i] = a[i] >> by | a[i + 1] << 64 - by }
    r[a.len - 1] = a[a.len - 1] >> by
    a[0] << 64 - by
}

pub fn shift_up_here(mut r: [u64], by: u32) -> u64
    requires by > 0 && by < 64
{
    var out = 0u64
    for i in 0..r.len {
        let x = r[i]
        r[i] = x << by | out
        out = x >> 64 - by
    }
    out
}

pub fn shift_down_here(mut r: [u64], by: u32)
    requires by > 0 && by < 64
{
    let n = r.len
    if n == 0 { return }
    for i in 0..n - 1 { r[i] = r[i] >> by | r[i + 1] << 64 - by }
    r[n - 1] >>= by
}

fn multiply_short(mut r: [u64], a: [u64], b: [u64])
    requires r.len == a.len + b.len && b.len > 0 && a.len >= b.len
{
    let n = a.len
    r[n] = times(mut r[..n], a, b[0])
    for j in 1..b.len {
        r[n + j] = add_times(mut r[j..n + j], a, b[j])
    }
}

fn square_short(mut r: [u64], a: [u64])
    requires r.len == 2 * a.len && a.len > 0
{
    let n = a.len
    if n > 1 {
        r[n] = times(mut r[1..n], a[1..], a[0])
        for j in 1..n - 1 {
            r[n + j] = add_times(mut r[2 * j + 1..n + j], a[j + 1..], a[j])
        }
    }
    r[0] = 0
    r[2 * n - 1] = 0
    var top = 0u64
    var c = false
    for i in 0..n {
        let (low, high) = mul_wide(a[i], a[i])
        let (x, y) = (r[2 * i], r[2 * i + 1])
        let (s, d) = add_carry(x << 1 | top, low, c)
        let (t, e) = add_carry(y << 1 | x >> 63, high, d)
        top = y >> 63
        r[2 * i] = s
        r[2 * i + 1] = t
        c = e
    }
}

fn apart(mut r: [u64], a: [u64], b: [u64]) -> bool
    requires r.len == a.len && b.len <= a.len
{
    let n = b.len
    if a.len == n || significant(a[n..]) == 0 {
        if compare(a[..n], b) == Less {
            _ = sub(mut r[..n], b, a[..n])
            r[n..].fill(0)
            return true
        }
    }
    let c = sub(mut r[..n], a[..n], b)
    r[n..].copy_from(a[n..])
    _ = borrow_on(mut r, n, c)
    false
}

fn room_for(n: usize) -> usize
    ensures result == 4 * n + 256
{ 4 * n + 256 }

fn multiply_halves(mut r: [u64], a: [u64], b: [u64], mut t: [u64])
    requires a.len == b.len && r.len == 2 * a.len && a.len > 0 && t.len >= 4 * a.len + 256
{
    let n = a.len
    if n < KARATSUBA { return multiply_short(mut r, a, b) }
    let h = n - n / 2
    let less = apart(mut r[..h], a[..h], a[h..])
    let other = apart(mut r[h..2 * h], b[..h], b[h..])
    t.split_change(2 * h, |mut m, mut u| {
        multiply_halves(mut m, r[..h], r[h..2 * h], mut u)
        multiply_halves(mut r[..2 * h], a[..h], b[..h], mut u)
        multiply_halves(mut r[2 * h..], a[h..], b[h..], mut u)
        middle(mut r, m, mut u, h, less == other)
    })
}

fn middle(mut r: [u64], m: [u64], mut u: [u64], h: usize, minus: bool) {
    let k = 2 * h
    let rest = r.len - k
    u[..k].copy_from(r[..k])
    var top = add_to(mut u[..k], r[k..]) as i64
    if minus {
        top -= sub_from(mut u[..k], m) as i64
    } else {
        top += add_to(mut u[..k], m) as i64
    }
    u[k] = top as u64
    _ = rest
    _ = add_to(mut r[h..], u[..if h + k + 1 <= r.len { k + 1 } else { k }])
}

fn square_halves(mut r: [u64], a: [u64], mut t: [u64])
    requires r.len == 2 * a.len && a.len > 0 && t.len >= 4 * a.len + 256
{
    let n = a.len
    if n < KARATSUBA_SQUARE { return square_short(mut r, a) }
    let h = n - n / 2
    _ = apart(mut r[..h], a[..h], a[h..])
    t.split_change(2 * h, |mut m, mut u| {
        square_halves(mut m, r[..h], mut u)
        square_halves(mut r[..2 * h], a[..h], mut u)
        square_halves(mut r[2 * h..], a[h..], mut u)
        middle(mut r, m, mut u, h, true)
    })
}

pub fn square(mut r: [u64], a: [u64])
    needs Alloc
    requires r.len == 2 * a.len
{
    let n = a.len
    if n == 0 { return }
    if n < KARATSUBA_SQUARE { return square_short(mut r, a) }
    if n >= TRANSFORM_SQUARE && 2 * n <= transform.LONGEST { return transform.multiply(mut r, a, a) }
    var t: Vec<u64> = [0; room_for(n)]
    square_halves(mut r, a, mut t)
}

pub fn multiply(mut r: [u64], a: [u64], b: [u64])
    needs Alloc
    requires r.len == a.len + b.len
{
    if a.len < b.len { return multiply(mut r, b, a) }
    let (n, m) = (a.len, b.len)
    if m == 0 {
        r.fill(0)
        return
    }
    if m < KARATSUBA { return multiply_short(mut r, a, b) }
    if m >= TRANSFORM && n < 3 * m && n + m <= transform.LONGEST { return transform.multiply(mut r, a, b) }
    if n == m && m <= transform.LONGEST / 2 {
        var t: Vec<u64> = [0; room_for(n)]
        return multiply_halves(mut r, a, b, mut t)
    }
    multiply_pieces(mut r, a, b)
}

fn multiply_pieces(mut r: [u64], a: [u64], b: [u64])
    needs Alloc
    requires r.len == a.len + b.len && a.len >= b.len && b.len > 0
{
    let most = transform.LONGEST / 2
    let m = if b.len > most { most } else { b.len }
    let piece = if m >= TRANSFORM && 2 * m <= most { 2 * m } else { m }
    var u: Vec<u64> = [0; piece + b.len]
    r.fill(0)
    var i = 0
    while i < a.len {
        let k = if a.len - i < piece { a.len - i } else { piece }
        if b.len > most {
            var j = 0
            while j < b.len {
                let l = if b.len - j < most { b.len - j } else { most }
                multiply(mut u[..k + l], a[i..i + k], b[j..j + l])
                _ = add_to(mut r[i + j..], u[..k + l])
                j += l
            }
        } else {
            multiply(mut u[..k + b.len], a[i..i + k], b)
            _ = add_to(mut r[i..], u[..k + b.len])
        }
        i += k
    }
}

pub fn reciprocal(d: u64) -> u64
    requires d >= 1 << 63
{
    let d9 = d >> 55
    let v0 = ((1u64 << 19) - 3 * 256) / d9
    let d40 = (d >> 24) + 1
    let v1 = (v0 << 11) -% (v0 *% v0 *% d40 >> 40) -% 1
    let v2 = (v1 << 13) +% (v1 *% ((1u64 << 60) -% v1 *% d40) >> 47)
    let odd = d & 1
    let d63 = (d >> 1) +% odd
    let e = (v2 >> 1 & 0u64 -% odd) -% v2 *% d63
    let (_, h) = mul_wide(v2, e)
    let v3 = (v2 <<% 31) +% (h >> 1)
    let (low, high) = mul_wide(v3, d)
    let (_, c) = add_carry(low, d, false)
    v3 -% (high +% d +% c as u64)
}

@inline
pub fn divide_two(high: u64, low: u64, d: u64, v: u64) -> (u64, u64) {
    let (q0, q1) = mul_wide(high, v)
    let (l, c) = add_carry(q0, low, false)
    let (h, _) = add_carry(q1, high, c)
    var q = h +% 1
    var r = low -% q *% d
    if r > l {
        q -%= 1
        r +%= d
    }
    if r >= d {
        q +%= 1
        r -%= d
    }
    (q, r)
}

pub struct Divisor {
    d: u64
    v: u64
    shift: u32
}

impl Divisor {
    pub fn of(d: u64) -> Divisor
        requires d > 0
    {
        let shift = d.leading_zeros()
        let whole = d <<% shift
        Divisor { d: whole, v: reciprocal(whole | 1 << 63), shift }
    }
}

pub fn divide_one(mut q: [u64], a: [u64], by: Divisor, start: u64 = 0) -> u64
    requires q.len == a.len
{
    let n = a.len
    if n == 0 { return start }
    let (d, v, s) = (by.d, by.v, by.shift)
    var i = n
    if s == 0 {
        var r = start
        while i > 0 {
            i -= 1
            let (x, y) = divide_two(r, a[i], d, v)
            q[i] = x
            r = y
        }
        return r
    }
    var above = a[n - 1]
    var r = start <<% s | above >>% 64 - s
    while i > 1 {
        i -= 1
        let below = a[i - 1]
        let (x, y) = divide_two(r, above <<% s | below >>% 64 - s, d, v)
        q[i] = x
        r = y
        above = below
    }
    let (x, y) = divide_two(r, above <<% s, d, v)
    q[0] = x
    y >>% s
}

pub fn divide_one_here(mut q: [u64], by: Divisor, start: u64 = 0) -> u64 {
    let (d, v, s) = (by.d, by.v, by.shift)
    var r = start <<% s
    var i = q.len
    while i > 0 {
        i -= 1
        let x = q[i]
        let high = if s == 0 { r } else { r | x >>% 64 - s }
        let (y, z) = divide_two(high, x <<% s, d, v)
        q[i] = y
        r = z
    }
    r >>% s
}

pub fn remainder_one(a: [u64], by: Divisor, start: u64 = 0) -> u64 {
    let (d, v, s) = (by.d, by.v, by.shift)
    var r = start <<% s
    var i = a.len
    while i > 0 {
        i -= 1
        let x = a[i]
        let high = if s == 0 { r } else { r | x >>% 64 - s }
        r = divide_two(high, x <<% s, d, v).1
    }
    r >>% s
}

fn reciprocal_of_two(d1: u64, d0: u64) -> u64
    requires d1 >= 1 << 63
{
    var v = reciprocal(d1)
    var p = d1 *% v +% d0
    if p < d0 {
        v -%= 1
        if p >= d1 {
            v -%= 1
            p -%= d1
        }
        p -%= d1
    }
    let (t0, t1) = mul_wide(v, d0)
    p +%= t1
    if p < t1 {
        v -%= 1
        if p > d1 || p == d1 && t0 >= d0 { v -%= 1 }
    }
    v
}

fn divide_short(mut q: [u64], mut u: [u64], d: [u64], v: u64) -> bool
    requires d.len >= 2 && u.len == q.len + d.len
{
    let n = d.len
    let (d1, d0) = (d[n - 1], d[n - 2])
    let m = q.len
    var over = false
    if compare(u[m..], d) != Less {
        _ = sub_from(mut u[m..], d)
        over = true
    }
    var i = m
    while i > 0 {
        i -= 1
        let (u2, u1, u0) = (u[i + n], u[i + n - 1], u[i + n - 2])
        if u2 == d1 && u1 == d0 {
            let c = sub_times(mut u[i..i + n], d, u64.MAX)
            u[i + n] = 0
            _ = c
            q[i] = u64.MAX
            continue
        }
        let (p0, p1) = mul_wide(u2, v)
        let (l, c) = add_carry(p0, u1, false)
        var x = p1 +% u2 +% c as u64
        var r1 = u1 -% x *% d1
        let (t0, t1) = mul_wide(d0, x)
        x +%= 1
        let (a0, b0) = sub_borrow(u0, t0, false)
        let (a1, _) = sub_borrow(r1, t1, b0)
        let (s0, b1) = sub_borrow(a0, d0, false)
        let (s1, _) = sub_borrow(a1, d1, b1)
        r1 = s1
        var r0 = s0
        if r1 >= l {
            x -%= 1
            let (y0, c0) = add_carry(r0, d0, false)
            let (y1, _) = add_carry(r1, d1, c0)
            r0 = y0
            r1 = y1
        }
        if r1 > d1 || r1 == d1 && r0 >= d0 {
            x +%= 1
            let (y0, c0) = sub_borrow(r0, d0, false)
            let (y1, _) = sub_borrow(r1, d1, c0)
            r0 = y0
            r1 = y1
        }
        let c = sub_times(mut u[i..i + n - 2], d[..n - 2], x)
        let (y0, c0) = sub_borrow(r0, c, false)
        let (y1, c1) = sub_borrow(r1, 0, c0)
        u[i + n - 2] = y0
        u[i + n - 1] = y1
        u[i + n] = 0
        if c1 {
            x -%= 1
            _ = add_to(mut u[i..i + n], d)
        }
        q[i] = x
    }
    over
}

fn divide_halves(mut q: [u64], mut u: [u64], d: [u64], v: u64, mut t: [u64]) -> bool
    needs Alloc
    requires q.len == d.len && u.len == 2 * d.len && d.len >= 4 && t.len >= d.len
{
    let n = d.len
    let k = n / 2
    let h = n - k
    var over = divide_level(mut q[k..], mut u[2 * k..], d[k..], v, mut t)
    multiply(mut t[..n], q[k..], d[..k])
    var c = sub_from(mut u[k..k + n], t[..n]) as i64
    if over { c += sub_from(mut u[n..n + k], d[..k]) as i64 }
    while c != 0 {
        if borrow_on(mut q[k..], 0, true) { over = false }
        c -= add_to(mut u[k..k + n], d) as i64
    }
    let more = divide_level(mut q[..k], mut u[h..h + 2 * k], d[h..], v, mut t)
    multiply(mut t[..n], d[..h], q[..k])
    c = sub_from(mut u[..n], t[..n]) as i64
    if more { c += sub_from(mut u[k..n], d[..h]) as i64 }
    while c != 0 {
        _ = borrow_on(mut q[..k], 0, true)
        c -= add_to(mut u[..n], d) as i64
    }
    over
}

fn divide_level(mut q: [u64], mut u: [u64], d: [u64], v: u64, mut t: [u64]) -> bool
    needs Alloc
    requires q.len == d.len && u.len == 2 * d.len && d.len >= 2 && t.len >= d.len
{
    if d.len < DIVIDE_IN_HALVES { divide_short(mut q, mut u, d, v) } else { divide_halves(mut q, mut u, d, v, mut t) }
}

pub fn divide(mut q: [u64], mut u: [u64], d: [u64])
    needs Alloc
    requires d.len >= 2 && d[d.len - 1] >= 1 << 63 && u.len == q.len + d.len
{
    let n = d.len
    let v = reciprocal_of_two(d[n - 1], d[n - 2])
    if n < DIVIDE_IN_HALVES || q.len < DIVIDE_IN_HALVES {
        _ = divide_short(mut q, mut u, d, v)
        return
    }
    var t: Vec<u64> = [0; n]
    if q.len < n {
        divide_by_top(mut q, mut u, d, v, mut t)
        return
    }
    var i = q.len
    let first = q.len % n
    if first > 0 {
        i -= first
        if first < DIVIDE_IN_HALVES {
            _ = divide_short(mut q[i..], mut u[i..], d, v)
        } else {
            divide_by_top(mut q[i..], mut u[i..], d, v, mut t)
        }
    }
    while i > 0 {
        i -= n
        _ = divide_halves(mut q[i..i + n], mut u[i..i + 2 * n], d, v, mut t)
    }
}

fn divide_by_top(mut q: [u64], mut u: [u64], d: [u64], v: u64, mut t: [u64])
    needs Alloc
    requires d.len > q.len && u.len == q.len + d.len && t.len >= d.len && q.len >= 2
{
    let (n, k) = (d.len, q.len)
    let rest = n - k
    let over = divide_level(mut q, mut u[rest..], d[rest..], v, mut t)
    multiply(mut t[..n], q, d[..rest])
    var c = sub_from(mut u[..n], t[..n]) as i64
    if over { c += sub_from(mut u[k..n], d[..rest]) as i64 }
    while c != 0 {
        _ = borrow_on(mut q, 0, true)
        c -= add_to(mut u[..n], d) as i64
    }
}
'''
lines=out.split('\n'); o=[]
for i,l in enumerate(lines):
    if re.match(r'\s*(pub )?fn ',l):
        j=i
        while lines[j].rstrip()[-1:] not in '{}' or lines[j].strip()=='' : j+=1
        if any('requires' in q for q in lines[i:j+1]): o.append(re.match(r'\s*',l).group(0)+'@checked')
    o.append(l)
open('/home/user/dream/std/limbs.dream','w').write('\n'.join(o))
