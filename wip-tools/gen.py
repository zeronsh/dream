out='''use std.intrinsics.{add_carry, mul_wide, sub_borrow}

@inline
fn step(a: u64, f: u64, high: u64, c: bool) -> (u64, u64, bool) {
    let (low, up) = mul_wide(a, f)
    let (x, d) = add_carry(low, high, c)
    (x, up, d)
}
'''
for nm,op in [("add","add_carry"),("sub","sub_borrow")]:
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
    while i + 8 <= n {{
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
for nm,op in [("times",None),("add_times","add_carry"),("sub_times","sub_borrow")]:
    if op is None:
        body='''    var high = start
    var c = false
    for k in 0..N {
        let (x, h, d) = step(a[at + k], f, high, c)
        r[at + k] = x
        high = h
        c = d
    }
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
fn {nm}_block<const N: usize>(mut r: [u64], a: [u64], at: usize, f: u64, start: u64) -> u64
    requires a.len == r.len && at + N <= r.len
{{
{body}}}

@noinline
pub fn {nm}(mut r: [u64], a: [u64], f: u64, start: u64 = 0) -> u64
    requires a.len == r.len
{{
    let n = r.len
    var high = start
    var i = 0
    while i + 8 <= n {{
        high = {nm}_block<8>(mut r, a, i, f, high)
        i += 8
    }}
    if n & 4 != 0 && i + 4 <= n {{
        high = {nm}_block<4>(mut r, a, i, f, high)
        i += 4
    }}
    while i < n {{
        high = {nm}_block<1>(mut r, a, i, f, high)
        i += 1
    }}
    high
}}
'''
out+='''
pub fn multiply_short(mut r: [u64], a: [u64], b: [u64])
    requires r.len == a.len + b.len && b.len > 0 && a.len >= b.len
{
    let n = a.len
    r[n] = times(mut r[..n], a, b[0])
    for j in 1..b.len {
        r[n + j] = add_times(mut r[j..n + j], a, b[j])
    }
}
'''
open('/home/user/dream/std/limbs.dream','w').write(out)
