roots=open('/home/user/work/roots.txt').read()
src='''use std.alloc.Alloc
use std.intrinsics.{add_carry, mul_wide}

type Four = Simd<f64, 4>

const PRIMES: [f64; 3] = [1125899437080577.0, 1125899302862849.0, 1125899286085633.0]

const ROOTS: [[f64; 23]; 3] = [
'''+roots+''']

const FIRST_IN_SECOND: f64 = 562949643042821.0
const BOTH_IN_THIRD: f64 = 500399406812881.0
const SECOND_IN_THIRD: f64 = -67108827.0
const FIRST: u64 = 1125899437080577
const BOTH_LOW: u64 = 285978575264284673
const BOTH_HIGH: u64 = 68719411200

const NEAR: usize = 4096

pub const LONGEST: usize = 1 << 23

@inline
fn four(x: [f64], i: usize) -> Four
    requires i + 4 <= x.len
{
    Simd.load(x[i..i + 4])
}

@inline
fn put(mut x: [f64], i: usize, v: Four)
    requires i + 4 <= x.len
{
    v.store(mut x[i..i + 4])
}

struct Field {
    p: Four
    inverse: Four
}

impl Field {
    @inline
    fn of(k: usize) -> Field
        requires k < 3
    {
        Field { p: Simd.splat(PRIMES[k]), inverse: Simd.splat(1.0 / PRIMES[k]) }
    }
    @inline
    fn times(self, a: Four, b: Four) -> Four {
        let high = a * b
        let low = a.mul_add(b, -high)
        let q = (high * self.inverse).round()
        (-q).mul_add(self.p, high) + low
    }
    @inline
    fn small(self, a: Four) -> Four {
        let q = (a * self.inverse).round()
        (-q).mul_add(self.p, a)
    }
}

fn turns(k: usize, count: usize) -> Vec<f64>
    needs Alloc
    requires k < 3
{
    let f = Field.of(k)
    var w: Vec<f64> = [0.0; count]
    let i = ROOTS[k][0]
    let eighth = ROOTS[k][1]
    put(mut w, 0, f.times(Simd.load([1.0, 1.0, eighth, eighth]), Simd.load([1.0, i, 1.0, i])))
    var have = 4
    var level = 2
    while have < count {
        let g: Four = Simd.splat(ROOTS[k][level])
        var j = 0
        while j < have {
            put(mut w, have + j, f.times(four(w, j), g))
            j += 4
        }
        have *= 2
        level += 1
    }
    w
}

@inline
fn turned(a: Four, b: Four, c: Four, d: Four) -> (Four, Four, Four, Four) {
    let (e, f) = (a.interleave_low(c), a.interleave_high(c))
    let (g, h) = (b.interleave_low(d), b.interleave_high(d))
    (e.interleave_low(g), e.interleave_high(g), f.interleave_low(h), f.interleave_high(h))
}

@inline
fn apart(f: Field, x0: Four, x1: Four, x2: Four, x3: Four, w: Four, u: Four, v: Four) -> (Four, Four, Four, Four) {
    let y0 = f.small(x0)
    let (y2, y3) = (f.times(x2, w), f.times(x3, w))
    let (a, c) = (y0 + y2, y0 - y2)
    let (b, d) = (f.times(x1 + y3, u), f.times(x1 - y3, v))
    (a + b, a - b, c + d, c - d)
}

@inline
fn apart_first(f: Field, x0: Four, x1: Four, x2: Four, x3: Four, i: Four) -> (Four, Four, Four, Four) {
    let (y0, y2) = (f.small(x0), f.small(x2))
    let (a, c) = (y0 + y2, y0 - y2)
    let (b, d) = (f.small(x1 + x3), f.times(x1 - x3, i))
    (a + b, a - b, c + d, c - d)
}

@inline
fn together(f: Field, y0: Four, y1: Four, y2: Four, y3: Four, w: Four, u: Four, v: Four) -> (Four, Four, Four, Four) {
    let (a, c) = (y0 + y1, y2 + y3)
    let (b, d) = (f.times(y1 - y0, u), f.times(y3 - y2, v))
    (f.small(a + c), f.small(b + d), f.times(c - a, w), f.times(d - b, w))
}

@inline
fn together_first(f: Field, y0: Four, y1: Four, y2: Four, y3: Four, i: Four) -> (Four, Four, Four, Four) {
    let (a, c) = (y0 + y1, y2 + y3)
    let (b, d) = (y0 - y1, f.times(y3 - y2, i))
    (f.small(a + c), f.small(b + d), f.small(a - c), f.small(b - d))
}

@inline
fn mirrored(j: usize) -> usize
    requires j > 0
{
    j ^ ((1 << (63 - j.leading_zeros())) - 1)
}

fn split(f: Field, mut x: [f64], j: usize, w: [f64])
    requires x.len % 16 == 0 && 2 * j + 1 < w.len
{
    let q = x.len / 4
    var i = 0
    if j == 0 {
        let t: Four = Simd.splat(w[1])
        while i < q {
            let (a, b, c, d) = apart_first(f, four(x, i), four(x, q + i), four(x, 2 * q + i), four(x, 3 * q + i), t)
            put(mut x, i, a)
            put(mut x, q + i, b)
            put(mut x, 2 * q + i, c)
            put(mut x, 3 * q + i, d)
            i += 4
        }
        return
    }
    let (r, s, t): (Four, Four, Four) = (Simd.splat(w[j]), Simd.splat(w[2 * j]), Simd.splat(w[2 * j + 1]))
    while i < q {
        let (a, b, c, d) = apart(f, four(x, i), four(x, q + i), four(x, 2 * q + i), four(x, 3 * q + i), r, s, t)
        put(mut x, i, a)
        put(mut x, q + i, b)
        put(mut x, 2 * q + i, c)
        put(mut x, 3 * q + i, d)
        i += 4
    }
}

fn join(f: Field, mut x: [f64], j: usize, w: [f64])
    requires x.len % 16 == 0 && 2 * j + 1 < w.len
{
    let q = x.len / 4
    var i = 0
    if j == 0 {
        let t: Four = Simd.splat(w[1])
        while i < q {
            let (a, b, c, d) = together_first(f, four(x, i), four(x, q + i), four(x, 2 * q + i), four(x, 3 * q + i), t)
            put(mut x, i, a)
            put(mut x, q + i, b)
            put(mut x, 2 * q + i, c)
            put(mut x, 3 * q + i, d)
            i += 4
        }
        return
    }
    let m = mirrored(j)
    let (r, s, t): (Four, Four, Four) = (Simd.splat(w[m]), Simd.splat(w[2 * m + 1]), Simd.splat(w[2 * m]))
    while i < q {
        let (a, b, c, d) = together(f, four(x, i), four(x, q + i), four(x, 2 * q + i), four(x, 3 * q + i), r, s, t)
        put(mut x, i, a)
        put(mut x, q + i, b)
        put(mut x, 2 * q + i, c)
        put(mut x, 3 * q + i, d)
        i += 4
    }
}

fn halve(f: Field, mut x: [f64], j: usize, w: [f64])
    requires x.len % 8 == 0 && j < w.len
{
    let q = x.len / 2
    let r: Four = Simd.splat(w[j])
    var i = 0
    while i < q {
        let (a, b) = (f.small(four(x, i)), f.times(four(x, q + i), r))
        put(mut x, i, a + b)
        put(mut x, q + i, a - b)
        i += 4
    }
}

fn unhalve(f: Field, mut x: [f64], j: usize, w: [f64])
    requires x.len % 8 == 0 && j < w.len
{
    let q = x.len / 2
    let r: Four = Simd.splat(if j == 0 { 1.0 } else { -w[mirrored(j)] })
    var i = 0
    while i < q {
        let (a, b) = (four(x, i), four(x, q + i))
        put(mut x, i, f.small(a + b))
        put(mut x, q + i, f.times(a - b, r))
        i += 4
    }
}

fn split_last(f: Field, mut x: [f64], first: usize, w: [f64])
    requires x.len % 16 == 0 && 8 * first + x.len / 2 <= w.len
{
    var i = 0
    var j = first
    while i < x.len {
        let (a, b, c, d) = (four(x, i), four(x, i + 4), four(x, i + 8), four(x, i + 12))
        let (a, b, c, d) = if j == 0 {
            apart_first(f, a, b, c, d, Simd.splat(w[1]))
        } else {
            apart(f, a, b, c, d, Simd.splat(w[j]), Simd.splat(w[2 * j]), Simd.splat(w[2 * j + 1]))
        }
        let (a, b, c, d) = turned(a, b, c, d)
        let (e, o) = (four(w, 8 * j), four(w, 8 * j + 4))
        let (a, b, c, d) = apart(f, a, b, c, d, four(w, 4 * j), e.evens(o), e.odds(o))
        put(mut x, i, a)
        put(mut x, i + 4, b)
        put(mut x, i + 8, c)
        put(mut x, i + 12, d)
        i += 16
        j += 1
    }
}

fn join_last(f: Field, mut x: [f64], first: usize, w: [f64])
    requires x.len % 16 == 0 && 8 * first + x.len / 2 <= w.len
{
    var i = 0
    var j = first
    while i < x.len {
        let (a, b, c, d) = (four(x, i), four(x, i + 4), four(x, i + 8), four(x, i + 12))
        let (a, b, c, d) = if j == 0 {
            let (y, z) = (w[1], w[3])
            let r = Simd.load([-1.0, y, z, w[2]])
            let s = Simd.load([-1.0, z, w[7], w[5]])
            let t = Simd.load([y, w[2], w[6], w[4]])
            together(f, a, b, c, d, r, s, t)
        } else {
            let m = mirrored(j)
            let (e, o) = (four(w, 8 * m).reversed(), four(w, 8 * m + 4).reversed())
            together(f, a, b, c, d, four(w, 4 * m).reversed(), o.evens(e), o.odds(e))
        }
        let (a, b, c, d) = turned(a, b, c, d)
        let (a, b, c, d) = if j == 0 {
            together_first(f, a, b, c, d, Simd.splat(w[1]))
        } else {
            let m = mirrored(j)
            together(f, a, b, c, d, Simd.splat(w[m]), Simd.splat(w[2 * m + 1]), Simd.splat(w[2 * m]))
        }
        put(mut x, i, a)
        put(mut x, i + 4, b)
        put(mut x, i + 8, c)
        put(mut x, i + 12, d)
        i += 16
        j += 1
    }
}

fn forward(f: Field, mut x: [f64], first: usize, w: [f64])
    requires x.len >= 16 && (first + 1) * (x.len / 2) <= w.len
{
    let n = x.len
    if n.trailing_zeros() & 1 == 1 {
        halve(f, mut x, first, w)
        forward(f, mut x[..n / 2], 2 * first, w)
        forward(f, mut x[n / 2..], 2 * first + 1, w)
        return
    }
    if n > NEAR {
        split(f, mut x, first, w)
        for k in 0..4 { forward(f, mut x[k * (n / 4)..(k + 1) * (n / 4)], 4 * first + k, w) }
        return
    }
    var part = n
    var j = first
    while part > 16 {
        for k in 0..n / part { split(f, mut x[k * part..(k + 1) * part], j + k, w) }
        part /= 4
        j *= 4
    }
    split_last(f, mut x, j, w)
}

fn backward(f: Field, mut x: [f64], first: usize, w: [f64])
    requires x.len >= 16 && (first + 1) * (x.len / 2) <= w.len
{
    let n = x.len
    if n.trailing_zeros() & 1 == 1 {
        backward(f, mut x[..n / 2], 2 * first, w)
        backward(f, mut x[n / 2..], 2 * first + 1, w)
        unhalve(f, mut x, first, w)
        return
    }
    if n > NEAR {
        for k in 0..4 { backward(f, mut x[k * (n / 4)..(k + 1) * (n / 4)], 4 * first + k, w) }
        join(f, mut x, first, w)
        return
    }
    join_last(f, mut x, first * (n / 16), w)
    var part = 64
    while part <= n {
        let count = n / part
        for k in 0..count { join(f, mut x[k * part..(k + 1) * part], first * count + k, w) }
        part *= 4
    }
}

struct Shape {
    parts: usize
    each: usize
}

impl Shape {
    fn of(n: usize) -> Shape {
        var each = 16
        while each * 8 < n { each *= 2 }
        var parts = 8
        while parts > 5 && each * (parts - 1) >= n { parts -= 1 }
        Shape { parts, each }
    }
    fn len(self) -> usize { self.parts * self.each }
}

fn load(f: Field, mut x: [f64], a: [u64], s: Shape, k: usize, w: [f64])
    requires k < 3
{
    let half: Simd<u64, 4> = Simd.splat(0xffff_ffff)
    let low: Simd<u64, 4> = Simd.splat(0x4330_0000_0000_0000)
    let high: Simd<u64, 4> = Simd.splat(0x4530_0000_0000_0000)
    let (low_off, high_off): (Four, Four) = (low.view_as<f64, 4>(), high.view_as<f64, 4>())
    let whole = a.len & ~3
    var i = 0
    while i < whole {
        let v = Simd.load(a[i..i + 4])
        let l = ((v & half) | low).view_as<f64, 4>() - low_off
        let h = ((v >> 32) | high).view_as<f64, 4>() - high_off
        put(mut x, i, f.small(h) + l)
        i += 4
    }
    if i < x.len {
        var last = [0u64; 4]
        for t in i..a.len { last[t - i] = a[t] }
        let v = Simd.load(last)
        let l = ((v & half) | low).view_as<f64, 4>() - low_off
        let h = ((v >> 32) | high).view_as<f64, 4>() - high_off
        put(mut x, i, f.small(h) + l)
        i += 4
    }
    for t in i..x.len { x[t] = 0.0 }
    fold(f, mut x, s, w)
}

fn fold(f: Field, mut x: [f64], s: Shape, w: [f64]) {
    let e = s.each
    let (i, u, v): (Four, Four, Four) = (Simd.splat(w[1]), Simd.splat(w[2]), Simd.splat(w[3]))
    var at = 0
    if s.parts == 5 {
        let u3 = f.times(u, i)
        while at < e {
            let (c0, c1, c2, c3, c4) = (four(x, at), four(x, e + at), four(x, 2 * e + at), four(x, 3 * e + at), four(x, 4 * e + at))
            put(mut x, at, c0 + c4)
            put(mut x, 4 * e + at, f.small(c0 - c4 + f.times(c1, u) + f.times(c2, i) + f.times(c3, u3)))
            at += 4
        }
    } else if s.parts == 6 {
        while at < e {
            let (c0, c1, c2, c3) = (four(x, at), four(x, e + at), four(x, 2 * e + at), four(x, 3 * e + at))
            let (c4, c5) = (four(x, 4 * e + at), four(x, 5 * e + at))
            put(mut x, at, c0 + c4)
            put(mut x, e + at, c1 + c5)
            put(mut x, 4 * e + at, c0 - c4 + f.times(c2, i))
            put(mut x, 5 * e + at, c1 - c5 + f.times(c3, i))
            at += 4
        }
    } else if s.parts == 7 {
        while at < e {
            let (c0, c1, c2, c3) = (four(x, at), four(x, e + at), four(x, 2 * e + at), four(x, 3 * e + at))
            let (c4, c5, c6) = (four(x, 4 * e + at), four(x, 5 * e + at), four(x, 6 * e + at))
            put(mut x, at, c0 + c4)
            put(mut x, e + at, c1 + c5)
            put(mut x, 2 * e + at, c2 + c6)
            let (m, n) = (c0 - c4, c1 - c5)
            let (y, z) = (f.times(c2 - c6, i), f.times(c3, i))
            put(mut x, 4 * e + at, m + y)
            put(mut x, 5 * e + at, n + z)
            put(mut x, 6 * e + at, m - y + f.times(n - z, v))
            at += 4
        }
    }
}

fn unfold(f: Field, mut x: [f64], s: Shape, w: [f64]) {
    let e = s.each
    let half: Four = Simd.splat(-0.5) * (f.p - Simd.splat(1.0))
    let (i, u, v): (Four, Four, Four) = (Simd.splat(w[1]), Simd.splat(w[2]), Simd.splat(w[3]))
    var at = 0
    if s.parts == 5 {
        let u3 = f.times(u, i)
        while at < e {
            let (a0, a1, a2, a3, b) = (four(x, at), four(x, e + at), four(x, 2 * e + at), four(x, 3 * e + at), four(x, 4 * e + at))
            let c4 = f.times(f.small(a0 - b) + f.times(a1, u) + f.times(a2, i) + f.times(a3, u3), half)
            put(mut x, at, a0 - c4)
            put(mut x, 4 * e + at, c4)
            at += 4
        }
    } else if s.parts < 8 {
        let quarter = f.times(f.times(half, half), -i)
        while at < e {
            let (a0, a1, a2, a3) = (four(x, at), four(x, e + at), four(x, 2 * e + at), four(x, 3 * e + at))
            let (b0, b1) = (four(x, 4 * e + at), four(x, 5 * e + at))
            var c4 = f.times(a0 - b0 + f.times(a2, i), half)
            let c5 = f.times(a1 - b1 + f.times(a3, i), half)
            var c0 = a0 - c4
            let c1 = a1 - c5
            if s.parts == 7 {
                let have = f.small(c0 - c4) - f.times(a2, i) + f.times(f.small(c1 - c5) - f.times(a3, i), v)
                let c6 = f.times(four(x, 6 * e + at) - have, quarter)
                let y = f.times(c6, i)
                c4 = c4 - y
                c0 = c0 + y
                put(mut x, 2 * e + at, a2 - c6)
                put(mut x, 6 * e + at, c6)
            }
            put(mut x, at, c0)
            put(mut x, e + at, c1)
            put(mut x, 4 * e + at, c4)
            put(mut x, 5 * e + at, c5)
            at += 4
        }
    }
}

fn each_part(s: Shape, on: fn(usize, usize, usize)) {
    let e = s.each
    if s.parts == 8 {
        on(0, 8 * e, 0)
        return
    }
    on(0, 4 * e, 0)
    if s.parts == 5 {
        on(4 * e, 5 * e, 4)
    } else {
        on(4 * e, 6 * e, 2)
        if s.parts == 7 { on(6 * e, 7 * e, 6) }
    }
}

fn scaled(f: Field, mut x: [f64], y: [f64], count: usize)
    requires x.len == y.len && x.len % 4 == 0
{
    let s: Four = Simd.splat(-1.0 / count as f64) * (f.p - Simd.splat(1.0))
    var i = 0
    while i < x.len {
        put(mut x, i, f.times(four(x, i), f.times(four(y, i), s)))
        i += 4
    }
}

fn squared(f: Field, mut x: [f64], count: usize)
    requires x.len % 4 == 0
{
    let s: Four = Simd.splat(-1.0 / count as f64) * (f.p - Simd.splat(1.0))
    var i = 0
    while i < x.len {
        let v = four(x, i)
        put(mut x, i, f.times(v, f.times(v, s)))
        i += 4
    }
}

@inline
fn positive(f: Field, v: Four) -> Four {
    let r = f.small(v)
    r + (r.lanes_lt(Simd.splat(0.0)) & f.p)
}

@inline
fn as_integers(v: Four) -> [u64; 4] {
    let magic: Four = Simd.splat(4503599627370496.0)
    ((v + magic).view_as<u64, 4>() ^ magic.view_as<u64, 4>()).to_array()
}

fn gathered(mut r: [u64], x: [f64], y: [f64], z: [f64])
    requires x.len == y.len && x.len == z.len && x.len % 4 == 0 && r.len <= x.len
{
    let (f, g, h) = (Field.of(0), Field.of(1), Field.of(2))
    let (m, n, o): (Four, Four, Four) = (Simd.splat(FIRST_IN_SECOND), Simd.splat(BOTH_IN_THIRD), Simd.splat(SECOND_IN_THIRD))
    var (k0, k1) = (0u64, 0u64)
    var i = 0
    while i < r.len {
        let a = positive(f, four(x, i))
        let b = positive(g, g.times(four(y, i) - a, m))
        let c = positive(h, h.times(four(z, i) - a, n) - h.times(b, o))
        let (ap, bs, cs) = (as_integers(a), as_integers(b), as_integers(c))
        for t in 0..4 {
            if i + t < r.len {
                let (p0, p1) = mul_wide(bs[t], FIRST)
                let (q0, q1) = mul_wide(cs[t], BOTH_LOW)
                let (s0, s1) = mul_wide(cs[t], BOTH_HIGH)
                let (d0, c0) = add_carry(p0, ap[t], false)
                let (d1, _) = add_carry(p1, 0, c0)
                let (e0, c1) = add_carry(d0, q0, false)
                let (e1, c2) = add_carry(d1, q1, c1)
                let (e2, _) = add_carry(s1, 0, c2)
                let (g0, c3) = add_carry(e0, k0, false)
                let (g1, c4) = add_carry(e1, k1, c3)
                let (g2, _) = add_carry(e2, 0, c4)
                let (h1, c5) = add_carry(g1, s0, false)
                let (h2, _) = add_carry(g2, 0, c5)
                r[i + t] = g0
                k0 = h1
                k1 = h2
            }
        }
        i += 4
    }
}

pub fn multiply(mut r: [u64], a: [u64], b: [u64])
    needs Alloc
    requires r.len == a.len + b.len && r.len <= LONGEST
{
    let s = Shape.of(r.len)
    let n = s.len()
    let same = a.len == b.len && a == b
    var xs: [Vec<f64>; 3] = [[0.0; n], [0.0; n], [0.0; n]]
    var y: Vec<f64> = if same { [] } else { [0.0; n] }
    for k in 0..3 {
        let f = Field.of(k)
        let w = turns(k, 4 * s.each)
        load(f, mut xs[k], a, s, k, w)
        if !same { load(f, mut y, b, s, k, w) }
        each_part(s, |from, to, j| {
            forward(f, mut xs[k][from..to], j, w)
            if same {
                squared(f, mut xs[k][from..to], to - from)
            } else {
                forward(f, mut y[from..to], j, w)
                scaled(f, mut xs[k][from..to], y[from..to], to - from)
            }
            backward(f, mut xs[k][from..to], j, w)
        })
        unfold(f, mut xs[k], s, w)
    }
    gathered(mut r, xs[0], xs[1], xs[2])
}
'''
open('/home/user/dream/std/transform.dream','w').write(src)
import re,sys
if len(sys.argv)<2:
    lines=src.split('\n'); out=[]
    for i,l in enumerate(lines):
        if re.match(r'\s*(pub )?fn ',l):
            j=i
            while '{' not in lines[j] or lines[j].strip().startswith('fn') and lines[j].rstrip()[-1] not in '{}': j+=1
            if any('requires' in q for q in lines[i:j+1]): out.append(re.match(r'\s*',l).group(0)+'@checked')
        out.append(l)
    open('/home/user/dream/std/transform.dream','w').write('\n'.join(out))
