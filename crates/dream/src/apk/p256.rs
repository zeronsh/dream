use dream_link::sha256;

type Number = [u64; 4];
pub type Scalar = [u8; 32];

const PRIME: Number = [0xffff_ffff_ffff_ffff, 0x0000_0000_ffff_ffff, 0, 0xffff_ffff_0000_0001];
const ORDER: Number = [0xf3b9_cac2_fc63_2551, 0xbce6_faad_a717_9e84, 0xffff_ffff_ffff_ffff, 0xffff_ffff_0000_0000];
const START: [Number; 2] = [[0xf4a1_3945_d898_c296, 0x7703_7d81_2deb_33a0, 0xf8bc_e6e5_63a4_40f2, 0x6b17_d1f2_e12c_4247], [0xcbb6_4068_37bf_51f5, 0x2bce_3357_6b31_5ece, 0x8ee7_eb4a_7c0f_9e16, 0x4fe3_42e2_fe1a_7f9b]];
const ZERO: Number = [0; 4];
const ONE: Number = [1, 0, 0, 0];
const BLOCK: usize = 64;

fn read(bytes: &Scalar) -> Number {
    std::array::from_fn(|i| u64::from_be_bytes(bytes[24 - 8 * i..32 - 8 * i].try_into().unwrap()))
}
fn written(n: Number) -> Scalar {
    std::array::from_fn(|i| n[3 - i / 8].to_be_bytes()[i % 8])
}
fn is_below(a: Number, b: Number) -> bool {
    a.iter().rev().lt(b.iter().rev())
}
fn plus(a: Number, b: Number) -> (Number, bool) {
    let mut carry = false;
    let sum = std::array::from_fn(|i| {
        let (s, c) = a[i].overflowing_add(b[i]);
        let (s, d) = s.overflowing_add(carry as u64);
        carry = c | d;
        s
    });
    (sum, carry)
}
fn minus(a: Number, b: Number) -> Number {
    let mut borrow = false;
    std::array::from_fn(|i| {
        let (s, c) = a[i].overflowing_sub(b[i]);
        let (s, d) = s.overflowing_sub(borrow as u64);
        borrow = c | d;
        s
    })
}
fn bit(n: Number, i: usize) -> bool {
    n[i / 64] >> (i % 64) & 1 != 0
}

#[derive(Clone, Copy)]
struct Field(Number);
impl Field {
    fn add(self, a: Number, b: Number) -> Number {
        let (sum, carry) = plus(a, b);
        if carry || !is_below(sum, self.0) { minus(sum, self.0) } else { sum }
    }
    fn sub(self, a: Number, b: Number) -> Number {
        if is_below(a, b) { minus(plus(a, self.0).0, b) } else { minus(a, b) }
    }
    fn mul(self, a: Number, b: Number) -> Number {
        (0..256).rev().fold(ZERO, |sum, i| {
            let twice = self.add(sum, sum);
            if bit(b, i) { self.add(twice, a) } else { twice }
        })
    }
    fn inverse(self, a: Number) -> Number {
        let power = minus(self.0, [2, 0, 0, 0]);
        (0..256).rev().fold(ONE, |sum, i| {
            let square = self.mul(sum, sum);
            if bit(power, i) { self.mul(square, a) } else { square }
        })
    }
}

type Point = [Number; 3];

fn twice([x, y, z]: Point) -> Point {
    let f = Field(PRIME);
    let (delta, gamma) = (f.mul(z, z), f.mul(y, y));
    let beta = f.mul(x, gamma);
    let part = f.mul(f.sub(x, delta), f.add(x, delta));
    let alpha = f.add(part, f.add(part, part));
    let four = f.add(f.add(beta, beta), f.add(beta, beta));
    let x3 = f.sub(f.mul(alpha, alpha), f.add(four, four));
    let sum = f.add(y, z);
    let z3 = f.sub(f.sub(f.mul(sum, sum), gamma), delta);
    let square = f.mul(gamma, gamma);
    let eight = (0..3).fold(square, |s, _| f.add(s, s));
    [x3, f.sub(f.mul(alpha, f.sub(four, x3)), eight), z3]
}

fn sum(a: Point, b: Point) -> Point {
    let f = Field(PRIME);
    if a[2] == ZERO {
        return b;
    }
    if b[2] == ZERO {
        return a;
    }
    let (za, zb) = (f.mul(a[2], a[2]), f.mul(b[2], b[2]));
    let (ua, ub) = (f.mul(a[0], zb), f.mul(b[0], za));
    let (sa, sb) = (f.mul(a[1], f.mul(b[2], zb)), f.mul(b[1], f.mul(a[2], za)));
    let (h, r) = (f.sub(ub, ua), f.sub(sb, sa));
    if h == ZERO {
        return if r == ZERO { twice(a) } else { [ONE, ONE, ZERO] };
    }
    let hh = f.mul(h, h);
    let (hhh, v) = (f.mul(h, hh), f.mul(ua, hh));
    let x = f.sub(f.sub(f.mul(r, r), hhh), f.add(v, v));
    [x, f.sub(f.mul(r, f.sub(v, x)), f.mul(sa, hhh)), f.mul(h, f.mul(a[2], b[2]))]
}

fn times_start(n: Number) -> [Number; 2] {
    let start = [START[0], START[1], ONE];
    let [x, y, z] = (0..256).rev().fold([ONE, ONE, ZERO], |p, i| {
        let double = twice(p);
        if bit(n, i) { sum(double, start) } else { double }
    });
    let f = Field(PRIME);
    let back = f.inverse(z);
    let square = f.mul(back, back);
    [f.mul(x, square), f.mul(y, f.mul(square, back))]
}

fn keyed(key: &[u8; 32], parts: &[&[u8]]) -> [u8; 32] {
    let pad = |with: u8| -> Vec<u8> { (0..BLOCK).map(|i| key.get(i).unwrap_or(&0) ^ with).collect() };
    let inside = sha256(&[pad(0x36), parts.concat()].concat());
    sha256(&[&pad(0x5c)[..], &inside].concat())
}

struct Drawn {
    key: [u8; 32],
    last: [u8; 32],
}
impl Drawn {
    fn new(secret: &Scalar, digest: &Scalar) -> Drawn {
        let mut d = Drawn { key: [0; 32], last: [1; 32] };
        d.mix(&[&[0], secret, digest]);
        d.mix(&[&[1], secret, digest]);
        d
    }
    fn mix(&mut self, with: &[&[u8]]) {
        self.key = keyed(&self.key, &[&[&self.last[..]], with].concat());
        self.last = keyed(&self.key, &[&self.last]);
    }
    fn next(&mut self) -> Number {
        loop {
            self.last = keyed(&self.key, &[&self.last]);
            let n = read(&self.last);
            if n != ZERO && is_below(n, ORDER) {
                return n;
            }
            self.mix(&[&[0]]);
        }
    }
}

pub struct Key(Number);

impl Key {
    pub fn of(secret: &Scalar) -> Option<Key> {
        let n = read(secret);
        (n != ZERO && is_below(n, ORDER)).then_some(Key(n))
    }
    pub fn public(&self) -> [u8; 65] {
        let [x, y] = times_start(self.0).map(written);
        let mut out = [4; 65];
        out[1..33].copy_from_slice(&x);
        out[33..].copy_from_slice(&y);
        out
    }
    pub fn sign(&self, digest: &Scalar) -> (Scalar, Scalar) {
        let f = Field(ORDER);
        let within = |n: Number| if is_below(n, ORDER) { n } else { minus(n, ORDER) };
        let e = within(read(digest));
        let mut drawn = Drawn::new(&written(self.0), &written(e));
        loop {
            let k = drawn.next();
            let r = within(times_start(k)[0]);
            let s = f.mul(f.inverse(k), f.add(e, f.mul(r, self.0)));
            if r != ZERO && s != ZERO {
                return (written(r), written(s));
            }
            drawn.mix(&[&[0]]);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(text: &str) -> Scalar {
        std::array::from_fn(|i| u8::from_str_radix(&text[2 * i..2 * i + 2], 16).unwrap())
    }

    #[test]
    fn a_signature_is_the_one_everybody_makes() {
        let key = Key::of(&hex("c9afa9d845ba75166b5c215767b1d6934e50c3db36e89b127b8a622b120f6721")).unwrap();
        let public = key.public();
        assert_eq!(public[1..33], hex("60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6"));
        assert_eq!(public[33..], hex("7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299"));
        let known = [("sample", "efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716", "f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8"), ("test", "f1abb023518351cd71d881567b1ea663ed3efcf6c5132b354f28d3b0b7d38367", "019f4113742a2b14bd25926b49c649155f267e60d3814b4c0cc84250e46f0083")];
        for (text, r, s) in known {
            assert_eq!(key.sign(&sha256(text.as_bytes())), (hex(r), hex(s)), "{text}");
        }
        assert!(Key::of(&[0; 32]).is_none() && Key::of(&[0xff; 32]).is_none());
    }
}
