use crate::sem::{r32, r64};
use dream_ir::Type;

pub type V = [u64; 4];

macro_rules! lanes {
    ($t:ty, $n:expr, $a:expr, $b:expr, $f:expr) => {{
        let a: [$t; $n] = unsafe { std::mem::transmute($a) };
        let b: [$t; $n] = unsafe { std::mem::transmute($b) };
        let mut r = [<$t>::default(); $n];
        for i in 0..$n {
            r[i] = $f(a[i], b[i]);
        }
        unsafe { std::mem::transmute::<[$t; $n], V>(r) }
    }};
}
macro_rules! by_type {
    ($name:ident, $u8:expr, $u16:expr, $u32:expr, $u64:expr) => {
        pub fn $name(ty: u16, a: V, b: V) -> V {
            match Type(ty as u8).scalar() {
                Type::I8 | Type::B1 => lanes!(u8, 32, a, b, $u8),
                Type::I16 => lanes!(u16, 16, a, b, $u16),
                Type::I32 | Type::F32 => lanes!(u32, 8, a, b, $u32),
                _ => lanes!(u64, 4, a, b, $u64),
            }
        }
    };
}
by_type!(add, u8::wrapping_add, u16::wrapping_add, u32::wrapping_add, u64::wrapping_add);
by_type!(sub, u8::wrapping_sub, u16::wrapping_sub, u32::wrapping_sub, u64::wrapping_sub);
by_type!(umin, |a: u8, b: u8| a.min(b), |a: u16, b: u16| a.min(b), |a: u32, b: u32| a.min(b), |a: u64, b: u64| a.min(b));
by_type!(umax, |a: u8, b: u8| a.max(b), |a: u16, b: u16| a.max(b), |a: u32, b: u32| a.max(b), |a: u64, b: u64| a.max(b));
by_type!(eq, |a, b| if a == b { u8::MAX } else { 0 }, |a, b| if a == b { u16::MAX } else { 0 }, |a, b| if a == b { u32::MAX } else { 0 }, |a, b| if a == b { u64::MAX } else { 0 });
by_type!(ugt, |a, b| if a > b { u8::MAX } else { 0 }, |a, b| if a > b { u16::MAX } else { 0 }, |a, b| if a > b { u32::MAX } else { 0 }, |a, b| if a > b { u64::MAX } else { 0 });
by_type!(
    sgt,
    |a, b| if a as i8 > b as i8 { u8::MAX } else { 0 },
    |a, b| if a as i16 > b as i16 { u16::MAX } else { 0 },
    |a, b| if a as i32 > b as i32 { u32::MAX } else { 0 },
    |a, b| if a as i64 > b as i64 { u64::MAX } else { 0 }
);

macro_rules! float {
    ($name:ident, $op:tt) => {
        pub fn $name(ty: u16, a: V, b: V) -> V {
            if Type(ty as u8).scalar() == Type::F32 {
                lanes!(u32, 8, a, b, |a, b| r32(f32::from_bits(a) $op f32::from_bits(b)) as u32)
            } else {
                lanes!(u64, 4, a, b, |a, b| r64(f64::from_bits(a) $op f64::from_bits(b)))
            }
        }
    };
}
float!(fadd, +);
float!(fsub, -);
float!(fmul, *);

pub fn bits(a: V, b: V, f: impl Fn(u64, u64) -> u64) -> V {
    [f(a[0], b[0]), f(a[1], b[1]), f(a[2], b[2]), f(a[3], b[3])]
}
pub fn splat(ty: u16, v: u64) -> V {
    [match Type(ty as u8).scalar_bytes() {
        1 => (v & 0xff) * 0x0101_0101_0101_0101,
        2 => (v & 0xffff) * 0x0001_0001_0001_0001,
        4 => (v & 0xffff_ffff) * 0x0000_0001_0000_0001,
        _ => v,
    }; 4]
}
pub fn shuffle_bytes(a: V, ix: V) -> V {
    let a: [u8; 32] = unsafe { std::mem::transmute(a) };
    let ix: [u8; 32] = unsafe { std::mem::transmute(ix) };
    let mut r = [0u8; 32];
    for i in 0..32 {
        r[i] = if ix[i] & 0x80 != 0 { 0 } else { a[i & 16 | (ix[i] & 15) as usize] };
    }
    unsafe { std::mem::transmute(r) }
}
pub fn byte_mask(a: V, lanes: u32) -> u64 {
    let mut m = 0;
    for (i, w) in a.iter().enumerate() {
        m |= ((w & 0x8080_8080_8080_8080).wrapping_mul(0x0002_0408_1020_4081) >> 56) << (i * 8);
    }
    m & (u64::MAX >> (64 - lanes))
}
