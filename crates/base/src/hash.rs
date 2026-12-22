//! Fast non-cryptographic hashing for tables, and a stable 128-bit hash for the
//! definition store (same value across runs, machines and thread schedules).

use std::hash::{BuildHasherDefault, Hasher};

pub type FxHashMap<K, V> = std::collections::HashMap<K, V, BuildHasherDefault<FxHasher>>;
pub type FxHashSet<K> = std::collections::HashSet<K, BuildHasherDefault<FxHasher>>;

#[derive(Default, Clone, Copy)]
pub struct FxHasher(u64);
const K: u64 = 0xf135_7aea_2e62_a9c5;
impl FxHasher {
    #[inline]
    fn add(&mut self, v: u64) {
        self.0 = (self.0.wrapping_add(v)).wrapping_mul(K);
    }
}
impl Hasher for FxHasher {
    #[inline]
    fn write(&mut self, b: &[u8]) {
        self.add(hash_bytes(b));
    }
    #[inline]
    fn write_u8(&mut self, v: u8) {
        self.add(v as u64)
    }
    #[inline]
    fn write_u16(&mut self, v: u16) {
        self.add(v as u64)
    }
    #[inline]
    fn write_u32(&mut self, v: u32) {
        self.add(v as u64)
    }
    #[inline]
    fn write_u64(&mut self, v: u64) {
        self.add(v)
    }
    #[inline]
    fn write_usize(&mut self, v: usize) {
        self.add(v as u64)
    }
    #[inline]
    fn finish(&self) -> u64 {
        self.0.rotate_left(26)
    }
}

#[inline]
fn mum(a: u64, b: u64) -> u64 {
    let r = (a as u128) * (b as u128);
    (r as u64) ^ (r >> 64) as u64
}
#[inline]
fn rd8(b: &[u8]) -> u64 {
    u64::from_le_bytes(b[..8].try_into().unwrap())
}
#[inline]
fn rd4(b: &[u8]) -> u64 {
    u32::from_le_bytes(b[..4].try_into().unwrap()) as u64
}

const P0: u64 = 0xa076_1d64_78bd_642f;
const P1: u64 = 0xe703_7ed1_a0b4_28db;
const P2: u64 = 0x8ebc_6af0_9c88_c6e3;

/// wyhash-style byte hash; deterministic.
#[inline]
pub fn hash_bytes(b: &[u8]) -> u64 {
    hash_bytes_seeded(b, P2)
}
pub fn hash_bytes_seeded(b: &[u8], seed: u64) -> u64 {
    let n = b.len();
    let mut s = seed ^ P0;
    let (x, y);
    if n <= 16 {
        if n >= 8 {
            x = rd8(b);
            y = rd8(&b[n - 8..]);
        } else if n >= 4 {
            x = rd4(b);
            y = rd4(&b[n - 4..]);
        } else if n > 0 {
            x = (b[0] as u64) << 16 | (b[n / 2] as u64) << 8 | b[n - 1] as u64;
            y = 0;
        } else {
            x = 0;
            y = 0;
        }
    } else {
        let mut p = b;
        while p.len() > 16 {
            s = mum(rd8(p) ^ P1, rd8(&p[8..]) ^ s);
            p = &p[16..];
        }
        x = rd8(&b[n - 16..]);
        y = rd8(&b[n - 8..]);
    }
    mum(P1 ^ n as u64, mum(x ^ P1, y ^ s))
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct Hash128(pub u64, pub u64);
impl std::fmt::Debug for Hash128 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:016x}{:016x}", self.0, self.1)
    }
}

/// Streaming 128-bit stable hasher (two independent multiply-fold lanes).
#[derive(Clone)]
pub struct StableHasher {
    a: u64,
    b: u64,
    n: u64,
}
impl Default for StableHasher {
    fn default() -> Self {
        StableHasher { a: P0, b: P2, n: 0 }
    }
}
impl StableHasher {
    #[inline]
    pub fn u64(&mut self, v: u64) -> &mut Self {
        self.a = mum(self.a ^ v, P1);
        self.b = mum(self.b.rotate_left(23) ^ v, P2 ^ 0x5555);
        self.n += 1;
        self
    }
    #[inline]
    pub fn u32(&mut self, v: u32) -> &mut Self {
        self.u64(v as u64)
    }
    pub fn bytes(&mut self, b: &[u8]) -> &mut Self {
        self.u64(b.len() as u64);
        self.u64(hash_bytes_seeded(b, P0));
        self.u64(hash_bytes_seeded(b, P1))
    }
    pub fn str(&mut self, s: &str) -> &mut Self {
        self.bytes(s.as_bytes())
    }
    pub fn hash(&mut self, h: Hash128) -> &mut Self {
        self.u64(h.0).u64(h.1)
    }
    pub fn finish(&self) -> Hash128 {
        Hash128(mum(self.a ^ self.n, P0), mum(self.b ^ self.n, P1 ^ self.a))
    }
}
