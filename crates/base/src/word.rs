use std::sync::atomic::{AtomicU32, Ordering};

static BITS: AtomicU32 = AtomicU32::new(64);

pub fn bits() -> u32 {
    BITS.load(Ordering::Relaxed)
}
pub fn bytes() -> u32 {
    bits() / 8
}
pub fn longest() -> i128 {
    (1 << (bits() - 1)) - 1
}
pub fn set_bits(bits: u32) {
    assert!(bits == 32 || bits == 64);
    BITS.store(bits, Ordering::Relaxed);
}

pub const OTHER_BITS_ON_WINDOWS: &str = "_not_on_windows";
