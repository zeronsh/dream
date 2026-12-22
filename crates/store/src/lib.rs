mod file;
mod function;
mod log;

pub use function::{FunctionKey, decode_code, encode_code};
pub use log::Store;

use dream_base::{Hash128, StableHasher};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Kind {
    Build = 1,
    Check = 2,
    Expansion = 3,
    Code = 4,
}

pub fn key(kind: Kind, content: Hash128) -> Hash128 {
    let mut h = StableHasher::default();
    h.u64(kind as u64).hash(content);
    h.finish()
}

pub fn compiler_identity() -> Hash128 {
    use std::os::unix::fs::MetadataExt;
    let mut h = StableHasher::default();
    if let Ok(m) = std::fs::metadata("/proc/self/exe") {
        h.u64(m.mtime() as u64).u64(m.mtime_nsec() as u64).u64(m.size()).u64(m.ino());
    }
    h.str(env!("CARGO_PKG_VERSION"));
    h.finish()
}
