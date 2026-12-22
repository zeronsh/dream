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
    Code = 2,
    Proof = 3,
}

pub fn key(kind: Kind, content: Hash128) -> Hash128 {
    let mut h = StableHasher::default();
    h.u64(kind as u64).hash(content);
    h.finish()
}

pub fn compiler_identity() -> Option<Hash128> {
    use std::os::unix::fs::MetadataExt;
    let m = dream_base::system::own_executable().and_then(std::fs::metadata).ok()?;
    let mut h = StableHasher::default();
    h.u64(m.dev()).u64(m.ino()).u64(m.size());
    h.u64(m.mtime() as u64).u64(m.mtime_nsec() as u64).u64(m.ctime() as u64).u64(m.ctime_nsec() as u64);
    h.str(env!("CARGO_PKG_VERSION"));
    Some(h.finish())
}
