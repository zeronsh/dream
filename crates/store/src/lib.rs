mod file;
mod function;
mod log;

pub use function::{FunctionKey, decode_code, encode_code};
pub use log::Store;

use dream_base::system::Facts;
use dream_base::{Hash128, StableHasher};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Kind {
    Build = 1,
    Code = 2,
    Proof = 3,
    Test = 4,
    Body = 5,
    Shader = 6,
}

pub fn key(kind: Kind, content: Hash128) -> Hash128 {
    Hash128(content.0 ^ kind as u64, content.1)
}

pub fn compiler_identity() -> Option<Hash128> {
    dream_base::system::own_executable().and_then(|p| Facts::of(&p)).ok().map(|m| identity_of(&m))
}

fn identity_of(m: &Facts) -> Hash128 {
    let mut h = StableHasher::default();
    h.u64(m.inode).u64(m.size);
    h.u64(m.modified.0 as u64).u64(m.modified.1 as u64).u64(m.changed.0 as u64).u64(m.changed.1 as u64);
    h.str(env!("CARGO_PKG_VERSION"));
    h.finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_compiler_is_the_same_one_wherever_its_folder_is_mounted() {
        let here = |device, inode, changed| identity_of(&Facts { is_file: true, is_folder: false, device, inode, links: 1, size: 39_600_128, modified: (1_767_000_000, 5), changed });
        let one = here(1, 7, (1_767_000_000, 9));
        assert_eq!(one, here(2, 7, (1_767_000_000, 9)));
        assert_ne!(one, here(1, 8, (1_767_000_000, 9)));
        assert_ne!(one, here(1, 7, (1_767_000_000, 10)));
    }
}
