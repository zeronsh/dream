//! Shared foundations: interning, spans, diagnostics, index arenas, hashing and
//! the parallel-for used by every phase. No dependencies, no global locks on hot paths.

pub mod diag;
pub mod hash;
pub mod index;
pub mod par;
pub mod source;
pub mod symbol;

pub use diag::{Diag, Severity};
pub use hash::{FxHashMap, FxHashSet, Hash128, StableHasher};
pub use index::{BitSet, IndexVec, List, Pool};
pub use source::{FileId, SourceMap, Span};
pub use symbol::{Symbol, sym};
