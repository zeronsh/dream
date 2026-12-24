pub mod fetch;
pub mod git;
pub mod lock;
pub mod manifest;
pub mod name;
pub mod official;
pub mod resolve;
pub mod store;
pub mod toml;
pub mod version;
pub mod workspace;

pub use lock::{Lock, Locked};
pub use manifest::{Dependency, Manifest, Source};
pub use resolve::{Ask, Chosen, Graph, circle};
pub use store::{Content, Store};
pub use version::Version;
pub use workspace::{Part, Workspace};

pub const DESCRIPTION: &str = "dream.toml";
pub const LOCK: &str = "dream.lock";
