use std::path::{Path, PathBuf};

pub fn whole(folder: &Path) -> PathBuf {
    dream_base::system::whole(folder).unwrap()
}

pub fn address_of(folder: &Path) -> String {
    format!("file://{}{}", if cfg!(windows) { "/" } else { "" }, folder.display())
}
