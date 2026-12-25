use std::path::{Path, PathBuf};

pub fn whole(folder: &Path) -> PathBuf {
    dream_base::system::whole(folder).unwrap()
}

pub fn address_of(folder: &Path) -> String {
    if cfg!(windows) { format!("file:///{}", folder.display().to_string().replace('\\', "/")) } else { format!("file://{}", folder.display()) }
}
