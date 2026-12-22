use std::fs::OpenOptions;
use std::io::{ErrorKind, Result, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;

pub fn write_executable(path: &Path, image: &[u8]) -> Result<()> {
    let create = || OpenOptions::new().write(true).create_new(true).mode(0o755).open(path);
    let mut file = match create() {
        Err(e) if e.kind() == ErrorKind::AlreadyExists => {
            std::fs::remove_file(path)?;
            create()?
        }
        r => r?,
    };
    file.write_all(image)
}
