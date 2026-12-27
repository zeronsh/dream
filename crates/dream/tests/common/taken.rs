use std::fs::File;
use std::path::{Path, PathBuf};

pub fn that_nobody_uses(name: &Path) -> (PathBuf, File) {
    let try_it = |n: usize| {
        let taken = File::create(name.with_extension(format!("{n}.taken"))).unwrap();
        taken.try_lock().ok().map(|()| (name.with_extension(n.to_string()), taken))
    };
    (0..).find_map(try_it).unwrap()
}
