use dream_base::package::Stamp;
use std::path::{Path, PathBuf};
use std::time::Duration;

const MOST_FILES: usize = 20_000;
const LEFT_OUT: [&str; 2] = ["node_modules", "target"];

#[derive(PartialEq)]
pub struct Files(Vec<Stamp>);

impl Files {
    pub fn of(root: &Path) -> Files {
        let mut found = vec![];
        let mut folders: Vec<PathBuf> = vec![root.to_owned()];
        while let Some(folder) = folders.pop() {
            for entry in std::fs::read_dir(&folder).into_iter().flatten().flatten() {
                let name = entry.file_name();
                let name = name.to_string_lossy();
                if name.starts_with('.') || LEFT_OUT.contains(&&*name) || found.len() >= MOST_FILES {
                    continue;
                }
                match entry.file_type() {
                    Ok(t) if t.is_dir() => folders.push(entry.path()),
                    Ok(_) if !name.ends_with(".assume") => found.push(entry.path()),
                    _ => {}
                }
            }
        }
        found.sort();
        Files(found.iter().map(|p| Stamp::of(p)).collect())
    }
    pub fn wait_for_change(self, root: &Path, every: Duration) -> Files {
        let mut last = self;
        loop {
            std::thread::sleep(every);
            let now = Files::of(root);
            if now != last {
                std::thread::sleep(every / 3);
                let settled = Files::of(root);
                if settled == now {
                    return settled;
                }
                last = Files(vec![]);
            }
        }
    }
}
