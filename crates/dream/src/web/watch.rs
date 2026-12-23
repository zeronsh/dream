use dream_base::package::Stamp;
use std::path::{Path, PathBuf};
use std::time::Duration;

const MOST_FILES: usize = 20_000;
const LEFT_OUT: [&str; 2] = ["node_modules", "target"];
const OF_A_PAGE: [&str; 14] = ["dream", "toml", "html", "css", "js", "mjs", "json", "wgsl", "svg", "png", "jpg", "jpeg", "webp", "csv"];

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
                    Ok(_) if name.rsplit_once('.').is_some_and(|(_, end)| OF_A_PAGE.contains(&end)) => found.push(entry.path()),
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_a_page_uses_is_watched_and_what_programs_write_is_not() {
        let folder = std::env::temp_dir().join(format!("dream-watch-{}", std::process::id()));
        std::fs::create_dir_all(folder.join("art")).unwrap();
        std::fs::write(folder.join("page.dream"), "fn main() {}").unwrap();
        let before = Files::of(&folder);
        for name in ["out.log", "dream.assume", "notes", ".hidden.dream"] {
            std::fs::write(folder.join(name), "x").unwrap();
        }
        assert!(before == Files::of(&folder));
        std::fs::write(folder.join("art/sky.png"), "x").unwrap();
        assert!(before != Files::of(&folder));
        std::fs::remove_dir_all(&folder).unwrap();
    }
}
