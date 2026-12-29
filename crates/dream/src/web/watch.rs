use dream_base::system::Facts;
use std::path::{Path, PathBuf};
use std::time::Duration;

const MOST_FILES: usize = 20_000;
const LEFT_OUT: [&str; 2] = ["node_modules", "target"];
const OF_A_PAGE: [&str; 14] = ["dream", "toml", "html", "css", "js", "mjs", "json", "wgsl", "svg", "png", "jpg", "jpeg", "webp", "csv"];

#[derive(PartialEq)]
struct Written {
    path: PathBuf,
    state: Option<((i64, i64), u64)>,
}

#[derive(PartialEq)]
pub struct Files(Vec<Written>);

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
        Files(found.into_iter().map(|path| Written { state: Facts::of(&path).ok().map(|f| (f.modified, f.size)), path }).collect())
    }
    pub fn wait_for_change(self, root: &Path, every: Duration) -> Files {
        self.changed(|has_changed| {
            std::thread::sleep(if has_changed { every / 3 } else { every });
            Files::of(root)
        })
    }
    fn changed(self, mut look: impl FnMut(bool) -> Files) -> Files {
        loop {
            let mut now = look(false);
            while now != self {
                let settled = look(true);
                if settled == now {
                    return settled;
                }
                now = settled;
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

    #[test]
    fn a_page_is_built_again_only_when_something_was_written() {
        let folder = std::env::temp_dir().join(format!("dream-watch-again-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        let (page, moved) = (folder.join("page.dream"), folder.join("moved.dream"));
        std::fs::write(&page, "fn main() {}").unwrap();
        let before = Files::of(&folder);
        let mut looks = 0;
        let after = before.changed(|_| {
            looks += 1;
            match looks {
                1 => std::fs::rename(&page, &moved).unwrap(),
                2 => std::fs::rename(&moved, &page).unwrap(),
                3 => std::fs::set_permissions(&page, std::fs::metadata(&page).unwrap().permissions()).unwrap(),
                4 => std::fs::write(&page, "fn main() { }").unwrap(),
                _ => {}
            }
            Files::of(&folder)
        });
        assert!(looks == 5 && after == Files::of(&folder), "{looks} looks");
        std::fs::remove_dir_all(&folder).unwrap();
    }
}
