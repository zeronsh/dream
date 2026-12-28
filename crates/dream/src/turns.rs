use crate::cached::are_of_user;
use crate::cli::Cache;
use crate::library::cache_directory;
use dream_base::system::{make_own_folder, own_files};
use std::fs::File;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

pub const TURNS: &str = "turns";
const AT_WORK: usize = 2;
const IN_LINE: usize = 14;
const LONGEST: Duration = Duration::from_secs(30);
const PAUSE: Duration = Duration::from_millis(15);

fn of_all_projects(cache: &Cache) -> Option<PathBuf> {
    let is_of_the_user = *cache == Cache::Project && std::env::var_os("XDG_CACHE_HOME").is_none();
    let folder = cache_directory().filter(|_| is_of_the_user)?.join(TURNS);
    make_own_folder(&folder).ok().map(|()| folder)
}

fn free(folder: &Path, name: &str, most: usize) -> Option<File> {
    let files = (0..most).filter_map(|n| own_files().read(true).write(true).create(true).truncate(false).open(folder.join(format!("{name}-{n}"))).ok());
    files.into_iter().find(|f| f.try_lock().is_ok())
}

pub fn take_a_free_turn(states: &Path) -> bool {
    let Some(folder) = of_all_projects(&Cache::Project).filter(|_| are_of_user(states)) else { return true };
    let turn = free(&folder, "at-work", AT_WORK);
    turn.map(std::mem::forget).is_some()
}

pub fn wait_for_a_turn(cache: &Cache) -> bool {
    let Some(folder) = of_all_projects(cache) else { return true };
    let Some(in_line) = free(&folder, "in-line", IN_LINE) else { return false };
    let began = Instant::now();
    while began.elapsed() < LONGEST {
        if let Some(turn) = free(&folder, "at-work", AT_WORK) {
            drop(in_line);
            std::mem::forget(turn);
            return true;
        }
        std::thread::sleep(PAUSE);
    }
    false
}
