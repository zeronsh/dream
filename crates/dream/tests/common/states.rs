use std::io::Read;
use std::path::{Path, PathBuf};
use std::time::Duration;

#[cfg(not(windows))]
#[allow(dead_code)]
pub fn wait_until_nobody_writes(states: &Path) {
    if !cfg!(target_os = "linux") {
        return until_no_state_is_locked(states);
    }
    let states = states.canonicalize().unwrap();
    let is_open = || {
        let processes = std::fs::read_dir("/proc").unwrap().flatten().filter(|e| e.file_name().to_string_lossy().bytes().all(|b| b.is_ascii_digit()));
        let files = processes.filter_map(|p| std::fs::read_dir(p.path().join("fd")).ok()).flatten().flatten();
        files.filter_map(|f| std::fs::read_link(f.path()).ok()).any(|f| f.starts_with(&states))
    };
    let start = std::time::Instant::now();
    while is_open() {
        assert!(start.elapsed() < Duration::from_secs(600), "a state in {} is still written", states.display());
        std::thread::sleep(Duration::from_millis(5));
    }
}

#[cfg(windows)]
#[allow(dead_code)]
pub fn wait_until_nobody_writes(folder: &Path) {
    use std::os::windows::fs::OpenOptionsExt;
    fn all_below(folder: &Path) -> Vec<PathBuf> {
        let here = std::fs::read_dir(folder).into_iter().flatten().flatten().map(|e| e.path());
        here.flat_map(|p| if p.is_dir() { all_below(&p) } else { vec![p] }).collect()
    }
    let start = std::time::Instant::now();
    while !all_below(folder).iter().all(|f| std::fs::File::options().read(true).share_mode(0).open(f).is_ok()) {
        assert!(start.elapsed() < Duration::from_secs(600), "a state in {} is still written", folder.display());
        std::thread::sleep(Duration::from_millis(5));
    }
}

#[cfg(not(windows))]
#[allow(dead_code)]
fn until_no_state_is_locked(folder: &Path) {
    let start = std::time::Instant::now();
    for path in std::fs::read_dir(folder).into_iter().flatten().flatten().map(|e| e.path()) {
        if path.is_dir() {
            until_no_state_is_locked(&path);
        } else if path.file_name().is_some_and(|n| n.to_string_lossy().starts_with("state")) && let Ok(file) = std::fs::File::open(&path) {
            while file.try_lock_shared().is_err() {
                assert!(start.elapsed() < Duration::from_secs(600), "{} is still written", path.display());
                std::thread::sleep(Duration::from_millis(5));
            }
        }
    }
}

fn cache_of_the_user() -> Option<PathBuf> {
    let set = |name: &str| std::env::var_os(name).map(PathBuf::from);
    let usual = || if cfg!(windows) { set("LOCALAPPDATA") } else { Some(set("HOME")?.join(".cache")) };
    set("XDG_CACHE_HOME").filter(|p| p.is_absolute()).or_else(usual)
}

pub fn states_kept_for_the_user(dir: &Path) -> Vec<PathBuf> {
    let Ok(project) = dir.canonicalize() else { return vec![] };
    let caches = dir.parent().map(|root| root.join("of_all")).into_iter().chain([".dream/of_user", ".of_user"].map(|own| dir.join(own))).chain(cache_of_the_user());
    let folders = caches.flat_map(|cache| std::fs::read_dir(cache.join("dream/states"))).flatten().flatten().map(|e| e.path());
    folders.filter(|f| std::fs::read_to_string(f.join("of")).is_ok_and(|p| Path::new(&p).canonicalize().is_ok_and(|p| p == project))).collect()
}

pub fn wait_for_new_states(dir: &Path) {
    let folders = ["store", ".dream"].iter().map(|d| dir.join(d)).chain(states_kept_for_the_user(dir));
    let files = folders.flat_map(|d| [d.join("editor"), d]).flat_map(std::fs::read_dir).flatten().flatten().map(|e| e.path());
    files.filter(|p| p.extension().is_some_and(|x| x == "next")).for_each(|p| {
        if !cfg!(windows) {
            let Ok(file) = std::fs::File::open(&p) else { return };
            const LONGEST_FOR_A_WRITER_THAT_GIVES_WAY: Duration = Duration::from_secs(1200);
            let start = std::time::Instant::now();
            while file.try_lock().is_err() {
                assert!(start.elapsed() < LONGEST_FOR_A_WRITER_THAT_GIVES_WAY, "{} is still written", p.display());
                std::thread::sleep(Duration::from_millis(5));
            }
            return;
        }
        const ROUNDS_WITHOUT_A_WRITER: usize = 400;
        const LONGEST_UNTIL_A_WRITER_THAT_GIVES_WAY_BEGINS: Duration = Duration::from_secs(60);
        let (start, mut free) = (std::time::Instant::now(), 0);
        while free < ROUNDS_WITHOUT_A_WRITER
            && let Ok(mut file) = std::fs::File::open(&p)
        {
            let has_begun = file.metadata().is_ok_and(|m| m.len() > 0);
            free += (file.read(&mut [0]).is_ok() && has_begun) as usize;
            drop(file);
            if !has_begun && start.elapsed() > LONGEST_UNTIL_A_WRITER_THAT_GIVES_WAY_BEGINS {
                let _ = std::fs::remove_file(&p);
                return;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
    });
}
