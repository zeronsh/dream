use std::collections::BTreeSet;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};

const FOLDER: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../dreamfuzz");
const BOOK: &str = "DREAM_LOOKED_AT";
const OF_THE_SYSTEM: [&str; 3] = ["HOME", "PATH", "TMPDIR"];
const LONGEST_TOLD: usize = 300;

fn names_in(text: &str) -> impl Iterator<Item = &str> {
    text.split("environ").skip(1).filter_map(|rest| {
        let rest = [".get(", "[", ".pop(", ".setdefault("].iter().find_map(|how| rest.strip_prefix(how))?.trim_start();
        rest.strip_prefix(['"', '\''])?.split(['"', '\'']).next()
    })
}

pub fn choices() -> &'static BTreeSet<String> {
    static CHOICES: OnceLock<BTreeSet<String>> = OnceLock::new();
    CHOICES.get_or_init(|| {
        let files = std::fs::read_dir(FOLDER).unwrap().map(|f| f.unwrap().path()).filter(|f| f.extension().is_some_and(|e| e == "py"));
        let texts: Vec<String> = files.map(|f| std::fs::read_to_string(f).unwrap()).collect();
        texts.iter().flat_map(|t| names_in(t)).filter(|n| !n.starts_with("DREAM") && !OF_THE_SYSTEM.contains(n) && *n != "JOBS").map(str::to_owned).collect()
    })
}

pub fn generator() -> Command {
    static BOOKS: AtomicUsize = AtomicUsize::new(0);
    let mut python = Command::new(if cfg!(windows) { "python" } else { "python3" });
    choices().iter().for_each(|name| _ = python.env_remove(name));
    let book = std::env::temp_dir().join(format!("dream-looked-at-{}-{}", std::process::id(), BOOKS.fetch_add(1, Ordering::Relaxed)));
    python.env("PYTHONUTF8", "1").env("PYTHONPATH", Path::new(FOLDER).join("counted")).env(BOOK, book).env("DREAM_COUNTED_COMPILER", env!("CARGO_BIN_EXE_dream"));
    python
}

pub fn has_looked_at_something(python: &Command, said: &Output) {
    let Some(book) = python.get_envs().find(|(name, _)| *name == BOOK).and_then(|(_, book)| Some(PathBuf::from(book?))) else { return };
    let calls = std::fs::metadata(&book).map_or(0, |m| m.len());
    _ = std::fs::remove_file(&book);
    let script = python.get_args().map(Path::new).filter(|a| a.extension().is_some_and(|e| e == "py")).filter_map(|a| a.file_stem()?.to_str()).collect::<Vec<_>>().join(" ");
    let said = String::from_utf8_lossy(&said.stdout);
    let last: String = said.lines().rfind(|l| !l.trim().is_empty()).unwrap_or_default().chars().take(LONGEST_TOLD).collect();
    assert!(calls > 0, "{script} looked at NO PROGRAM: it never called the compiler, so it has shown nothing\n{said}");
    _ = std::io::stderr().write_all(format!("\nLOOKED AT: {script}: {calls} calls of the compiler; {last}\n").as_bytes());
}
