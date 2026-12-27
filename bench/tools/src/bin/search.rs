use memchr::memmem;
use rayon::prelude::*;
use std::fmt::Write;
use std::path::{Path, PathBuf};
use walkdir::WalkDir;

fn search(path: &Path, wanted: &str) -> String {
    let mut found = String::new();
    let Ok(text) = std::fs::read_to_string(path) else { return found };
    let finder = memmem::Finder::new(wanted);
    if finder.find(text.as_bytes()).is_none() {
        return found;
    }
    for (n, line) in text.lines().enumerate() {
        if finder.find(line.as_bytes()).is_some() {
            writeln!(found, "{}:{}:{line}", path.display(), n + 1).unwrap();
        }
    }
    found
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let files = WalkDir::new(&args[2]).into_iter().filter_map(|e| e.ok()).filter(|e| e.file_type().is_file());
    let mut paths: Vec<PathBuf> = files.map(|e| e.into_path()).collect();
    paths.sort();
    let found: Vec<String> = paths.par_iter().map(|p| search(p, &args[1])).collect();
    for text in found {
        print!("{text}");
    }
}
