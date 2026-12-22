use crate::cli::Options;
use crate::{EXIT_FAILURE, diagnostics};
use dream_base::SourceMap;
use dream_base::par::par_map;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

fn sources_under(path: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if !path.is_dir() {
        out.push(path.to_owned());
        return Ok(());
    }
    let unreadable = |e| format!("cannot read {}: {e}", path.display());
    for entry in std::fs::read_dir(path).map_err(unreadable)? {
        let entry = entry.map_err(unreadable)?;
        let hidden = entry.file_name().to_string_lossy().starts_with('.');
        let is_directory = entry.file_type().map_err(unreadable)?.is_dir();
        if !hidden && (is_directory || entry.path().extension().is_some_and(|e| e == "dream")) {
            sources_under(&entry.path(), out)?;
        }
    }
    Ok(())
}

pub fn run(o: &Options) -> Result<ExitCode, String> {
    let mut paths = vec![];
    let here = [PathBuf::from(".")];
    for input in if o.inputs.is_empty() { &here[..] } else { &o.inputs } {
        sources_under(input, &mut paths)?;
    }
    paths.sort();
    paths.dedup();
    if let Some(n) = o.jobs {
        dream_base::par::set_threads(n);
    }
    let mut sources = SourceMap::default();
    for path in &paths {
        let text = std::fs::read_to_string(path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        sources.add(path, "", text);
    }
    let formatted = par_map(paths.len(), 1, |i| {
        let id = dream_base::FileId(i as u32);
        dream_fmt::format(id, sources.file(id))
    });
    let (mut failed, mut unformatted) = (false, false);
    for (path, (file, result)) in paths.iter().zip(sources.files.iter().zip(formatted)) {
        match result {
            Err(diags) => failed |= diagnostics::report(&diags, &sources),
            Ok(text) if *text == *file.text => {}
            Ok(_) if o.check_only => {
                println!("{}", path.display());
                unformatted = true;
            }
            Ok(text) => write_whole(path, &text)?,
        }
    }
    diagnostics::summarize();
    Ok(if failed || unformatted { ExitCode::from(EXIT_FAILURE) } else { ExitCode::SUCCESS })
}

fn write_whole(path: &Path, text: &str) -> Result<(), String> {
    let target = path.canonicalize().map_err(|e| format!("cannot write {}: {e}", path.display()))?;
    let partial = target.with_extension(format!("dream-{}", std::process::id()));
    let permissions = std::fs::metadata(&target).map(|m| m.permissions());
    let written = std::fs::write(&partial, text).and_then(|()| std::fs::set_permissions(&partial, permissions?)).and_then(|()| std::fs::rename(&partial, &target));
    written.map_err(|e| {
        let _ = std::fs::remove_file(&partial);
        format!("cannot write {}: {e}", path.display())
    })
}
