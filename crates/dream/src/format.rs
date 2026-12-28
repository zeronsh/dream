use dream_base::located::Located;
use dream_base::Text;
use crate::cli::Options;
use crate::laid_out::Macros;
use crate::{EXIT_FAILURE, diagnostics};
use dream_base::par::par_map;
use dream_base::{Diag, FileId, SourceFile, SourceMap, Symbol};
use dream_fmt::Formatted;
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, Instant};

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

fn sources_of(input: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let space = if input.is_dir() { dream_package::workspace::root_around(input)? } else { None };
    let Some((_, manifest, within)) = space else { return sources_under(input, out) };
    let listed = manifest.workspace.and_then(|w| w.members).unwrap_or_default();
    let below = |path: &str, folder: &str| folder.is_empty() || path == folder || path.strip_prefix(folder).is_some_and(|rest| rest.starts_with('/'));
    if listed.is_empty() || !within.is_empty() && listed.iter().any(|m| below(&within, &m.1)) || listed.iter().any(|m| m.1.is_empty()) {
        return sources_under(input, out);
    }
    for (_, member) in listed.iter().filter(|m| below(&m.1, &within)) {
        sources_under(&input.join(member[within.len()..].trim_start_matches('/')), out)?;
    }
    let own = input.join("src");
    if own.is_dir() {
        sources_under(&own, out)?;
    }
    let entries = std::fs::read_dir(input).map_err(|e| format!("cannot read {}: {e}", input.display()))?;
    out.extend(entries.flatten().map(|e| e.path()).filter(|p| p.is_file() && p.extension().is_some_and(|e| e == "dream")));
    Ok(())
}

pub fn run(o: &Options) -> Result<ExitCode, String> {
    let mut paths = vec![];
    let here = [PathBuf::from(".")];
    let from_stdin = o.inputs.iter().any(|i| i.as_os_str() == "-");
    if from_stdin && o.inputs.len() > 1 {
        return Err("`-` cannot be combined with files".into());
    }
    if o.range.is_some() && (o.inputs.len() != 1 || o.inputs[0].is_dir()) {
        return Err("`--range` works on one file".into());
    }
    let mut sources = SourceMap::default();
    if from_stdin {
        let mut text = String::new();
        std::io::stdin().read_to_string(&mut text).map_err(|e| format!("cannot read standard input: {e}"))?;
        sources.add("<stdin>", "", text);
    } else {
        for input in if o.inputs.is_empty() { &here[..] } else { &o.inputs } {
            sources_of(input, &mut paths)?;
        }
        paths.sort();
        paths.dedup();
        for path in &paths {
            let text = std::fs::read_to_string(path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
            sources.add(path, "", text);
        }
    }
    let ids: Vec<FileId> = (0..sources.files.len()).map(|i| FileId(i as u32)).collect();
    let texts = Default::default();
    let macros = Macros::new(&texts);
    let formatted = par_map(ids.len(), 1, |i| {
        let (id, file) = (ids[i], sources.file(ids[i]));
        let called = macros.called_by(&file.path, id, file);
        match o.range {
            Some(lines) => only_lines(id, file, lines, &called),
            None => dream_fmt::format_with(id, file, dream_fmt::LIMIT, &called),
        }
    });
    let (mut failed, mut unformatted) = (false, false);
    let mut written = SourceMap::default();
    let mut problems = vec![];
    for (file, result) in sources.files.iter().zip(formatted) {
        let text: Text = match result {
            Err(refusal) => {
                failed |= diagnostics::report(&[refusal], &sources);
                file.text.clone()
            }
            Ok(done) => {
                let text = if done.text == *file.text { file.text.clone() } else { done.text.into() };
                if !done.problems.is_empty() {
                    let id = written.add(&file.path, "", text.clone());
                    problems.extend(dream_parse::parse_file(id, written.file(id)).1);
                }
                text
            }
        };
        if from_stdin && !o.check_only {
            std::io::stdout().write_all(text.as_bytes()).map_err(|e| format!("cannot write to standard output: {e}"))?;
        } else if text != file.text && o.check_only {
            println!("{}", file.path.display());
            unformatted = true;
        } else if text != file.text {
            write_whole(&file.path, &text)?;
        }
    }
    failed |= diagnostics::report(&problems, &written);
    diagnostics::summarize();
    Ok(if failed || unformatted { ExitCode::from(EXIT_FAILURE) } else { ExitCode::SUCCESS })
}

fn only_lines(id: FileId, file: &SourceFile, (first, last): (usize, usize), macros: &[Symbol]) -> Result<Formatted, Diag> {
    let starts: Vec<usize> = std::iter::once(0).chain(file.text.match_indices('\n').map(|(i, _)| i + 1)).collect();
    let start = starts.get(first - 1).copied().unwrap_or(file.text.len());
    let end = starts.get(last).map_or(file.text.len(), |next| next - 1);
    let edits = dream_fmt::format_range(id, file, start..end, macros)?;
    Ok(Formatted { text: dream_fmt::apply(&file.text, &edits), problems: dream_parse::parse_file(id, file).1 })
}

fn replace_once_free(new: &Path, target: &Path) -> std::io::Result<()> {
    const PATIENCE: Duration = Duration::from_millis(480);
    const ACCESS_DENIED: i32 = 5;
    const SHARING_VIOLATION: i32 = 32;
    let begin = Instant::now();
    loop {
        match std::fs::rename(new, target) {
            Err(e) if cfg!(windows) && matches!(e.raw_os_error(), Some(ACCESS_DENIED | SHARING_VIOLATION)) && begin.elapsed() < PATIENCE => std::thread::sleep(Duration::from_millis(5)),
            done => return done,
        }
    }
}

pub fn write_whole(path: &Path, text: &str) -> Result<(), String> {
    let target = Some(path).filter(|p| p.located().is_symlink()).and_then(|p| dream_base::system::whole(p).ok()).unwrap_or_else(|| path.located().into_owned());
    let partial = target.with_extension(format!("dream-{}", std::process::id()));
    let permissions = std::fs::metadata(&target).map(|m| m.permissions());
    let written = std::fs::write(&partial, text).and_then(|()| permissions.map_or(Ok(()), |p| std::fs::set_permissions(&partial, p))).and_then(|()| replace_once_free(&partial, &target));
    written.map_err(|e| {
        let _ = std::fs::remove_file(&partial);
        format!("cannot write {}: {e}", path.display())
    })
}
