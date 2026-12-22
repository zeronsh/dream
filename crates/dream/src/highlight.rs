use crate::analysis::{Analysis, Look, Texts};
use crate::cli::{Options, Shape};
use dream_base::{SourceMap, crash};
use dream_highlight::Piece;
use std::io::{IsTerminal, Read as _, Write as _};
use std::path::Path;
use std::process::ExitCode;
use std::sync::Arc;

pub const STDIN: &str = "<stdin>";

pub fn from_tokens(path: &Path, text: Arc<str>) -> Vec<Piece> {
    let mut sources = SourceMap::default();
    let id = sources.add(path, "", text);
    let (ast, _) = dream_parse::parse_file(id, sources.file(id));
    dream_highlight::highlight(sources.file(id), &ast, None)
}

fn from_compiler(path: &Path, text: Arc<str>) -> Option<Vec<Piece>> {
    let texts = Texts::from_iter([(path.to_owned(), text)]);
    let analysis = Analysis::of(&[path.to_owned()], texts, Look::Everything).ok()?;
    Some(analysis.highlight(analysis.file(path)?))
}

pub fn run(o: &Options) -> Result<ExitCode, String> {
    let [input] = &o.inputs[..] else { return Err("`dream highlight` takes one file, or `-` for standard input".into()) };
    let from_stdin = input.as_os_str() == "-";
    let mut text = String::new();
    if from_stdin {
        std::io::stdin().read_to_string(&mut text).map_err(|e| format!("cannot read standard input: {e}"))?;
    } else {
        text = std::fs::read_to_string(input).map_err(|e| format!("cannot read {}: {e}", input.display()))?;
    }
    let path = if from_stdin { Path::new(STDIN) } else { input };
    let text: Arc<str> = text.into();
    let shape = o.shape.unwrap_or(Shape::Ansi);
    let color = o.color.wanted(std::io::stdout().is_terminal());
    let print = {
        let (path, text) = (path.to_owned(), text.clone());
        move |known: Option<Vec<Piece>>| write(shape, color, &path, &text, known)
    };
    if !o.tokens_only {
        let print = print.clone();
        crash::on_crash(move || _ = print(None));
    }
    print(if o.tokens_only { None } else { from_compiler(path, text) })
}

fn write(shape: Shape, color: bool, path: &Path, text: &Arc<str>, known: Option<Vec<Piece>>) -> Result<ExitCode, String> {
    let checked = known.is_some();
    let pieces = known.unwrap_or_else(|| from_tokens(path, text.clone()));
    let shown = path.to_string_lossy();
    let out = match shape {
        Shape::Ansi if !color => text.to_string(),
        Shape::Ansi => dream_highlight::ansi(text, &pieces),
        Shape::Html => dream_highlight::html(&shown, text, &pieces),
        Shape::Json => dream_highlight::json(&shown, checked, text, &pieces),
    };
    match std::io::stdout().write_all(out.as_bytes()) {
        Err(e) if e.kind() != std::io::ErrorKind::BrokenPipe => Err(format!("cannot write: {e}")),
        _ => Ok(ExitCode::SUCCESS),
    }
}
