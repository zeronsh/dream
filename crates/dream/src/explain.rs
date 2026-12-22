use crate::topics::{CHAPTERS, TOPICS, Topic};
use crate::{EXIT_FAILURE, diagnostics};
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::ExitCode;

fn normalize(code: &str) -> String {
    let upper = code.trim().trim_matches(|c| matches!(c, '[' | ']')).to_ascii_uppercase();
    let (letter, digits) = match upper.strip_prefix(['E', 'W']) {
        Some(digits) => (&upper[..1], digits),
        None => ("E", &upper[..]),
    };
    format!("{letter}{digits:0>4}")
}

fn indented(program: &str) -> String {
    program.lines().map(|l| if l.is_empty() { "\n".to_owned() } else { format!("    {l}\n") }).collect()
}

fn wrapped(text: &str) -> String {
    let mut out = String::new();
    let mut column = 0;
    for word in text.split(' ') {
        let width = word.chars().count();
        if column > 0 && column + 1 + width > 100 {
            out.push('\n');
            column = 0;
        } else if column > 0 {
            out.push(' ');
            column += 1;
        }
        out.push_str(word);
        column += width;
    }
    out + "\n"
}

fn describe(t: &Topic) -> String {
    let mut out = format!("{}: {}\n\n{}", t.code, t.title, wrapped(t.text));
    if let Some(wrong) = t.wrong {
        let _ = write!(out, "\nThis is {}:\n\n{}", if t.code.starts_with('W') { "reported" } else { "rejected" }, indented(wrong));
    }
    out
}

fn list() -> String {
    let mut out = String::new();
    for (range, name) in CHAPTERS {
        let _ = writeln!(out, "{name}");
        for t in TOPICS.iter().filter(|t| t.code[1..3] == **range) {
            let _ = writeln!(out, "  {}  {}", t.code, t.title);
        }
        out.push('\n');
    }
    out + "`dream explain CODE` tells more about one of them.\n"
}

pub fn run(code: Option<&str>) -> ExitCode {
    let text = match code {
        None => list(),
        Some(code) => match TOPICS.iter().find(|t| t.code == normalize(code)) {
            Some(t) => describe(t),
            None => {
                diagnostics::failure(&format!("there is no error code `{code}`\n\n`dream explain` lists all of them"));
                return ExitCode::from(EXIT_FAILURE);
            }
        },
    };
    let _ = std::io::stdout().write_all(text.as_bytes());
    ExitCode::SUCCESS
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;
    use std::path::{Path, PathBuf};

    fn sources(dir: &Path, out: &mut Vec<PathBuf>) {
        for path in std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()) {
            if path.is_dir() {
                sources(&path, out);
            } else if path.extension().is_some_and(|e| e == "rs") {
                out.push(path);
            }
        }
    }

    fn codes_in(text: &str) -> impl Iterator<Item = &str> {
        text.split('"').filter(|s| s.len() == 5 && s.starts_with(['E', 'W']) && s[1..].bytes().all(|b| b.is_ascii_digit()))
    }

    #[test]
    fn every_code_is_explained_and_every_explanation_is_used() {
        let mut files = vec![];
        sources(&Path::new(env!("CARGO_MANIFEST_DIR")).join(".."), &mut files);
        let mut used = BTreeSet::new();
        for file in files.iter().filter(|f| !f.ends_with("topics.rs") && !f.ends_with("render.rs") && !f.components().any(|c| c.as_os_str() == "tests")) {
            used.extend(codes_in(&std::fs::read_to_string(file).unwrap()).map(str::to_owned));
        }
        let explained: BTreeSet<String> = TOPICS.iter().map(|t| t.code.to_owned()).collect();
        assert_eq!(used.difference(&explained).collect::<Vec<_>>(), Vec::<&String>::new(), "codes without an explanation");
        assert_eq!(explained.difference(&used).collect::<Vec<_>>(), Vec::<&String>::new(), "explanations of codes that are never reported");
        assert!(TOPICS.is_sorted_by_key(|t| (&t.code[1..], &t.code[..1])), "explanations are sorted");
        assert!(TOPICS.iter().all(|t| CHAPTERS.iter().any(|c| *c.0 == t.code[1..3])));
    }

    #[test]
    fn codes_may_be_abbreviated() {
        for code in ["E0301", "e0301", "301", "0301", "E301", "[E0301]"] {
            assert_eq!(normalize(code), "E0301");
        }
        assert_eq!(normalize("w520"), "W0520");
    }
}
