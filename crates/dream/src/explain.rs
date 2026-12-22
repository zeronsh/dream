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

fn describe(t: &Topic) -> String {
    let mut out = format!("{}: {}\n\n{}\n", t.code, t.title, t.text.trim());
    if let Some(wrong) = t.wrong {
        let _ = write!(out, "\nThis is {}:\n\n{}", if t.code.starts_with('W') { "reported" } else { "rejected" }, indented(wrong));
    }
    if let Some(right) = t.right {
        let _ = write!(out, "\nThis works:\n\n{}", indented(right));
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

    #[test]
    fn codes_may_be_abbreviated() {
        for code in ["E0301", "e0301", "301", "0301", "E301", "[E0301]"] {
            assert_eq!(normalize(code), "E0301");
        }
        assert_eq!(normalize("w520"), "W0520");
    }
}
