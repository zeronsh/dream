use dream_base::json::Json;
use std::path::Path;
use std::process::{Command, Output};

fn dream(args: &[&str]) -> Output {
    let data = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data");
    Command::new(env!("CARGO_BIN_EXE_dream")).current_dir(data).env_remove("NO_COLOR").args(["highlight"]).args(args).output().unwrap()
}
fn output(args: &[&str]) -> String {
    let o = dream(args);
    assert!(o.status.success() && o.stderr.is_empty(), "{}", String::from_utf8_lossy(&o.stderr));
    String::from_utf8(o.stdout).unwrap()
}

fn classes(file: &str, more: &[&str]) -> (bool, String) {
    let text = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data").join(file)).unwrap();
    let found = Json::parse(&output(&[&[file, "--format=json"], more].concat())).unwrap();
    let mut out = String::new();
    let mut line = 0;
    for s in found.get("spans").list() {
        let class = s.get("class").text().unwrap();
        if matches!(class, "punctuation" | "operator" | "keyword" | "string" | "primitive" | "number") {
            continue;
        }
        if s.get("line").index().unwrap() != line {
            line = s.get("line").index().unwrap();
            out += &format!("\n{line}:");
        }
        let word = &text[s.get("start").index().unwrap() as usize..s.get("end").index().unwrap() as usize];
        out += &format!(" {word} {class}");
        out.extend(s.get("modifiers").list().iter().map(|m| format!("+{}", m.text().unwrap())));
        out += ",";
    }
    (found.get("checked") == &Json::Bool(true), out.trim_start().to_owned() + "\n")
}

#[test]
fn names_are_colored_by_what_they_are() {
    let (checked, got) = classes("classes.dream", &[]);
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/classes.txt");
    if std::env::var_os("DREAM_BLESS").is_some() {
        std::fs::write(&path, &got).unwrap();
    }
    assert!(checked);
    let wanted = std::fs::read_to_string(&path).unwrap();
    for (g, w) in got.lines().zip(wanted.lines()) {
        assert_eq!(g, w);
    }
    assert_eq!(got.lines().count(), wanted.lines().count());
}

#[test]
fn the_output_is_the_text_in_colors() {
    let text = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/classes.dream")).unwrap();
    assert_eq!(output(&["classes.dream"]), text);
    let colored = output(&["classes.dream", "--color=always"]);
    let plain: String = colored.split("\x1b[").enumerate().map(|(i, p)| if i == 0 { p } else { p.split_once('m').unwrap().1 }).collect();
    assert_eq!(plain, text);
    assert!(output(&["classes.dream", "--format=html"]).contains("<span class=\"effect std\">Out</span>"));
    assert!(output(&["classes.dream", "--tokens", "--format=json"]).starts_with("{\"file\":\"classes.dream\",\"checked\":false,"));
}

#[test]
fn mistakes_are_reported() {
    for args in [&["missing.dream"][..], &[], &["classes.dream", "classes.dream"], &["classes.dream", "--format=xml"]] {
        let o = dream(args);
        assert!(!o.status.success() && o.stdout.is_empty() && !o.stderr.is_empty(), "{args:?}");
    }
}
