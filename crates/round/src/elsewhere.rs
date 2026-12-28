use crate::run::Done;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

const IS_RUN_BY_ANOTHER: &str = "the test below runs it";
const WHOLE: &str = "the whole test";
const SHOWN: usize = 6;

pub type Test = (String, String);

#[derive(Default)]
pub struct Told {
    pub system: String,
    pub commit: String,
    ran: BTreeSet<Test>,
    skipped: BTreeMap<Test, BTreeSet<String>>,
}

fn last(test: &str) -> &str {
    test.rsplit("::").next().unwrap_or(test)
}

fn what(told: &str) -> &str {
    told.split(": ").next().unwrap_or(told)
}

pub fn system() -> String {
    format!("{}-{}", std::env::consts::ARCH, std::env::consts::OS)
}

pub fn in_text(text: &str) -> Vec<String> {
    let mut found = vec![];
    let mut is_marked = false;
    for line in text.lines().map(str::trim) {
        if line == "#[test]" {
            is_marked = true;
        } else if let Some((_, rest)) = line.split_once("fn ").filter(|_| is_marked && !line.starts_with("#[")) {
            is_marked = false;
            let name = rest.split(|c: char| !c.is_ascii_alphanumeric() && c != '_').next().unwrap_or("");
            found.extend((!name.is_empty()).then(|| name.to_owned()));
        }
    }
    found
}

pub fn written(root: &Path) -> BTreeMap<Test, String> {
    let mut all = BTreeMap::new();
    for krate in std::fs::read_dir(root.join("crates")).into_iter().flatten().flatten() {
        let mut files = vec![];
        ["src", "tests"].iter().for_each(|d| crate::reach::all_below(&krate.path().join(d), &mut files));
        for file in files.iter().filter(|f| f.extension().is_some_and(|e| e == "rs")) {
            let place = file.strip_prefix(root).unwrap_or(file).display().to_string().replace('\\', "/");
            let text = std::fs::read_to_string(file).unwrap_or_default();
            all.extend(in_text(&text).into_iter().map(|t| ((krate.file_name().to_string_lossy().into_owned(), t), place.clone())));
        }
    }
    all
}

pub fn not_here(written: &BTreeMap<Test, String>, listed: impl Iterator<Item = Test>) -> Vec<String> {
    let listed: BTreeSet<Test> = listed.map(|(krate, test)| (krate, last(&test).to_owned())).collect();
    written.iter().filter(|(t, _)| !listed.contains(t)).map(|((_, test), place)| format!("{place} {test}")).collect()
}

impl Told {
    pub fn of(commit: String, done: &[Done]) -> Told {
        let mut told = Told { system: system(), commit, ..Told::default() };
        for d in done {
            let named = |t: &String| (d.part.program.name.clone(), t.clone());
            told.ran.extend(d.part.tests.iter().filter(|t| !d.red.contains(t) && !d.ignored.contains_key(*t) && (d.how.is_ok() || !d.red.is_empty())).map(named));
            for (test, why) in &d.ignored {
                told.skipped.entry(named(test)).or_default().insert(format!("{WHOLE}: {why}"));
            }
            for (why, tests) in &d.skipped {
                let of: Vec<&String> = if tests.is_empty() { d.part.tests.iter().collect() } else { tests.iter().collect() };
                of.into_iter().for_each(|t| _ = told.skipped.entry(named(t)).or_default().insert(why.clone()));
            }
        }
        told
    }

    pub fn render(&self) -> String {
        let mut text = format!("system\t{}\t{}\n", self.system, self.commit);
        self.ran.iter().for_each(|(p, t)| text += &format!("ran\t{p}\t{t}\n"));
        self.skipped.iter().flat_map(|((p, t), all)| all.iter().map(move |w| format!("skipped\t{p}\t{t}\t{w}\n"))).for_each(|l| text += &l);
        text
    }

    pub fn read(text: &str) -> Result<Told, String> {
        let mut told = Told::default();
        for line in text.lines() {
            match line.split('\t').collect::<Vec<_>>()[..] {
                ["system", system, commit] => (told.system, told.commit) = (system.into(), commit.into()),
                ["ran", p, t] => _ = told.ran.insert((p.into(), t.into())),
                ["skipped", p, t, w] => _ = told.skipped.entry((p.into(), t.into())).or_default().insert(w.into()),
                _ => return Err(format!("`{line}` is no line of what a round tells")),
            }
        }
        if told.system.is_empty() { Err("this is not what a round tells".into()) } else { Ok(told) }
    }

    fn does(&self, test: &Test, part: Option<&str>) -> bool {
        let leaves_out = |all: &BTreeSet<String>| all.iter().any(|w| part.is_none_or(|p| what(w) == p));
        self.ran.contains(test) && (part.is_none() || !self.skipped.get(test).is_some_and(leaves_out))
    }
}

pub fn together(all: &[Told], written: &BTreeMap<Test, String>) -> (Vec<String>, Vec<String>) {
    let (mut lines, mut red): (BTreeMap<String, BTreeSet<String>>, BTreeMap<String, BTreeSet<String>>) = Default::default();
    let mut tell = |(program, test): &Test, part: &str, why: &str| {
        let who: Vec<&str> = all.iter().filter(|t| t.does(&(program.clone(), test.clone()), (part != WHOLE).then_some(part))).map(|t| &*t.system).collect::<BTreeSet<_>>().into_iter().collect();
        if who.is_empty() {
            red.entry(format!("{part}: {why}")).or_default().insert(format!("{program} {test}"));
        } else {
            lines.entry(format!("{part} on {}", who.join(", "))).or_default().insert(format!("{program} {test}"));
        }
    };
    for told in all {
        for (test, whys) in &told.skipped {
            whys.iter().filter(|w| !w.contains(IS_RUN_BY_ANOTHER)).for_each(|w| tell(test, what(w), w.split_once(": ").map_or("", |w| w.1)));
        }
    }
    let known = |krate: &str, test: &str| all.iter().any(|a| a.ran.iter().chain(a.skipped.keys()).any(|(p, t)| p.split('.').next() == Some(krate) && last(t) == test));
    let mut nowhere: BTreeSet<String> = written.iter().filter(|((krate, test), _)| !known(krate, test)).map(|((_, test), place)| format!("{place} {test}")).collect();
    let few = |tests: BTreeSet<String>| {
        let more = tests.len().saturating_sub(SHOWN);
        tests.into_iter().take(SHOWN).map(|t| format!("\n    {t}")).collect::<String>() + &if more > 0 { format!("\n    and {more} more") } else { String::new() }
    };
    let mut wrong: Vec<String> = red.into_iter().map(|(why, tests)| format!("RED no machine does {why}{}", few(tests))).collect();
    if !nowhere.is_empty() {
        wrong.push(format!("RED {} tests are on no machine{}", nowhere.len(), std::mem::take(&mut nowhere).into_iter().map(|t| format!("\n    {t}")).collect::<String>()));
    }
    (lines.into_iter().map(|(what, tests)| format!("{what}{}", few(tests))).collect(), wrong)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn told(system: &str, ran: &[&str], skipped: &[(&str, &str)]) -> Told {
        let text = format!("system\t{system}\tc0\n{}{}", ran.iter().map(|t| format!("ran\tk.a\t{t}\n")).collect::<String>(), skipped.iter().map(|(t, w)| format!("skipped\tk.a\t{t}\t{w}\n")).collect::<String>());
        let read = Told::read(&text).unwrap();
        assert_eq!(read.render(), text);
        read
    }

    #[test]
    fn what_no_machine_does_is_red_and_the_others_are_named() {
        let written: BTreeMap<Test, String> = ["draws", "adds", "lost"].map(|t| (("k".to_owned(), t.to_owned()), "crates/k/tests/a.rs".to_owned())).into();
        let linux = told("linux", &["adds", "draws"], &[("draws", "a card by Metal: it is not here"), ("draws", "a phone: none is here")]);
        let mac = told("macos", &["m::draws"], &[]);
        let (lines, red) = together(&[linux, told("macos", &["draws"], &[("draws", "a phone: none is there")])], &written);
        assert_eq!(lines, ["a card by Metal on macos\n    k.a draws"]);
        assert!(red.len() == 3 && red[0].starts_with("RED no machine does a phone: none is here") && red[2] == "RED 1 tests are on no machine\n    crates/k/tests/a.rs lost", "{red:?}");
        assert!(together(&[mac], &written).1[0].contains("2 tests are on no machine"));
        assert!(Told::read("").is_err() && Told::read("ran a\n").is_err());
    }

    #[test]
    fn a_test_that_nobody_ran_whole_is_red() {
        let written = BTreeMap::new();
        let long = told("linux", &[], &[("helper", "the whole test: the test below runs it and reads"), ("long", "the whole test: for a machine with time")]);
        let (lines, red) = together(&[long], &written);
        assert!(lines.is_empty() && red == ["RED no machine does the whole test: for a machine with time\n    k.a long"], "{red:?}");
    }

    #[test]
    fn tests_are_found_in_the_text_of_a_file() {
        let text = "#[cfg(unix)]\n#[test]\n#[ignore = \"fn no\"]\nfn one() {}\nfn two() {}\n    #[test]\n    fn three() {\n    #[test]\n    fn $name() {}\n";
        assert_eq!(in_text(text), ["one", "three"]);
        let written = [(("k".to_owned(), "one".to_owned()), "a.rs".to_owned()), (("k".to_owned(), "two".to_owned()), "a.rs".to_owned())].into();
        assert_eq!(not_here(&written, [("k".to_owned(), "m::one".to_owned())].into_iter()), ["a.rs two"]);
    }
}
