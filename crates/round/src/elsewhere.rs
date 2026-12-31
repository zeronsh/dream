use crate::run::Done;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

const NO_TESTS: [&str; 2] = ["the test below runs it", "a tool that shows something"];
pub const NEEDS_TIME: &str = "for a machine with time";
const WHOLE: &str = "the whole test";
const SHOWN: usize = 6;

pub type Test = (String, String);

#[derive(Default)]
pub struct Told {
    pub system: String,
    pub commit: String,
    pub run_again: Vec<String>,
    ran: BTreeSet<Test>,
    skipped: BTreeMap<Test, BTreeSet<String>>,
}

fn last(test: &str) -> &str {
    test.rsplit("::").next().unwrap_or(test)
}

fn what(told: &str) -> &str {
    told.split(": ").next().unwrap_or(told)
}

pub fn is_no_test(why: &str) -> bool {
    NO_TESTS.iter().any(|n| why.contains(n))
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

pub type Written = BTreeMap<Test, BTreeSet<String>>;

fn is_from(place: &str, program: &str, test: &str) -> bool {
    let path = Path::new(place);
    let stem = |p: &Path| p.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
    let module = match &*stem(path) {
        "mod" => path.parent().map(stem).unwrap_or_default(),
        name => name.to_owned(),
    };
    ["lib", "main"].contains(&&*module) || program.split('.').chain(test.rsplit("::").skip(1)).any(|part| part == module)
}

fn on_none(written: &Written, listed: &BTreeSet<Test>) -> Vec<String> {
    let mut known: BTreeMap<(&str, &str), Vec<&Test>> = BTreeMap::new();
    listed.iter().for_each(|t| known.entry((t.0.split('.').next().unwrap_or(""), last(&t.1))).or_default().push(t));
    let is_missing = |krate: &str, name: &str, place: &str, is_only: bool| known.get(&(krate, name)).is_none_or(|all| !is_only && !all.iter().any(|(program, test)| is_from(place, program, test)));
    written.iter().flat_map(|((krate, name), places)| places.iter().filter(|p| is_missing(krate, name, p, places.len() == 1)).map(move |p| format!("{p} {name}"))).collect()
}

pub fn written(root: &Path) -> Written {
    let mut all = Written::new();
    for krate in std::fs::read_dir(root.join("crates")).into_iter().flatten().flatten() {
        let mut files = vec![];
        ["src", "tests"].iter().for_each(|d| crate::reach::all_below(&krate.path().join(d), &mut files));
        for file in files.iter().filter(|f| f.extension().is_some_and(|e| e == "rs")) {
            let place = file.strip_prefix(root).unwrap_or(file).display().to_string().replace('\\', "/");
            let text = std::fs::read_to_string(file).unwrap_or_default();
            for test in in_text(&text) {
                all.entry((krate.file_name().to_string_lossy().into_owned(), test)).or_default().insert(place.clone());
            }
        }
    }
    all
}

pub fn not_here(written: &Written, listed: impl Iterator<Item = Test>) -> Vec<String> {
    on_none(written, &listed.collect())
}

impl Told {
    pub fn of(commit: String, done: &[Done], run_again: &[String]) -> Told {
        let run_again = run_again.iter().map(|r| r.replace('\t', " ")).collect();
        let mut told = Told { system: system(), commit, run_again, ..Told::default() };
        for d in done {
            let named = |t: &String| (d.part.program.name.clone(), t.clone());
            told.ran.extend(d.part.tests.iter().filter(|t| !d.red.contains(t) && !d.ignored.contains_key(*t) && (d.how.is_ok() || !d.red.is_empty())).map(named));
            told.ran.extend(d.for_others.iter().cloned());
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
        self.run_again.iter().for_each(|r| text += &format!("again\t{r}\n"));
        self.ran.iter().for_each(|(p, t)| text += &format!("ran\t{p}\t{t}\n"));
        self.skipped.iter().flat_map(|((p, t), all)| all.iter().map(move |w| format!("skipped\t{p}\t{t}\t{w}\n"))).for_each(|l| text += &l);
        text
    }

    pub fn read(text: &str) -> Result<Told, String> {
        let mut told = Told::default();
        for line in text.lines() {
            match line.split('\t').collect::<Vec<_>>()[..] {
                ["system", system, commit] => (told.system, told.commit) = (system.into(), commit.into()),
                ["again", what] => told.run_again.push(what.into()),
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

pub fn together(all: &[Told], written: &Written) -> (Vec<String>, Vec<String>) {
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
            whys.iter().filter(|w| !is_no_test(w)).for_each(|w| tell(test, what(w), w.split_once(": ").map_or("", |w| w.1)));
        }
    }
    let known: BTreeSet<Test> = all.iter().flat_map(|a| a.ran.iter().chain(a.skipped.keys()).cloned()).collect();
    let nowhere = on_none(written, &known);
    let few = |tests: BTreeSet<String>| {
        let more = tests.len().saturating_sub(SHOWN);
        tests.into_iter().take(SHOWN).map(|t| format!("\n    {t}")).collect::<String>() + &if more > 0 { format!("\n    and {more} more") } else { String::new() }
    };
    let mut wrong: Vec<String> = red.into_iter().map(|(why, tests)| format!("RED no machine does {why}{}", few(tests))).collect();
    if !nowhere.is_empty() {
        wrong.push(format!("RED {} tests are on no machine{}", nowhere.len(), nowhere.iter().map(|t| format!("\n    {t}")).collect::<String>()));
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
        let written: Written = ["draws", "adds", "lost"].map(|t| (("k".to_owned(), t.to_owned()), BTreeSet::from(["crates/k/tests/a.rs".to_owned()]))).into();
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
        let written = Written::new();
        let long = told("linux", &[], &[("helper", "the whole test: the test below runs it and reads"), ("long", "the whole test: for a machine with time")]);
        let (lines, red) = together(&[long], &written);
        assert!(lines.is_empty() && red == ["RED no machine does the whole test: for a machine with time\n    k.a long"], "{red:?}");
    }

    #[test]
    fn tests_are_found_in_the_text_of_a_file() {
        let text = "#[cfg(unix)]\n#[test]\n#[ignore = \"fn no\"]\nfn one() {}\nfn two() {}\n    #[test]\n    fn three() {\n    #[test]\n    fn $name() {}\n";
        assert_eq!(in_text(text), ["one", "three"]);
        let written = ["one", "two"].map(|t| (("k".to_owned(), t.to_owned()), BTreeSet::from(["a.rs".to_owned()]))).into();
        assert_eq!(not_here(&written, [("k".to_owned(), "m::one".to_owned())].into_iter()), ["a.rs two"]);
    }

    #[test]
    fn two_tests_of_one_name_are_two_tests() {
        let places = ["crates/k/src/tests/arm.rs", "crates/k/src/tests/x64.rs", "crates/k/tests/asks.rs"].map(str::to_owned);
        let written: Written = [(("k".to_owned(), "asks".to_owned()), BTreeSet::from(places))].into();
        let listed = |all: &[(&str, &str)]| all.iter().map(|(p, t)| ((*p).to_owned(), (*t).to_owned())).collect::<Vec<_>>().into_iter();
        assert_eq!(not_here(&written, listed(&[("k.lib", "tests::x64::asks"), ("k.asks", "asks")])), ["crates/k/src/tests/arm.rs asks"]);
        assert_eq!(not_here(&written, listed(&[("k.lib", "tests::x64::asks"), ("k.lib", "tests::arm::asks")])), ["crates/k/tests/asks.rs asks"]);
        assert_eq!(not_here(&written, listed(&[("l.lib", "tests::x64::asks")])).len(), 3);
    }
}
