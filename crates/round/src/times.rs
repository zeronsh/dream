use std::collections::BTreeMap;
use std::fmt::Write;
use std::path::Path;

const OF_THE_REPOSITORY: &str = include_str!("../times");
pub const UNKNOWN: f64 = 2.0;

#[derive(Clone, Copy, Default, PartialEq, Debug)]
pub struct Took {
    pub worked: f64,
    pub lasted: f64,
    pub cores: usize,
}

#[derive(Clone, Default)]
pub struct Times {
    pub parts: BTreeMap<String, Took>,
    pub tests: BTreeMap<String, f64>,
}

impl Times {
    pub fn of_the_repository() -> Times {
        Times::parse(OF_THE_REPOSITORY)
    }
    pub fn at(file: &Path) -> Times {
        let mut times = Times::of_the_repository();
        times.add(Times::parse(&std::fs::read_to_string(file).unwrap_or_default()));
        times
    }
    pub fn add(&mut self, newer: Times) {
        self.parts.extend(newer.parts);
        self.tests.extend(newer.tests);
    }
    pub fn forget(&mut self, newer: &Times) {
        let program = |name: &str| name.split('/').next().unwrap_or(name).to_owned();
        let again: std::collections::BTreeSet<String> = newer.parts.keys().map(|p| program(p)).collect();
        self.parts.retain(|name, _| !again.contains(&program(name)));
    }
    pub fn parse(text: &str) -> Times {
        let mut times = Times::default();
        for line in text.lines() {
            let words: Vec<&str> = line.split(' ').collect();
            let number = |i: usize| words.get(i).and_then(|w| w.parse::<f64>().ok());
            match (words[0], number(1), number(2), number(3)) {
                (name, Some(worked), Some(lasted), Some(cores)) => _ = times.parts.insert(name.into(), Took { worked, lasted, cores: cores as usize }),
                (name, Some(lasted), None, None) => _ = times.tests.insert(name.into(), lasted),
                _ => {}
            }
        }
        times
    }
    pub fn render(&self) -> String {
        let mut out = String::new();
        self.parts.iter().for_each(|(name, t)| _ = writeln!(out, "{name} {:.1} {:.1} {}", t.worked, t.lasted, t.cores));
        self.tests.iter().filter(|t| *t.1 >= 0.5).for_each(|(name, t)| _ = writeln!(out, "{name} {t:.1}"));
        out
    }
    pub fn of_test(&self, program: &str, test: &str) -> f64 {
        self.tests.get(&format!("{program}@{test}")).copied().unwrap_or(0.1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_was_written_is_read_again() {
        let mut times = Times::default();
        times.parts.insert("opt.edits".into(), Took { worked: 12.5, lasted: 3.0, cores: 4 });
        times.tests.insert("opt.edits@an::edit".into(), 2.5);
        let again = Times::parse(&times.render());
        assert_eq!((again.parts, again.tests), (times.parts, times.tests));
        assert_eq!(Times::parse("a b c\n\nx").parts.len(), 0);
    }
}
