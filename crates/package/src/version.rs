use std::fmt;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct Version {
    pub major: u32,
    pub minor: u32,
    pub patch: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Line(pub u32, pub u32);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Step {
    Patch,
    Minor,
    Major,
}

impl Version {
    pub fn new(major: u32, minor: u32, patch: u32) -> Version {
        Version { major, minor, patch }
    }
    pub fn parse(text: &str) -> Option<Version> {
        let mut parts = text.split('.');
        let mut number = || {
            let part = parts.next()?;
            let is_plain = part.bytes().all(|b| b.is_ascii_digit()) && (part == "0" || !part.starts_with('0'));
            part.parse::<u32>().ok().filter(|_| is_plain)
        };
        let version = Version::new(number()?, number()?, number()?);
        parts.next().is_none().then_some(version)
    }
    pub fn line(self) -> Line {
        if self.major == 0 { Line(0, self.minor) } else { Line(self.major, 0) }
    }
    pub fn after(self, step: Step) -> Version {
        match step {
            Step::Major if self.major > 0 => Version::new(self.major + 1, 0, 0),
            Step::Major => Version::new(0, self.minor + 1, 0),
            Step::Minor if self.major > 0 => Version::new(self.major, self.minor + 1, 0),
            _ => Version::new(self.major, self.minor, self.patch + 1),
        }
    }
}

impl fmt::Display for Version {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{}.{}", self.major, self.minor, self.patch)
    }
}
impl Line {
    pub fn in_name(self, name: &str) -> String {
        format!("{name}@{}", self.to_string().replace('.', "_"))
    }
}
impl fmt::Display for Line {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0 == 0 { write!(f, "0.{}", self.1) } else { write!(f, "{}", self.0) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn versions_are_three_numbers() {
        assert_eq!(Version::parse("1.20.3"), Some(Version::new(1, 20, 3)));
        for wrong in ["", "1", "1.2", "1.2.3.4", "v1.2.3", "1.2.x", "01.2.3", "1.2.3-beta", "1.2.+3", "1.2.4294967296", "1..3"] {
            assert_eq!(Version::parse(wrong), None, "{wrong}");
        }
        assert!(Version::new(1, 10, 0) > Version::new(1, 9, 9));
    }

    #[test]
    fn the_next_version_follows_from_what_changed() {
        let next = |v: &str, step| Version::parse(v).unwrap().after(step).to_string();
        assert_eq!([Step::Patch, Step::Minor, Step::Major].map(|s| next("1.2.3", s)), ["1.2.4", "1.3.0", "2.0.0"]);
        assert_eq!([Step::Patch, Step::Minor, Step::Major].map(|s| next("0.2.3", s)), ["0.2.4", "0.2.4", "0.3.0"]);
        let line = |v: &str| Version::parse(v).unwrap().line();
        assert!(line("1.2.3") == line("1.9.0") && line("0.2.3") != line("0.3.0") && line("1.0.0") != line("2.0.0"));
    }
}
