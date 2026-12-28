use std::fmt;

const LARGEST: u32 = 99;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Release(u32);

impl Release {
    pub const fn new(major: u32, minor: u32) -> Release {
        Release(major << 16 | minor << 8)
    }
    pub fn parse(text: &str) -> Option<Release> {
        let number = |t: &str| t.parse::<u32>().ok().filter(|n| *n <= LARGEST && n.to_string() == t);
        let (major, minor) = text.split_once('.')?;
        Some(Release::new(number(major)?, number(minor)?))
    }
    pub fn word(self) -> u32 {
        self.0
    }
}
impl fmt::Display for Release {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{}", self.0 >> 16, self.0 >> 8 & 0xff)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum System {
    MacOs,
    Ios,
}
impl System {
    pub const fn name(self) -> &'static str {
        match self {
            System::MacOs => "macOS",
            System::Ios => "iOS",
        }
    }
    pub const fn oldest(self) -> Release {
        match self {
            System::MacOs => Release::new(14, 4),
            System::Ios => Release::new(17, 4),
        }
    }
    const fn oldest_sdk(self) -> Release {
        match self {
            System::MacOs => Release::new(14, 0),
            System::Ios => Release::new(17, 0),
        }
    }
    const fn usual_sdk(self) -> Release {
        match self {
            System::MacOs => Release::new(14, 0),
            System::Ios => Release::new(26, 0),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Which {
    Oldest,
    Sdk,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
struct Pair {
    oldest: Option<Release>,
    sdk: Option<Release>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Systems {
    macos: Pair,
    ios: Pair,
}

pub const KEYS: [(&str, System, Which); 4] =
    [("macos_oldest", System::MacOs, Which::Oldest), ("macos_sdk", System::MacOs, Which::Sdk), ("ios_oldest", System::Ios, Which::Oldest), ("ios_sdk", System::Ios, Which::Sdk)];

impl Systems {
    fn pair(&self, system: System) -> Pair {
        match system {
            System::MacOs => self.macos,
            System::Ios => self.ios,
        }
    }
    pub fn put(&mut self, key: &str, text: &str) -> Result<bool, String> {
        let Some((_, system, which)) = KEYS.into_iter().find(|k| k.0 == key) else { return Ok(false) };
        let release = Release::parse(text).ok_or_else(|| format!("`{key}` is a version of two numbers, as in `{key} = \"{}\"`, and `{text}` is none", if which == Which::Oldest { system.oldest() } else { Release::new(26, 0) }))?;
        let name = system.name();
        let (least, why) = match which {
            Which::Oldest => (system.oldest(), format!("a program of this compiler calls functions that {name} has since {}", system.oldest())),
            Which::Sdk => (system.oldest_sdk(), format!("this compiler builds with the SDK of {name} {} or a newer one", system.oldest_sdk())),
        };
        if release < least {
            return Err(format!("`{key} = \"{release}\"` is too old: {why}"));
        }
        let pair = if system == System::MacOs { &mut self.macos } else { &mut self.ios };
        *(if which == Which::Oldest { &mut pair.oldest } else { &mut pair.sdk }) = Some(release);
        Ok(true)
    }
    pub fn within(self, outer: Systems) -> Systems {
        let both = |own: Pair, outer: Pair| Pair { oldest: own.oldest.or(outer.oldest), sdk: own.sdk.or(outer.sdk) };
        Systems { macos: both(self.macos, outer.macos), ios: both(self.ios, outer.ios) }
    }
    pub fn check(&self) -> Result<(), String> {
        for system in [System::MacOs, System::Ios] {
            if let Pair { oldest: Some(oldest), sdk: Some(sdk) } = self.pair(system)
                && oldest > sdk
            {
                let [of_oldest, of_sdk] = [Which::Oldest, Which::Sdk].map(|w| KEYS.iter().find(|k| k.1 == system && k.2 == w).map_or("", |k| k.0));
                return Err(format!("`{of_oldest} = \"{oldest}\"` is newer than `{of_sdk} = \"{sdk}\"`: the SDK is of the oldest system or of a newer one"));
            }
        }
        Ok(())
    }
    pub fn oldest(&self, system: System) -> Release {
        self.pair(system).oldest.unwrap_or(system.oldest())
    }
    pub fn sdk(&self, system: System) -> Release {
        let Pair { oldest, sdk } = self.pair(system);
        sdk.unwrap_or_else(|| system.usual_sdk().max(oldest.unwrap_or(system.usual_sdk())))
    }
    pub fn words(&self) -> [u32; 4] {
        [self.macos, self.ios].map(|p| [p.oldest, p.sdk].map(|r| r.map_or(0, Release::word))).concat().try_into().expect("two of two")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn of(entries: &[(&str, &str)]) -> Systems {
        let mut all = Systems::default();
        entries.iter().for_each(|(k, v)| assert!(all.put(k, v).unwrap()));
        all
    }

    #[test]
    fn a_release_is_two_numbers() {
        for text in ["14.4", "26.0", "99.99", "15.10"] {
            assert_eq!(Release::parse(text).unwrap().to_string(), text);
        }
        for text in ["", "26", "26.", ".4", "26.0.1", "026.0", "+26.0", "100.0", "26.0 ", "26.100"] {
            assert_eq!(Release::parse(text), None, "{text:?}");
        }
        assert_eq!(Release::new(14, 4).word(), 0x000e_0400);
    }

    #[test]
    fn what_is_not_said_is_as_usual() {
        let both = |s: Systems, of: System| (s.oldest(of).to_string(), s.sdk(of).to_string());
        let pair = |a: &str, b: &str| (a.to_owned(), b.to_owned());
        assert_eq!(both(Systems::default(), System::Ios), pair("17.4", "26.0"));
        assert_eq!(both(of(&[("macos_sdk", "26.1")]), System::MacOs), pair("14.4", "26.1"));
        assert_eq!(both(of(&[("macos_sdk", "26.1")]), System::Ios), pair("17.4", "26.0"));
        assert_eq!(both(of(&[("macos_oldest", "27.0")]), System::MacOs), pair("27.0", "27.0"));
        assert_eq!(both(of(&[("ios_oldest", "18.0"), ("ios_sdk", "18.2")]), System::Ios), pair("18.0", "18.2"));
        let outer = of(&[("macos_oldest", "15.0"), ("macos_sdk", "26.0")]);
        assert_eq!(both(of(&[("macos_sdk", "27.0")]).within(outer), System::MacOs), pair("15.0", "27.0"));
        assert!(of(&[("macos_sdk", "14.0")]).check().is_ok() && of(&[("macos_sdk", "14.9")]).within(outer).check().unwrap_err().contains("`macos_oldest = \"15.0\"` is newer than `macos_sdk = \"14.9\"`"));
    }
}
