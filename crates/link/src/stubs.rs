use dream_obj::Os;
use std::cmp::Ordering;
use std::ops::Range;

const KINDS: [(&str, Kind); 6] = [
    ("symbols", Kind::Symbols),
    ("weak-symbols", Kind::Symbols),
    ("thread-local-symbols", Kind::Symbols),
    ("objc-classes", Kind::Classes),
    ("objc-eh-types", Kind::Exceptions),
    ("objc-ivars", Kind::Members),
];
const PREFIXES: [(&str, Kind); 4] = [("OBJC_CLASS_$_", Kind::Classes), ("OBJC_METACLASS_$_", Kind::Classes), ("OBJC_EHTYPE_$_", Kind::Exceptions), ("OBJC_IVAR_$_", Kind::Members)];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Symbols,
    Classes,
    Exceptions,
    Members,
}

#[derive(Clone, Debug)]
pub struct Stubs {
    text: String,
    lists: Vec<(Kind, Range<usize>)>,
    pub install_name: String,
    pub versions: [u32; 2],
    pub reexported: Vec<String>,
}

fn bare(token: &str) -> &str {
    token.trim().trim_matches(['\'', '"'])
}

pub fn version(text: &str) -> Option<u32> {
    let mut numbers = bare(text).split('.').map(|n| n.parse::<u32>().ok());
    let mut next = |most: u32| numbers.next().map_or(Some(0), |n| n.map(|n| n.min(most)));
    Some(next(0xffff)? << 16 | next(0xff)? << 8 | next(0xff)?)
}

const OF_MACOS: [&str; 2] = ["arm64-macos", "arm64e-macos"];

fn targets(os: Os) -> [&'static str; 2] {
    match os {
        Os::Ios => ["arm64-ios", "arm64e-ios"],
        Os::IosSimulator => ["arm64-ios-simulator", "arm64e-ios-simulator"],
        _ => OF_MACOS,
    }
}

impl Stubs {
    pub fn read(text: String, os: Os) -> Option<Stubs> {
        let targets = targets(os);
        if !text.starts_with("--- !tapi-tbd") {
            return None;
        }
        let mut s = Stubs { text: String::new(), lists: vec![], install_name: String::new(), versions: [1 << 16; 2], reexported: vec![] };
        let mut at = 0;
        let mut applies = false;
        let mut section = "";
        while at < text.len() {
            let open = text[at..].find('[').map_or(text.len(), |n| at + n);
            let mut key = "";
            for line in text[at..open].lines() {
                let (name, value) = line.split_once(':').unwrap_or((line, ""));
                key = name.trim_start_matches([' ', '-']).trim();
                if line.starts_with(|c: char| c.is_ascii_lowercase()) {
                    section = key;
                }
                match key {
                    "install-name" if s.install_name.is_empty() => s.install_name = bare(value).into(),
                    "current-version" if s.lists.is_empty() => s.versions[0] = version(value)?,
                    "compatibility-version" if s.lists.is_empty() => s.versions[1] = version(value)?,
                    _ => {}
                }
            }
            if open == text.len() {
                break;
            }
            let close = open + text[open..].find(']')?;
            let list = open + 1..close;
            at = close + 1;
            if key == "targets" {
                let names = |of: [&str; 2]| text[list.clone()].split(',').any(|t| of.contains(&bare(t)));
                let is_part_of_the_host = os == Os::IosSimulator && !s.install_name.is_empty();
                applies = names(targets) || is_part_of_the_host && names(OF_MACOS);
                if s.install_name.is_empty() && !applies {
                    return None;
                }
            } else if !applies {
                continue;
            } else if key == "libraries" && section == "reexported-libraries" {
                s.reexported.extend(text[list].split(',').map(|t| bare(t).to_owned()));
            } else if matches!(section, "exports" | "reexports")
                && let Some((_, kind)) = KINDS.iter().find(|k| k.0 == key)
            {
                s.lists.push((*kind, list));
            }
        }
        s.text = text;
        (!s.install_name.is_empty()).then_some(s)
    }

    pub fn has(&self, symbol: &str) -> bool {
        let plain = |token: &str| token.strip_prefix('_').map_or(Ordering::Less, |t| t.cmp(symbol));
        let of_objects = PREFIXES.iter().find_map(|(prefix, kind)| Some((*kind, symbol.strip_prefix(prefix)?)));
        let found = |kind: Kind, order: &dyn Fn(&str) -> Ordering| self.lists.iter().any(|l| l.0 == kind && self.lies_in(l.1.clone(), order));
        found(Kind::Symbols, &plain) || of_objects.is_some_and(|(kind, name)| found(kind, &|t| t.cmp(name)))
    }
    fn lies_in(&self, list: Range<usize>, order: &dyn Fn(&str) -> Ordering) -> bool {
        let (mut low, mut high) = (list.start, list.end);
        while low < high {
            let bytes = self.text.as_bytes();
            let middle = low + (high - low) / 2;
            let start = low + bytes[low..middle].iter().rposition(|b| *b == b',').map_or(0, |n| n + 1);
            let end = middle + bytes[middle..high].iter().position(|b| *b == b',').unwrap_or(high - middle);
            if start >= end {
                high = middle;
                continue;
            }
            match order(bare(&self.text[start..end])) {
                Ordering::Equal => return true,
                Ordering::Less => low = end + 1,
                Ordering::Greater => high = start.saturating_sub(1).max(low),
            }
        }
        false
    }
    pub fn functions(&self) -> impl Iterator<Item = &str> {
        let lists = self.lists.iter().filter(|l| l.0 == Kind::Symbols);
        lists.flat_map(|l| self.text[l.1.clone()].split(',')).filter_map(|t| bare(t).strip_prefix('_'))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "--- !tapi-tbd
tbd-version:     4
targets:         [ x86_64-macos, arm64-macos, arm64e-macos ]
install-name:    '/usr/lib/libz.1.dylib'
current-version: 1.2.12
compatibility-version: 1.1
reexported-libraries:
  - targets:         [ x86_64-macos, arm64-macos ]
    libraries:       [ '/usr/lib/libobjc.A.dylib' ]
exports:
  - targets:         [ x86_64-macos ]
    symbols:         [ _only_intel ]
  - targets:         [ x86_64-macos, arm64-macos,
                       arm64e-macos ]
    symbols:         [ '_a$x', _adler32, _b,
                       _crc32, _zlibVersion ]
    objc-classes:    [ NSData, NSString ]
--- !tapi-tbd
tbd-version:     4
targets:         [ arm64e-macos ]
install-name:    '/usr/lib/other.dylib'
current-version: 7
exports:
  - targets:         [ arm64e-macos ]
    symbols:         [ _other ]
...
";

    #[test]
    fn the_text_that_stands_for_a_library_is_searched() {
        let s = Stubs::read(TEXT.into(), Os::MacOs).unwrap();
        assert_eq!((&*s.install_name, s.versions), ("/usr/lib/libz.1.dylib", [0x1_020c, 0x1_0100]));
        assert_eq!(s.reexported, ["/usr/lib/libobjc.A.dylib"]);
        for name in ["a$x", "adler32", "b", "crc32", "zlibVersion", "other", "OBJC_CLASS_$_NSData", "OBJC_METACLASS_$_NSString"] {
            assert!(s.has(name), "{name}");
        }
        for name in ["only_intel", "a", "adler3", "adler322", "zzz", "", "NSData", "OBJC_CLASS_$_NSDate", "OBJC_CLASS_$_"] {
            assert!(!s.has(name), "{name}");
        }
        assert_eq!(s.functions().count(), 6);
        assert!(Stubs::read("{}".into(), Os::MacOs).is_none());
    }
}
