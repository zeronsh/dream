use dream_ir::TrapCode;

pub const PANICKED: u8 = 101;

#[derive(Clone, PartialEq, Debug)]
pub enum End {
    Exit(u8),
    Trap(TrapCode),
    Crash(String),
    Undefined(String),
    TooLong,
    Waits,
}

#[derive(Clone, PartialEq, Debug)]
pub struct Behaviour {
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub end: End,
}

pub struct Difference {
    pub what: &'static str,
    pub detail: String,
}

pub fn reason(code: TrapCode) -> &'static str {
    if code == TrapCode::Panic { "" } else { code.reason() }
}

fn first_other_line(what: &'static str, a: &[u8], b: &[u8]) -> Difference {
    let lines = |bytes: &[u8]| String::from_utf8_lossy(bytes).lines().map(str::to_owned).collect::<Vec<_>>();
    let (a, b) = (lines(a), lines(b));
    let at = a.iter().zip(&b).take_while(|(x, y)| x == y).count();
    let show = |l: &[String]| l.get(at).map_or("nothing".into(), |l| format!("{l:?}"));
    Difference { what, detail: format!("{what} line {}: {} against {}", at + 1, show(&a), show(&b)) }
}

impl Behaviour {
    fn trap_said(&self) -> &str {
        let said = std::str::from_utf8(&self.stderr).unwrap_or_default();
        said.lines().rev().find_map(|l| l.strip_prefix("panic: ")).unwrap_or("no panic")
    }
    pub fn without_places(&self) -> Behaviour {
        let text = String::from_utf8_lossy(&self.stderr);
        let bare = |l: &str| if l.starts_with("panic: ") { l.rsplit_once(" at ").map_or(l, |x| x.0).to_owned() } else { l.to_owned() };
        Behaviour { stderr: text.lines().map(bare).collect::<Vec<_>>().join("\n").into_bytes(), ..self.clone() }
    }
    fn differs_by_places_in_std(&self, other: &Behaviour) -> bool {
        let names_std = |b: &Behaviour| String::from_utf8_lossy(&b.stderr).lines().any(|l| l.starts_with("panic: ") && l.contains(" at std/"));
        names_std(self) != names_std(other) && self.without_places().stderr == other.without_places().stderr
    }
    pub fn difference(&self, other: &Behaviour) -> Option<Difference> {
        let ends_alike = match (&self.end, &other.end) {
            (End::Trap(code), End::Exit(PANICKED)) => other.trap_said().starts_with(reason(*code)),
            (a, b) => a == b,
        };
        if !ends_alike {
            return Some(Difference { what: "end", detail: format!("{:?} against {:?} {:?}", self.end, other.end, String::from_utf8_lossy(&other.stderr)) });
        }
        if self.stdout != other.stdout {
            return Some(first_other_line("stdout", &self.stdout, &other.stdout));
        }
        if !matches!(self.end, End::Trap(_)) && self.stderr != other.stderr && !self.differs_by_places_in_std(other) {
            return Some(first_other_line("stderr", &self.stderr, &other.stderr));
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_panic_is_the_same_when_one_of_two_names_its_place_in_std() {
        let said = |stderr: &str| Behaviour { stdout: vec![], stderr: stderr.into(), end: End::Exit(PANICKED) };
        let (ours, of_std) = (said("panic: nobody comes at a.dream:7:5\n"), said("panic: nobody comes at std/rt.dream:82:5\n"));
        assert!(ours.difference(&of_std).is_none() && of_std.difference(&ours).is_none());
        assert!(ours.difference(&said("panic: nobody comes at a.dream:8:5\n")).is_some());
        assert!(ours.difference(&said("panic: somebody comes at std/rt.dream:82:5\n")).is_some());
        assert!(of_std.difference(&said("panic: nobody comes at std/rt.dream:83:5\n")).is_some());
    }
}
