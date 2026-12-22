use dream_ir::TrapCode;
use std::fmt::Write;

#[derive(Clone, PartialEq, Debug)]
pub enum End {
    Exit(u8),
    Trap(TrapCode),
    Crash(String),
    Undefined(String),
    TooLong,
}

#[derive(Clone, PartialEq, Debug)]
pub struct Behaviour {
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub end: End,
}

impl Behaviour {
    pub fn describe(&self) -> String {
        let mut out = String::from_utf8_lossy(&self.stdout).into_owned();
        if !out.is_empty() && !out.ends_with('\n') {
            out.push('\n');
        }
        if !self.stderr.is_empty() {
            let _ = write!(out, "stderr: {}", String::from_utf8_lossy(&self.stderr));
            if !out.ends_with('\n') {
                out.push('\n');
            }
        }
        let _ = writeln!(out, "=> {:?}", self.end);
        out
    }

    pub fn difference(&self, other: &Behaviour) -> Option<String> {
        if self == other {
            return None;
        }
        if self.end != other.end {
            return Some(format!("{:?} against {:?}", self.end, other.end));
        }
        let (a, b, what) = if self.stdout != other.stdout { (&self.stdout, &other.stdout, "stdout") } else { (&self.stderr, &other.stderr, "stderr") };
        let lines = |bytes: &[u8]| String::from_utf8_lossy(bytes).lines().map(str::to_owned).collect::<Vec<_>>();
        let (a, b) = (lines(a), lines(b));
        let at = a.iter().zip(&b).take_while(|(x, y)| x == y).count();
        let show = |l: &[String]| l.get(at).map_or("nothing".into(), |l| format!("{l:?}"));
        Some(format!("{what} line {}: {} against {}", at + 1, show(&a), show(&b)))
    }
}
