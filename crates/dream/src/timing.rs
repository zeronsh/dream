use std::fmt::Write;
use std::time::{Duration, Instant};

struct Phase {
    name: &'static str,
    time: Duration,
    work: Option<(u64, &'static str)>,
    note: Option<String>,
}

pub struct Timings {
    start: Instant,
    wanted: bool,
    phases: Vec<Phase>,
}

impl Timings {
    pub fn start(wanted: bool) -> Timings {
        Timings { start: Instant::now(), wanted, phases: vec![] }
    }
    pub fn phase<T>(&mut self, name: &'static str, run: impl FnOnce() -> T) -> T {
        crate::progress::enter(name);
        let start = Instant::now();
        let result = run();
        self.phases.push(Phase { name, time: start.elapsed(), work: None, note: None });
        result
    }
    pub fn note(&mut self, text: Option<String>) {
        if let Some(p) = self.phases.last_mut() {
            p.note = text;
        }
    }
    pub fn work(&mut self, amount: usize, unit: &'static str) {
        self.measured(|| amount, unit);
    }
    pub fn measured(&mut self, amount: impl FnOnce() -> usize, unit: &'static str) {
        if self.wanted && let Some(p) = self.phases.last_mut() {
            p.work = Some((amount() as u64, unit));
        }
    }
    pub fn table(&self) -> String {
        let total = self.start.elapsed();
        let mut out = String::from("phase            ms      %   throughput\n");
        let mut row = |name: &str, time: Duration, work: Option<(u64, &str)>, note: Option<&String>| {
            let ms = time.as_secs_f64() * 1e3;
            let _ = write!(out, "{name:<11} {ms:>8.3} {:>6.1}", 100.0 * time.as_secs_f64() / total.as_secs_f64());
            if let Some((amount, unit)) = work {
                let rate = amount as f64 / time.as_secs_f64().max(1e-9);
                let _ = write!(out, "   {amount} {unit}, {}/s", scaled(rate));
            }
            if let Some(note) = note {
                let _ = write!(out, "   {note}");
            }
            out.push('\n');
        };
        for p in &self.phases {
            row(p.name, p.time, p.work, p.note.as_ref());
        }
        let measured: Duration = self.phases.iter().map(|p| p.time).sum();
        row("other", total.saturating_sub(measured), None, None);
        row("total", total, None, None);
        out
    }
}

fn scaled(rate: f64) -> String {
    match rate {
        r if r >= 1e9 => format!("{:.2} G", r / 1e9),
        r if r >= 1e6 => format!("{:.2} M", r / 1e6),
        r if r >= 1e3 => format!("{:.2} k", r / 1e3),
        r => format!("{r:.0} "),
    }
}
