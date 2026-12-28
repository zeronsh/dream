use crate::execute::{PROCESSOR_TIME, PROCESSOR_TIME_TO_COMPARE};
use crate::behaviour::{Behaviour, End};
use crate::isolate::{self, Ending};
use crate::pipeline::{self, Rejected, Std, Tuning};
use dream::cli::Engine;
use dream_ir::{Inst, Module, TrapCode};

const FUEL: u64 = 1 << 24;
const FUEL_OF_DAMAGED: u64 = 1 << 21;

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Verdict {
    Agreed { end: String, trapped: bool },
    Endless,
    Discarded,
    Rejected(Failure),
    Failed(Failure),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Failure {
    pub signature: String,
    pub detail: String,
}

pub fn signature(kind: &str, message: &str) -> String {
    let mut out = format!("{kind}: ");
    let mut quoted = false;
    let mut last = ' ';
    for c in message.lines().next().unwrap_or_default().chars().take(260) {
        if c == '`' {
            quoted = !quoted;
        }
        if quoted && c != '`' {
            continue;
        }
        let c = if c.is_ascii_digit() { '#' } else { c };
        if c != '#' || last != '#' {
            out.push(if c == '\t' { ' ' } else { c });
        }
        last = c;
    }
    out
}

const ITERATORS_UNDER_HANDLERS: &str = "keeping iterators of one function as values under different handlers";
const BROKEN_PIPE: &str = "signal 13";

fn failure(kind: &str, message: String) -> Failure {
    Failure { signature: signature(kind, &message), detail: message }
}

#[derive(Clone, Copy, PartialEq, PartialOrd, Debug)]
pub enum Depth {
    Checked,
    Compiled,
    Debug,
    Interpreted,
    Facts,
    Optimized,
}
fn needs_a_bare_machine(m: &Module) -> bool {
    m.bodies.iter().flatten().any(|f| f.insts.iter().any(|i| matches!(i.op, Inst::Privileged(..))))
}
fn calls_foreign_code(m: &Module) -> bool {
    m.decls.iter().zip(m.bodies.iter()).any(|(d, b)| b.is_none() && d.name.starts_with(dream_obj::EXTERN_PREFIX))
}

impl Depth {
    pub fn showing(signature: &str) -> Depth {
        let early = ["parse", "expand", "sema", "borrow", "prove", "lower", "fmt"];
        match signature.split([' ', ':']).next().unwrap_or_default() {
            "parse" | "expand" | "check" | "borrow" => Depth::Checked,
            "prove" | "constants" | "lower" => Depth::Compiled,
            "reference" | "debug" => Depth::Debug,
            "interpreter" | "undefined" => Depth::Interpreted,
            "facts" => Depth::Facts,
            "panic" if early.iter().any(|c| signature.contains(&format!("crates/{c}/"))) => Depth::Compiled,
            _ => Depth::Optimized,
        }
    }
}

pub struct Trial<'s> {
    pub std: &'s Std,
    pub tunings: Vec<Tuning>,
    pub depth: Depth,
    pub expected: Option<Behaviour>,
    pub validated: Option<usize>,
}

fn rejected(r: Rejected) -> Verdict {
    let detail = r.render();
    let _ = r.json();
    if let Some(d) = r.errors().find(|d| d.code == dream::diagnostics::INTERNAL) {
        return Verdict::Failed(failure("panic", format!("{} {}", r.phase, d.msg)));
    }
    let first = r.errors().next().map(|d| format!("{} {}", d.code, d.msg)).unwrap_or_default();
    Verdict::Rejected(Failure { signature: signature(r.phase, &first), detail })
}

pub fn probed(std: &Std, text: &str, seed: u64) -> Verdict {
    let run = || -> Result<Verdict, Rejected> {
        let mut checked = pipeline::check_with(std, text, Some(seed))?;
        checked.prove(true)?;
        isolate::mark(isolate::MAY_BE_SLOW);
        checked.check_constants()?;
        isolate::mark(isolate::PROGRAM);
        let tested = checked.lower(true, false, false)?;
        if calls_foreign_code(&tested) {
            return Ok(Verdict::Discarded);
        }
        let baseline = Tuning::fast(dream_obj::Target::host().baseline());
        let facts = checked.run_native(&tested, Engine::Fast, baseline, false, PROCESSOR_TIME);
        let said = String::from_utf8_lossy(&facts.stderr).into_owned();
        if !matches!(facts.end, End::Crash(_)) && !said.contains(UNREACHABLE) {
            return Ok(if facts.end == End::TooLong || facts.end == End::Waits { Verdict::Endless } else { Verdict::Agreed { end: format!("{:?}, {}", facts.end, checked.asked()), trapped: said.contains("panic: ") } });
        }
        let plain = checked.lower(false, true, false)?;
        let debug = checked.run_native(&plain, Engine::Fast, baseline, false, PROCESSOR_TIME);
        let Some(d) = debug.difference(&facts) else { return Ok(Verdict::Discarded) };
        Ok(Verdict::Failed(Failure { signature: "probe".into(), detail: format!("{}\n{}", checked.disproved(&said).join("\n"), d.detail) }))
    };
    run().unwrap_or_else(|r| if is_not_part_yet(&r) { Verdict::Discarded } else { rejected(r) })
}

fn is_not_part_yet(r: &Rejected) -> bool {
    r.errors().all(|d| d.code == "E0900" && d.msg.starts_with(ITERATORS_UNDER_HANDLERS))
}

impl Trial<'_> {
    pub fn judge(&self, text: &str) -> Verdict {
        match self.compare(text) {
            Ok(v) => v,
            Err(r) if self.expected.is_some() && is_not_part_yet(&r) => Verdict::Discarded,
            Err(r) => rejected(r),
        }
    }

    fn compare(&self, text: &str) -> Result<Verdict, Rejected> {
        let mut checked = pipeline::check(self.std, text)?;
        if self.depth == Depth::Checked {
            return Ok(Verdict::Discarded);
        }
        checked.prove(false)?;
        isolate::mark(isolate::MAY_BE_SLOW);
        checked.check_constants()?;
        isolate::mark(isolate::PROGRAM);
        let plain = checked.lower(false, true, false)?;
        if calls_foreign_code(&plain) || needs_a_bare_machine(&plain) {
            return Ok(Verdict::Discarded);
        }
        checked.prove(true)?;
        let assumed = checked.lower(false, false, false)?;
        let smaller = checked.lower(false, false, true)?;
        let tested = checked.lower(true, false, false)?;
        if self.depth == Depth::Compiled {
            return Ok(Verdict::Discarded);
        }
        let baseline = Tuning::fast(pipeline::target().baseline());
        let debug = checked.run_native(&plain, Engine::Fast, baseline, self.validated.is_some(), PROCESSOR_TIME);
        let ends_in_assembly = |detail: &str| text.contains("asm ") && detail.matches("fatal: signal").count() == 2;
        let by_chance = |detail: &str| self.expected.is_none() && (detail.contains(BROKEN_PIPE) || text.contains("std.time") || ends_in_assembly(detail));
        if let End::Crash(why) = &debug.end {
            if by_chance(why) {
                return Ok(Verdict::Endless);
            }
            return Ok(Verdict::Failed(failure("debug crash", why.clone())));
        }
        if String::from_utf8_lossy(&debug.stderr).contains("cannot reserve memory for a ") {
            return Ok(if self.expected.is_some() { Verdict::Discarded } else { Verdict::Endless });
        }
        if let Some(expected) = &self.expected
            && let Some(d) = expected.difference(&debug)
        {
            return Ok(Verdict::Failed(Failure { signature: format!("reference {}", d.what), detail: d.detail }));
        }
        let exhausted = |b: &Behaviour| ["stack overflow", "out of memory"].iter().any(|why| String::from_utf8_lossy(&b.stderr).contains(why));
        if self.expected.is_none() && (exhausted(&debug) || debug.end == End::Waits) {
            return Ok(Verdict::Endless);
        }
        if self.depth == Depth::Debug {
            return Ok(Verdict::Discarded);
        }
        let before_avx = self.tunings.iter().map(|t| pipeline::is_before_avx(t.cpu).then(|| checked.lower_for(t.cpu, false, false, t.small)).transpose()).collect::<Result<Vec<_>, _>>()?;
        let unstable = || self.expected.is_none() && (0..3).any(|_| checked.run_native(&plain, Engine::Fast, baseline, false, PROCESSOR_TIME_TO_COMPARE).difference(&debug).is_some());
        let prints_addresses = |what: &str| self.expected.is_none() && what.contains("stdout") && text.contains(".address()");
        let differs = |what: String, detail: String| if by_chance(&detail) || prints_addresses(&what) || unstable() { Verdict::Endless } else { Verdict::Failed(Failure { signature: what, detail }) };
        let threads = self.expected.is_none() && ["par_", "spawn", "std.thread", "std.crew"].iter().any(|w| text.contains(w));
        let by_threads = |again: &dyn Fn() -> bool| threads && (0..RUNS_OF_THREADS).any(|_| again());
        let fuel = if self.expected.is_some() { FUEL } else { FUEL_OF_DAMAGED };
        if self.expected.is_none() {
            isolate::mark(isolate::MAY_BE_SLOW);
        }
        let interpreted = pipeline::run_interpreted(&assumed, fuel);
        isolate::mark(isolate::PROGRAM);
        match &interpreted.end {
            End::Undefined(why) => return Ok(Verdict::Failed(failure("undefined", why.clone()))),
            End::Crash(why) if why.contains("Unsupported") => {}
            End::Crash(why) => return Ok(Verdict::Failed(failure("interpreter", why.clone()))),
            End::TooLong | End::Waits => {}
            End::Trap(TrapCode::StackOverflow) if self.expected.is_none() => {}
            End::Trap(TrapCode::Panic) if self.expected.is_none() && exhausted(&interpreted) => {}
            End::Exit(_) | End::Trap(_) => {
                if let Some(d) = interpreted.difference(&debug) {
                    if self.expected.is_none() && d.what == "stdout" && ["Fixed {", "std.cpu"].iter().any(|w| text.contains(w)) {
                        return Ok(Verdict::Endless);
                    }
                    return Ok(differs(format!("interpreter against debug {}", d.what), d.detail));
                }
            }
        }
        if debug.end == End::TooLong {
            return Ok(if self.expected.is_some() { Verdict::Failed(failure("debug", "takes too long".into())) } else { Verdict::Endless });
        }
        let facts = checked.run_native(&tested, Engine::Fast, baseline, false, PROCESSOR_TIME_TO_COMPARE);
        if self.expected.is_none() && (facts.end == End::TooLong || exhausted(&facts)) {
            return Ok(Verdict::Endless);
        }
        if let Some(d) = debug.difference(&facts) {
            if by_threads(&|| debug.difference(&checked.run_native(&tested, Engine::Fast, baseline, false, PROCESSOR_TIME_TO_COMPARE)).is_none()) {
                return Ok(Verdict::Endless);
            }
            return Ok(differs(format!("facts {}", d.what), d.detail));
        }
        for (i, tuning) in self.tunings.iter().copied().enumerate() {
            let module = pipeline::optimized(before_avx[i].as_ref().unwrap_or(if tuning.small { &smaller } else { &assumed }), tuning);
            let is_validated = self.validated.is_some_and(|v| v % self.tunings.len() == i);
            let optimized = checked.run_native(&module, Engine::Optimizing, tuning, is_validated, PROCESSOR_TIME_TO_COMPARE);
            let alike = |b: &Behaviour| debug.without_places().difference(&b.without_places());
            if let Some(d) = alike(&optimized) {
                if self.expected.is_none() && exhausted(&optimized) {
                    return Ok(Verdict::Endless);
                }
                if by_threads(&|| alike(&checked.run_native(&module, Engine::Optimizing, tuning, false, PROCESSOR_TIME_TO_COMPARE)).is_none()) {
                    return Ok(Verdict::Endless);
                }
                return Ok(differs(format!("optimized {} {}", tuning.name(), d.what), d.detail));
            }
        }
        let panicked = String::from_utf8_lossy(&debug.stderr).contains("panic: ");
        let end = match &interpreted.end {
            End::Crash(why) => format!("{:?}, not interpreted: {why}", debug.end),
            End::TooLong => format!("{:?}, not interpreted", debug.end),
            end => format!("{end:?}"),
        };
        Ok(Verdict::Agreed { end, trapped: panicked })
    }
}

const UNREACHABLE: &str = "panic: entered unreachable code";
const RUNS_OF_THREADS: usize = 12;
const DIVIDER: char = '\u{1f}';

impl Verdict {
    fn encode(&self) -> String {
        match self {
            Verdict::Agreed { end, trapped } => format!("A{trapped}{DIVIDER}{end}"),
            Verdict::Endless => "E".into(),
            Verdict::Discarded => "D".into(),
            Verdict::Rejected(f) => format!("R{}{DIVIDER}{}", f.signature, f.detail),
            Verdict::Failed(f) => format!("F{}{DIVIDER}{}", f.signature, f.detail),
        }
    }
    fn decode(text: &str) -> Verdict {
        let failure = || {
            let (signature, detail) = text[1..].split_once(DIVIDER).unwrap_or((&text[1..], ""));
            Failure { signature: signature.into(), detail: detail.into() }
        };
        match text.as_bytes().first() {
            Some(b'A') => Verdict::Agreed { end: failure().detail, trapped: text.starts_with("Atrue") },
            Some(b'E') => Verdict::Endless,
            Some(b'D') => Verdict::Discarded,
            Some(b'R') => Verdict::Rejected(failure()),
            _ => Verdict::Failed(failure()),
        }
    }
}

pub fn alone(work: impl FnOnce() -> Verdict) -> Verdict {
    match isolate::run(|| work().encode()) {
        Ending::Done(text) => Verdict::decode(&text),
        Ending::Panicked(message) => Verdict::Failed(failure("panic", message)),
        Ending::Crashed(message) => Verdict::Failed(failure("crash", message)),
        Ending::Slow => Verdict::Endless,
        Ending::Hung => Verdict::Failed(failure("hang", "the compiler does not come to an end".into())),
    }
}
