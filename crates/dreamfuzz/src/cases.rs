use crate::behaviour::Behaviour;
use crate::corpus::Corpus;
use crate::judge::{Depth, Trial, Verdict, alone, probed};
use crate::model::eval::Eval;
use crate::model::tree::Program;
use crate::pipeline::{self, Std, Tuning};
use crate::{damage, grow, model};
use dream_cpu::Cpu;
use dream_obj::{Arch, Target};

const FORMATTED: u64 = 8;
const VALIDATED: u64 = 499;
const ANY_VECTORS: (u64, u64) = (11, 3);
const LARGEST_FORMATTED: usize = 200_000;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Valid,
    Damaged,
    Probed,
}
impl Kind {
    pub fn name(self) -> &'static str {
        match self {
            Kind::Valid => "valid",
            Kind::Damaged => "damaged",
            Kind::Probed => "probed",
        }
    }
    pub fn named(name: &str) -> Option<Kind> {
        [Kind::Valid, Kind::Damaged, Kind::Probed].into_iter().find(|k| k.name() == name)
    }
}

pub struct Bench {
    pub std: Std,
    pub corpus: Corpus,
    processors: Vec<&'static Cpu>,
}

pub fn expected(p: &Program) -> Option<Behaviour> {
    Eval::new(p, grow::FUEL).program().behaviour
}

impl Bench {
    pub fn new() -> Bench {
        let std = Std::load();
        let processors = pipeline::processors(&std);
        Bench { std, corpus: Corpus::read(), processors }
    }

    pub fn case(&self, kind: Kind, seed: u64) -> Verdict {
        match kind {
            Kind::Valid => alone(|| self.valid(seed)),
            Kind::Probed => self.probed(&model::print::program(&grow::program(seed)), seed),
            Kind::Damaged => alone(|| self.damaged(&damage::text(seed, &self.corpus), seed, None)),
        }
    }

    pub fn probed(&self, text: &str, seed: u64) -> Verdict {
        alone(|| probed(&self.std, text, seed))
    }

    fn valid(&self, seed: u64) -> Verdict {
        let p = grow::program(seed);
        self.of_tree(&p, seed)
    }

    pub fn of_tree(&self, p: &Program, seed: u64) -> Verdict {
        let Some(expected) = expected(p) else { return Verdict::Discarded };
        let text = model::print::program(p);
        self.trial(Some(expected), seed, None).judge(&if seed % FORMATTED == 0 { tidy(&text) } else { text })
    }

    pub fn tree_again(&self, p: &Program, seed: u64, wanted: &str) -> Verdict {
        let Some(expected) = expected(p) else { return Verdict::Discarded };
        self.trial(Some(expected), seed, Some(wanted)).judge(&model::print::program(p))
    }

    pub fn of_text(&self, text: &str, expected: Option<Behaviour>, seed: u64, wanted: Option<&str>) -> Verdict {
        self.trial(expected, seed, wanted).judge(text)
    }

    pub fn damaged(&self, text: &str, seed: u64, wanted: Option<&str>) -> Verdict {
        if text.len() < LARGEST_FORMATTED && let Ok(once) = pipeline::formatted(text) {
            assert!(pipeline::formatted(&once).is_ok(), "the formatter breaks a program");
        }
        let other = without_a_line(text, seed);
        dream::outline::is_found(text, &other);
        dream::outline::is_found(&other, text);
        self.trial(None, seed, wanted).judge(text)
    }

    fn trial(&self, expected: Option<Behaviour>, seed: u64, wanted: Option<&str>) -> Trial<'_> {
        let rotating = self.processors[seed as usize % self.processors.len()];
        let mut tunings = match wanted.and_then(|w| w.strip_prefix("optimized ")) {
            Some(w) => {
                let all = self.processors.iter().flat_map(|cpu| [true, false].map(|small| Tuning { cpu, small }));
                all.filter(|t| w.starts_with(&format!("{} ", t.name())) && (t.small || !w.starts_with(&format!("{} small ", t.name())))).collect()
            }
            None => {
                let base = pipeline::target().baseline();
                let usual = [base, Cpu::native().ok().filter(|_| pipeline::target() == Target::host()).unwrap_or(base), rotating];
                usual.map(Tuning::fast).into_iter().chain([Tuning { cpu: rotating, small: true }]).collect::<Vec<_>>()
            }
        };
        tunings.dedup();
        if expected.is_some() && seed % ANY_VECTORS.0 == ANY_VECTORS.1 {
            unsafe { std::env::set_var("DREAM_VEC_ANY", "1") };
        }
        Trial { std: &self.std, tunings, depth: wanted.map_or_else(|| std::env::var("DREAMFUZZ_UP_TO").map_or(Depth::Optimized, |stage| Depth::showing(&stage)), Depth::showing), expected, validated: (pipeline::target().arch == Arch::X64 && seed % VALIDATED == 0).then_some((seed / VALIDATED) as usize) }
    }
}

fn without_a_line(text: &str, seed: u64) -> String {
    let gone = seed as usize % text.split_inclusive('\n').count().max(1);
    text.split_inclusive('\n').enumerate().filter(|(i, _)| *i != gone).map(|(_, line)| line).collect()
}

fn tidy(text: &str) -> String {
    let once = pipeline::formatted(text).unwrap_or_else(|d| panic!("the formatter refuses a program: {}", d.msg));
    let twice = pipeline::formatted(&once).unwrap_or_else(|d| panic!("the formatter breaks a program: {}", d.msg));
    assert!(once == twice, "formatting twice changes a program again");
    once
}
