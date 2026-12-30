pub mod abreast;
pub mod alias;
pub mod apiece;
pub mod aside;
pub mod balance;
pub mod bits;
pub mod blocks;
pub mod bytes;
pub mod calls;
pub mod carries;
pub mod chosen;
pub mod clone;
pub mod control;
pub mod dce;
mod dwindling;
pub mod edit;
mod entries;
pub mod facts;
pub mod fan;
pub mod fields;
pub mod filled;
pub mod fold;
mod grown;
pub mod guards;
mod held;
mod likeness;
pub mod homes;
pub mod ipo;
pub mod leaps;
pub mod kept;
pub mod keys;
pub mod laws;
pub mod limits;
pub mod loops;
pub mod members;
pub mod memory;
pub mod moves;
pub mod nests;
pub mod orders;
pub mod pause;
pub mod pack;
pub mod pieces;
pub mod pipeline;
pub mod pm;
pub mod promote;
pub mod ranges;
pub mod residues;
pub mod settle;
pub mod simplify;
pub mod sink;
pub mod skips;
pub mod ssa;
mod stacks;
pub mod standing;
pub mod states;
pub mod steps;
pub mod stored;
pub mod stores;
pub mod summary;
pub mod tables;
mod twins;
pub mod vec;
pub mod versions;
pub mod views;
pub mod words;

pub use ipo::graph::Order;
pub use kept::Kept;
pub use pm::{Body, Change, ModCx, Pass, Timing};

use dream_cpu::Cpu;
use dream_ir::{FuncId, Function, Module};

pub const WHOLE: &str = "*";

pub type Validator<'a> = dyn Fn(&Module, FuncId, &str, &Function, &Function) -> Result<(), String> + Sync + 'a;

pub type WholeValidator<'a> = dyn Fn(&str, usize, &Module, &Module) -> Result<(), String> + Sync + 'a;

pub struct Opts<'a> {
    pub level: u8,
    pub small: bool,
    pub cpu: &'a Cpu,
    pub verify: bool,
    pub print_after: Option<String>,
    pub print_func: Option<String>,
    pub time: bool,
    pub skip: Vec<String>,
    pub validate: Option<&'a Validator<'a>>,
    pub validate_whole: Option<&'a WholeValidator<'a>>,
    pub check_laws: bool,
    pub noise: bool,
    pub traps_return: bool,
    pub bodies: Option<&'a dyn stored::Bodies>,
}

pub use dream_base::crash::checks_itself;

impl Default for Opts<'_> {
    fn default() -> Self {
        Opts { level: 2, small: false, cpu: Cpu::baseline(), verify: checks_itself(), print_after: None, print_func: None, time: false, skip: vec![], validate: None, validate_whole: None, check_laws: false, noise: false, traps_return: false, bodies: None }
    }
}

impl Opts<'_> {
    pub fn are_plain(&self) -> bool {
        self.level == Opts::default().level && self.print_after.is_none() && self.skip.is_empty() && self.validate.is_none() && self.validate_whole.is_none() && !self.time && !self.noise
    }
    pub fn from_env() -> Self {
        let var = |n: &str| std::env::var(n).ok().filter(|s| !s.is_empty());
        let mut o = Opts { print_after: var("DREAM_PRINT_AFTER"), print_func: var("DREAM_PRINT_FUNC"), ..Opts::default() };
        o.skip = var("DREAM_SKIP_PASS").map_or(vec![], |s| s.split(',').map(str::to_owned).collect());
        o.time = var("DREAM_TIME_PASSES").is_some();
        o.noise = var("DREAM_NOISE").is_some();
        o.level = var("DREAM_OPT_LEVEL").and_then(|l| l.parse().ok()).unwrap_or(o.level);
        o.verify = checks_itself();
        o.cpu = var("DREAM_CPU").and_then(|n| Cpu::named(&n)).unwrap_or(o.cpu);
        o.small = var("DREAM_OPT_SMALL").is_some();
        o
    }
}

#[derive(Default, Debug)]
pub struct Stats {
    pub timing: Timing,
}

pub fn pass_named(name: &str) -> Option<Pass> {
    pipeline::ALL.iter().copied().find(|p| p.name == name)
}

pub fn optimize_with(m: &mut Module, opts: &Opts, passes: &[Pass]) -> Stats {
    let mut stats = Stats::default();
    pm::run_functions(m, opts, &mut stats.timing, &[passes]);
    stats
}

pub fn optimize(m: &mut Module, opts: &Opts) -> Stats {
    optimize_and_keep(m, opts, false).0
}

fn say_for_size(m: &mut Module, opts: &Opts) {
    for g in m.globals.iter_mut().filter(|g| g.name == dream_ir::FOR_SIZE) {
        g.data = vec![opts.small as u8];
        g.writable = false;
    }
}

pub fn optimize_and_keep(m: &mut Module, opts: &Opts, keep: bool) -> (Stats, Option<Kept>) {
    let mut stats = Stats::default();
    if !opts.cpu.has_vectors() {
        m.without_vectors();
    }
    say_for_size(m, opts);
    let kept = if opts.level > 0 { kept::run(m, opts, &mut stats.timing, keep && opts.are_plain()) } else { None };
    if opts.noise {
        m.bodies.iter_mut().flatten().for_each(filled::fill_with_noise);
    }
    (stats, kept)
}
