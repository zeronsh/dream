pub mod alias;
pub mod clone;
pub mod control;
pub mod loops;
pub mod vec;
pub mod dce;
pub mod edit;
pub mod facts;
pub mod fold;
pub mod memory;
pub mod pm;
pub mod promote;
pub mod simplify;
pub mod ssa;
pub mod summary;

pub use pm::{Body, Change, ModCx, Pass, Timing};

use dream_ir::{FuncId, Function, Module};

pub type Validator<'a> = dyn Fn(&Module, FuncId, &str, &Function, &Function) -> Result<(), String> + Sync + 'a;

pub struct Opts<'a> {
    pub level: u8,
    pub verify: bool,
    pub print_after: Option<String>,
    pub print_func: Option<String>,
    pub time: bool,
    pub skip: Vec<String>,
    pub validate: Option<&'a Validator<'a>>,
}

impl Default for Opts<'_> {
    fn default() -> Self {
        Opts { level: 2, verify: cfg!(debug_assertions), print_after: None, print_func: None, time: false, skip: vec![], validate: None }
    }
}

impl Opts<'_> {
    pub fn from_env() -> Self {
        let var = |n: &str| std::env::var(n).ok().filter(|s| !s.is_empty());
        let mut o = Opts { print_after: var("DREAM_PRINT_AFTER"), print_func: var("DREAM_PRINT_FUNC"), ..Opts::default() };
        o.skip = var("DREAM_SKIP_PASS").map_or(vec![], |s| s.split(',').map(str::to_owned).collect());
        o.time = var("DREAM_TIME_PASSES").is_some();
        o.verify |= var("DREAM_VERIFY").is_some();
        o
    }
}

#[derive(Default, Debug)]
pub struct Stats {
    pub timing: Timing,
}

const SCALAR: &[Pass] = &[
    control::CLEAN_CFG,
    simplify::SIMPLIFY,
    promote::PROMOTE,
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
    control::THREAD,
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
    memory::MEMORY,
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
    control::THREAD,
    control::IF_CONVERT,
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
    control::FORM_SWITCHES,
    simplify::SIMPLIFY_LATE,
    control::MERGE_TAILS,
    control::CLEAN_CFG,
];

pub fn pass_named(name: &str) -> Option<Pass> {
    [&[loops::CANON, loops::LICM, dce::DCE], SCALAR].concat().into_iter().find(|p| p.name == name)
}

pub fn optimize_with(m: &mut Module, opts: &Opts, passes: &[Pass]) -> Stats {
    let mut stats = Stats::default();
    pm::run_functions(m, opts, &mut stats.timing, &[passes]);
    stats
}

pub fn optimize(m: &mut Module, opts: &Opts) -> Stats {
    if opts.level == 0 {
        return Stats::default();
    }
    optimize_with(m, opts, SCALAR)
}
