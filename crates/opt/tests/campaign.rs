use dream_interp::diff::*;
use dream_opt::{Opts, optimize};

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(default)
}

#[test]
fn generated_programs_survive_the_optimizer() {
    let c = Campaign::new(setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 1500));
    c.expect_clean(&|c| {
        check_transform(c, &|m| {
            optimize(m, &Opts { verify: true, ..Opts::from_env() });
        })
    });
}
