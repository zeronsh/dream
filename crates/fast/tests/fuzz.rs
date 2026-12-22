mod common;
use common::execute;
use dream_interp::diff::{Campaign, check_native};

#[test]
fn random_programs_agree_with_the_interpreter() {
    let number = |name: &str, default: u64| std::env::var(name).map_or(default, |s| s.parse().unwrap());
    let c = Campaign::new(number("FUZZ_FIRST", 0), number("FUZZ_COUNT", 20000));
    c.expect_clean(&|c| check_native(c, &execute));
}
