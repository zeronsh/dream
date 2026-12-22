pub const OPTIMIZES: bool = cfg!(target_arch = "x86_64");

#[allow(dead_code)]
pub fn modes(wanted: &[&str]) -> Vec<String> {
    let mut modes: Vec<String> = wanted.iter().map(|m| if OPTIMIZES { m.to_string() } else { m.replace("--release", "--debug").replace("--opt", "--fast").replace(" --cpu=native", "") }).collect();
    modes.dedup();
    modes
}
