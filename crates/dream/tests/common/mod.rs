pub mod cases;
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
pub mod processors;

pub const OPTIMIZES: bool = true;

#[allow(dead_code)]
pub fn modes(wanted: &[&str]) -> Vec<String> {
    let mut modes: Vec<String> = wanted.iter().map(|m| if OPTIMIZES { m.to_string() } else { m.replace("--release", "--debug").replace("--opt", "--fast").replace(" --cpu=native", "") }).collect();
    modes.dedup();
    modes
}
