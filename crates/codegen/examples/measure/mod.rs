#[cfg(target_os = "linux")]
mod linux;
#[cfg(target_os = "macos")]
mod macos;

#[cfg(target_os = "linux")]
pub use linux::*;
#[cfg(target_os = "macos")]
pub use macos::*;

impl Cycles {
    pub fn fewest(&mut self, runs: u32, mut f: impl FnMut()) -> u64 {
        (0..runs)
            .map(|_| {
                let before = self.read();
                f();
                self.read() - before
            })
            .min()
            .unwrap()
    }
}
