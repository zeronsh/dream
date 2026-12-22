mod behaviour;
mod interpret;
mod judge;
#[cfg_attr(not(all(target_arch = "x86_64", target_os = "linux")), path = "elsewhere.rs")]
mod native;
mod pipeline;
mod system;

use dream_base::alloc::ThreadHeap;
use judge::{Verdict, judge};
use std::process::ExitCode;

#[global_allocator]
static HEAP: ThreadHeap = ThreadHeap;

fn main() -> ExitCode {
    let files: Vec<String> = std::env::args().skip(1).collect();
    if files.is_empty() {
        println!("dreamfuzz FILES");
        return ExitCode::from(2);
    }
    dream_base::par::set_threads(1);
    let mut fine = true;
    for file in files {
        let text = match std::fs::read_to_string(&file) {
            Ok(text) => text,
            Err(e) => {
                println!("cannot read {file}: {e}");
                return ExitCode::from(2);
            }
        };
        match judge(&text) {
            Verdict::Agreed(b) => println!("{file}: agreed, {:?}", b.end),
            Verdict::Rejected(f) => {
                fine = false;
                println!("{file}: rejected, {}\n{}", f.signature, f.detail);
            }
            Verdict::Failed(f) => {
                fine = false;
                println!("{file}: failed, {}", f.detail);
            }
        }
    }
    if fine { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}
