mod backend;
mod bench;
mod cli;
mod diagnostics;
mod driver;
mod fingerprint;
mod format;
mod generate;
mod incremental;
mod interpret;
mod ir_command;
mod memory;
mod modules;
mod process;
mod timing;

use dream_base::alloc::ThreadHeap;
use std::process::ExitCode;

#[global_allocator]
static HEAP: ThreadHeap = ThreadHeap;

pub const EXIT_FAILURE: u8 = 1;
pub const EXIT_USAGE: u8 = 2;
pub const EXIT_INTERNAL: i32 = 70;

fn main() -> ExitCode {
    memory::grow_heaps_in_large_steps();
    std::panic::set_hook(Box::new(|info| {
        if dream_base::crash::note(info) {
            return;
        }
        eprintln!("internal compiler error: {info}");
        std::process::exit(EXIT_INTERNAL);
    }));
    let options = match cli::parse(std::env::args_os().skip(1)) {
        Ok(cli::Request::Run(options)) => options,
        Ok(cli::Request::Print(text)) => {
            print!("{text}");
            return ExitCode::SUCCESS;
        }
        Err(message) => {
            eprintln!("error: {message}\n\nrun `dream help` for usage");
            return ExitCode::from(EXIT_USAGE);
        }
    };
    if let Some(jobs) = options.jobs {
        dream_base::par::set_threads(jobs);
    }
    let result = match options.command {
        cli::Command::Ir => ir_command::run(&options),
        _ => driver::run(&options),
    };
    match result {
        Ok(code) => code,
        Err(message) => {
            eprintln!("error: {message}");
            ExitCode::from(EXIT_FAILURE)
        }
    }
}
