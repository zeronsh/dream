mod backend;
mod bench;
mod cli;
mod diagnostics;
mod driver;
mod explain;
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
mod topics;

use dream_base::alloc::ThreadHeap;
use std::io::Write as _;
use std::process::ExitCode;

#[global_allocator]
static HEAP: ThreadHeap = ThreadHeap;

pub const EXIT_FAILURE: u8 = 1;
pub const EXIT_USAGE: u8 = 2;
pub const EXIT_INTERNAL: u8 = 70;

fn main() -> ExitCode {
    memory::grow_heaps_in_large_steps();
    std::panic::set_hook(Box::new(|info| {
        if dream_base::crash::note(info) {
            return;
        }
        diagnostics::failure(&format!("internal compiler error: {info}\n\nthis is a bug in the compiler, not in your program"));
        std::process::exit(EXIT_INTERNAL.into());
    }));
    let options = match cli::parse(std::env::args_os().skip(1)) {
        Ok(cli::Request::Run(options)) => options,
        Ok(cli::Request::Print(text)) => {
            let _ = std::io::stdout().write_all(text.as_bytes());
            return ExitCode::SUCCESS;
        }
        Ok(cli::Request::Explain(code)) => return explain::run(code.as_deref()),
        Err(message) => {
            diagnostics::configure(false, cli::Color::Auto);
            diagnostics::failure(&format!("{message}\n\n`dream help` shows how to use it"));
            return ExitCode::from(EXIT_USAGE);
        }
    };
    diagnostics::configure(options.json, options.color);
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
            diagnostics::failure(&message);
            ExitCode::from(EXIT_FAILURE)
        }
    }
}
