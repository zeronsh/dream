use dream::{EXIT_FAILURE, EXIT_INTERNAL, EXIT_USAGE, cli, diagnostics, driver, explain, guide, ir_command, lsp, memory};
use dream_base::alloc::ThreadHeap;
use std::io::Write as _;
use std::process::ExitCode;

#[global_allocator]
static HEAP: ThreadHeap = ThreadHeap;

fn main() -> ExitCode {
    memory::grow_heaps_in_large_steps();
    std::panic::set_hook(Box::new(|info| {
        if cfg!(panic = "unwind") && dream_base::crash::note(info) {
            return;
        }
        if let Some(finish) = dream_base::crash::last_resort() {
            finish();
            std::process::exit(0);
        }
        if diagnostics::release() {
            diagnostics::summarize();
            std::process::exit(EXIT_FAILURE.into());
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
        Ok(cli::Request::Guide(topic)) => return guide::run(topic.as_deref()),
        Ok(cli::Request::Work) => return lsp::worker::run(),
        Ok(cli::Request::Explain(code)) => return explain::run(code.as_deref()),
        Err(message) => {
            diagnostics::configure(None, cli::Color::Auto);
            diagnostics::failure(&format!("{message}\n\n`dream help` shows how to use it"));
            return ExitCode::from(EXIT_USAGE);
        }
    };
    diagnostics::configure(options.diagnostics, options.color);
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
