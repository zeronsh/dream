use dream::{EXIT_FAILURE, EXIT_INTERNAL, EXIT_USAGE, cli, diagnostics, driver, explain, guide, ir_command, library, lsp, process, turns};
use dream_base::alloc::ThreadHeap;
use std::io::Write as _;
use std::process::ExitCode;

#[global_allocator]
static HEAP: ThreadHeap = ThreadHeap;

fn main() -> ExitCode {
    dream_base::par::on_large_stack(|| {
        let code = process::number_of(run());
        if cfg!(windows) { dream_base::system::leave(code) } else { std::process::exit(code) }
    })
}

fn run() -> ExitCode {
    dream_base::system::grow_heaps_in_large_steps();
    let shows_every_crash = std::env::var_os("DREAM_SHOW_EVERY_CRASH").is_some();
    std::panic::set_hook(Box::new(move |info| {
        dream_base::progress::wipe();
        if let Some(why) = info.payload_as_str().and_then(diagnostics::why_nothing_is_written) {
            let reader_left = why.kind() == std::io::ErrorKind::BrokenPipe;
            if !reader_left {
                let _ = writeln!(std::io::stderr(), "error: the output cannot be written: {why}");
            }
            dream_base::system::leave(if reader_left { 0 } else { EXIT_FAILURE.into() });
        }
        if !shows_every_crash {
            dream::fallback::start_a_part_over();
            dream_base::kept::start_over_if_loaded();
        }
        dream::fallback::build_again(&info.to_string());
        if cfg!(panic = "unwind") && dream_base::crash::note(info) {
            return;
        }
        if let Some(finish) = dream_base::crash::last_resort() {
            finish(&info.to_string());
            dream_base::system::leave(0);
        }
        diagnostics::crashed(&info.to_string());
        dream_base::system::leave(EXIT_INTERNAL.into());
    }));
    let request = cli::parse(std::env::args_os().skip(1)).and_then(|request| {
        let counts = matches!(&request, cli::Request::Run(o) if o.jobs.is_none());
        dream_base::par::jobs_of_the_environment().map(drop).or_else(|e| if counts { Err(e) } else { Ok(()) })?;
        Ok(request)
    });
    if request.as_ref().is_ok_and(cli::Request::reads_std) {
        dream_base::system::start_again_at_fixed_addresses();
    }
    let options = match request {
        Ok(cli::Request::Run(options)) => options,
        Ok(cli::Request::Print(text)) => return diagnostics::print_text(&text),
        Ok(cli::Request::Guide(topic)) => return guide::run(topic.as_deref()),
        Ok(cli::Request::Work) => return lsp::worker::run(),
        Ok(cli::Request::Make { bits }) => {
            dream_base::system::give_way();
            dream_base::word::set_bits(bits);
            return if library::Library::prepare(Some(process::input_as_file())).is_ok() { ExitCode::SUCCESS } else { ExitCode::from(EXIT_FAILURE) };
        }
        Ok(cli::Request::Explain(code)) => return explain::run(code.as_deref()),
        Err(message) => {
            diagnostics::configure(None, cli::Color::Auto);
            diagnostics::failure(&format!("{message}\n\n`dream help` shows how to use it"));
            return ExitCode::from(EXIT_USAGE);
        }
    };
    diagnostics::configure(options.diagnostics, options.color);
    if let Some((name, value)) = options.chance.iter().find(|(name, value)| std::env::var_os(name).is_none_or(|v| v != value.as_str())) {
        diagnostics::failure(&process::start_over_as(name, value));
        return ExitCode::from(EXIT_FAILURE);
    }
    if driver::refresh_asked().1.is_some() {
        dream_base::system::give_way();
        let next = std::mem::ManuallyDrop::new(process::input_as_file());
        if next.try_lock().is_err() || !turns::wait_for_a_turn(&options.cache) {
            return ExitCode::SUCCESS;
        }
    }
    if let Some(remark) = &options.remark {
        diagnostics::remark(remark);
    }
    let looks_once = matches!(options.command, cli::Command::Build | cli::Command::Check | cli::Command::Test | cli::Command::Bench | cli::Command::Run);
    let known = looks_once.then(dream_base::known::while_nobody_edits_the_project);
    let options = match dream::space::settle(options) {
        Ok(options) => options,
        Err(message) => {
            diagnostics::failure(&message);
            return ExitCode::from(EXIT_FAILURE);
        }
    };
    let _known = known.filter(|_| !driver::serves_a_page(&options));
    dream_base::word::set_bits(if options.target.is_narrow() { 32 } else { 64 });
    if let Some(jobs) = options.jobs {
        dream_base::par::set_threads(jobs);
    }
    let result = match options.command {
        cli::Command::Ir => ir_command::run(&options),
        _ if options.crash.is_some() => dream::debugger::tell_crash(&options),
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

#[cfg(target_os = "linux")]
mod unwind_tables_are_found_by_the_program_headers {
    #[unsafe(no_mangle)]
    extern "C" fn __wrap___register_frame_info(_: *const u8, _: *mut u8) {}
    #[unsafe(no_mangle)]
    extern "C" fn __wrap___deregister_frame_info(_: *const u8) -> *mut u8 {
        std::ptr::null_mut()
    }
}
