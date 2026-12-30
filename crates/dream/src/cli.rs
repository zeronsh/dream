use dream_base::located::Located;
use crate::packages::Access;
use dream_cpu::{Cpu, CpuName};
use dream_obj::{Os, Target};
use dream_base::Symbol;
use dream_base::apple::Systems;
use dream_base::system::terminal;
use dream_base::similar::Closest;
use std::ffi::OsString;
use std::path::PathBuf;

macro_rules! commands {
    ($($variant:ident $name:literal $help:literal $usage:literal $more:literal),* $(,)?) => {
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub enum Command { $($variant),* }
        impl Command {
            pub const ALL: &[Command] = &[$(Command::$variant),*];
            pub fn is_about_the_tool(self) -> bool { matches!(self, Command::Lsp | Command::Clean | Command::Fmt | Command::Highlight | Command::New | Command::Reduce | Command::Ir | Command::Guide | Command::Explain) }
            pub fn name(self) -> &'static str { match self { $(Command::$variant => $name),* } }
            fn help(self) -> &'static str { match self { $(Command::$variant => $help),* } }
            fn usage(self) -> &'static str { match self { $(Command::$variant => $usage),* } }
            fn more(self) -> &'static str { match self { $(Command::$variant => $more),* } }
        }
    };
}
commands! {
    Build "build" "compile a program" "[FILE | DIRECTORY | NAME]..."
"Writes an executable named after the program into the current directory, or to the place given with `-o`.
Without `--release` it compiles fast; with it, the program runs fast.
In a workspace (`dream guide packages`) it builds all programs below the directory into `.dream/build`, from one
compilation; packages and programs can also be given by their names.",
    Run "run" "compile and run a program" "[FILE | DIRECTORY] [ARGS]"
"Everything after the file is passed to the program, apart from a `--trace` that follows it directly. The exit status is that of the program.\nA panic of a debug build shows the values involved, the calls that led there and their variables.\nWith `--target=wasm32-web` it serves the program as a page on this machine and builds it again whenever a file changes.",
    Test "test" "compile and run the `test` blocks" "[FILE | DIRECTORY]... [--again] [NAME..]"
"Runs every `test \"name\" { .. }` of the root file, or those with NAME in their name, and exits with 1 if one of them fails.\nOnly failures are shown, with the values that were compared and those of the variables used.\nA test with `sim.each_seed` names the seed that failed; `--seed` runs only that one again, `--seeds` tries more.\nA test fails too when a `Heap` it made ends with memory that was never given back; the lines that made it are named.\nA test with parameters is tried with made up values; `--fuzz` looks longer for some that fail, `--orders` goes through all orders of threads and tasks,\n`--coverage` shows what no test reaches. `dream guide testing` tells more.
In a workspace it runs the tests of all packages and programs below the directory, or of those that are named, apart
from tests that passed before and that no edit has reached since; `--again` runs those too.",
    Check "check" "report errors without generating code" "[FILE | DIRECTORY | NAME]..."
"The fastest way to see whether a program is valid. In a workspace it checks everything below the directory at once.
With `--leaks` it also names what a `Heap` keeps until it ends.",
    Fix "fix" "apply the suggested fixes to the source files" "[FILE | DIRECTORY | NAME]..."
"Repeats checking and applying fixes until none is left, then reports the errors that remain.",
    Reduce "reduce" "shrink a program while it still fails the same way" "FILE [--says TEXT] [-o FILE] [-- COMMAND..]"
"Removes and simplifies parts of FILE as long as COMMAND (default: `dream run FILE`) fails with the same panic, error code
or exit status, or as long as its output contains TEXT. FILE stays as it is; the smallest program found is printed.
Example: `dream reduce big.dream -- dream check big.dream`.",
    Api "api" "show signatures of std and of your own modules" "[NAME.. | --search WORDS..] [FILE]"
"NAME is a type, service, trait, module, function or `Type.method`. Without a name it lists the modules.
With `--search` it finds what matches the words best. Example: `dream api --search read line`.",
    Query "query" "definition, type, uses, callers and why a function needs or fails" "NAME.. | FILE:LINE[:COLUMN].. [FILE]"
"NAME is a function, type, `Type.method` or variable of the program. Lists are cut at 20 lines unless `--all` is given.
`--json` gives the same as JSON.",
    New "new" "start a program or a package" "[--package] NAME"
"Creates the folder NAME with a small program, or with `--package` a package that programs can share: its description
`dream.toml` (name, version, the packages it uses) and its first module `src/NAME.dream`.",
    Add "add" "use a package in this program" "NAME | FOLDER | ADDRESS [--commit=TAG] [--folder=DIR] [--accept]"
"Writes the package into `dream.toml`, fetches it and shows what it may do. NAME is a package that comes with the compiler,
FOLDER one on this machine, ADDRESS a git repository: `dream add https://example.com/json`. It takes the newest version,
or the one that `--commit` names (a tag, a branch or a commit). `--folder` is for a package inside of a repository.
In a workspace the root's `dream.toml` and `dream.lock` are written, and all members can use the package.
A package that has trusted modules, calls C, assumes something or needs services of the system is built only after you
accepted that: with `--accept`, or later with `dream trust --accept NAME`. `dream.lock` holds the exact content.",
    Remove "remove" "no longer use a package" "NAME.."
"Takes the packages out of `dream.toml` and `dream.lock`.",
    Update "update" "take newer versions of packages" "[NAME..] [--commit=TAG] [--accept]"
"Without NAME it is about all packages. It takes the newest version that does not break programs: 1.4.0 after 1.2.0, but
not 2.0.0, which `--commit=v2.0.0` takes. What a new version may do beyond the old one is shown and has to be accepted.",
    Compare "compare" "say what a new version of a package breaks, and its number" "[OLD [NEW]] | [PACKAGE..] [OLD]"
"OLD and NEW are folders, or tags and commits of the repository around the package. Without NEW it is the folder here,
without OLD the newest tag that is a version (`v1.2.0`, or `NAME-v1.2.0` for one of many packages in a repository).
At the root of a workspace it is about all packages, or about those that are named. It compares what other code can use: names, types, contracts, services,
errors, traits. The exit code is 1 while the number in `dream.toml` promises more than the changes keep.",
    Trust "trust" "count what trusted code states about memory and what of it is proven" "[MODULE.. | PACKAGE..] [--accept] [FILE]"
"Code in `@trusted` modules works with addresses. What it needs of them is stated and most of it is proven.
`open` is what nobody proved and somebody has to read; `outside` counts the functions of the system or of C whose
promises are believed. With MODULE it lists both. Without a program it is about std.
For a program with packages it shows what each of them may do. With `--accept` that is written into `dream.lock`;
a package that wants more than was accepted is not built.",
    Guide "guide" "learn the language: a short reference of all of it, or one topic" "[TOPIC | all]"
"Everything it shows is compiled by the tests of this compiler. `dream guide` lists the topics.",
    Explain "explain" "tell more about an error code" "[CODE]"
"Shows what the error means, an example and the corrected example. Without a code it lists all of them.",
    Expand "expand" "show the code generated by macros and derives" "[FILE | FILE:LINE]"
"With `:LINE` it only shows what the macro or derive on that line produces.",
    Fmt "fmt" "format source files in place" "[--check] [--range=FIRST:LAST] [FILE | DIRECTORY | -]..."
"There is one layout, 100 columns wide. One blank line stands between two declarations, or two members of an `impl`,
a `trait` or a `service`, when either takes more than one line. Three things are yours: the other blank lines,
whether the first thing inside `{ }` starts a new line (it then stays open), and a comma after the last element,
which asks for one element per line. What stands between the braces of a macro is laid out where the macro is marked
`@format`, which says that it is ordinary code, or `@format(lines)`, which names a function that lays it out
(`dream guide format`); otherwise its lines are yours too. A note says where such a function went wrong.
A declaration with a syntax error is left as it is; everything around it is formatted, and the exit status is 1.

With `-` the program is read from standard input and written to standard output.
With `--range=FIRST:LAST` only the statements or declarations on these lines are formatted.
With `--check` nothing is written: it names the files that would change and exits with 1 if there are any.",
    Highlight "highlight" "print a file in colors, as HTML or as JSON" "[--format=ansi|html|json] [--tokens] FILE | -"
"The colors come from the compiler: types, services, errors, macros, mutable variables (underlined) and uses that
move a value (italic) are told apart by what they are, not by how they are spelled. Where the program has errors,
names are judged by their place in the text.

`ansi` prints plain text when it is not a terminal; `--color=always` changes that. `html` is a whole page, light or
dark as the reader prefers. `json` has one span per word: `start` and `end` in bytes, `line`, `column`, `class` and `modifiers`.
With `--tokens` only this one file is looked at, and nothing is checked.",
    Lsp "lsp" "answer the questions of an editor" ""
"A language server: it speaks the Language Server Protocol over standard input and output. It reports errors while you
type with their fixes, colors names by what they are, and formats files and selections. Editors start it themselves;
the folder `editors` has the settings for VS Code, Neovim, Helix and Zed.",
    Bench "bench" "compile with optimizations and measure run time" "[FILE | DIRECTORY] [ARGS]"
"Runs the program repeatedly and shows its time and memory.",
    Clean "clean" "delete what earlier builds left" "[DIRECTORY] [--all]"
"What was kept for the programs of the directory goes: `.dream` with the programs that `run` and `test` built, and the
states of its builds in the cache of the user. It says how much that was and what the cache still holds for all
projects. With `--all` that goes too, also the packages that were fetched.",
    Ir "ir" "compile, interpret or run a textual IR module" "FILE.ir [--run] [-- ARGS]"
"A tool for working on the compiler itself.",
}

macro_rules! emits {
    ($($variant:ident $name:literal),* $(,)?) => {
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub enum Emit { $($variant),* }
        impl Emit {
            fn from_name(name: &str) -> Option<Emit> { match name { $($name => Some(Emit::$variant),)* _ => None } }
        }
        const EMIT_NAMES: &[&str] = &[$($name),*];
    };
}
emits! { Tokens "tokens", Ast "ast", Thir "thir", Ir "ir", Asm "asm", Checks "checks", Loops "loops" }

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Engine {
    Fast,
    Optimizing,
    Interpreter,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Color {
    Auto,
    Always,
    Never,
}
impl Color {
    pub fn wanted(self, terminal: bool) -> bool {
        match self {
            Color::Always => true,
            Color::Never => false,
            Color::Auto => terminal && std::env::var_os("NO_COLOR").is_none_or(|v| v.is_empty()) && std::env::var_os("TERM").is_none_or(|t| t != "dumb") && terminal::takes_escapes(),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Progress {
    Auto,
    Always,
    Never,
    Plain,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
    Ansi,
    Html,
    Json,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Style {
    Brief,
    #[default]
    Text,
    Json,
}
impl Style {
    pub fn named(name: &str) -> Option<Style> {
        Some(match name {
            "brief" => Style::Brief,
            "text" => Style::Text,
            "json" => Style::Json,
            _ => return None,
        })
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Options {
    pub command: Command,
    pub inputs: Vec<PathBuf>,
    pub line: Option<u32>,
    pub program_args: Vec<OsString>,
    pub remark: Option<String>,
    pub trace: Vec<String>,
    pub limit: usize,
    pub says: Option<String>,
    pub crash: Option<Crash>,
    pub chance: Vec<(&'static str, String)>,
    pub fuzz: bool,
    pub orders: bool,
    pub coverage: bool,
    pub leaks: bool,
    pub corpus: Option<PathBuf>,
    pub engine: Engine,
    pub cpu: CpuName,
    pub target: Target,
    pub target_given: bool,
    pub systems: Systems,
    pub output: Option<PathBuf>,
    pub library_path: Vec<PathBuf>,
    pub rpath: Vec<String>,
    pub emit: Vec<Emit>,
    pub run: bool,
    pub no_run: bool,
    pub jobs: Option<usize>,
    pub time: bool,
    pub debug_info: Option<bool>,
    pub strip: bool,
    pub small: bool,
    pub check_all: bool,
    pub check_proofs: bool,
    pub check_facts: bool,
    pub count_checks: bool,
    pub validate: bool,
    pub accept_assume: bool,
    pub builds_each: bool,
    pub no_assume: Option<Vec<String>>,
    pub locked: bool,
    pub accept: bool,
    pub of_packages: bool,
    pub again: bool,
    pub commit: Option<String>,
    pub folder: Option<String>,
    pub check_only: bool,
    pub words: Vec<String>,
    pub search: bool,
    pub range: Option<(usize, usize)>,
    pub shape: Option<Shape>,
    pub tokens_only: bool,
    pub exports_of_std: bool,
    pub cache: Cache,
    pub diagnostics: Option<Style>,
    pub color: Color,
    pub progress: Progress,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Cache {
    Project,
    At(PathBuf),
    Off,
}

pub const WORKER: &str = "lsp-worker";
pub const MAKER: &str = "make-std";
pub const TELLER: &str = "tell-crash";

#[derive(Clone, Debug, PartialEq)]
pub struct Crash {
    pub program: PathBuf,
    pub registers: String,
}

#[derive(Debug, PartialEq)]
pub enum Request {
    Run(Options),
    Print(String),
    Explain(Option<String>),
    Guide(Option<String>),
    Work,
    Make { bits: u32 },
}
impl Request {
    pub fn asks_what_is_known_first(&self) -> bool {
        let is_plain = |o: &Options| o.remark.is_none() && o.crash.is_none() && o.chance.is_empty() && crate::driver::refresh_asked() == (false, None);
        matches!(self, Request::Run(o) if matches!(o.command, Command::Build | Command::Check | Command::Run | Command::Test | Command::Bench) && is_plain(o))
    }
    pub fn reads_std(&self) -> bool {
        match self {
            Request::Run(o) if o.command == Command::Fmt => std::env::var_os(crate::laid_out::WITH_STD).is_some(),
            Request::Run(o) => !matches!(o.command, Command::Clean | Command::Reduce | Command::Lsp | Command::Ir),
            Request::Work | Request::Make { .. } => true,
            _ => false,
        }
    }
}

const OPTIONS: &str = "options (`dream help options` lists all):
  -O, --release     optimize
  -o FILE           where to write the program
  --trace=WHAT,..   for `run` and `test`: print the arguments, changing variables and result of each call
                    of a function (`--trace=total`), or the variables whenever a line is reached (`--trace=main.dream:12`)
  --limit N         end the trace after N lines (default 200)
  --json            for `check`: one JSON object per error
";
const MORE_OPTIONS: &str = "more options:
  --target=NAME     the machine to write programs for: x86_64-linux, x86_64-windows, x86_64-freebsd, aarch64-macos,
                    aarch64-linux, aarch64-freebsd, riscv64-linux, aarch64-ios, aarch64-ios-sim, aarch64-android,
                    x86_64-android, wasm32-web, wasm32-wasi, or without a system x86_64-none and aarch64-none
                    (default: this one)
  --cpu=NAME        with `-O`: tune for one CPU and use all its instructions; `native` is this one
                    (x86-64-v3 (default), x86-64-v2 without AVX, znver3, znver4, znver5, skylake, cascadelake,
                    alderlake, sapphirerapids;
                    on ARM armv8-a (default on Linux), cortex-a72, cortex-a76, neoverse-n1, neoverse-v1, neoverse-v2,
                    apple-m1 (default on macOS), apple-a12 (default on iOS);
                    on RISC-V rv64gc (default), rva23)
  --library-path=DIR   also look for the shared libraries of `foreign` blocks in DIR
  --rpath=DIR       where the program looks for its shared libraries first when it starts: from `/` or from `$ORIGIN` (`@loader_path` on macOS)
  -j N              use at most N threads, and for `test` at most N processes at once
  -g, --no-debug    include or leave out line tables (default: included unless optimizing)
  --small           optimize for the size of the program instead of its speed
  --strip           leave out the symbol table too
  --emit=KIND,..    print tokens, ast, thir, ir or asm, or the run-time checks that are left;
                    `build` writes a program beside it only with -o
  --diagnostics=KIND   brief (default when not on a terminal), text (with excerpts) or json (one object per line)
  --color=WHEN      auto (default: only on terminals, unless NO_COLOR is set), always or never
  --progress=WHEN   what is worked on, in one line on stderr that is wiped at the end: auto (default: only on terminals),
                    always, never, or plain (a line for each step, for logs)
  --cache DIR       keep what the next build can use in DIR instead of the cache of the user (see below)
  --no-cache        neither read nor keep what was built before
  --all             for `check`: also report errors in unused parts of std; for `clean`: the cache of the user too
  --accept-assume   record every `assume` of the program in `dream.assume`
  --no-assume[=MODULE,..]   refuse what is assumed and not proven, in the whole program or in these modules and folders
  --locked          for packages: `dream.lock` must fit to `dream.toml` as it is, nothing is fetched and nothing written
  --check-proofs    let a second, independent checker verify every proof
  --check-facts     test at run time everything that was proven (with -O: before optimizing)
  --count-checks    for `run`: count how often each remaining check runs
  --validate        prove the generated machine code equivalent to its IR, and count what could not be proven
  --time            print how long each phase took
  --interp          for `run` and `test`: run the program step by step and stop at the first undefined behaviour,
                    which only a wrong `assume` or a bug of the compiler can cause (exit status 102)
  --fast --opt --interp   for `ir`: the debug backend, the optimizer and optimizing backend, or the interpreter
  --run             for `ir`: run the program after building it
  --seeds=N         for `test`: run every simulated world with N seeds
  --seed=SEED[:N]   for `test`: run simulated worlds only with this seed, with chance only in the first N decisions
  --orders[=SECONDS] for `test`: only the tests with `every_order`, which go through all orders in which threads can run,
                    that long for each (default 10, 0 is without end)
  --leaks           for `check`: name every value made with a `Heap` that is not given back before the heap ends, and why
  --coverage        for `test`: which lines and branches the tests reach, and which conditions are proven, tested or only assumed
  --fuzz[=SECONDS]  for `test`: look for values of the parameters of a test that make it fail, that long for each test
                    (default 10, 0 is without end), and keep those that reach new code in `.dream/fuzz`
  --corpus=DIR      for `test`: keep them in DIR
  --replay=FILE     for `test`: run a test with parameters only with the values in this file
  --no-run          for `test`: only build the program that runs the tests, also for another machine
";
const FILES: &str = "files that a build writes; all but `.dream` belong into version control:
  dream.lock        which version of every package was taken
  dream.assume      what is believed without a proof (`--accept-assume`)
  dream.proofs      how the proofs were found that took long to find, one line for each function: whoever builds the
                    program next, on whatever machine, checks them instead of looking for them again; it is written
                    next to a `dream.toml` or `dream.assume` when that saves about a second, for a package
                    already when it saves a sixtieth, as each program that uses it saves it; nothing in it is believed,
                    and without it a build is only slower
  .dream            programs that `run` and `test` built, only for this machine
the cache of the user is the folder `dream` below `$XDG_CACHE_HOME`, `~/.cache` or, on Windows, `%LOCALAPPDATA%`: compiled code
and the states of earlier builds, for all projects together at most 512 MB, packages that were fetched, and std. A state that
no build used for a week goes, and that of a project that is gone after a day. `dream clean` tells what is there and deletes it.
";
const FUZZ_SECONDS: &str = "10";
const EXIT_STATUS: &str = "exit status:
  0    success
  1    the program has errors, a test failed, or something could not be read or written
  2    the command line is wrong
  70   the compiler itself failed: a bug in it, not in your program
  `run` exits with the status of the program: 1 when `main` fails, 101 after a panic,
  102 with `--interp` after undefined behaviour
";

fn take_trace(rest: &[OsString], o: &mut Options) -> Result<usize, String> {
    let mut at = 0;
    while let Some(word) = rest.get(at).map(|w| w.to_string_lossy().into_owned()) {
        let (name, inline) = word.split_once('=').map_or((&word[..], None), |(n, v)| (n, Some(v.to_owned())));
        if !matches!(name, "--trace" | "--limit") {
            break;
        }
        let next = rest.get(at + 1).map(|v| v.to_string_lossy().into_owned());
        at += 1 + inline.is_none() as usize;
        let value = inline.or(next).ok_or_else(|| format!("`{name}` needs a value"))?;
        o.set_trace(name, &value)?;
    }
    Ok(at)
}

fn about_options_after_the_file(up_to_the_file: &[OsString], rest: &[OsString]) -> Option<String> {
    let (file, before) = up_to_the_file.split_last()?;
    let of_the_program = &rest[..rest.iter().position(|w| w == "--").unwrap_or(rest.len())];
    let mut in_order = before.to_vec();
    let mut named = vec![];
    let mut at = 0;
    while let Some(word) = of_the_program.get(at) {
        let is_ours = |words: &[OsString]| {
            let line = in_order.iter().chain(words).chain([file]).cloned();
            matches!(parse(line), Ok(Request::Run(o)) if o.program_args.is_empty() && matches!(&o.inputs[..], [one] if one.as_os_str() == file))
        };
        let may_be_ours = word.to_string_lossy().starts_with('-');
        let taken = (1..=2).filter_map(|n| of_the_program.get(at..at + n)).find(|words| may_be_ours && is_ours(words));
        if let Some(words) = taken {
            in_order.extend_from_slice(words);
            named.push(format!("`{}`", word.display()));
        }
        at += taken.map_or(1, <[_]>::len);
    }
    let (last, others) = named.split_last()?;
    let (named, stand, go, them) = if others.is_empty() { (last.clone(), "stands", "goes", "it") } else { (format!("{} and {last}", others.join(", ")), "stand", "go", "them") };
    let command = in_order.iter().chain([file]).map(|w| w.to_string_lossy()).collect::<Vec<_>>().join(" ");
    Some(format!("{named} {stand} after `{}` and {go} to the program; `dream {command}` gives {them} to `dream`", file.display()))
}

impl Options {
    pub fn access(&self) -> Access {
        if self.locked { Access::Locked } else { Access::Build }
    }
    pub fn only_prints(&self) -> bool {
        self.command == Command::Build && !self.emit.is_empty() && self.output.is_none() && !self.run
    }
    fn set_trace(&mut self, name: &str, value: &str) -> Result<(), String> {
        if name == "--trace" {
            self.trace.extend(value.split(',').map(String::from));
            return Ok(());
        }
        self.limit = value.parse().map_err(|_| format!("`--limit` needs a number of lines, not `{value}`"))?;
        Ok(())
    }
}

fn usage() -> String {
    let mut text = String::from("usage: dream COMMAND [OPTIONS] [FILE] [ARGS]\n\nNew to Dream? `dream guide` shows the whole language in one page, `dream api NAME` the signatures of std.\n\ncommands:\n");
    for c in Command::ALL {
        text += &format!("  {:<8} {}\n", c.name(), c.help());
    }
    text + "  help     show this, or more about one command: `dream help run`\n\nWithout a file, `src/main.dream` of the current directory is used.\n\n" + OPTIONS + "\n" + EXIT_STATUS
}

fn command_named(name: &str) -> Result<Command, String> {
    Command::ALL.iter().copied().find(|c| c.name() == name).ok_or_else(|| {
        if name.ends_with(".dream") {
            return format!("`{name}` is a file: run it with `dream run {name}`");
        }
        let mut closest = Closest::new(name);
        Command::ALL.iter().for_each(|c| closest.offer(Symbol::intern(c.name())));
        match closest.get() {
            Some(c) => format!("unknown command `{name}`; did you mean `{c}`?"),
            None => format!("unknown command `{name}`"),
        }
    })
}

fn help_for(c: Command) -> String {
    format!("usage: dream {} {}\n\n{}\n\n`dream help options` lists the options.\n", c.name(), c.usage(), c.more())
}

fn cpu_named(name: &str, target: Target) -> Result<CpuName, String> {
    let choice = || format!("choose from native, {}", Cpu::names(target.arch).collect::<Vec<_>>().join(", "));
    let cpu = match name {
        "native" => Cpu::native().map_err(|missing| format!("compiled programs cannot run on this CPU: it does not have {missing:?}"))?,
        _ => Cpu::named(name).ok_or_else(|| format!("unknown CPU `{name}`; {}", choice()))?,
    };
    if cpu.arch != target.arch && name == "native" {
        return Err(format!("`native` is the CPU of this machine, and a program for {target} runs on another one; choose from {}", Cpu::names(target.arch).collect::<Vec<_>>().join(", ")));
    }
    if cpu.arch != target.arch {
        return Err(format!("`{}` is no CPU for {target}; {}", cpu.name, choice()));
    }
    Ok(CpuName::of(cpu))
}

fn target_named(name: &str) -> Result<Target, String> {
    Target::from_name(name).ok_or_else(|| format!("unknown target `{name}`; choose from {}", Target::ALL.map(Target::name).join(", ")))
}

pub fn as_programs_write_it(path: &std::path::Path) -> String {
    let text = path.to_string_lossy();
    if cfg!(windows) { text.replace('\\', "/") } else { text.into_owned() }
}
pub fn parse(args: impl Iterator<Item = OsString>) -> Result<Request, String> {
    let given: Vec<OsString> = args.collect();
    let mut args = given.iter().cloned().peekable();
    let Some(first) = args.next() else { return Ok(Request::Print(usage())) };
    let first = first.to_string_lossy();
    match &*first {
        "help" | "--help" | "-h" => {
            return Ok(Request::Print(match args.next() {
                Some(name) if name == "options" => format!("{OPTIONS}\n{MORE_OPTIONS}\n{FILES}"),
                Some(name) => help_for(command_named(&name.to_string_lossy())?),
                None => usage(),
            }));
        }
        WORKER => return Ok(Request::Work),
        TELLER => {
            let (Some(program), Some(registers)) = (args.next(), args.next()) else { return Err("a crash has a program and registers".into()) };
            let mut asked = parse(args)?;
            if let Request::Run(o) = &mut asked {
                o.crash = Some(Crash { program: program.into(), registers: registers.to_string_lossy().into_owned() });
            }
            return Ok(asked);
        }
        MAKER => return Ok(Request::Make { bits: if args.next().is_some_and(|b| b == "32") { 32 } else { 64 } }),
        "version" | "--version" | "-V" => return Ok(Request::Print(format!("dream {}\n", env!("VERSION_OF_DREAM")))),
        _ => {}
    }
    let command = command_named(&first)?;
    let mut cpu: Option<String> = None;
    let mut o = Options {
        command,
        inputs: vec![],
        line: None,
        program_args: vec![],
        remark: None,
        trace: vec![],
        limit: crate::debugger::MOST_LINES,
        says: None,
        chance: vec![],
        crash: None,
        fuzz: false,
        orders: false,
        coverage: false,
        leaks: false,
        corpus: None,
        engine: if command == Command::Bench { Engine::Optimizing } else { Engine::Fast },
        cpu: CpuName::BASELINE,
        target: Target::host(),
        target_given: false,
        systems: Systems::default(),
        output: None,
        library_path: vec![],
        rpath: vec![],
        emit: vec![],
        run: false,
        no_run: false,
        jobs: None,
        time: false,
        debug_info: None,
        strip: false,
        small: false,
        check_all: false,
        check_proofs: false,
        check_facts: false,
        count_checks: false,
        validate: false,
        accept_assume: false,
        builds_each: false,
        no_assume: None,
        locked: false,
        accept: false,
        of_packages: false,
        again: false,
        commit: None,
        folder: None,
        check_only: false,
        words: vec![],
        search: false,
        range: None,
        shape: None,
        tokens_only: false,
        exports_of_std: false,
        cache: Cache::Project,
        diagnostics: None,
        color: Color::Auto,
        progress: Progress::Auto,
    };
    let runs_program = matches!(command, Command::Run | Command::Bench | Command::Ir);
    while let Some(arg) = args.next() {
        let text = arg.to_string_lossy().into_owned();
        if text == "--" {
            o.program_args.extend(args);
            break;
        }
        if !text.starts_with('-') || text == "-" {
            if command == Command::Expand
                && let Some((file, line)) = text.rsplit_once(':')
                && let Ok(line) = line.parse()
            {
                o.line = Some(line);
                o.inputs.push(file.into());
                continue;
            }
            if matches!(command, Command::Add | Command::Remove | Command::Update | Command::Compare) {
                o.words.push(text);
                continue;
            }
            if matches!(command, Command::Api | Command::Query | Command::Trust) && !std::path::Path::new(&arg).located().exists() {
                o.words.push(text);
                continue;
            }
            if matches!(command, Command::Test | Command::Check) && o.inputs.iter().filter(|i| i.located().exists()).chain([&(&arg).into()]).all(|f| crate::driver::is_package(f) || f.located().is_dir() && dream_package::workspace::root_around(f).is_ok_and(|r| r.is_some())) {
                if !o.program_args.is_empty() && crate::space::are_members(&o.program_args) {
                    o.inputs.extend(o.program_args.drain(..).map(PathBuf::from));
                }
                o.inputs.push(arg.into());
                continue;
            }
            if command == Command::Test && (!o.inputs.is_empty() || !text.ends_with(".dream") && !std::path::Path::new(&arg).located().exists()) {
                o.program_args.push(arg);
                continue;
            }
            o.inputs.push(arg.into());
            if runs_program && command != Command::Ir {
                let rest: Vec<OsString> = args.collect();
                let ours = if command == Command::Run { take_trace(&rest, &mut o)? } else { 0 };
                o.remark = about_options_after_the_file(&given[..given.len() - rest.len()], &rest[ours..]);
                o.program_args.extend(rest.into_iter().skip(ours));
                break;
            }
            continue;
        }
        let (name, inline) = match text.split_once('=') {
            Some((n, v)) => (n, Some(v.to_owned())),
            None if text.starts_with("-j") && text.len() > 2 => ("-j", Some(text[2..].to_owned())),
            None => (&text[..], None),
        };
        let takes_value = matches!(name, "-o" | "--output" | "--cpu" | "--target" | "-j" | "--jobs" | "--emit" | "--cache" | "--diagnostics" | "--color" | "--progress" | "--range" | "--format" | "--trace" | "--limit" | "--says" | "--no-assume" | "--seed" | "--seeds" | "--library-path" | "--rpath" | "--fuzz" | "--corpus" | "--replay" | "--orders" | "--commit" | "--folder");
        let mut value = || inline.clone().map(OsString::from).or_else(|| args.next()).ok_or_else(|| format!("`{name}` needs a value"));
        match name {
            "-O" | "--release" | "--opt" => o.engine = Engine::Optimizing,
            "--small" => (o.engine, o.small) = (Engine::Optimizing, true),
            "--debug" | "--fast" => o.engine = Engine::Fast,
            "--interp" => o.engine = Engine::Interpreter,
            "--seed" | "--seeds" => {
                let v = value()?.to_string_lossy().into_owned();
                let is_number = |t: &str| t.parse::<u64>().is_ok();
                let is_right = is_number(&v) || name == "--seed" && v.split_once(':').is_some_and(|(a, b)| is_number(a) && is_number(b));
                if !is_right {
                    return Err(format!("`{name}` needs a number, not `{v}`"));
                }
                o.chance.push((if name == "--seed" { "DREAM_SEED" } else { "DREAM_SEEDS" }, v));
            }
            "--fuzz" if command == Command::Test => {
                let seconds = inline.clone().unwrap_or_else(|| FUZZ_SECONDS.into());
                let number = seconds.trim_end_matches('s');
                if number.parse::<u64>().is_err() {
                    return Err(format!("`--fuzz` needs a number of seconds, as in `--fuzz=60`, not `{seconds}`"));
                }
                o.fuzz = true;
                o.engine = Engine::Optimizing;
                o.chance.push(("DREAM_FUZZ", number.to_owned()));
            }
            "--orders" if command == Command::Test => {
                let seconds = inline.clone().unwrap_or("10".into());
                let number = seconds.trim_end_matches('s');
                if number.parse::<u64>().is_err() {
                    return Err(format!("`--orders` needs a number of seconds, as in `--orders=60`, not `{seconds}`"));
                }
                o.chance.push(("DREAM_ORDERS", number.to_owned()));
                o.orders = true;
                o.engine = Engine::Optimizing;
            }
            "--coverage" if command == Command::Test => o.coverage = true,
            "--leaks" if command == Command::Check => o.leaks = true,
            "--corpus" if command == Command::Test => o.corpus = Some(value()?.into()),
            "--replay" if command == Command::Test => o.chance.push(("DREAM_REPLAY", as_programs_write_it(value()?.as_ref()))),
            "--says" => o.says = Some(value()?.to_string_lossy().into_owned()),
            "--trace" | "--limit" => {
                let v = value()?.to_string_lossy().into_owned();
                o.set_trace(name, &v)?;
            }
            "-o" | "--output" => o.output = Some(value()?.into()),
            "--library-path" => o.library_path.push(value()?.into()),
            "--rpath" => o.rpath.push(value()?.to_string_lossy().into_owned()),
            "--target" => (o.target, o.target_given) = (target_named(&value()?.to_string_lossy())?, true),
            "--cpu" => cpu = Some(value()?.to_string_lossy().into_owned()),
            "-j" | "--jobs" => {
                let v = value()?.to_string_lossy().into_owned();
                o.jobs = Some(v.parse().ok().filter(|n| *n > 0).ok_or_else(|| format!("`-j` needs a positive number, not `{v}`"))?);
            }
            "--emit" => {
                for kind in value()?.to_string_lossy().split(',') {
                    o.emit.push(Emit::from_name(kind).ok_or_else(|| format!("cannot emit `{kind}`; choose from {}", EMIT_NAMES.join(", ")))?);
                }
            }
            "--diagnostics" => {
                let name = value()?;
                o.diagnostics = Some(Style::named(&name.to_string_lossy()).ok_or_else(|| format!("`--diagnostics` is `brief`, `text` or `json`, not `{}`", name.display()))?);
            }
            "--color" => {
                o.color = match &*value()?.to_string_lossy() {
                    "auto" => Color::Auto,
                    "always" => Color::Always,
                    "never" => Color::Never,
                    other => return Err(format!("`--color` is `auto`, `always` or `never`, not `{other}`")),
                }
            }
            "--progress" => {
                o.progress = match &*value()?.to_string_lossy() {
                    "auto" => Progress::Auto,
                    "always" => Progress::Always,
                    "never" => Progress::Never,
                    "plain" => Progress::Plain,
                    other => return Err(format!("`--progress` is `auto`, `always`, `never` or `plain`, not `{other}`")),
                }
            }
            "-h" | "--help" => return Ok(Request::Print(help_for(command))),
            "--run" => o.run = true,
            "--no-run" if command == Command::Test => o.no_run = true,
            "--time" => o.time = true,
            "-g" => o.debug_info = Some(true),
            "--no-debug" => o.debug_info = Some(false),
            "--cache" => o.cache = Cache::At(value()?.into()),
            "--no-cache" => o.cache = Cache::Off,
            "--strip" => o.strip = true,
            "--check" if command == Command::Fmt => o.check_only = true,
            "--range" if command == Command::Fmt => {
                let v = value()?.to_string_lossy().into_owned();
                let lines = v.split_once(':').and_then(|(a, b)| Some((a.parse().ok()?, b.parse().ok()?)));
                o.range = Some(lines.filter(|(a, b)| 0 < *a && a <= b).ok_or_else(|| format!("`--range` needs the first and last line as in `3:7`, not `{v}`"))?);
            }
            "--search" if command == Command::Api => o.search = true,
            "--json" => o.diagnostics = Some(Style::Json),
            "--tokens" if command == Command::Highlight => o.tokens_only = true,
            "--format" if command == Command::Highlight => {
                o.shape = Some(match &*value()?.to_string_lossy() {
                    "ansi" => Shape::Ansi,
                    "html" => Shape::Html,
                    "json" => Shape::Json,
                    other => return Err(format!("`--format` is `ansi`, `html` or `json`, not `{other}`")),
                });
            }
            "--all" => o.check_all = true,
            "--check-proofs" => o.check_proofs = true,
            "--check-facts" => o.check_facts = true,
            "--count-checks" if command == Command::Run => o.count_checks = true,
            "--validate" => o.validate = true,
            "--locked" => o.locked = true,
            "--accept" if matches!(command, Command::Trust | Command::Add | Command::Update) => o.accept = true,
            "--package" if command == Command::New => o.of_packages = true,
            "--packages" if command == Command::Test => o.of_packages = true,
            "--again" if command == Command::Test => o.again = true,
            "--commit" if matches!(command, Command::Add | Command::Update) => o.commit = Some(value()?.to_string_lossy().into_owned()),
            "--folder" if command == Command::Add => o.folder = Some(value()?.to_string_lossy().into_owned()),
            "--accept-assume" => o.accept_assume = true,
            "--no-assume" => o.no_assume = Some(inline.iter().flat_map(|all| all.split(',')).map(str::to_owned).collect()),
            _ => return Err(format!("unknown option `{name}`")),
        }
        if inline.is_some() && !takes_value {
            return Err(format!("`{name}` does not take a value"));
        }
    }
    if o.engine == Engine::Interpreter && !o.target.is_narrow() {
        o.target = Target::X64_LINUX;
    }
    if o.fuzz as u8 + o.orders as u8 + o.coverage as u8 > 1 {
        return Err("`--fuzz`, `--orders` and `--coverage` are three different ways to run the tests: choose one".into());
    }
    if o.target.is_wasm() && (o.fuzz || o.orders || o.coverage) {
        return Err("`--fuzz`, `--orders` and `--coverage` need a program that runs here, not one for WebAssembly".into());
    }
    if o.orders && !matches!(o.target.os, Os::Linux | Os::FreeBsd) {
        return Err("`--orders` needs a program for Linux or FreeBSD: it goes back to every point where threads could have gone on differently, and only there a program can be copied while it runs".into());
    }
    if o.coverage && (o.engine == Engine::Interpreter || o.target.os == Os::Windows) {
        return Err("`--coverage` needs a program that runs here: it knows neither `--interp` nor Windows".into());
    }
    o.cpu = cpu.map_or(Ok(o.target.baseline_name()), |name| cpu_named(&name, o.target))?;
    if command == Command::Guide {
        return match &o.inputs[..] {
            [] => Ok(Request::Guide(None)),
            [topic, ..] => Ok(Request::Guide(Some(topic.to_string_lossy().into_owned()))),
        };
    }
    if command == Command::Explain {
        return match &o.inputs[..] {
            [] => Ok(Request::Explain(None)),
            [code] => Ok(Request::Explain(Some(code.to_string_lossy().into_owned()))),
            _ => Err("`dream explain` takes one code".into()),
        };
    }
    check_what_is_named(&o)?;
    Ok(Request::Run(o))
}

fn check_what_is_named(o: &Options) -> Result<(), String> {
    let has_one = matches!(&o.inputs[..], [one] if !one.as_os_str().is_empty());
    let wrong = match o.command {
        Command::New if !has_one => "`dream new` takes one name: `dream new hello`, or `dream new --package json` for code that programs share",
        Command::Reduce if !has_one => "`dream reduce` takes one file, and the command that fails after `--`",
        Command::Highlight if !has_one => "`dream highlight` takes one file, or `-` for standard input",
        Command::Ir if !has_one => "`dream ir` takes one file",
        Command::Clean if o.inputs.len() > 1 => "`dream clean` takes one directory",
        Command::Add if o.words.len() != 1 => "`dream add` takes one package: its name if it comes with the compiler, its folder (`../json`) or its address (`https://..`)",
        Command::Remove if o.words.is_empty() => "`dream remove` needs the name of a package",
        Command::Update if o.commit.is_some() && o.words.len() != 1 => "`--commit` is for one package: `dream update json --commit=v2.0.0`",
        _ => return Ok(()),
    };
    Err(wrong.into())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn options(line: &str) -> Options {
        match parse(line.split(' ').map(OsString::from)).unwrap() {
            Request::Run(o) => o,
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn options_after_the_file_belong_to_the_program() {
        let o = options("run -O -j4 a.dream --time x");
        assert_eq!((o.engine, o.jobs, o.time), (Engine::Optimizing, Some(4), false));
        assert_eq!(o.inputs, [PathBuf::from("a.dream")]);
        assert_eq!(o.program_args, ["--time", "x"]);
        let o = options("ir a.ir --run --emit=ir,asm -o out -- -x");
        assert!(o.run && o.emit == [Emit::Ir, Emit::Asm] && o.output == Some("out".into()));
        assert_eq!(o.program_args, ["-x"]);
        let o = options("expand src/a.dream:12");
        assert_eq!((o.inputs, o.line), (vec![PathBuf::from("src/a.dream")], Some(12)));
    }

    #[test]
    fn an_option_that_reaches_the_program_by_its_place_is_remarked_on() {
        let remark = |line: &str| options(line).remark.unwrap_or_default();
        assert_eq!(remark("run a.dream -O"), "`-O` stands after `a.dream` and goes to the program; `dream run -O a.dream` gives it to `dream`");
        assert_eq!(remark("run --trace total a.dream --limit=3 x --cpu native y --small -- --time"), "`--cpu` and `--small` stand after `a.dream` and go to the program; `dream run --trace total --cpu native --small a.dream` gives them to `dream`");
        assert_eq!(remark("bench a.dream --debug"), "`--debug` stands after `a.dream` and goes to the program; `dream bench --debug a.dream` gives it to `dream`");
        assert_eq!(options("run a.dream -O x").program_args, ["-O", "x"]);
        assert_eq!(options("run a.dream -- -O").program_args, ["--", "-O"]);
        let nothing_to_say = ["run -O a.dream", "run a.dream -- -O", "run a.dream --trace=main x", "run a.dream O release - -x --help -h --size=3", "run a.dream --fuzz --coverage --tokens", "run a.dream -O=3 --cpu=mine -j0 -o", "test a.dream -O", "bench a.dream --count-checks", "build a.dream -O"];
        for line in nothing_to_say {
            assert_eq!(remark(line), "", "{line}");
        }
    }

    #[test]
    fn programs_are_compiled_for_the_cpu_asked_for() {
        assert_eq!(options("build a.dream").cpu, Target::host().baseline_name());
        assert_eq!(options("build --target=x86_64-linux a.dream").cpu.as_str(), "x86-64-v3");
        assert_eq!(options("build -O --target=aarch64-macos a.dream").cpu.as_str(), "apple-m1");
        assert_eq!(options("build --cpu=x86-64-v2 --target=x86_64-linux a.dream").cpu.as_str(), "x86-64-v2");
        assert_eq!(options("build -O --target=aarch64-ios-sim a.dream").cpu.as_str(), "apple-a12");
        assert_eq!(options("build -O --target=aarch64-linux a.dream").cpu.as_str(), "armv8-a");
        assert_eq!(options("build -O --target=riscv64-linux a.dream").cpu.as_str(), "rv64gc");
        assert_eq!(options("build -O --cpu=znver4 --target=x86_64-linux a.dream").cpu.as_str(), "znver4");
        if let Ok(native) = Cpu::native() {
            assert_eq!(options("build -O --cpu native a.dream").cpu.get(), native);
        }
        let error = |line: &str| parse(line.split(' ').map(OsString::from)).unwrap_err();
        let unknown = error("build --cpu=znver9 --target=x86_64-linux a.dream");
        assert!(unknown.contains("`znver9`") && unknown.contains("sapphirerapids") && !unknown.contains("apple-m1"), "{unknown}");
        let foreign = error("build --cpu=znver4 --target=aarch64-macos a.dream");
        assert!(foreign.contains("`znver4` is no CPU for aarch64-macos") && foreign.contains("apple-m1"), "{foreign}");
    }

    #[test]
    fn mistakes_come_with_a_suggestion() {
        let error = |line: &str| parse(line.split(' ').map(OsString::from)).unwrap_err();
        assert!(error("biuld a.dream").contains("`build`"));
        assert_eq!(error("build --lib=shared a.dream"), "unknown option `--lib`");
        assert_eq!(error("build --small=3 a.dream"), "`--small` does not take a value");
        assert!(error("a.dream").contains("dream run a.dream"));
    }

    #[test]
    fn every_command_has_help() {
        for c in Command::ALL {
            for line in [format!("help {}", c.name()), format!("{} --help", c.name())] {
                let Request::Print(text) = parse(line.split(' ').map(OsString::from)).unwrap() else { panic!("{line}") };
                assert!(text.starts_with(&format!("usage: dream {} ", c.name())), "{text}");
            }
        }
    }

    #[test]
    fn rejects_mistakes() {
        for line in ["bild", "build --fsat", "build -j 0", "build -j", "build --emit=foo", "build --time=3", "check --diagnostics=xml", "check --color=red", "check --progress=red", "explain E0001 E0002", "help bild", "fmt --range=3 a.dream", "fmt --range=0:2 a.dream", "fmt --range=4:2 a.dream", "check --range=1:2 a.dream", "test --coverage --fuzz a.dream", "test --coverage --interp a.dream"] {
            assert!(parse(line.split(' ').map(OsString::from)).is_err(), "{line}");
        }
    }
}
