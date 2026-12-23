use std::ffi::OsString;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::process::Command;

const NODE: &str = include_str!("node.mjs");
const DEEP: &str = "--stack-size=3900";
const MAGIC: [u8; 4] = *b"\0asm";
const NONE_FOUND: &str = "programs for WebAssembly run in node 20 or newer, or in wasmtime when they are for wasm32-wasi; neither is on the PATH";

pub fn is_module(program: &Path) -> bool {
    let mut first = [0; 4];
    std::fs::File::open(program).and_then(|mut f| f.read_exact(&mut first)).is_ok() && first == MAGIC
}

fn on_path(name: &str) -> Option<PathBuf> {
    let name = format!("{name}{}", std::env::consts::EXE_SUFFIX);
    std::env::split_paths(&std::env::var_os("PATH")?).map(|d| d.join(&name)).find(|p| p.is_file())
}

pub fn find(is_for_web: bool) -> Result<(), &'static str> {
    if on_path("node").is_some() || !is_for_web && on_path("wasmtime").is_some() { Ok(()) } else { Err(NONE_FOUND) }
}

pub fn command(module: &Path, args: &[OsString]) -> Command {
    let mut command;
    if let (None, Some(wasmtime)) = (on_path("node"), on_path("wasmtime")) {
        command = Command::new(wasmtime);
        command.args(["run", "-S", "inherit-env=y", "--dir=/", "--dir=."]);
        if let Ok(here) = std::env::current_dir() {
            command.env("PWD", here);
        }
    } else {
        command = Command::new("node");
        if cfg!(unix) {
            command.arg(DEEP);
        }
        command.args(["--no-warnings", "--input-type=module", "-e", NODE, "--"]);
    }
    command.arg(module).args(args);
    command
}
