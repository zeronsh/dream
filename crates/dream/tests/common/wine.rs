use std::path::Path;
use std::process::Command;
use std::sync::LazyLock;

pub const OWN_TEMPORARY_FOLDER: &str = "DREAM_TEMPORARY_FOLDER";

pub fn on_windows(program: impl AsRef<Path>) -> Command {
    let program = program.as_ref();
    if cfg!(windows) {
        return Command::new(program);
    }
    const LONGEST_RUN: &str = "120";
    let mut c = Command::new("timeout");
    let place = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign/wine");
    c.args([LONGEST_RUN, "wine"]).arg(program).env("WINEPREFIX", place).env(OWN_TEMPORARY_FOLDER, r"C:\windows\temp").env("WINEDEBUG", "-all").env("WINEDLLOVERRIDES", "winedbg.exe=d").env_remove("DISPLAY").env_remove("WAYLAND_DISPLAY");
    c
}

pub fn runs_windows() -> bool {
    static RUNS: LazyLock<bool> = LazyLock::new(|| {
        let has_wine = !cfg!(windows) && Command::new("wine").arg("--version").output().is_ok_and(|o| o.status.success());
        if has_wine {
            std::fs::create_dir_all(Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign")).unwrap();
            let started = on_windows("cmd").args(["/c", "exit"]).output().unwrap();
            assert!(started.status.success(), "wine does not start: {started:?}");
            for name in ["TMP", "TEMP"] {
                let taken = format!("%{OWN_TEMPORARY_FOLDER}%");
                let set = on_windows("reg").args(["add", r"HKCU\Environment", "/v", name, "/t", "REG_EXPAND_SZ", "/d", &taken, "/f"]).output().unwrap();
                assert!(set.status.success(), "wine keeps no setting: {set:?}");
            }
        }
        cfg!(windows) || has_wine
    });
    *RUNS
}
