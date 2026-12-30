#![cfg(windows)]

#[path = "common/places.rs"]
#[allow(dead_code)]
mod places;

use std::path::Path;
use std::process::{Command, Output, Stdio};

fn powershell(folder: &Path, more: &[&str], variables: &[(&str, &Path)]) -> Output {
    Command::new("powershell").args(["-NoProfile", "-ExecutionPolicy", "Bypass"]).args(more).current_dir(folder).env("DREAM_KEEP_PATH", "1").envs(variables.iter().copied()).output().unwrap()
}

fn said(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned() + &String::from_utf8_lossy(&o.stderr)
}

#[test]
fn a_release_takes_the_place_of_a_compiler_that_runs_and_a_damaged_one_changes_nothing() {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("install windows");
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(folder.join("release")).unwrap();
    let folder = places::whole(&folder);
    let release = folder.join("release");
    std::fs::copy(env!("CARGO_BIN_EXE_dream"), release.join("dream.exe")).unwrap();
    let packs = "Compress-Archive -CompressionLevel Fastest release/dream.exe release/dream-x86_64-windows.zip; (Get-FileHash -Algorithm SHA256 release/dream-x86_64-windows.zip).Hash.ToLower() + '  dream-x86_64-windows.zip' | Set-Content release/SHA256SUMS";
    let packed = powershell(&folder, &["-Command", packs], &[]);
    assert!(packed.status.success(), "{}", said(&packed));
    let script = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../install.ps1");
    let address = places::address_of(&release);
    let home = folder.join("home of dream");
    let install = || powershell(&folder, &["-File", places::whole(&script).to_str().unwrap()], &[("DREAM_HOME", &home), ("DREAM_FROM", Path::new(&address))]);
    let files = || {
        let mut names: Vec<String> = std::fs::read_dir(home.join("bin")).unwrap().map(|e| e.unwrap().file_name().into_string().unwrap()).collect();
        names.sort();
        names
    };
    let first = install();
    assert!(first.status.success() && files() == ["dream.exe", "dream.std"], "{}", said(&first));
    let mut runs = Command::new(home.join("bin/dream.exe")).arg("lsp").stdin(Stdio::piped()).stdout(Stdio::null()).stderr(Stdio::null()).spawn().unwrap();
    std::thread::sleep(std::time::Duration::from_millis(300));
    let second = install();
    let is_running = runs.try_wait().unwrap().is_none();
    let beside = files();
    runs.kill().unwrap();
    runs.wait().unwrap();
    assert!(is_running && second.status.success(), "{}", said(&second));
    assert!(["dream.exe", "dream.std"].iter().all(|f| beside.iter().any(|b| b == f)) && beside.iter().any(|f| f.starts_with("dream.exe.old-")), "{beside:?}");
    let third = install();
    assert!(third.status.success() && files() == ["dream.exe", "dream.std"], "{:?} {}", files(), said(&third));
    let archive = release.join("dream-x86_64-windows.zip");
    let mut bytes = std::fs::read(&archive).unwrap();
    let middle = bytes.len() / 2;
    bytes[middle] ^= 1;
    std::fs::write(&archive, bytes).unwrap();
    let damaged = install();
    assert!(!damaged.status.success() && said(&damaged).contains("its checksum is wrong") && files() == ["dream.exe", "dream.std"], "{}", said(&damaged));
    std::fs::remove_dir_all(&folder).unwrap();
}
