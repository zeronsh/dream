#![cfg(unix)]

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const MACHINES: [&str; 3] = ["x86_64-linux", "aarch64-linux", "aarch64-macos"];

fn did(command: &mut Command) -> Output {
    let out = command.output().unwrap();
    assert!(out.status.success(), "{command:?}\n{}", String::from_utf8_lossy(&out.stderr));
    out
}

fn released(at: &Path) -> PathBuf {
    let release = at.join("release");
    std::fs::create_dir_all(&release).unwrap();
    std::fs::copy(env!("CARGO_BIN_EXE_dream"), release.join("dream")).unwrap();
    let packed = MACHINES.map(|m| format!("dream-{m}.tar.gz"));
    for name in &packed {
        did(Command::new("tar").current_dir(&release).args(["-czf", name, "dream"]));
    }
    let tool: &[&str] = if cfg!(target_os = "macos") { &["shasum", "-a", "256"] } else { &["sha256sum"] };
    let sums = did(Command::new(tool[0]).args(&tool[1..]).args(&packed).current_dir(&release)).stdout;
    std::fs::write(release.join("SHA256SUMS"), sums).unwrap();
    release
}

fn install(home: &Path, release: &Path) -> Output {
    let script = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../install.sh");
    let from = format!("file://{}", release.display());
    Command::new("sh").arg(script).env_clear().env("HOME", home).env("SHELL", "/bin/zsh").env("PATH", "/usr/bin:/bin:/usr/sbin:/sbin").env("DREAM_FROM", from).output().unwrap()
}

#[test]
fn a_release_is_installed_once_and_a_damaged_one_never() {
    let at = std::env::temp_dir().join(format!("dream-install-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&at);
    let home = at.join("a home");
    std::fs::create_dir_all(&home).unwrap();
    let release = released(&at);
    for _ in 0..2 {
        let out = install(&home, &release);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    }
    let program = home.join(".dream/bin/dream");
    assert!(did(Command::new(&program).arg("--version")).stdout.starts_with(b"dream "));
    assert_eq!(std::fs::read_to_string(home.join(".zshrc")).unwrap().matches(".dream/bin").count(), 1);

    for name in MACHINES.map(|m| format!("dream-{m}.tar.gz")) {
        std::fs::write(release.join(name), "something else").unwrap();
    }
    std::fs::remove_file(&program).unwrap();
    let out = install(&home, &release);
    assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains("its checksum is wrong"));
    assert!(!program.exists());
    std::fs::remove_dir_all(at).unwrap();
}
