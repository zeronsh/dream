#![cfg(any(target_os = "linux", target_os = "macos"))]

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

fn a_stranger_needs_nothing_else(home: &Path, program: &Path) {
    let folder = home.join("work");
    std::fs::create_dir_all(folder.join("src")).unwrap();
    let dream = |args: &[&str]| {
        let out = did(Command::new(program).args(args).current_dir(&folder).env_clear().env("HOME", home).env("PATH", home.join("no tools")));
        let told = String::from_utf8_lossy(&out.stderr);
        assert!(!told.contains("made a mistake"), "{told}");
        String::from_utf8(out.stdout).unwrap()
    };
    let mut names: Vec<String> = std::fs::read_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../packages")).unwrap().map(|p| p.unwrap()).filter(|p| p.path().join("dream.toml").is_file()).map(|p| p.file_name().into_string().unwrap()).collect();
    names.sort();
    names.iter().for_each(|n| drop(dream(&["add", n])));
    let uses: String = names.iter().map(|n| format!("use {n}\n")).collect();
    let main = "\nfn main()\n    needs Out, Alloc\n{\n    let date = regex! { (\\d+)-(\\d+) }\n    let port = match try http.Url.parse(\"http://a.example:81/b\") {\n        Ok(at) => at.port\n        Err(_) => 0\n    }\n    Out.println(\"{date.is_match(\"2026-12\")} {port}\")\n}\n";
    std::fs::write(folder.join("src/main.dream"), format!("{uses}use regex.regex\n{main}")).unwrap();
    assert_eq!(dream(&["run"]), "true 81\n");
}

#[test]
fn a_release_is_installed_once_and_a_damaged_one_never() {
    let at = std::env::temp_dir().join(format!("dream-install-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&at);
    let home = at.join("a home");
    let left_by_others = ["dream.std", "dream.std32", "dream.fmt", "dream.std.4711", "dream.std32.4711", "dream.fmt.4711"].map(|n| home.join(".dream/bin").join(n));
    std::fs::create_dir_all(home.join(".dream/bin")).unwrap();
    let release = released(&at);
    for _ in 0..2 {
        left_by_others.iter().for_each(|f| std::fs::write(f, "of another compiler").unwrap());
        let out = install(&home, &release);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        left_by_others.iter().for_each(|f| assert!(std::fs::read(f).is_err() || std::fs::metadata(f).unwrap().len() > 100, "{}", f.display()));
    }
    let program = home.join(".dream/bin/dream");
    assert!(did(Command::new(&program).arg("--version")).stdout.starts_with(b"dream "));
    assert_eq!(std::fs::read_to_string(home.join(".zshrc")).unwrap().matches(".dream/bin").count(), 1);

    a_stranger_needs_nothing_else(&home, &program);

    for name in MACHINES.map(|m| format!("dream-{m}.tar.gz")) {
        std::fs::write(release.join(name), "something else").unwrap();
    }
    std::fs::remove_file(&program).unwrap();
    let out = install(&home, &release);
    assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains("its checksum is wrong"));
    assert!(!program.exists());
    std::fs::remove_dir_all(at).unwrap();
}
