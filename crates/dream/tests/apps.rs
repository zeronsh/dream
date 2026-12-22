#![cfg(target_os = "linux")]

mod common;

use common::modes;
use dream_base::par::par_for;
use std::ffi::{OsStr, OsString};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::{PermissionsExt, symlink};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::time::{Duration, SystemTime};

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn scratch() -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("apps");
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn dream(args: &[&str]) {
    let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(args).current_dir(repository()).env("NO_COLOR", "1").output().unwrap();
    assert!(o.status.success(), "dream {args:?}\n{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
}

fn unescaped(text: &str) -> Vec<u8> {
    let mut out = Vec::new();
    let mut rest = text.bytes();
    while let Some(b) = rest.next() {
        if b != b'\\' {
            out.push(b);
            continue;
        }
        match rest.next().unwrap() {
            b'n' => out.push(b'\n'),
            b't' => out.push(b'\t'),
            b'x' => {
                let digits = [rest.next().unwrap(), rest.next().unwrap()];
                out.push(u8::from_str_radix(std::str::from_utf8(&digits).unwrap(), 16).unwrap());
            }
            other => out.push(other),
        }
    }
    out
}

fn make_tree(spec: &str, root: &Path) {
    if root.exists() {
        remove(root);
    }
    let place = |text: &str| root.join(OsStr::from_bytes(&unescaped(text)));
    let mut later = Vec::new();
    for line in spec.lines() {
        let parts: Vec<&str> = line.split('\t').collect();
        let path = place(parts[1]);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        match parts[0] {
            "dir" => std::fs::create_dir_all(&path).unwrap(),
            "file" => std::fs::File::create(&path).unwrap().set_len(parts[4].parse().unwrap()).unwrap(),
            "text" => std::fs::write(&path, unescaped(parts[4])).unwrap(),
            "link" => symlink(OsStr::from_bytes(&unescaped(parts[2])), &path).unwrap(),
            "hard" => std::fs::hard_link(place(parts[2]), &path).unwrap(),
            "pipe" => assert!(Command::new("mkfifo").arg(&path).status().unwrap().success()),
            "socket" => {
                let near = std::env::temp_dir().join(format!("dream-socket-{}", std::process::id()));
                drop(std::os::unix::net::UnixListener::bind(&near).unwrap());
                std::fs::rename(&near, &path).unwrap_or_else(|_| drop(std::os::unix::net::UnixListener::bind(&path).unwrap()));
            }
            other => panic!("{other}"),
        }
        if matches!(parts[0], "dir" | "file" | "text") {
            later.push((path, u32::from_str_radix(parts[2], 8).unwrap(), parts[3].parse::<u64>().unwrap()));
        }
    }
    for (path, mode, time) in later.into_iter().rev() {
        let file = std::fs::File::open(&path).unwrap();
        file.set_modified(SystemTime::UNIX_EPOCH + Duration::from_secs(time)).unwrap();
        std::fs::set_permissions(&path, PermissionsExt::from_mode(mode)).unwrap();
    }
}

fn open_up(folder: &Path) {
    let _ = std::fs::set_permissions(folder, PermissionsExt::from_mode(0o755));
    for entry in std::fs::read_dir(folder).unwrap().flatten() {
        if entry.file_type().unwrap().is_dir() {
            open_up(&entry.path());
        }
    }
}

fn remove(folder: &Path) {
    open_up(folder);
    std::fs::remove_dir_all(folder).unwrap();
}

struct Case {
    words: Vec<OsString>,
    unordered: bool,
    code: i32,
    out: Vec<u8>,
}

fn read_cases(text: &str) -> Vec<Case> {
    let mut cases: Vec<Case> = Vec::new();
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("$ ").or(line.strip_prefix("~ ")) {
            let mut parts = rest.split('\t');
            let code = parts.next().unwrap().parse().unwrap();
            let words = parts.map(|p| OsString::from_vec(unescaped(p))).collect();
            cases.push(Case { words, unordered: line.starts_with('~'), code, out: Vec::new() });
        } else {
            cases.last_mut().unwrap().out.extend(unescaped(&line[1..]));
        }
    }
    cases
}

fn pieces(out: &[u8]) -> Vec<&[u8]> {
    let mut all: Vec<&[u8]> = out.split(|b| b"\n\0| ".contains(b)).collect();
    all.sort();
    all
}

fn replaced(text: &[u8], from: &[u8], to: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < text.len() {
        if text[i..].starts_with(from) {
            out.extend(to);
            i += from.len();
        } else {
            out.push(text[i]);
            i += 1;
        }
    }
    out
}

fn answers_as_recorded(app: &str) {
    let folder = repository().join("apps").join(app);
    let outside = std::env::temp_dir().canonicalize().unwrap().join(format!("dream-{app}-{}", std::process::id()));
    let tree = outside.join("t");
    make_tree(&std::fs::read_to_string(folder.join("tests/tree")).unwrap(), &tree);
    let cases = read_cases(&std::fs::read_to_string(folder.join("tests/cases")).unwrap());
    let host = std::fs::read_to_string("/proc/sys/kernel/hostname").unwrap();
    for mode in &modes(&["--debug", "--release"]) {
        let program = scratch().join(format!("{app}{mode}"));
        dream(&["build", mode, &format!("apps/{app}/main.dream"), "-o", program.to_str().unwrap()]);
        let wrong = Mutex::new(Vec::new());
        par_for(cases.len(), 1, |i| {
            let case = &cases[i];
            let ran = Command::new(&program)
                .args(&case.words)
                .current_dir(&tree)
                .env_clear()
                .env("PATH", std::env::var("PATH").unwrap_or("/usr/bin:/bin".into()))
                .env("HOME", "/nonexistent")
                .env("LC_ALL", "C")
                .env("TZ", "UTC")
                .env("LS_COLORS", "di=01;34:ln=01;36:pi=33:so=01;35:ex=01;32:su=37;41:sg=30;43:tw=30;42:ow=34;42:st=37;44:or=31;01:*.txt=31:*.gz=01;31:mh=44:fi=90")
                .stdin(Stdio::null())
                .output()
                .unwrap();
            let out = replaced(&ran.stdout, tree.to_str().unwrap().as_bytes(), b"<TREE>");
            let out = replaced(&out, format!("file://{}", host.trim()).as_bytes(), b"file://<HOST>");
            let same = if case.unordered { pieces(&out) == pieces(&case.out) } else { out == case.out };
            if ran.status.code() != Some(case.code) || !same {
                wrong.lock().unwrap().push(format!("{app} {:?}\nexit status {:?}, wanted {}\n{}wanted\n{}{}", case.words, ran.status.code(), case.code, String::from_utf8_lossy(&out), String::from_utf8_lossy(&case.out), String::from_utf8_lossy(&ran.stderr)));
            }
        });
        let wrong = wrong.into_inner().unwrap();
        if !wrong.is_empty() {
            remove(&outside);
        }
        assert!(wrong.is_empty(), "{mode}: {} of {} cases\n{}", wrong.len(), cases.len(), wrong[..wrong.len().min(5)].join("\n"));
    }
    remove(&outside);
}

#[test]
fn dfd_answers_as_recorded() {
    answers_as_recorded("dfd");
}

#[test]
fn modules_of_apps() {
    let mut modules = Vec::new();
    for app in std::fs::read_dir(repository().join("apps")).unwrap().flatten() {
        for file in std::fs::read_dir(app.path()).unwrap().flatten() {
            let path = file.path();
            if path.extension().is_some_and(|e| e == "dream") && std::fs::read_to_string(&path).unwrap().lines().any(|l| l.starts_with("test \"")) {
                modules.push(path);
            }
        }
    }
    let wrong = Mutex::new(Vec::new());
    par_for(modules.len(), 1, |i| {
        for mode in &modes(&["--debug", "--release"]) {
            let name: String = modules[i].to_str().unwrap().replace('/', "-");
            let output = scratch().join(format!("{name}{mode}-tests"));
            let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(["test", modules[i].to_str().unwrap(), mode, "-o", output.to_str().unwrap()]).current_dir(repository()).output().unwrap();
            let _ = std::fs::remove_file(&output);
            if !o.status.success() {
                wrong.lock().unwrap().push(format!("{}\n{}{}", modules[i].display(), String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr)));
            }
        }
    });
    assert!(wrong.lock().unwrap().is_empty(), "{}", wrong.lock().unwrap().join("\n"));
}
