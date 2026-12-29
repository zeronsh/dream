#![cfg(any(target_os = "linux", target_os = "freebsd", target_os = "macos", windows))]

mod common;

use common::cases::patient;
use common::modes;
use dream_base::par::par_for;
use std::collections::BTreeMap;
#[cfg(unix)]
use std::collections::HashMap;
use std::ffi::OsString;
#[cfg(unix)]
use std::ffi::OsStr;
#[cfg(unix)]
use std::os::unix::ffi::{OsStrExt, OsStringExt};
#[cfg(unix)]
use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex, OnceLock};
#[cfg(unix)]
use std::sync::atomic::{AtomicUsize, Ordering};
#[cfg(unix)]
use std::time::{Duration, SystemTime};

#[cfg(unix)]
fn within(kilobytes: &str, command: &str) -> String {
    if cfg!(target_os = "macos") { command.into() } else { format!("ulimit -v {kilobytes}; {command}") }
}

#[cfg(unix)]
static SOCKETS: AtomicUsize = AtomicUsize::new(0);

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

#[cfg(unix)]
fn word(bytes: Vec<u8>) -> OsString {
    OsString::from_vec(bytes)
}
#[cfg(windows)]
fn word(bytes: Vec<u8>) -> OsString {
    String::from_utf8(bytes).unwrap_or(NO_TEXT.into()).into()
}
#[cfg(windows)]
const NO_TEXT: &str = "\u{fffd}no text";
#[cfg(unix)]
fn can_be_given(_: &[OsString]) -> bool {
    true
}
#[cfg(windows)]
fn can_be_given(words: &[OsString]) -> bool {
    !words.iter().any(|w| w == NO_TEXT)
}
#[cfg(unix)]
fn places_of_programs() -> OsString {
    "/usr/bin:/bin".into()
}
#[cfg(windows)]
fn places_of_programs() -> OsString {
    let all: Vec<PathBuf> = std::env::split_paths(&std::env::var_os("PATH").unwrap()).collect();
    let of_the_shell = all.iter().find(|p| p.join("sh.exe").exists() && p.join("sort.exe").exists());
    std::env::join_paths(of_the_shell.into_iter().chain(&all)).unwrap()
}

fn alone(program: &Path) -> Command {
    let mut command = Command::new(program);
    command.env_clear().env("PATH", places_of_programs());
    if let Some(root) = std::env::var_os("SystemRoot") {
        command.env("SystemRoot", root);
    }
    command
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

#[cfg(unix)]
fn make_tree(spec: &str, root: &Path) -> Vec<PathBuf> {
    if root.exists() {
        remove(root);
    }
    let place = |text: &str| root.join(OsStr::from_bytes(&unescaped(text)));
    let (mut later, mut refused) = (Vec::new(), Vec::new());
    for line in spec.lines() {
        let parts: Vec<&str> = line.split('\t').collect();
        let path = place(parts[1]);
        if cfg!(target_os = "macos") && (path.to_str().is_none() || parts[0] != "dir" && path.symlink_metadata().is_ok()) {
            refused.push(path);
            continue;
        }
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        match parts[0] {
            "dir" => std::fs::create_dir_all(&path).unwrap(),
            "file" => std::fs::File::create(&path).unwrap().set_len(parts[4].parse().unwrap()).unwrap(),
            "text" => std::fs::write(&path, unescaped(parts[4])).unwrap(),
            "link" => symlink(OsStr::from_bytes(&unescaped(parts[2])), &path).unwrap(),
            "hard" => std::fs::hard_link(place(parts[2]), &path).unwrap(),
            "pipe" => assert!(Command::new("mkfifo").arg(&path).status().unwrap().success()),
            "socket" => {
                let near = std::env::temp_dir().join(format!("dream-socket-{}-{}", std::process::id(), SOCKETS.fetch_add(1, Ordering::Relaxed)));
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
    refused
}

#[cfg(unix)]
fn open_up(folder: &Path) {
    let _ = std::fs::set_permissions(folder, PermissionsExt::from_mode(0o755));
    for entry in std::fs::read_dir(folder).unwrap().flatten() {
        if entry.file_type().unwrap().is_dir() {
            open_up(&entry.path());
        }
    }
}

fn remove(folder: &Path) {
    #[cfg(unix)]
    open_up(folder);
    std::fs::remove_dir_all(folder).unwrap();
}

#[cfg(unix)]
enum Order {
    Recorded,
    Disk,
    Any,
}

#[cfg(unix)]
struct Case {
    words: Vec<OsString>,
    input: Option<PathBuf>,
    order: Order,
    code: i32,
    out: Vec<Vec<u8>>,
    others: Vec<Other>,
}

#[cfg(unix)]
struct Other {
    listed: Vec<(PathBuf, PathBuf)>,
    changes: Vec<(bool, Vec<u8>)>,
}

#[cfg(unix)]
impl Case {
    fn wanted(&self, tree: &Path) -> Vec<u8> {
        let mut disk = Disk { tree, seen: HashMap::new() };
        let mut lines = self.out.clone();
        let mut others = self.others.iter().filter(|o| o.listed.iter().all(|(a, b)| disk.place(a) < disk.place(b)));
        if let Some(other) = others.next() {
            let mut at = 0;
            for (added, line) in &other.changes {
                if *added {
                    lines.insert(at, line.clone());
                    at += 1;
                } else {
                    at += lines[at..].iter().position(|l| l == line).unwrap();
                    lines.remove(at);
                }
            }
        }
        assert!(others.next().is_none(), "{:?} has two answers", self.words);
        if let Order::Disk = self.order {
            lines.sort_by_cached_key(|line| self.place_of_line(line, &mut disk));
        }
        lines.concat()
    }

    fn place_of_line(&self, line: &[u8], disk: &mut Disk) -> Vec<usize> {
        let line = line.strip_suffix(b"\n").unwrap();
        let path = Path::new(OsStr::from_bytes(line.splitn(2, |b| *b == b'\t').last().unwrap()));
        let roots = self.words.iter().filter(|w| !w.as_bytes().starts_with(b"-"));
        let root = roots.clone().position(|w| path.starts_with(w));
        let mut place = vec![root.unwrap_or(if path == Path::new("total") { roots.count() } else { 0 })];
        let mut above = PathBuf::new();
        for part in path.components() {
            above.push(part);
            place.push(disk.place(&above));
        }
        place.push(usize::MAX);
        place
    }
}

#[cfg(unix)]
struct Disk<'a> {
    tree: &'a Path,
    seen: HashMap<PathBuf, Vec<OsString>>,
}

#[cfg(unix)]
impl Disk<'_> {
    fn place(&mut self, path: &Path) -> usize {
        let folder = path.parent().unwrap_or(Path::new(""));
        let names = self.seen.entry(folder.into()).or_insert_with(|| std::fs::read_dir(self.tree.join(folder)).unwrap().map(|e| e.unwrap().file_name()).collect());
        path.file_name().and_then(|name| names.iter().position(|n| n == name)).unwrap_or(0)
    }
}

#[cfg(unix)]
fn read_cases(text: &str) -> Vec<Case> {
    let mut cases: Vec<Case> = Vec::new();
    for line in text.lines() {
        let (kind, rest) = line.split_at(1);
        let order = match kind {
            "$" => Order::Recorded,
            "^" => Order::Disk,
            "~" => Order::Any,
            _ => {
                let case = cases.last_mut().unwrap();
                match kind {
                    "@" => {
                        let listed = rest.trim_start().split('\t').map(|p| p.split_once('<').unwrap()).map(|(a, b)| (a.into(), b.into())).collect();
                        case.others.push(Other { listed, changes: Vec::new() });
                    }
                    "+" | "-" => case.others.last_mut().unwrap().changes.push((kind == "+", unescaped(rest))),
                    " " => case.out.push(unescaped(rest)),
                    _ => panic!("{line}"),
                }
                continue;
            }
        };
        let mut parts = rest.trim_start().split('\t');
        let (code, input) = parts.next().map(|p| p.split_once('<').map_or((p, None), |(code, input)| (code, Some(OsString::from_vec(unescaped(input)).into())))).unwrap();
        let words = parts.map(|p| OsString::from_vec(unescaped(p))).collect();
        cases.push(Case { words, input, order, code: code.parse().unwrap(), out: Vec::new(), others: Vec::new() });
    }
    cases
}

#[cfg(unix)]
fn pieces(out: &[u8]) -> Vec<&[u8]> {
    let mut all: Vec<&[u8]> = out.split(|b| b"\n\0| ".contains(b)).collect();
    all.sort();
    all
}

#[cfg(unix)]
fn mentions(text: &[u8], files: &[PathBuf]) -> bool {
    let is_part = |b: Option<&u8>| b.is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'.');
    files.iter().map(|f| f.file_name().unwrap().as_bytes()).any(|name| {
        let found = (0..text.len()).filter(|i| text[*i..].starts_with(name));
        found.into_iter().any(|i| !is_part(text[..i].last()) && !is_part(text.get(i + name.len())))
    })
}

#[cfg(unix)]
fn could_see(words: &[OsString], tree: &Path, files: &[PathBuf]) -> bool {
    let roots: Vec<PathBuf> = words.iter().filter_map(|w| tree.join(w).canonicalize().ok()).collect();
    files.iter().any(|f| roots.is_empty() || roots.iter().any(|root| f.starts_with(root)))
}

#[cfg(unix)]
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

#[cfg(unix)]
fn masked(text: &[u8]) -> Vec<u8> {
    let digits = ["scan=", "\"scan_ms\":", "\"disk_bytes\":", "\"timestamp\":", "\"dev\":", "\"ino\":"];
    let mut out: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < text.len() {
        if out.ends_with(b"disk=") {
            i += text[i..].iter().take_while(|b| **b != b')').count();
        } else if digits.iter().any(|d| out.ends_with(d.as_bytes())) {
            i += text[i..].iter().take_while(|b| b.is_ascii_digit()).count();
        }
        out.extend(text.get(i));
        i += 1;
    }
    out
}

#[cfg(unix)]
fn without_times(text: &[u8]) -> Vec<u8> {
    let before = ["\"nanos\":", "\"human\":\"", " bytes searched\n", "seconds spent searching\n"];
    let mut out: Vec<u8> = Vec::new();
    let mut rest = text;
    while let Some((&b, more)) = rest.split_first() {
        rest = more;
        if !(b.is_ascii_digit() && before.iter().any(|d| out.ends_with(d.as_bytes()))) {
            out.push(b);
            continue;
        }
        rest = &rest[rest.iter().take_while(|b| b.is_ascii_digit() || **b == b'.').count()..];
    }
    out
}

#[cfg(unix)]
fn answers_as_recorded(app: &str) {
    let folder = repository().join("apps").join(app);
    let outside = std::env::temp_dir().canonicalize().unwrap().join(format!("dream-{app}-{}", std::process::id()));
    let tree = outside.join("t");
    let refused = make_tree(&std::fs::read_to_string(folder.join("tests/tree")).unwrap(), &tree);
    let cases = read_cases(&std::fs::read_to_string(folder.join("tests/cases")).unwrap());
    let host = String::from_utf8(Command::new("uname").arg("-n").output().unwrap().stdout).unwrap();
    for mode in &modes(&["--debug", "--release"]) {
        let program = built(app, mode);
        let (wrong, others) = (Mutex::new(Vec::new()), AtomicUsize::new(0));
        par_for(cases.len(), 1, |i| {
            let case = &cases[i];
            if case.input.iter().map(|path| path.as_os_str()).chain(case.words.iter().map(|w| w.as_os_str())).any(|w| mentions(w.as_bytes(), &refused)) {
                return;
            }
            let ran = Command::new(&program)
                .args(&case.words)
                .current_dir(&tree)
                .env_clear()
                .env("PATH", std::env::var("PATH").unwrap_or("/usr/bin:/bin".into()))
                .env("HOME", "/nonexistent")
                .env("LC_ALL", "C")
                .env("TZ", "UTC")
                .env("LS_COLORS", "di=01;34:ln=01;36:pi=33:so=01;35:ex=01;32:su=37;41:sg=30;43:tw=30;42:ow=34;42:st=37;44:or=31;01:*.txt=31:*.gz=01;31:mh=44:fi=90")
                .stdin(case.input.as_ref().map_or(Stdio::null(), |p| std::fs::File::open(tree.join(p)).unwrap().into()))
                .output()
                .unwrap();
            let out = replaced(&ran.stdout, tree.to_str().unwrap().as_bytes(), b"<TREE>");
            let out = replaced(&out, format!("file://{}", host.trim()).as_bytes(), b"file://<HOST>");
            let out = match app {
                "ddu" => masked(&out),
                "dgrep" => without_times(&out),
                _ => out,
            };
            let mut wanted = case.wanted(&tree);
            if mentions(&wanted, &refused) {
                wanted = wanted.split_inclusive(|b| *b == b'\n').filter(|line| !mentions(line, &refused)).collect::<Vec<_>>().concat();
            }
            let same = if let Order::Any = case.order { pieces(&out) == pieces(&wanted) } else { out == wanted };
            if !same && ran.status.code() == Some(case.code) && could_see(&case.words, &tree, &refused) {
                others.fetch_add(1, Ordering::Relaxed);
                return;
            }
            if ran.status.code() != Some(case.code) || !same {
                wrong.lock().unwrap().push(format!("{app} {:?}\nexit status {:?}, wanted {}\n{}wanted\n{}{}", case.words, ran.status.code(), case.code, String::from_utf8_lossy(&out), String::from_utf8_lossy(&wanted), String::from_utf8_lossy(&ran.stderr)));
            }
        });
        let wrong = wrong.into_inner().unwrap();
        if !wrong.is_empty() {
            remove(&outside);
        }
        assert!(wrong.is_empty(), "{mode}: {} of {} cases\n{}", wrong.len(), cases.len(), wrong[..wrong.len().min(5)].join("\n"));
        let others = others.into_inner();
        assert!(others * 10 < cases.len() * 3, "{mode}: {others} of {} cases answer otherwise without {refused:?}", cases.len());
    }
    remove(&outside);
}

fn built(app: &str, mode: &str) -> PathBuf {
    static BUILT: Mutex<BTreeMap<String, Arc<OnceLock<()>>>> = Mutex::new(BTreeMap::new());
    let name = format!("{app}{mode}");
    let program = scratch().join(&name);
    let once = BUILT.lock().unwrap().entry(name).or_default().clone();
    once.get_or_init(|| dream(&["build", mode, &format!("apps/{app}/main.dream"), "-o", program.to_str().unwrap()]));
    program
}

#[cfg(unix)]
#[test]
fn dgrep_answers_as_recorded() {
    answers_as_recorded("dgrep");
}

#[cfg(unix)]
const PACKS: &str = r#"use std.gzip.{gunzip, gzip}

fn main(args: [str])
    needs Fs, Out, Alloc
    fails IoError
{
    for path in args.iter().skip(1) {
        let text = read(path)?
        for level in 0..10u32 {
            Fs.save("{path}.{level}.gz", gzip(text, level))?
            if level == 0 { continue }
            let back = gunzip(read("{path}.{level}.z")?) catch { _ => panic("{path} {level} is not read") }
            if back != text { panic("{path} {level}") }
        }
    }
}

fn read(path: str) -> Vec<u8>
    needs Fs, Alloc
    fails IoError
{
    let file = Fs.open(path)?
    defer Fs.close(move file)
    Fs.read_bytes(file)?
}
"#;

#[cfg(unix)]
#[test]
fn gzip_of_every_level_is_read_by_another_program_and_the_other_way() {
    let place = scratch().join("gzip");
    std::fs::create_dir_all(&place).unwrap();
    let source = place.join("packs.dream");
    std::fs::write(&source, PACKS).unwrap();
    let words = std::fs::read(repository().join("std/deflate.dream")).unwrap();
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = |most: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state >> 20) as usize % most
    };
    let files: Vec<PathBuf> = (0..40)
        .map(|i| {
            let mut text = Vec::new();
            for _ in 0..i % 8 {
                let n = 1 << next(17);
                let end = text.len() + n + next(n);
                match next(6) {
                    0 => text.resize_with(end, || next(256) as u8),
                    1 => text.resize(end, next(256) as u8),
                    2 => text.resize_with(end, || b"acgt"[next(4)]),
                    3 => text.resize_with(end, || (next(16) * next(17)) as u8),
                    4 if !text.is_empty() => {
                        let back = 1 + next(text.len().min(33_000));
                        while text.len() < end {
                            text.push(text[text.len() - back]);
                        }
                    }
                    _ => {
                        let from = next(words.len());
                        text.extend(words[from..].iter().take(end - text.len()));
                    }
                }
            }
            let file = place.join(format!("text{i}"));
            std::fs::write(&file, text).unwrap();
            file
        })
        .collect();
    let named = |file: &Path, end: String| PathBuf::from(format!("{}.{end}", file.display()));
    par_for(files.len(), 1, |i| {
        for level in 1..10 {
            let o = Command::new("gzip").arg(format!("-{level}")).arg("-c").arg(&files[i]).output().unwrap();
            assert!(o.status.success());
            std::fs::write(named(&files[i], format!("{level}.z")), o.stdout).unwrap();
        }
    });
    let modes = modes(&["--release --cpu=native", "--release", "--debug"]);
    par_for(modes.len(), 1, |m| {
        let program = place.join(format!("packs{m}"));
        let mut args = vec!["build"];
        args.extend(modes[m].split(' '));
        args.extend([source.to_str().unwrap(), "-o", program.to_str().unwrap()]);
        dream(&args);
    });
    for m in 0..modes.len() {
        let o = Command::new(place.join(format!("packs{m}"))).args(&files).output().unwrap();
        assert!(o.status.success(), "{}: {}", modes[m], String::from_utf8_lossy(&o.stderr));
        par_for(files.len(), 1, |i| {
            for level in 0..10 {
                let packed = named(&files[i], format!("{level}.gz"));
                let o = Command::new("gzip").arg("-dc").stdin(std::fs::File::open(&packed).unwrap()).output().unwrap();
                assert!(o.status.success() && o.stdout == std::fs::read(&files[i]).unwrap(), "{} {}", modes[m], packed.display());
            }
        });
    }
}

#[test]
fn dgrep_shares_a_large_file_among_threads() {
    let place = scratch();
    let dgrep = built("dgrep", "--release");
    let begun = place.join("begun.txt");
    std::fs::write(&begun, "needle 1\nneedle 2\n").unwrap();
    let mut input = std::fs::File::open(&begun).unwrap();
    std::io::Seek::seek(&mut input, std::io::SeekFrom::Start(9)).unwrap();
    let rest = Command::new(&dgrep).args(["-b", "needle"]).stdin(input).output().unwrap();
    assert_eq!(rest.stdout, b"0:needle 2\n");
    let mut text = Vec::new();
    for i in 0..400_000u32 {
        text.extend_from_slice(match i.wrapping_mul(2_654_435_761) >> 26 {
            0 => format!("{i} needle and needle\r\n"),
            1..=5 => format!("  é {i} Needle\n"),
            6 => "\n".to_string(),
            _ => format!("{i} some other words of a line\n"),
        }.as_bytes());
    }
    text.truncate(text.len() - 1);
    let whole = place.join("whole.txt");
    std::fs::write(&whole, &text).unwrap();
    let at = text.len() * 2 / 3;
    text[at] = 0;
    text.extend_from_slice(b"\0needle");
    let binary = place.join("binary.txt");
    std::fs::write(&binary, &text).unwrap();
    text[100] = 0;
    let early = place.join("early.txt");
    std::fs::write(&early, &text).unwrap();
    let long = place.join("long.txt");
    std::fs::write(&long, [&b"needle\n"[..], &b"some needle ".repeat(500_000), b"\nneedle\n", &b"\n".repeat(700_000), b"needle"].concat()).unwrap();
    let cases = [
        "-n needle", "-c needle", "-in needle", "-v -c e", "-b -o [a-z]+dle", "-H --heading -n needle", "--count-matches needle", "-n --column --color=always needle",
        "-n --crlf needle$", "-x -n .*Needle", "-n ^$", "-c \\z", "-n -P (?<=and.)needle", "-n -r <$0> [0-9]+.needle", "-a -n needle", "-l needle", "-m3 needle", "-A1 -n needle", "-n zzz", "-vn .",
    ];
    par_for(cases.len(), 1, |i| {
        for file in [&whole, &binary, &early, &long] {
            let ran = |threads: &str| Command::new(&dgrep).arg(threads).args(cases[i].split(' ')).arg(file).output().unwrap();
            let (mapped, read) = (ran("-j1"), ran("--no-mmap"));
            let wanted = if [&binary, &early].contains(&file) { &mapped } else { &read };
            for threads in ["-j1", "-j5"] {
                let got = ran(threads);
                assert!(got.status == wanted.status && got.stdout == wanted.stdout, "{threads} {} {}", cases[i], file.display());
            }
        }
    });
    let run = |threads: &str| Command::new(&dgrep).args([threads, "-in", "needle"]).arg(&whole).output().unwrap().stdout;
    let wanted = run("--no-mmap");
    par_for(200, 1, |_| assert!(run("-j5") == wanted));
}

#[test]
fn dgrep_prints_sorted_files_alike_with_any_threads() {
    let place = scratch();
    let dgrep = built("dgrep", "--release");
    let root = place.join("sorted");
    for i in 0..900u32 {
        let dir = root.join(format!("d{}", i.wrapping_mul(2_654_435_761) >> 28));
        std::fs::create_dir_all(&dir).unwrap();
        let mut text = Vec::new();
        for k in 0..i % 40 {
            text.extend_from_slice(match (i + k * 7) % 11 {
                0 => format!("{k} needle 123456 of {i}\n"),
                1 => "abcdefghijklmnopqrstuvwxyz_\n".to_string(),
                2 => "\n".to_string(),
                _ => format!("{k} words\n"),
            }.as_bytes());
        }
        if i % 50 == 49 {
            text.extend_from_slice(b"\0 needle\n");
        }
        std::fs::write(dir.join(format!("{i}.txt")), &text).unwrap();
    }
    let cases = [
        "-n needle", "--heading -n needle", "-C1 -n needle", "-c needle", "-v -c needle", "-l needle", "--files-without-match needle", "--count-matches [a-z]",
        "--heading -A1 \\d{6}", "[a-z_]{25,}", "-c \\d{6}", "--json needle", "-U -n needle.*\\n", "-m1 needle", "zzz", "--files",
        "-q needle", "-C2 needle", "-n words - .",
    ];
    par_for(cases.len(), 1, |i| {
        for order in [["--sort", "path"], ["--sortr", "path"]] {
            let ran = |threads: &str| {
                let out = Command::new(&dgrep).arg(threads).args(order).args(cases[i].split(' ')).current_dir(&root).output().unwrap();
                let text = String::from_utf8(out.stdout).unwrap();
                (out.status, text.lines().map(|line| line.split("\"elapsed").next().unwrap().to_string()).collect::<Vec<_>>())
            };
            assert_eq!(ran("-j1"), ran("-j5"), "{}", cases[i]);
        }
        let printed = |threads: &str| {
            let out = Command::new(&dgrep).args([threads, "--stats", "--sort", "path"]).args(cases[i].split(' ')).current_dir(&root).output().unwrap();
            let text = String::from_utf8(out.stdout).unwrap();
            text.lines().filter(|line| line.ends_with("bytes printed") || line.ends_with("matches")).map(str::to_string).collect::<Vec<_>>()
        };
        assert_eq!(printed("-j1"), printed("-j5"), "{}", cases[i]);
    });
}

#[test]
fn dgrep_prints_a_file_alike_whatever_it_read_before() {
    let place = scratch();
    let dgrep = built("dgrep", "--release");
    let root = place.join("forgets");
    let mut mixed: Vec<u8> = (0..9000).flat_map(|i| format!("{i} needle\n").into_bytes()).collect();
    mixed.extend_from_slice(b"\0\n");
    for (dir, long) in [("alone", 0), ("after", 300_000)] {
        std::fs::create_dir_all(root.join(dir)).unwrap();
        std::fs::write(root.join(dir).join("a"), [vec![b'x'; long], b"\n".to_vec()].concat()).unwrap();
        std::fs::write(root.join(dir).join("b"), &mixed).unwrap();
    }
    let ran = |dir: &str| {
        let out = Command::new(&dgrep).args(["-j1", "--sort", "path", "needle", "."]).current_dir(root.join(dir)).output().unwrap();
        String::from_utf8(out.stdout).unwrap()
    };
    let alone = ran("alone");
    assert!(alone.lines().count() > 1000);
    assert!(alone == ran("after"));
}

#[cfg(unix)]
#[test]
fn dgrep_holds_little_of_many_matching_lines() {
    let place = scratch();
    let dgrep = built("dgrep", "--release");
    let root = place.join("matching");
    let mut wanted = Vec::new();
    for i in 0..60u32 {
        let name = format!("d{}/{i:02}.txt", i / 10);
        std::fs::create_dir_all(root.join(&name).parent().unwrap()).unwrap();
        let count = if i % 3 == 0 { 40_000 } else { 400 };
        let text: String = (0..count).map(|k| format!("{k} needle {i} and words to fill the line\n")).collect();
        std::fs::write(root.join(&name), &text).unwrap();
        text.lines().enumerate().for_each(|(k, line)| wanted.extend_from_slice(format!("{name}:{}:{line}\n", k + 1).as_bytes()));
    }
    let bounded = |words: &[&str]| {
        let ran = Command::new("sh").args(["-c", &within("25000", "exec \"$0\" \"$@\""), dgrep.to_str().unwrap(), "-j5", "-n"]).args(words).args(["needle", "."]).current_dir(&root).output().unwrap();
        assert!(ran.status.success(), "{words:?}: {}", String::from_utf8_lossy(&ran.stderr));
        ran.stdout
    };
    let strip = |out: &[u8]| -> Vec<Vec<u8>> { out.split(|b| *b == b'\n').map(|line| line.strip_prefix(b"./").unwrap_or(line).to_vec()).collect() };
    let wanted = strip(&wanted);
    assert!(strip(&bounded(&["--sort", "path"])) == wanted);
    for _ in 0..4 {
        let mut got = strip(&bounded(&[]));
        let mut files: Vec<&[u8]> = got.iter().map(|line| line.split(|b| *b == b':').next().unwrap()).collect();
        files.dedup();
        let runs = files.len();
        files.sort();
        files.dedup();
        assert_eq!(runs, files.len(), "the lines of a file stay together");
        got.sort_by_key(|line| (line.is_empty(), line.split(|b| *b == b':').next().unwrap().to_vec()));
        assert!(got == wanted);
    }
    remove(&root);
    let names: Vec<String> = (0..20_000u32).map(|i| format!("folder_{:03}/a_file_with_a_rather_long_name_as_generated_ones_have_{i:05}.txt", i / 100)).collect();
    for name in &names {
        let at = root.join(name);
        if !at.parent().unwrap().exists() {
            std::fs::create_dir_all(at.parent().unwrap()).unwrap();
        }
        std::fs::write(at, "").unwrap();
    }
    let ran = Command::new("sh").args(["-c", &within("8000", "exec \"$0\" --files --sort path"), dgrep.to_str().unwrap()]).current_dir(&root).output().unwrap();
    assert!(ran.status.success() && String::from_utf8(ran.stdout).unwrap().lines().eq(names.iter().map(String::as_str)), "{}", String::from_utf8_lossy(&ran.stderr));
    remove(&root);
}

#[cfg(target_os = "linux")]
#[test]
fn dfd_holds_little_of_many_names() {
    use std::io::Read;
    const PIPE: usize = 65536;
    let place = scratch();
    let dfd = built("dfd", "--release");
    let root = place.join("names");
    let mut names: Vec<String> = (0..12_000u32).map(|i| format!("folder_{:02}/{}_{i:05}.txt", i / 200, "a_long_name".repeat(18))).collect();
    for name in &names {
        let at = root.join(name);
        if !at.parent().unwrap().exists() {
            std::fs::create_dir_all(at.parent().unwrap()).unwrap();
        }
        std::fs::write(at, "").unwrap();
    }
    names.sort();
    let wanted: usize = names.iter().map(|name| name.len() + 1).sum();
    for words in [["-e", "txt"], ["--glob", "*_name_*.txt"], [r"_\d{5}\.txt$", "."]] {
        let mut running = Command::new(&dfd).arg("-j16").args(words).current_dir(&root).stdout(Stdio::piped()).spawn().unwrap();
        let mut out = running.stdout.take().unwrap();
        let mut text = vec![0; wanted - 2 * PIPE];
        out.read_exact(&mut text).unwrap();
        let status = std::fs::read_to_string(format!("/proc/{}/status", running.id())).unwrap();
        running.stdout = Some(out);
        let rest = patient::output(running);
        assert!(rest.status.success(), "{words:?}");
        text.extend(rest.stdout);
        let most: usize = status.lines().find_map(|line| line.strip_prefix("VmHWM:")).unwrap().trim().trim_end_matches(" kB").parse().unwrap();
        assert!(most < 8000, "{words:?}: {most} KB");
        let text = String::from_utf8(text).unwrap();
        let mut got: Vec<&str> = text.lines().map(|line| line.strip_prefix("./").unwrap_or(line)).collect();
        got.sort();
        assert!(got.iter().eq(names.iter()), "{words:?}: {} names", got.len());
    }
    remove(&root);
}

#[cfg(unix)]
#[test]
fn dfd_answers_as_recorded() {
    answers_as_recorded("dfd");
}

struct Program<'a> {
    code: i32,
    locale: &'a str,
    input: &'a str,
    words: Vec<OsString>,
    out: Vec<u8>,
}

type Texts<'a> = Vec<(&'a str, Vec<u8>)>;

fn read_programs(text: &str) -> (Texts<'_>, Texts<'_>, Vec<Program<'_>>) {
    let (mut inputs, mut beside, mut programs) = (Vec::new(), Vec::new(), Vec::<Program>::new());
    for line in text.lines() {
        let (kind, rest) = line.split_at(3);
        match kind {
            "in " | "by " => {
                let (name, text) = rest.split_once(' ').unwrap();
                if kind == "in " { &mut inputs } else { &mut beside }.push((name, unescaped(text)));
            }
            "== " => {
                let mut parts = rest.split(' ');
                let code = parts.next().unwrap().parse().unwrap();
                programs.push(Program { code, locale: parts.next().unwrap(), input: parts.next().unwrap(), words: Vec::new(), out: Vec::new() });
            }
            " > " => programs.last_mut().unwrap().out = unescaped(rest),
            _ => programs.last_mut().unwrap().words.push(word(unescaped(rest))),
        }
    }
    (inputs, beside, programs)
}

#[test]
fn dawk_answers_as_recorded() {
    let text = ["expected.txt", "random.txt"].map(|f| std::fs::read_to_string(repository().join("apps/dawk/tests").join(f)).unwrap()).concat();
    let (inputs, beside, programs) = read_programs(&text);
    let outside = std::env::temp_dir().join(format!("dream-dawk-{}", std::process::id()));
    for mode in &modes(&["--debug", "--release"]) {
        let dawk = built("dawk", mode);
        let wrong = Mutex::new(Vec::new());
        par_for(programs.len(), 1, |i| {
            let p = &programs[i];
            let place = outside.join(i.to_string());
            std::fs::create_dir_all(&place).unwrap();
            let input = place.join("input");
            std::fs::write(&input, &inputs.iter().find(|(name, _)| *name == p.input).unwrap().1).unwrap();
            for (name, text) in &beside {
                std::fs::write(place.join(name), text).unwrap();
            }
            if !can_be_given(&p.words) {
                return;
            }
            let ran = alone(&dawk)
                .args(&p.words)
                .current_dir(&place)
                .env("LC_ALL", p.locale)
                .env("TZ", "UTC")
                .stdin(std::fs::File::open(&input).unwrap())
                .output()
                .unwrap();
            if ran.status.code() != Some(p.code) || ran.stdout != p.out {
                wrong.lock().unwrap().push(format!("dawk {:?} with {}\nexit status {:?}, wanted {}\n{}wanted\n{}{}", p.words, p.input, ran.status.code(), p.code, String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&p.out), String::from_utf8_lossy(&ran.stderr)));
            }
        });
        remove(&outside);
        let wrong = wrong.into_inner().unwrap();
        assert!(wrong.is_empty(), "{mode}: {} of {} programs\n{}", wrong.len(), programs.len(), wrong[..wrong.len().min(5)].join("\n"));
    }
}

#[test]
fn dawk_tells_times_of_the_zone_or_of_greenwich() {
    let dawk = built("dawk", "--debug");
    let program = r#"BEGIN {
        print strftime("%H %Z", 0), strftime("%H %Z", 0, 0), strftime("%H %Z", 0, ""), strftime("%H %Z", 0, 1), strftime("%H %Z", 0, "a")
        print mktime("2026 07 01 0 0 0"), mktime("2026 07 01 0 0 0", 0), mktime("2026 07 01 0 0 0", 1)
        print mktime("99999999999999999 1 1 0 0 0"), "[" strftime("%F", 1e18) "]", "[" strftime("%F", -1e300) "]"
    }"#;
    let ran = Command::new(&dawk).arg(program).env("TZ", "EST5EDT,M3.2.0,M11.1.0").output().unwrap();
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "19 EST 19 EST 19 EST 00 GMT 00 GMT\n1782878400 1782878400 1782864000\n-1 [] []\n");
}

#[cfg(unix)]
#[test]
fn dawk_gives_back_what_it_no_longer_needs() {
    let dawk = built("dawk", "--release");
    let lines = scratch().join("dawk-lines");
    std::fs::write(&lines, "1\n2\n3\n").unwrap();
    let turns = [
        (4000000, r#"x = sprintf("%.2f %x %e", i / 7, i, i)"#),
        (8000000, r#"x = i * 1e13 "" i / 7"#),
        (3000, r#"n += ("a" i) ~ (i "x+")"#),
        (3000, r#"n += split("a" i "b", parts, "[a" i "]")"#),
        (3000, r#"RS = "x" i; FS = "y" i; OFS = ORS = i"#),
        (3000, r#"while ((getline x < lines) > 0) n += x; close(lines)"#),
        (3000000, r#"w[i % 100] = i; if (i % 100 == 0) { for (k in w) n++; n += asort(w, sorted) }"#),
        (3000000, r#"OFMT = CONVFMT = "%." i % 9 "f"; x = i / 7 """#),
    ];
    par_for(turns.len(), 1, |i| {
        let (count, turn) = turns[i];
        let program = format!("BEGIN {{ for (i = 1; i <= {count}; i++) {{ {turn} }} }}");
        let ran = Command::new("/bin/sh").args(["-c", &within("262144", "exec \"$@\""), "sh"]).arg(&dawk).arg("-v").arg(format!("lines={}", lines.display())).arg(&program).output().unwrap();
        assert!(ran.status.success(), "{program}\n{:?} {}", ran.status, String::from_utf8_lossy(&ran.stderr));
    });
}

#[derive(Default)]
struct Query {
    code: i32,
    words: Vec<OsString>,
    input: Vec<u8>,
    out: Vec<u8>,
    err: Vec<u8>,
}

fn djq_queries() -> (Vec<(String, Vec<u8>)>, Vec<Query>) {
    let text = std::fs::read_to_string(repository().join("apps/djq/tests/expected.txt")).unwrap();
    let (mut beside, mut queries) = (Vec::new(), Vec::<Query>::new());
    for line in text.lines() {
        let (kind, rest) = line.split_at(3);
        if kind == "by " {
            let (name, text) = rest.split_once(' ').unwrap();
            beside.push((name.to_string(), unescaped(text)));
            continue;
        }
        if kind == "== " {
            queries.push(Query { code: rest.parse().unwrap(), ..Default::default() });
            continue;
        }
        let query = queries.last_mut().unwrap();
        match kind {
            " . " => query.words.push(word(unescaped(rest))),
            " < " => query.input = unescaped(rest),
            " > " => query.out = unescaped(rest),
            _ => query.err = unescaped(rest),
        }
    }
    (beside, queries)
}

#[test]
fn djq_reads_a_long_list_one_item_at_a_time() {
    let (_, mut queries) = djq_queries();
    queries.retain(|q| q.words.len() == 5 && q.words[1] == "--argjson" && q.input.starts_with(b"[") && !String::from_utf8_lossy(&q.err).contains("column"));
    assert!(queries.len() > 60);
    let djq = built("djq", "--release");
    par_for(queries.len(), 1, |i| {
        let q = &queries[i];
        let comma = q.input.iter().position(|b| *b == b',').unwrap_or(0);
        for at in [1, comma + 1] {
            let input = scratch().join(format!("djq-items-{i}"));
            std::fs::write(&input, [&q.input[..at], &b" ".repeat(70_000), &q.input[at..]].concat()).unwrap();
            let ran = alone(&djq).args(&q.words).stdin(std::fs::File::open(&input).unwrap()).output().unwrap();
            std::fs::remove_file(&input).unwrap();
            let seen = [&ran.stdout, &ran.stderr, &q.out, &q.err].map(|t| String::from_utf8_lossy(t).into_owned());
            assert!(ran.status.code() == Some(q.code) && ran.stdout == q.out && ran.stderr == q.err, "djq {:?} with blanks at {at} of {}\n{seen:?}", q.words, String::from_utf8_lossy(&q.input));
        }
    });
}

#[test]
fn djq_answers_as_recorded() {
    let (beside, queries) = djq_queries();
    let outside = std::env::temp_dir().join(format!("dream-djq-{}", std::process::id()));
    std::fs::create_dir_all(outside.join("inputs")).unwrap();
    for (name, text) in &beside {
        let path = outside.join("place").join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    for mode in &modes(&["--debug", "--release"]) {
        let djq = built("djq", mode);
        let wrong = Mutex::new(Vec::new());
        par_for(queries.len(), 1, |i| {
            let q = &queries[i];
            let input = outside.join("inputs").join(i.to_string());
            std::fs::write(&input, &q.input).unwrap();
            if !can_be_given(&q.words) {
                return;
            }
            let ran = alone(&djq)
                .args(&q.words)
                .current_dir(outside.join("place"))
                .env("HOME", "/nonexistent")
                .env("TZ", "UTC")
                .env("LC_ALL", "C")
                .stdin(std::fs::File::open(&input).unwrap())
                .output()
                .unwrap();
            if ran.status.code() != Some(q.code) || ran.stdout != q.out || ran.stderr != q.err {
                let texts = [&ran.stdout, &ran.stderr, &q.out, &q.err].map(|t| String::from_utf8_lossy(t).into_owned());
                wrong.lock().unwrap().push(format!("djq {:?} with {}\nexit status {:?}\n{}{}wanted {}\n{}{}", q.words, String::from_utf8_lossy(&q.input), ran.status.code(), texts[0], texts[1], q.code, texts[2], texts[3]));
            }
        });
        let wrong = wrong.into_inner().unwrap();
        assert!(wrong.is_empty(), "{mode}: {} of {} queries\n{}", wrong.len(), queries.len(), wrong[..wrong.len().min(5)].join("\n"));
    }
    remove(&outside);
}

#[test]
fn djq_reads_one_big_document_in_pieces() {
    use std::io::Write;
    let djq = built("djq", "--release");
    let mut text = String::from("[");
    for i in 0..20_000 {
        let tail = ["\\\\", "\\\"]", "{[", "", "\\\\\\\""][i % 5];
        text.push_str(&format!("{{\"{}\":[{i},{{\"b\":\"{}{tail}\"}}]}},", "k".repeat(i % 37), "é]".repeat(i % 11)));
    }
    text.push_str("null]");
    let text = format!("{text}\n{text}\n7\n");
    for size in [text.len(), 65_536, 4_999] {
        let mut ran = Command::new(&djq).args(["-c", "."]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        let mut input = ran.stdin.take().unwrap();
        let bytes = text.clone().into_bytes();
        let writer = std::thread::spawn(move || {
            for piece in bytes.chunks(size) {
                input.write_all(piece).unwrap();
            }
        });
        let out = patient::output(ran);
        writer.join().unwrap();
        assert!(out.status.success() && out.stdout == text.as_bytes(), "pieces of {size}: {} bytes of {}", out.stdout.len(), text.len());
    }
}

#[cfg(unix)]
#[test]
fn djq_streams_in_constant_memory() {
    let djq = built("djq", "--release");
    let lines: String = (0..600_000).map(|i| format!("{{\"a\":{i},\"t\":\"x{}y/z\"}}\n", i % 977)).collect();
    let input = scratch().join("djq-long.ndjson");
    std::fs::write(&input, lines).unwrap();
    for program in [
        ".a",
        ".t|gsub(\"[0-9]+\";\"-\")|split(\"/\")|join(\"+\")",
        "tojson|fromjson|to_entries|from_entries|keys",
        "(try error(.) catch .a), (.a.b?), ([.t,.a]|@csv)",
        "path(..)|tostring",
        ".t as $t|reduce range(3) as $i ([];.+[$t])|sort|group_by(.)|length",
        "\"2015-03-05T23:51:47Z\"|strptime(\"%Y-%m-%dT%H:%M:%SZ\")|mktime|todate",
    ] {
        let ran = Command::new("sh")
            .args(["-c", &within("16000", "exec \"$0\" -c \"$1\" \"$2\" > /dev/null")])
            .args([djq.to_str().unwrap(), program, input.to_str().unwrap()])
            .output()
            .unwrap();
        assert!(ran.status.success(), "{program}: {}", String::from_utf8_lossy(&ran.stderr));
    }
    std::fs::remove_file(&input).unwrap();
}

#[cfg(unix)]
#[test]
fn djq_keeps_of_a_list_what_is_asked_for() {
    let djq = built("djq", "--release");
    let lines: Vec<String> = (0..300_000u32)
        .map(|i| format!("{{\"a\":{},\"t\":\"x{}y\",\"u\":{{\"n\":{}}},\"l\":[{},\"some words that nobody asks for\"]}}", i % 977, i % 31, i % 7, i % 3))
        .collect();
    let (many, one) = (scratch().join("djq-many.ndjson"), scratch().join("djq-one.json"));
    std::fs::write(&many, lines.join("\n")).unwrap();
    std::fs::write(&one, format!("[{}]", lines.join(","))).unwrap();
    let programs = [
        ("length", "300000\n"),
        ("group_by(.u.n)|map({n:.[0].u.n,c:length})|map(.c)|add", "300000\n"),
        ("group_by(.t)|map(max_by(.a).a)|unique|length", "1\n"),
        ("unique_by(.a)|map(.a)|add", "476776\n"),
        ("map(.t)|unique|length", "31\n"),
        ("map(select(.a>970))|length", "1842\n"),
        ("map(.u.n)|[min,max,add,length]", "[0,6,899997,300000]\n"),
        ("[.[]|.l[0]]|add", "300000\n"),
        ("max_by(.a)|.t", "\"x13y\"\n"),
        ("reduce .[] as $r ({};.[$r.t]+=1)|length", "31\n"),
        ("first(.[]|select(.a==5)).t", "\"x5y\"\n"),
        ("any(.a==976),all(.a<977)", "true\ntrue\n"),
    ];
    let bounded = |words: &[&str], input: &Path, limit: &str| {
        let command = within(limit, "exec \"$0\" \"$@\"");
        let ran = Command::new("sh").args(["-c", &command, djq.to_str().unwrap(), "-c"]).args(words).arg(input).output().unwrap();
        assert!(ran.status.success(), "{words:?} within {limit}: {}", String::from_utf8_lossy(&ran.stderr));
        ran.stdout
    };
    for (program, wanted) in programs {
        assert_eq!(String::from_utf8(bounded(&["-s", program], &many, "20000")).unwrap(), wanted, "-s {program}");
        assert_eq!(String::from_utf8(bounded(&[program], &one, "20000")).unwrap(), wanted, "{program}");
        assert_eq!(String::from_utf8(bounded(&["-n", &format!("[inputs]|{program}")], &many, "20000")).unwrap(), wanted, "[inputs]|{program}");
    }
    let names = bounded(&["map(.u.n)"], &one, "20000");
    assert!(names.len() == 600_002 && names.ends_with(b"0]\n"));
    std::fs::remove_file(&many).unwrap();
    std::fs::remove_file(&one).unwrap();
}

#[cfg(unix)]
#[test]
fn ddu_answers_as_recorded() {
    answers_as_recorded("ddu");
}

#[cfg(unix)]
fn blocks_of(folder: &Path, seen: &mut std::collections::HashSet<u64>) -> u64 {
    let mut sum = std::fs::symlink_metadata(folder).unwrap().blocks();
    for entry in std::fs::read_dir(folder).unwrap().flatten() {
        let info = entry.path().symlink_metadata().unwrap();
        if info.is_dir() {
            sum += blocks_of(&entry.path(), seen);
        } else if seen.insert(info.ino()) {
            sum += info.blocks();
        }
    }
    sum
}

#[cfg(unix)]
#[test]
fn ddu_counts_blocks_and_reads_what_it_writes() {
    let outside = std::env::temp_dir().canonicalize().unwrap().join(format!("dream-ddu-blocks-{}", std::process::id()));
    let tree = outside.join("t");
    make_tree(&std::fs::read_to_string(repository().join("apps/ddu/tests/tree")).unwrap(), &tree);
    std::fs::write(tree.join("hl/full"), vec![7u8; 200_000]).unwrap();
    std::fs::hard_link(tree.join("hl/full"), tree.join("deep/full")).unwrap();
    let blocks = blocks_of(&tree, &mut Default::default());
    let program = built("ddu", "--debug");
    let run = |args: &[&str]| {
        let ran = Command::new(&program).args(args).current_dir(&tree).output().unwrap();
        assert!(ran.status.success(), "{args:?}: {}", String::from_utf8_lossy(&ran.stderr));
        ran.stdout
    };
    let saved = outside.join("saved");
    let saved = saved.to_str().unwrap();
    for threads in ["1", "3", "8"] {
        assert_eq!(String::from_utf8(run(&["-s", "-k", "-j", threads])).unwrap(), format!("{}\t.\n", blocks.div_ceil(2)));
        run(&["-o", saved, "-j", threads]);
        assert_eq!(masked(&run(&["--tree"])), masked(&run(&["--tree", "-f", saved])));
        assert_eq!(run(&["-o", "-", "-f", saved]).len(), std::fs::metadata(saved).unwrap().len() as usize);
    }
    remove(&outside);
}

#[test]
fn ember_runs_scripts_as_recorded() {
    let folder = repository().join("apps/ember/tests");
    let scripts: Vec<PathBuf> = std::fs::read_dir(&folder).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "js")).collect();
    assert!(!scripts.is_empty());
    for mode in &modes(&["--debug", "--release"]) {
        let ember = built("ember", mode);
        let wrong = Mutex::new(Vec::new());
        par_for(scripts.len(), 1, |i| {
            let ran = alone(&ember).arg(&scripts[i]).output().unwrap();
            let wanted = std::fs::read(scripts[i].with_extension("txt")).unwrap();
            if !ran.status.success() || ran.stdout != wanted {
                wrong.lock().unwrap().push(format!("{} {:?}\n{}{}", scripts[i].display(), ran.status.code(), String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr)));
            }
        });
        let wrong = wrong.into_inner().unwrap();
        assert!(wrong.is_empty(), "{mode}\n{}", wrong.join("\n"));
    }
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
            let name: String = modules[i].strip_prefix(repository()).unwrap().to_str().unwrap().replace(['/', '\\'], "-");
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
