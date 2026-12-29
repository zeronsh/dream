#[path = "common/skipped.rs"]
mod skipped;
#[path = "common/wine.rs"]
mod wine;
#[path = "common/patient.rs"]
mod patient;

use dream_base::par::par_for;
use std::path::{Path, PathBuf};
use std::process::Command;
#[cfg(windows)]
use std::time::{Duration, Instant};

const PROGRAMS: [&str; 15] = [
    "apps/dawk/main", "apps/ddu/main", "apps/dfd/main", "apps/dgrep/main", "apps/djq/main", "examples/actors/main", "examples/archive/main", "examples/chess/main", "examples/get", "examples/kv/main", "examples/library/main", "examples/quorum/main", "examples/search/main", "bench/actors/actors", "bench/cores/cores",
];
const BASE: u64 = 0x40_0000;
const BASE_OF_LIBRARIES: u64 = 0x1_8000_0000;

struct Image {
    bytes: Vec<u8>,
    sections: Vec<(String, usize, usize, usize)>,
}

impl Image {
    fn read(bytes: Vec<u8>) -> Image {
        let mut image = Image { bytes, sections: vec![] };
        assert!(image.bytes.starts_with(b"MZ") && &image.bytes[0x40..0x44] == b"PE\0\0" && image.half(0x44) == 0x8664);
        assert_eq!(image.word(0x48), 0, "the time of the link is in the file");
        let mut end = 4096;
        for i in 0..image.half(0x46) {
            let at = 0x58 + 240 + i * 40;
            let name = String::from_utf8(image.bytes[at..at + 8].iter().copied().take_while(|b| *b != 0).collect()).unwrap();
            let (room, address, size, offset) = (image.word(at + 8), image.word(at + 12), image.word(at + 16), image.word(at + 20));
            assert!(room > 0 && address == end, "{name} is empty or lies apart, Windows starts no such program");
            end = (address + room).next_multiple_of(4096);
            assert!(address % 4096 == 0 && offset % 512 == 0 && offset + size <= image.bytes.len(), "{name}");
            let writes_code = 0xa000_0000;
            assert_ne!(image.word(at + 36) & writes_code, writes_code, "{name}");
            image.sections.push((name, address, size, offset));
        }
        assert_eq!(image.word(0x90), end, "the size of the program in memory");
        image
    }
    fn half(&self, at: usize) -> usize {
        u16::from_le_bytes(self.bytes[at..at + 2].try_into().unwrap()) as usize
    }
    fn word(&self, at: usize) -> usize {
        u32::from_le_bytes(self.bytes[at..at + 4].try_into().unwrap()) as usize
    }
    fn place(&self, address: usize) -> usize {
        let s = self.sections.iter().find(|s| (s.1..s.1 + s.2).contains(&address)).unwrap_or_else(|| panic!("{address:#x} is not in the file"));
        address - s.1 + s.3
    }
    fn directory(&self, i: usize) -> (usize, usize) {
        let at = 0x58 + 112 + i * 8;
        (self.word(at), self.word(at + 4))
    }
    fn text(&self, address: usize) -> &str {
        let at = self.place(address);
        std::str::from_utf8(self.bytes[at..].split(|b| *b == 0).next().unwrap()).unwrap()
    }
    fn section(&self, name: &str) -> &(String, usize, usize, usize) {
        self.sections.iter().find(|s| s.0 == name).unwrap()
    }

    fn imports(&self) -> Vec<(String, String)> {
        let mut found = vec![];
        let mut at = self.place(self.directory(1).0);
        while self.word(at + 12) != 0 {
            let library = self.text(self.word(at + 12)).to_owned();
            let mut slot = self.place(self.word(at));
            while self.word(slot) != 0 {
                found.push((library.clone(), self.text(self.word(slot) + 2).to_owned()));
                slot += 8;
            }
            at += 20;
        }
        found
    }

    fn exports(&self) -> Vec<(&str, usize)> {
        let at = self.place(self.directory(0).0);
        let [count, places, names, order] = [24, 28, 32, 36].map(|i| self.word(at + i));
        let place = |i: usize| self.word(self.place(places) + self.half(self.place(order) + i * 2) * 4);
        (0..count).map(|i| (self.text(self.word(self.place(names) + i * 4)), place(i))).collect()
    }

    fn check_relocations(&self) {
        let (address, size) = self.directory(5);
        let (start, end) = (self.place(address), self.place(address) + size);
        let highest = self.sections.iter().map(|s| s.1 + s.2.max(1 << 24)).max().unwrap() as u64;
        let base = u64::from_le_bytes(self.bytes[0x70..0x78].try_into().unwrap());
        let (mut at, mut last) = (start, 0);
        while at < end {
            let (page, len) = (self.word(at), self.word(at + 4));
            assert!(page % 4096 == 0 && page >= last && len % 4 == 0 && len > 8, "{page:#x}");
            for entry in (at + 8..at + len).step_by(2).map(|e| self.half(e)).filter(|e| *e != 0) {
                let there = self.place(page + (entry & 4095));
                let value = match entry >> 12 {
                    3 if base == BASE => self.word(there) as u64,
                    10 => u64::from_le_bytes(self.bytes[there..there + 8].try_into().unwrap()),
                    kind => panic!("a relocation of kind {kind}"),
                };
                assert!((base..base + highest).contains(&value), "{value:#x} at {:#x}", page + (entry & 4095));
            }
            (at, last) = (at + len, page);
        }
    }

    fn check_unwinding(&self) {
        let (address, size) = self.directory(3);
        let code = self.section(".text");
        let mut last = code.1;
        for at in (self.place(address)..self.place(address) + size).step_by(12) {
            let (start, end, about) = (self.word(at), self.word(at + 4), self.place(self.word(at + 8)));
            assert!(start >= last && start < end && end <= code.1 + code.2, "{start:#x} to {end:#x}");
            last = end;
            let [version, prologue, codes, _] = self.bytes[about..about + 4] else { unreachable!() };
            assert!(version & 7 == 1 && prologue as usize <= end - start);
            let codes: Vec<usize> = (0..codes as usize).map(|i| self.half(about + 4 + i * 2)).collect();
            let mut i = 0;
            let mut before = prologue as usize;
            while i < codes.len() {
                let (offset, what, more) = (codes[i] & 255, codes[i] >> 8 & 15, codes[i] >> 12);
                assert!(offset <= before, "the steps of a prologue are listed backwards");
                before = offset;
                i += match (what, more) {
                    (0 | 2 | 3, _) => 1,
                    (1, 0) | (4 | 8, _) => 2,
                    (1, 1) | (5 | 9, _) => 3,
                    _ => panic!("step {what} with {more}"),
                };
            }
            assert_eq!(i, codes.len());
        }
        assert!(last > code.1);
    }
}

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn built(name: &str, mode: &str, out: &str) -> Vec<u8> {
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("windows-{}{mode}{out}.exe", name.replace('/', "-")));
    let done = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", mode, "--no-cache", "--target=x86_64-windows", &format!("{name}.dream"), "-o"]).arg(&out).current_dir(root()).output().unwrap();
    assert!(done.status.success(), "{name} {mode}\n{}", String::from_utf8_lossy(&done.stderr));
    let bytes = std::fs::read(&out).unwrap();
    std::fs::remove_file(&out).unwrap();
    bytes
}

#[test]
fn programs_for_windows_are_what_its_loader_expects() {
    par_for(PROGRAMS.len() * 2, 1, |i| {
        let (name, mode) = (PROGRAMS[i / 2], ["--debug", "--release"][i % 2]);
        let bytes = built(name, mode, "");
        assert!(i > 5 || built(name, mode, "-again") == bytes, "{name} {mode} is not the same twice");
        let image = Image::read(bytes);
        let imports = image.imports();
        assert!(imports.iter().any(|(library, name)| library.eq_ignore_ascii_case("kernel32.dll") && name == "WriteFile"), "{imports:?}");
        for (library, function) in &imports {
            assert!(function.bytes().all(|b| b.is_ascii_alphanumeric()) && library.ends_with(".dll"), "{library} {function}");
        }
        image.check_relocations();
        image.check_unwinding();
    });
}

#[test]
fn programs_that_do_next_to_nothing_start_on_windows() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("next-to-nothing");
    std::fs::create_dir_all(&dir).unwrap();
    let programs = [
        ("empty", "fn main() {}\n", 0, ""),
        ("asserts", "fn main() {\n    var n = 1\n    assert n == 5\n}\n", 101, "panic: assertion failed at "),
        ("reads", "fn main() {\n    let xs = [1, 2]\n    var i = 5\n    let _ = xs[i]\n}\n", 101, "panic: index out of bounds at "),
        ("panics", "fn main() { panic(\"no\") }\n", 101, "panic: no at "),
        ("leaves", "fn main()\n    needs Proc\n{\n    Proc.exit(7)\n}\n", 7, ""),
    ];
    let modes: [&[&str]; 7] = [&["--debug"], &["--release"], &["--small"], &["--release", "-g"], &["--debug", "--strip"], &["--release", "--strip"], &["--small", "--strip"]];
    let is_run = wine::runs_windows();
    if !is_run {
        skipped::skipped("runs of programs for Windows", "this system has no wine");
    }
    par_for(programs.len() * modes.len(), 1, |i| {
        let ((name, text, status, says), mode) = (programs[i / modes.len()], modes[i % modes.len()]);
        let (source, out) = (dir.join(format!("{name}-{i}.dream")), dir.join(format!("{name}-{i}.exe")));
        std::fs::write(&source, text).unwrap();
        let done = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "--no-cache", "--target=x86_64-windows"]).args(mode).arg(&source).arg("-o").arg(&out).output().unwrap();
        assert!(done.status.success(), "{name} {mode:?}\n{}", String::from_utf8_lossy(&done.stderr));
        let image = Image::read(std::fs::read(&out).unwrap());
        image.check_relocations();
        assert!(image.imports().iter().any(|(_, name)| name == "TerminateProcess"));
        if is_run {
            let ran = wine::ran(&mut wine::on_windows(&out));
            assert!(ran.status.code() == Some(status) && ran.stdout.is_empty() && String::from_utf8_lossy(&ran.stderr).starts_with(says), "{name} {mode:?}: {ran:?}");
        }
    });
}

#[test]
fn a_library_for_windows_may_lie_anywhere() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("library-for-windows");
    let source = dir.join("shapes.dream");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::copy(root().join("tests/foreign/library/shapes.dream"), &source).unwrap();
    par_for(3, 1, |i| {
        let mode = ["--debug", "--release", "--small"][i];
        let out = dir.join(format!("shapes{mode}.dll"));
        let done = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "--accept-assume", mode, "--target=x86_64-windows"]).arg(&source).arg("-o").arg(&out).output().unwrap();
        assert!(done.status.success(), "{mode}\n{}", String::from_utf8_lossy(&done.stderr));
        let image = Image::read(std::fs::read(&out).unwrap());
        let (is_library, may_move_far) = (0x2000, 0x60);
        assert!(image.half(0x56) & is_library != 0 && image.half(0x9e) & may_move_far == may_move_far);
        assert_eq!(u64::from_le_bytes(image.bytes[0x70..0x78].try_into().unwrap()), BASE_OF_LIBRARIES);
        let exports = image.exports();
        let code = image.section(".text");
        let is_code = |name: &str| exports.iter().find(|e| e.0 == name).map(|e| (code.1..code.1 + code.2).contains(&e.1));
        assert!(exports.is_sorted_by_key(|e| e.0), "{exports:?}");
        assert_eq!(["add", "visit", "moves", "last_row", "visits"].map(is_code), [Some(true), Some(true), Some(false), Some(false), None]);
        image.check_relocations();
        image.check_unwinding();
        assert!(std::fs::read(out.with_extension("lib")).unwrap().starts_with(b"!<arch>\n"));
    });
}

#[cfg(windows)]
#[test]
fn programs_are_made_and_run_wherever_a_folder_lies() {
    let start = Path::new(env!("CARGO_TARGET_TMPDIR")).join("odd places");
    let _ = std::fs::remove_dir_all(&start);
    std::fs::create_dir_all(&start).unwrap();
    let start = start.canonicalize().unwrap();
    for place in ["two words".into(), "ünï 日本 🎨".into(), "100% & ^x (1)".into(), ["a folder with a long name"; 12].join("\\")] {
        let folder = start.join(&place).join("app");
        std::fs::create_dir_all(folder.join("src")).unwrap();
        std::fs::write(folder.join("src/main.dream"), "fn main() needs Out { Out.println(\"here\") }\n\ntest \"one\" { expect 1 + 1 == 2 }\n").unwrap();
        let shown = dream_base::system::whole(&folder).unwrap();
        for (command, out, err) in [(&["run"][..], "here\n", ""), (&["run", "-O"], "here\n", ""), (&["test"], "", "1 passed, 0 failed\n")] {
            let ran = Command::new(env!("CARGO_BIN_EXE_dream")).args(command).arg(&shown).current_dir(&start).output().unwrap();
            assert!(ran.status.success() && ran.stdout == out.as_bytes() && ran.stderr == err.as_bytes(), "{command:?} in {place}: {ran:?}");
        }
    }
    const LONGEST_FOR_WHAT_PREPARES_THE_NEXT_BUILD_THERE: Duration = Duration::from_secs(600);
    let began = Instant::now();
    while let Err(e) = std::fs::remove_dir_all(&start) {
        assert!(began.elapsed() < LONGEST_FOR_WHAT_PREPARES_THE_NEXT_BUILD_THERE, "{e} {:?}", held_below(&start));
        std::thread::sleep(Duration::from_millis(20));
    }
}

#[cfg(windows)]
fn held_below(folder: &Path) -> Vec<String> {
    let inside = std::fs::read_dir(folder).into_iter().flatten().flatten().map(|e| e.path());
    inside.flat_map(|p| if p.is_dir() { held_below(&p) } else { vec![format!("{} is held by {:?}", p.display(), who_holds(&p))] }).collect()
}

#[cfg(windows)]
fn who_holds(file: &Path) -> Vec<String> {
    use std::os::windows::ffi::OsStrExt;
    use std::ptr::null;
    #[repr(C)]
    #[derive(Clone, Copy)]
    struct Holder {
        process: u32,
        since: [u32; 2],
        name: [u16; 256],
        service: [u16; 64],
        about: [u32; 4],
    }
    #[link(name = "rstrtmgr")]
    unsafe extern "system" {
        fn RmStartSession(session: *mut u32, flags: u32, key: *mut u16) -> u32;
        fn RmRegisterResources(session: u32, files: u32, names: *const *const u16, programs: u32, of_programs: *const u8, services: u32, of_services: *const u8) -> u32;
        fn RmGetList(session: u32, needed: *mut u32, count: *mut u32, found: *mut Holder, reasons: *mut u32) -> u32;
        fn RmEndSession(session: u32) -> u32;
    }
    const MOST: usize = 16;
    let name: Vec<u16> = file.as_os_str().encode_wide().chain([0]).collect();
    let (mut session, mut key, mut needed, mut count, mut reasons) = (0, [0; 33], 0, MOST as u32, 0);
    let mut found = [Holder { process: 0, since: [0; 2], name: [0; 256], service: [0; 64], about: [0; 4] }; MOST];
    let status = unsafe {
        let begun = RmStartSession(&mut session, 0, key.as_mut_ptr());
        if begun != 0 {
            return vec![format!("somebody, nobody tells who: error {begun}")];
        }
        let mut status = RmRegisterResources(session, 1, &name.as_ptr(), 0, null(), 0, null());
        if status == 0 {
            status = RmGetList(session, &mut needed, &mut count, found.as_mut_ptr(), &mut reasons);
        }
        RmEndSession(session);
        status
    };
    if status != 0 {
        return vec![format!("somebody, nobody tells who: error {status}")];
    }
    let text = |name: &[u16]| String::from_utf16_lossy(name.split(|c| *c == 0).next().unwrap());
    found[..count as usize].iter().map(|h| format!("{} {}", h.process, text(&h.name))).collect()
}

#[test]
#[cfg(windows)]
fn who_holds_a_file_is_told() {
    let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("held.txt");
    std::fs::write(&file, "").unwrap();
    assert_eq!(who_holds(&file), [""; 0]);
    let held = std::fs::File::open(&file).unwrap();
    let holders = who_holds(&file);
    assert!(holders.len() == 1 && holders[0].starts_with(&format!("{} ", std::process::id())), "{holders:?}");
    drop(held);
    assert_eq!(who_holds(&file), [""; 0]);
}

#[test]
#[cfg(windows)]
fn the_status_that_the_system_gives_is_handed_on_whole() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("statuses");
    std::fs::create_dir_all(&dir).unwrap();
    par_for(3, 1, |i| {
        let status = [256u32, 3000, 0xc000_013a][i];
        let source = dir.join(format!("leaves-{i}.dream"));
        std::fs::write(&source, format!("@trusted\n\nuse std.c.Foreign\n\nforeign \"kernel32\" {{\n    fn ExitProcess(status: u32)\n}}\n\nfn main()\n    needs Foreign\n{{\n    ExitProcess({status})\n}}\n")).unwrap();
        for command in [&["run", "--accept-assume"][..], &["run", "--accept-assume", "-O"]] {
            let done = Command::new(env!("CARGO_BIN_EXE_dream")).args(command).arg(&source).output().unwrap();
            assert_eq!(done.status.code(), Some(status as i32), "{command:?}: {done:?}");
        }
    });
}

#[test]
#[cfg(windows)]
fn the_compiler_takes_the_memory_it_touches_and_no_more() {
    use std::os::windows::io::AsRawHandle;
    const MOST: usize = 160 << 20;
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn K32GetProcessMemoryInfo(process: *mut std::ffi::c_void, counts: *mut [usize; 9], size: u32) -> i32;
    }
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("touched");
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("squares.dream");
    std::fs::write(&source, "fn main()\n    needs Out, Alloc\n{\n    var v: Vec<u64> = []\n    for i in 0..400000u64 { v.push(i * i) }\n    var sum = 0u64\n    for x in v { sum = sum +% x }\n    Out.println(\"{sum}\")\n}\n").unwrap();
    let std_is_made = Command::new(env!("CARGO_BIN_EXE_dream")).args(["check", "--no-cache"]).arg(&source).env("DREAM_WAITS_FOR_STD", "1").status().unwrap();
    assert!(std_is_made.success());
    for command in [&["run", "--interp"][..], &["run"], &["check"], &["build", "-O", "-o", "NUL"]] {
        let mut child = Command::new(env!("CARGO_BIN_EXE_dream")).args(command).arg("--no-cache").arg(&source).stdout(std::process::Stdio::piped()).spawn().unwrap();
        let mut said = String::new();
        std::io::Read::read_to_string(child.stdout.as_mut().unwrap(), &mut said).unwrap();
        assert!(child.wait().unwrap().success(), "{command:?}");
        assert_eq!(said, if command[0] == "run" { "21333253333400000\n" } else { "" }, "{command:?}");
        let mut counts = [0; 9];
        assert!(unsafe { K32GetProcessMemoryInfo(child.as_raw_handle().cast(), &mut counts, size_of_val(&counts) as u32) } != 0);
        assert!(counts[8] < MOST, "{command:?} had {} MB from the system", counts[8] >> 20);
    }
}

#[test]
#[cfg(windows)]
fn a_limit_of_work_leaves_time_to_a_program_that_waits() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("limits");
    std::fs::create_dir_all(&dir).unwrap();
    let wait = "@trusted\n\nuse std.sys\nuse std.time.seconds\n\nfn main()\n    needs Io\n    fails Cancelled\n{\n    sys.limit_work(1, LONGEST)\n    Io.sleep(seconds(3))?\n}\n";
    let work = "@trusted\n\nuse std.sys\n\nfn main() {\n    sys.limit_work(1, 40)\n    var n = 1u64\n    loop { n = n *% 3 }\n}\n";
    let (by_its_work, by_the_clock) = (0xc000_0044u32 as i32, 0xe000_000eu32 as i32);
    let cases = [("waits", wait.replace("LONGEST", "20"), 0), ("sleeps", wait.replace("LONGEST", "2"), by_the_clock), ("works", work.into(), by_its_work)];
    par_for(cases.len(), 1, |i| {
        let (name, text, status) = &cases[i];
        let (source, out) = (dir.join(format!("{name}.dream")), dir.join(format!("{name}.exe")));
        std::fs::write(&source, text).unwrap();
        let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "--accept-assume", "-o"]).args([&out, &source]).output().unwrap();
        assert!(built.status.success(), "{name}: {built:?}");
        assert_eq!(Command::new(&out).status().unwrap().code(), Some(*status), "{name}");
    });
}

#[test]
#[cfg(windows)]
fn a_file_that_another_program_reads_is_written_once_it_is_free() {
    use std::os::windows::fs::OpenOptionsExt;
    const MAY_BE_READ_AND_WRITTEN_BUT_NOT_REPLACED: u32 = 3;
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("held");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("a.dream");
    std::fs::write(&source, "fn  a( ){ }").unwrap();
    let held = std::fs::File::options().read(true).share_mode(MAY_BE_READ_AND_WRITTEN_BUT_NOT_REPLACED).open(&source).unwrap();
    let formats = || Command::new(env!("CARGO_BIN_EXE_dream")).arg("fmt").arg(&source).stderr(std::process::Stdio::piped()).spawn().unwrap();
    let refused = patient::output(formats());
    assert!(!refused.status.success() && String::from_utf8_lossy(&refused.stderr).contains("cannot write "), "{refused:?}");
    assert_eq!(std::fs::read_to_string(&source).unwrap(), "fn  a( ){ }");
    assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 1);
    let mut formats = formats();
    while std::fs::read_dir(&dir).unwrap().count() == 1 && formats.try_wait().unwrap().is_none() {}
    std::thread::sleep(std::time::Duration::from_millis(20));
    drop(held);
    let done = patient::output(formats);
    assert!(done.status.success(), "{done:?}");
    assert_eq!(std::fs::read_to_string(&source).unwrap(), "fn a() {}\n");
    assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 1);
}

#[cfg(windows)]
mod left_behind {
    use std::ffi::c_void;
    use std::os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle};
    use std::time::{Duration, Instant};

    const PROCESSES: u32 = 2;
    const MAY_BE_WAITED_FOR_AND_ASKED: u32 = 0x100000 | 0x1000;
    const STILL_RUNS: u32 = 258;
    const MOST_WORK: Duration = Duration::from_secs(600);
    const LONGEST_REST: Duration = Duration::from_secs(120);

    #[repr(C)]
    struct Entry {
        size: u32,
        uses: u32,
        id: u32,
        heap: usize,
        module: u32,
        threads: u32,
        parent: u32,
        priority: i32,
        flags: u32,
        name: [u16; 260],
    }
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn CreateToolhelp32Snapshot(what: u32, process: u32) -> *mut c_void;
        fn Process32FirstW(all: *mut c_void, entry: *mut Entry) -> i32;
        fn Process32NextW(all: *mut c_void, entry: *mut Entry) -> i32;
        fn OpenProcess(access: u32, is_inherited: i32, id: u32) -> *mut c_void;
        fn WaitForSingleObject(handle: *mut c_void, millis: u32) -> u32;
        fn GetProcessTimes(process: *mut c_void, began: *mut u64, ended: *mut u64, in_the_system: *mut u64, of_its_own: *mut u64) -> i32;
    }

    pub struct LeftBehind(Vec<OwnedHandle>);

    pub fn by(parent: u32) -> LeftBehind {
        let all = unsafe { OwnedHandle::from_raw_handle(CreateToolhelp32Snapshot(PROCESSES, 0).cast()) };
        let mut entry: Entry = unsafe { std::mem::zeroed() };
        entry.size = size_of::<Entry>() as u32;
        let mut left = vec![];
        let mut is_one = unsafe { Process32FirstW(all.as_raw_handle().cast(), &mut entry) };
        while is_one != 0 {
            if entry.parent == parent {
                let process = unsafe { OpenProcess(MAY_BE_WAITED_FOR_AND_ASKED, 0, entry.id) };
                if !process.is_null() {
                    left.push(unsafe { OwnedHandle::from_raw_handle(process.cast()) });
                }
            }
            is_one = unsafe { Process32NextW(all.as_raw_handle().cast(), &mut entry) };
        }
        LeftBehind(left)
    }

    impl LeftBehind {
        pub fn is_there(&self) -> bool {
            self.0.iter().any(|p| unsafe { WaitForSingleObject(p.as_raw_handle().cast(), 0) } == STILL_RUNS)
        }
        fn work(&self) -> Duration {
            let of = |p: &OwnedHandle| {
                let mut times = [0u64; 4];
                let [began, ended, in_the_system, of_its_own] = &mut times;
                unsafe { GetProcessTimes(p.as_raw_handle().cast(), began, ended, in_the_system, of_its_own) };
                times[2] + times[3]
            };
            Duration::from_nanos(100 * self.0.iter().map(of).sum::<u64>())
        }
        pub fn wait_until(&self, is_so: impl Fn() -> bool, or_else: &str) {
            let (mut worked, mut since) = (self.work(), Instant::now());
            while !is_so() {
                assert!(self.is_there() || is_so(), "{or_else}: it has ended");
                let now = self.work();
                if now != worked {
                    (worked, since) = (now, Instant::now());
                }
                assert!(worked < MOST_WORK && since.elapsed() < LONGEST_REST, "{or_else}: it has worked for {worked:?} and rested for {:?}", since.elapsed());
                std::thread::sleep(Duration::from_millis(1));
            }
        }
    }
}

#[test]
#[cfg(windows)]
fn what_a_build_leaves_behind_holds_no_file_of_its_caller() {
    use std::os::windows::fs::OpenOptionsExt;
    use std::os::windows::io::AsRawHandle;
    const IS_INHERITED: u32 = 1;
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn SetHandleInformation(handle: *mut std::ffi::c_void, what: u32, flags: u32) -> i32;
    }
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("left behind {}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (source, of_the_caller) = (dir.join("a.dream"), dir.join("held"));
    let alone = || std::fs::File::options().write(true).create(true).truncate(false).share_mode(0).open(&of_the_caller);
    std::fs::write(&source, "fn main() {}").unwrap();
    let turns = dir.join("dream").join("turns");
    std::fs::create_dir_all(&turns).unwrap();
    let taken = ["at-work-0", "at-work-1"].map(|name| std::fs::File::create(turns.join(name)).unwrap());
    taken.iter().for_each(|turn| turn.lock().unwrap());
    let held = alone().unwrap();
    assert!(unsafe { SetHandleInformation(held.as_raw_handle().cast(), IS_INHERITED, IS_INHERITED) } != 0);
    let dream = |args: &[&str]| {
        let mut build = Command::new(env!("CARGO_BIN_EXE_dream")).args(args).arg(&source).env("LOCALAPPDATA", &dir).env("DREAM_WAITS_FOR_STD", "1").env_remove("XDG_CACHE_HOME").spawn().unwrap();
        assert!(patient::status(&mut build).success());
        left_behind::by(build.id())
    };
    dream(&["check", "--no-cache"]);
    let left = dream(&["check"]);
    drop(held);
    left.wait_until(|| turns.join("in-line-0").exists(), "the build left nobody behind who waits for a turn");
    let is_free_at_once = alone().is_ok();
    left.wait_until(|| alone().is_ok(), "the one who waits for a turn holds a file of the caller of the build");
    assert!(is_free_at_once || left.is_there(), "the one who waits for a turn held a file of the caller of the build until it ended");
    drop(taken);
    left.wait_until(|| !left.is_there(), "the one who had to wait for a turn does not end");
    let _ = std::fs::remove_dir_all(&dir);
}
