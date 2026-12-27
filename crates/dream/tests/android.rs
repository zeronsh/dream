#![cfg(any(all(target_os = "linux", target_arch = "x86_64"), all(target_os = "macos", target_arch = "aarch64")))]

#[path = "common/foreign.rs"]
mod shared;
#[path = "common/device.rs"]
mod device;

use dream_base::par::par_for;
use device::{Device, TARGETS};
use shared::*;
use std::path::{Path, PathBuf};

const MODES: [&[&str]; 3] = [&[], &["-O"], &["-O", "--small"]];
const PAGE: u64 = 16384;
const PROGRAMS: [&str; 10] = [
    "apps/dawk/main", "apps/dfd/main", "apps/dgrep/main", "apps/djq/main", "examples/archive/main", "examples/chess/main", "examples/get", "examples/kv/main", "examples/quorum/main", "examples/search/main",
];
const LOAD: u32 = 1;
const DYNAMIC: u32 = 2;
const INTERPRETER: u32 = 3;
const THREAD: u32 = 7;
const STACK: u32 = 0x6474_e551;
const READ_ONLY: u32 = 0x6474_e552;
const NEEDED: u64 = 1;
const NAMES: u64 = 5;
const TEXT_CHANGES: u64 = 22;
const RUNS_FIRST: u64 = 12;
const FLAGS: u64 = 30;
const HASHES: u64 = 0x6fff_fef5;
const FLAGS_MORE: u64 = 0x6fff_fffb;

struct Segment {
    kind: u32,
    flags: u32,
    offset: u64,
    address: u64,
    in_file: u64,
    size: u64,
    align: u64,
}

struct Image {
    bytes: Vec<u8>,
    segments: Vec<Segment>,
    dynamic: Vec<(u64, u64)>,
}

impl Image {
    fn read(path: &Path, machine: u16) -> Image {
        let bytes = std::fs::read(path).unwrap();
        assert!(bytes.starts_with(b"\x7fELF\x02\x01"));
        let mut image = Image { bytes, segments: vec![], dynamic: vec![] };
        assert_eq!([image.number(16, 2), image.number(18, 2)], [3, machine as u64]);
        for i in 0..image.number(56, 2) {
            let at = image.number(32, 8) + i * 56;
            let [offset, address, _, in_file, size, align] = std::array::from_fn(|k| image.number(at + 8 + k as u64 * 8, 8));
            image.segments.push(Segment { kind: image.number(at, 4) as u32, flags: image.number(at + 4, 4) as u32, offset, address, in_file, size, align });
        }
        let list = image.segment(DYNAMIC).offset;
        image.dynamic = (0..).map(|i| (image.number(list + i * 16, 8), image.number(list + i * 16 + 8, 8))).take_while(|e| e.0 != 0).collect();
        image
    }
    fn number(&self, at: u64, bytes: usize) -> u64 {
        let mut all = [0; 8];
        all[..bytes].copy_from_slice(&self.bytes[at as usize..at as usize + bytes]);
        u64::from_le_bytes(all)
    }
    fn found(&self, kind: u32) -> Option<&Segment> {
        self.segments.iter().find(|s| s.kind == kind)
    }
    fn segment(&self, kind: u32) -> &Segment {
        self.found(kind).unwrap_or_else(|| panic!("no segment {kind:#x}"))
    }
    fn text(&self, address: u64) -> &str {
        let s = self.segments.iter().find(|s| s.kind == LOAD && (s.address..s.address + s.in_file).contains(&address)).unwrap();
        std::str::from_utf8(self.bytes[(address - s.address + s.offset) as usize..].split(|b| *b == 0).next().unwrap()).unwrap()
    }
    fn entry(&self, tag: u64) -> Option<u64> {
        self.dynamic.iter().find(|e| e.0 == tag).map(|e| e.1)
    }
    fn needed(&self) -> Vec<&str> {
        let names = self.entry(NAMES).unwrap();
        self.dynamic.iter().filter(|e| e.0 == NEEDED).map(|e| self.text(names + e.1)).collect()
    }
    fn check(&self, what: &str) {
        let loads: Vec<&Segment> = self.segments.iter().filter(|s| s.kind == LOAD).collect();
        for (i, s) in loads.iter().enumerate() {
            assert!(s.align == PAGE && s.address % PAGE == s.offset % PAGE && s.in_file <= s.size, "{what}: segment {i}");
            assert_ne!(s.flags & 3, 3, "{what}: code that can be written");
            assert!(i == 0 || loads[i - 1].address + loads[i - 1].size <= s.address / PAGE * PAGE, "{what}: two segments share a page of 16 KB");
        }
        assert!(self.segment(STACK).flags & 1 == 0 && self.found(READ_ONLY).is_none_or(|s| (s.address + s.size) % PAGE == 0), "{what}");
        assert!(self.entry(TEXT_CHANGES).is_none() && self.entry(FLAGS).unwrap_or(0) & 4 == 0, "{what}: code would be changed when it is loaded");
        assert!(self.entry(HASHES).is_some(), "{what}: Android looks for names only in a table of hashes");
        assert!(self.needed().iter().all(|n| ["libc.so", "libdl.so", "libm.so", "liblog.so"].contains(n)), "{what}: {:?}", self.needed());
    }
}

fn place(name: &str, text: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("android").join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("a.dream"), text).unwrap();
    dir
}

#[test]
fn a_program_is_what_the_loader_of_android_takes() {
    let dir = place("programs", "");
    let jobs: Vec<_> = PROGRAMS.iter().flat_map(|p| TARGETS.iter().flat_map(move |t| MODES.iter().map(move |m| (*p, *t, *m)))).collect();
    par_for(jobs.len(), 4, |i| {
        let (program, (target, machine), mode) = jobs[i];
        let what = format!("{program} {target} {mode:?}");
        let out = dir.join(format!("p{i}"));
        good(dream(&repository(), &[&["build", target, &format!("{program}.dream"), "-o", out.to_str().unwrap()], mode].concat()), &what);
        let image = Image::read(&out, machine);
        image.check(&what);
        assert_eq!(image.text(image.segment(INTERPRETER).address), "/system/bin/linker64");
        assert_ne!(image.entry(FLAGS_MORE).unwrap() & 0x0800_0000, 0, "{what}: does not say that it is a program that lies anywhere");
        assert_eq!(image.segment(THREAD).align, 64, "{what}: bionic keeps the first words behind the thread pointer for itself");
    });
}

#[test]
fn a_library_is_what_the_loader_of_android_takes() {
    let dir = folder("library-of-android", &repository().join("tests/foreign/library"));
    for (target, machine) in TARGETS {
        for mode in MODES {
            let what = format!("{target} {mode:?}");
            good(dream(&dir, &[&["build", target, "--accept-assume", "shapes.dream", "-o", "libshapes.so"], mode].concat()), &what);
            let image = Image::read(&dir.join("libshapes.so"), machine);
            image.check(&what);
            assert!(image.found(INTERPRETER).is_none() && image.entry(FLAGS_MORE).unwrap_or(0) & 0x0800_0000 == 0, "{what}");
            assert_eq!(image.entry(RUNS_FIRST).is_some(), machine == 62, "{what}: only on x86-64 a library looks for its place when it is loaded");
            assert_eq!(image.found(THREAD).is_some(), machine == 183, "{what}: only on ARM a library asks the loader for its memory of a thread");
        }
    }
    let o = dream(&dir, &["build", TARGETS[0].0, "--accept-assume", "shapes.dream", "-o", "libshapes.a"]);
    assert!(!o.status.success());
}

const NEWER: &str = "@trusted\n\nuse std.c.Foreign\n\nforeign \"c\" {\n    fn getpid() -> i32\n    fn close_range(first: u32, last: u32, how: i32) -> i32\n}\n\nfn main()\n    needs Foreign\n{\n    CALL\n}\n";

#[test]
fn what_a_level_of_android_does_not_have_is_an_error_that_names_the_level() {
    let build = |name: &str, call: &str| dream(&place(name, &NEWER.replace("CALL", call)), &["build", TARGETS[1].0, "--accept-assume", "a.dream", "-o", "a"]);
    good(build("old", "getpid()"), "a function that every level has");
    let said = String::from_utf8(build("new", "close_range(9, 9, 0)").stderr).unwrap();
    assert!(["`close_range`", "since level 34", "level 29", "@optional"].iter().all(|w| said.contains(w)), "{said}");
    let none = NEWER.replace("CALL", "getpid()").replace("foreign \"c\"", "foreign \"crypto\"");
    let o = dream(&place("private", &none), &["build", TARGETS[1].0, "--accept-assume", "a.dream", "-o", "a"]);
    let said = String::from_utf8(o.stderr).unwrap();
    assert!(!o.status.success() && said.contains("Android has no library `crypto` that an app may use"), "{said}");
}

const REFUSED: &str = "@trusted\n\nuse std.c.Foreign\n\nforeign \"c\" {\n    fn setuid(user: u32) -> i32\n    fn sethostname(name: ptr<u8>?, len: usize) -> i32\n    fn clock_settime(clock: i32, time: ptr<i64>?) -> i32\n    fn getuid() -> u32\n}\n\npub foreign fn ask() -> i32\n    needs Foreign\n{\n    CALL\n}\n\nfn main()\n    needs Foreign\n{\n    ask()\n}\n";

#[test]
fn what_ends_an_app_is_an_error_that_names_it() {
    let cases = [("user", "setuid(0)", "another user", "`setuid`"), ("name", "sethostname(None, 0)", "changes the system", "`sethostname`"), ("clock", "clock_settime(0, None)", "sets the clock", "`clock_settime`")];
    for (name, call, what, how) in cases {
        let dir = place(name, &REFUSED.replace("CALL", call));
        for (target, _) in TARGETS {
            for mode in MODES {
                let o = dream(&dir, &[&["build", target, "--accept-assume", "a.dream", "-o", "liba.so"], mode].concat());
                let said = String::from_utf8_lossy(&o.stderr);
                assert!(!o.status.success() && ["a.dream:15:", "E0907", what, how].iter().all(|w| said.contains(w)), "{name} {target} {mode:?}: {said}");
            }
            good(dream(&dir, &["build", target, "--accept-assume", "a.dream", "-o", "a"]), "a program of the shell may ask");
        }
    }
    let dir = place("harmless", &REFUSED.replace("CALL", "getuid() as i32"));
    good(dream(&dir, &["build", TARGETS[0].0, "--accept-assume", "a.dream", "-o", "liba.so"]), "a question about the user");
}

const SAYS: &str = "fn half(n: i64) -> i64 {\n    if n % 2 == 1 { panic(\"{n} is odd\") }\n    n / 2\n}\n\nfn main(args: [str])\n    needs Out\n{\n    var n = args.len as i64 * 8\n    for _ in 0..5 {\n        Out.println(\"{n}\")\n        n = half(n)\n    }\n}\n";

#[test]
fn programs_run_on_a_device() {
    let Some(device) = Device::given("programs") else { return };
    let dir = place("says", SAYS);
    for (target, _) in device.runs() {
        for mode in MODES {
            good(dream(&dir, &[&["build", target, "a.dream", "-o", "a"], mode].concat()), target);
            device.send(&dir.join("a"));
            let said = device.shell(&format!("cd {}; NO_COLOR=1 ./a 2>&1; echo =$?", device.folder));
            assert!(said.contains("8\n4\n2\n1\n") && said.contains("1 is odd") && said.ends_with("=101\n"), "{target} {mode:?}: {said}");
        }
    }
}

#[test]
fn libraries_run_on_a_device() {
    let Some(device) = Device::given("library") else { return };
    let Ok(tools) = std::env::var("DREAM_NDK") else {
        return skipped("libraries on a device", "DREAM_NDK is not the folder with the clang of the NDK");
    };
    let dir = folder("library-on-a-device", &repository().join("tests/foreign/library"));
    for (target, machine) in device.runs() {
        for mode in &MODES[..2] {
            good(dream(&dir, &[&["build", target, "--accept-assume", "shapes.dream", "-o", "libshapes.so"], *mode].concat()), target);
            let clang = format!("{tools}/{}-linux-android29-clang", if machine == 62 { "x86_64" } else { "aarch64" });
            good(run(&clang, &["-I.", "use.c", "./libshapes.so", "-Wl,-rpath,$ORIGIN", "-o", "use"], &dir), "use.c");
            device.send(&dir.join("libshapes.so"));
            device.send(&dir.join("use"));
            let said = device.shell(&format!("cd {}; timeout 60 ./use 1 2>&1; echo =$?", device.folder));
            assert_eq!(said, "ok\n=0\n", "{target} {mode:?}");
        }
    }
}

#[test]
fn java_loads_a_library_on_a_device() {
    let Some(device) = Device::given("java") else { return };
    let Ok(tools) = std::env::var("DREAM_ANDROID_TOOLS") else {
        return skipped("Java on a device", "DREAM_ANDROID_TOOLS is not the folder with the d8 of the SDK");
    };
    let dir = folder("java-on-a-device", &repository().join("tests/foreign/android/host"));
    good(run("javac", &["--release", "11", "Host.java"], &dir), "Host.java");
    let classes: Vec<String> = std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().file_name().into_string().unwrap()).filter(|n| n.ends_with(".class")).collect();
    let classes: Vec<&str> = classes.iter().map(String::as_str).collect();
    good(run(&format!("{tools}/d8"), &[&["--min-api", "29", "--output", "host.jar"], &classes[..]].concat(), &dir), "d8");
    device.send(&dir.join("host.jar"));
    for (target, machine) in device.runs() {
        if machine != if device.shell("getprop ro.product.cpu.abi").contains("x86_64") { 62 } else { 183 } {
            continue;
        }
        for mode in MODES {
            good(dream(&dir, &[&["build", target, "--accept-assume", "native.dream", "-o", "libnative.so"], mode].concat()), target);
            device.send(&dir.join("libnative.so"));
            let said = device.shell(&format!("cd {0}; CLASSPATH=host.jar timeout 60 app_process {0} Host {0}/libnative.so 2>&1; echo =$?", device.folder));
            assert_eq!(said, "hello Ré 😀hello Ré 😀hello Ré 😀\n400 19800\n.\n=0\n", "{target} {mode:?}");
        }
    }
}
