#![cfg(any(all(target_os = "linux", target_arch = "x86_64"), all(target_os = "macos", target_arch = "aarch64")))]

#[path = "common/foreign.rs"]
mod shared;

use shared::*;
use std::path::PathBuf;

const NO_MAC: &str = "this system is no Mac";

const TARGETS: [(&str, u32); 2] = [("--target=aarch64-ios", 2), ("--target=aarch64-ios-sim", 7)];
const MODES: [&[&str]; 2] = [&[], &["-O"]];
const COMMANDS: usize = 32;
const BUILT_FOR: u32 = 0x32;
const OLDEST: u32 = 17 << 16 | 4 << 8;

fn place(name: &str, text: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("ios").join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("a.dream"), text).unwrap();
    dir
}

fn word(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap())
}

fn command(bytes: &[u8], wanted: u32) -> usize {
    let mut at = COMMANDS;
    for _ in 0..word(bytes, 16) {
        if word(bytes, at) == wanted {
            return at;
        }
        at += word(bytes, at + 4) as usize;
    }
    panic!("the program has no command {wanted:#x}");
}

#[test]
fn a_program_says_for_which_system_it_is() {
    let dir = place("hello", "fn main()\n    needs Out\n{\n    Out.println(\"hello\")\n}\n");
    for (target, platform) in TARGETS {
        for mode in MODES {
            good(dream(&dir, &[&["build", target, "a.dream", "-o", "a"], mode].concat()), "the program");
            let bytes = std::fs::read(dir.join("a")).unwrap();
            let at = command(&bytes, BUILT_FOR);
            assert_eq!([word(&bytes, at + 8), word(&bytes, at + 12)], [platform, OLDEST]);
            if cfg!(target_os = "macos") {
                good(run("codesign", &["-v", "--strict", "a"], &dir), "codesign");
            } else {
                skipped("what codesign says of a program", NO_MAC);
            }
        }
    }
    let o = dream(&dir, &["run", TARGETS[1].0, "a.dream"]);
    assert!(!o.status.success() && String::from_utf8_lossy(&o.stderr).contains("do not run on this machine"));
}

fn versions(file: &std::path::Path) -> [u32; 4] {
    let bytes = std::fs::read(file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
    let at = command(&bytes, BUILT_FOR);
    let of = |i: usize| word(&bytes, at + i);
    [of(12) >> 16, of(12) >> 8 & 0xff, of(16) >> 16, of(16) >> 8 & 0xff]
}

#[test]
fn a_project_says_which_systems_and_sdk_its_programs_are_for() {
    const MAC: &str = "--target=aarch64-macos";
    let dir = place("versions", "fn main()\n    needs Out\n{\n    Out.println(\"hello\")\n}\n\ntest \"nothing\" {}\n");
    let runs = cfg!(target_os = "macos");
    let says = |text: &str| std::fs::write(dir.join("dream.toml"), format!("[program]\n{text}")).unwrap();
    let usual = {
        good(dream(&dir, &["build", MAC, "a.dream", "-o", "usual"]), "a program without a project");
        versions(&dir.join("usual"))
    };
    for (text, target, wanted) in [
        ("macos_sdk = \"26.0\"", MAC, [14, 4, 26, 0]),
        ("macos_sdk = \"26.4\"", MAC, [14, 4, 26, 4]),
        ("macos_oldest = \"15.2\"\nmacos_sdk = \"27.10\"", MAC, [15, 2, 27, 10]),
        ("macos_oldest = \"99.0\"", MAC, [99, 0, 99, 0]),
        ("ios_sdk = \"27.0\"", MAC, usual),
        ("ios_sdk = \"27.0\"", TARGETS[0].0, [17, 4, 27, 0]),
        ("ios_oldest = \"18.1\"", TARGETS[1].0, [18, 1, 26, 0]),
        ("ios_sdk = \"18.0\"\nmacos_oldest = \"15.0\"", TARGETS[0].0, [17, 4, 18, 0]),
    ] {
        says(text);
        for mode in MODES {
            for _ in 0..2 {
                good(dream(&dir, &[&["build", target, "a.dream", "-o", "a"], mode].concat()), text);
                assert_eq!(versions(&dir.join("a")), wanted, "{text} {target} {mode:?}");
            }
            if runs {
                good(run("codesign", &["-v", "--strict", "a"], &dir), "codesign");
            }
            if runs && target == MAC && wanted[0] == 14 {
                assert_eq!(good(run("./a", &[], &dir), text), "hello\n");
            }
        }
    }
    if !runs {
        skipped("whether programs with an SDK of their own are signed and run", NO_MAC);
    }

    says("macos_sdk = \"26.0\"");
    good(dream(&dir, &["test", MAC, "--no-run", "a.dream", "-o", "tests"]), "the tests");
    assert_eq!(versions(&dir.join("tests")), [14, 4, 26, 0]);

    says("ios_oldest = \"18.0\"\nios_sdk = \"26.2\"");
    good(dream(&dir, &APP), "the app");
    let shown = std::fs::read_to_string(dir.join("One.app/Info.plist")).unwrap().replace(['\n', '\t'], "");
    assert_eq!(versions(&dir.join("One.app/One")), [18, 0, 26, 2]);
    assert!(shown.contains("<key>MinimumOSVersion</key><string>18.0</string>") && shown.contains("<key>DTPlatformVersion</key><string>26.2</string>"), "{shown}");

    for (text, why) in [
        ("macos_sdk = \"26\"", "dream.toml:2: `macos_sdk` is a version of two numbers, as in `macos_sdk = \"26.0\"`"),
        ("macos_oldest = \"13.0\"", "`macos_oldest = \"13.0\"` is too old: a program of this compiler calls functions that macOS has since 14.4"),
        ("macos_sdk = \"26.0\"\nmacos_oldest = \"26.1\"", "dream.toml:3: `macos_oldest = \"26.1\"` is newer than `macos_sdk = \"26.0\"`"),
    ] {
        says(text);
        not_built(&dir, &["build", MAC, "a.dream", "-o", "a"], why);
    }
}

#[test]
fn members_take_the_versions_of_their_workspace_or_say_their_own() {
    let dir = place("members", "");
    std::fs::remove_file(dir.join("a.dream")).unwrap();
    let write = |file: &str, text: &str| {
        std::fs::create_dir_all(dir.join(file).parent().unwrap()).unwrap();
        std::fs::write(dir.join(file), text).unwrap();
    };
    write("dream.toml", "[workspace]\n[program]\nmacos_oldest = \"15.0\"\nmacos_sdk = \"26.0\"\n");
    for name in ["one", "two", "three"] {
        write(&format!("{name}/main.dream"), "fn main()\n    needs Out\n{\n    Out.println(\"hello\")\n}\n");
    }
    write("two/dream.toml", "[program]\nmacos_sdk = \"27.0\"\n");
    write("three/dream.toml", "[program]\nmacos_oldest = \"16.0\"\n");
    let build = ["build", "--target=aarch64-macos", "."];
    for _ in 0..2 {
        good(dream(&dir, &build), "all members");
        for (name, wanted) in [("one", [15, 0, 26, 0]), ("two", [15, 0, 27, 0]), ("three", [16, 0, 26, 0])] {
            assert_eq!(versions(&dir.join(".dream/build/aarch64-macos").join(name)), wanted, "{name}");
        }
    }
    good(dream(&dir.join("two"), &["build", "--target=aarch64-macos", "-o", "alone"]), "one member");
    assert_eq!(versions(&dir.join("two/alone")), [15, 0, 27, 0]);
    write("two/dream.toml", "[program]\nmacos_sdk = \"14.0\"\n");
    not_built(&dir, &build, "two/dream.toml: `macos_oldest = \"15.0\"` is newer than `macos_sdk = \"14.0\"`");
    not_built(&dir.join("two"), &["build", "--target=aarch64-macos", "-o", "alone"], "is newer than `macos_sdk = \"14.0\"`");
}

const CHILD: &str = "fn date() -> String\n    needs Proc, Alloc\n    fails IoError\n{\n    Proc.run([\"date\"])?.out\n}\n\nfn main()\n    needs Proc, Alloc, Out\n    fails IoError\n{\n    Out.println(date()?)\n}\n";
const FORK: &str = "@trusted\n\nuse std.c.Foreign\n\nforeign \"c\" {\n    fn fork() -> i32\n    fn mmap(at: ptr<u8>?, len: usize, how: i32, kind: i32, file: i32, from: i64) -> ptr<u8>?\n}\n\nfn main()\n    needs Foreign\n{\n    CALL\n}\n";

#[test]
fn what_an_app_must_not_do_is_an_error_that_names_it() {
    const NO_PROCESS: &str = "an app on iOS cannot start another process";
    const NO_CODE: &str = "no memory that can be executed";
    let forked = FORK.replace("CALL", "fork()");
    let mapped = FORK.replace("CALL", "mmap(None, 16384, 1 | 4, 0x1002, -1, 0)");
    let cases = [("child", CHILD, 5, NO_PROCESS, "Proc.run"), ("fork", &forked, 13, NO_PROCESS, "`fork`"), ("code", &mapped, 13, NO_CODE, "`mmap`")];
    for (name, text, line, what, how) in cases {
        let dir = place(name, text);
        for (target, _) in TARGETS {
            for args in [&["check"][..], &["build", "-o", "a"], &["build", "-O", "-o", "a"]] {
                let o = dream(&dir, &[args, &[target, "--accept-assume", "a.dream"]].concat());
                let said = String::from_utf8_lossy(&[o.stderr, o.stdout].concat()).into_owned();
                assert!(!o.status.success(), "{name} {args:?}");
                assert!([&format!("a.dream:{line}:"), "E0907", what, how].iter().all(|w| said.contains(*w)), "{name} {args:?}: {said}");
            }
        }
    }
    let harmless = FORK.replace("CALL", "mmap(None, 16384, 1 | 2, 0x1002, -1, 0)");
    good(dream(&place("data", &harmless), &["build", TARGETS[0].0, "--accept-assume", "a.dream", "-o", "a"]), "memory for data");
}

#[test]
fn what_is_only_for_other_systems_may_stand_behind_a_question() {
    let asked = CHILD.replace("    Proc.run", "    if on_ios() { return \"no date\".to_string() }\n    Proc.run");
    let dir = place("asked", &format!("use std.intrinsics.on_ios\n\n{asked}"));
    good(dream(&dir, &["build", TARGETS[0].0, "a.dream", "-o", "a"]), "a program with a question");
    good(dream(&dir, &["build", "a.dream", "-o", "b"]), "the same for this machine");
}

const HELLO: &str = "fn main()\n    needs Out\n{\n    Out.println(\"hello\")\n}\n";
const APP: [&str; 5] = ["build", TARGETS[1].0, "a.dream", "-o", "One.app"];

fn not_built(dir: &std::path::Path, args: &[&str], why: &str) {
    let o = dream(dir, args);
    let said = String::from_utf8_lossy(&o.stderr);
    assert!(!o.status.success() && said.contains(why), "{args:?}: {said}");
}

fn signed(dir: &std::path::Path, app: &str) {
    if cfg!(target_os = "macos") {
        good(run("codesign", &["-v", "--strict", app], dir), "codesign");
        good(run("plutil", &["-lint", &format!("{app}/Info.plist"), &format!("{app}/_CodeSignature/CodeResources")], dir), "plutil");
    } else {
        skipped("what codesign and plutil say of an app", NO_MAC);
    }
}

#[test]
fn an_app_is_a_signed_folder() {
    let dir = place("app", HELLO);
    let read = |file: &str| std::fs::read(dir.join("One.app").join(file)).unwrap();
    let shown = || String::from_utf8(read("Info.plist")).unwrap();
    for (target, platform) in [(TARGETS[0].0, "iPhoneOS"), (TARGETS[1].0, "iPhoneSimulator")] {
        good(dream(&dir, &["build", target, "a.dream", "-o", "One.app"]), "the app");
        signed(&dir, "One.app");
        assert!(shown().contains(platform) && shown().contains("<string>dream.app.One</string>") && !shown().contains("CFBundleIcons"));
    }
    let first = read("One");
    std::fs::remove_dir_all(dir.join("One.app")).unwrap();
    good(dream(&dir, &APP), "the app again");
    assert!(first == read("One"));

    std::fs::copy(repository().join("examples/marbles/icon.png"), dir.join("icon.png")).unwrap();
    std::fs::write(dir.join("Info.plist"), "<plist version=\"1.0\"><dict><key>CFBundleIdentifier</key><string>a.b-c</string><key>NSCameraUsageDescription</key><string>Pictures &amp; films</string></dict></plist>").unwrap();
    std::fs::write(dir.join("One.app/levels.txt"), "1 2 3").unwrap();
    good(dream(&dir, &APP), "the app with more");
    signed(&dir, "One.app");
    assert!(shown().contains("a.b-c") && !shown().contains("dream.app.One") && shown().contains("Pictures &amp; films") && shown().contains("CFBundleIcons~ipad"));
    let sealed = String::from_utf8(read("_CodeSignature/CodeResources")).unwrap();
    assert!(sealed.contains("<key>AppIcon.png</key>") && sealed.contains("<key>levels.txt</key>") && !sealed.contains("<key>One</key>"));
    assert!(read("One").windows(5).any(|w| w == b"a.b-c"));

    for (text, why) in [
        ("bplist00", "is no property list of XML"),
        ("<plist><dict><key>CFBundleIdentifier</key><string>a b</string></dict></plist>", "may have only letters"),
        ("<plist><dict><key>CFBundleExecutable</key><string>Two</string></dict></plist>", "has to be `One`"),
    ] {
        std::fs::write(dir.join("Info.plist"), text).unwrap();
        not_built(&dir, &APP, why);
    }
    std::fs::remove_file(dir.join("Info.plist")).unwrap();
    std::fs::write(dir.join("icon.png"), "GIF").unwrap();
    not_built(&dir, &APP, "has to be a PNG of 1024 by 1024");
    std::fs::remove_file(dir.join("icon.png")).unwrap();
    good(dream(&dir, &APP), "the app without an icon");
    assert!(!dir.join("One.app/AppIcon.png").exists());
    not_built(&dir, &["build", "a.dream", "-o", "One.app"], "would be a bundle");
}

#[test]
fn the_marbles_roll() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("ios").join("marbles");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for entry in std::fs::read_dir(repository().join("examples/marbles")).unwrap().flatten().filter(|e| e.path().is_file()) {
        std::fs::copy(entry.path(), dir.join(entry.file_name())).unwrap();
    }
    for module in ["world.dream", "bells.dream"] {
        good(dream(&dir, &["test", module]), module);
    }
    if cfg!(target_os = "macos") && ["iphoneos", "iphonesimulator"].iter().all(|kit| run("xcrun", &["--sdk", kit, "--show-sdk-path"], &dir).status.success()) {
        for (target, mode) in [(TARGETS[0].0, "-O"), (TARGETS[1].0, "--strip")] {
            good(dream(&dir, &["build", target, mode, "main.dream", "-o", "Marbles.app"]), "the app");
            signed(&dir, "Marbles.app");
        }
    } else {
        skipped("the app of examples/marbles", "this system has no SDK of iOS");
    }
}
