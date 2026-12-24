#![cfg(any(all(target_os = "linux", target_arch = "x86_64"), all(target_os = "macos", target_arch = "aarch64")))]

#[path = "common/foreign.rs"]
mod shared;

use shared::{good, repository, skipped};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const TARGETS: [(&str, &str); 2] = [("--target=x86_64-android", "x86_64"), ("--target=aarch64-android", "arm64-v8a")];
const PAGE: usize = 16384;
const ANDROID: &str = "xmlns:android=\"http://schemas.android.com/apk/res/android\"";
const HELLO: &str = "use ui.window.{Screen, ScreenError}\n\nfn main()\n    needs Screen, Out\n    fails ScreenError\n{\n    let window = Screen.open()?\n    Out.println(\"hello\")\n    Screen.close(move window)\n}\n";

fn place(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("apk").join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("a.dream"), HELLO).unwrap();
    std::fs::write(dir.join("dream.toml"), "[dependencies]\nui = \"0.1.0\"\n").unwrap();
    dir
}

fn dream(dir: &Path, args: &[&str]) -> Output {
    let key = dir.join("folder/of/keys/one.key");
    Command::new(env!("CARGO_BIN_EXE_dream")).args(args).current_dir(dir).env("NO_COLOR", "1").env("DREAM_DIAGNOSTICS", "text").env("DREAM_ANDROID_KEY", key).output().unwrap()
}

struct Entry {
    name: String,
    at: usize,
    size: usize,
}

struct Package {
    bytes: Vec<u8>,
    entries: Vec<Entry>,
}

impl Package {
    fn read(path: &Path) -> Package {
        let bytes = std::fs::read(path).unwrap();
        let number = |at: usize, n: usize| bytes[at..at + n].iter().rev().fold(0, |all, b| all << 8 | *b as usize);
        let end = bytes.len() - 22;
        assert_eq!(number(end, 4), 0x0605_4b50);
        let list = number(end + 16, 4);
        assert_eq!(&bytes[list - 16..list], b"APK Sig Block 42");
        assert_eq!(number(list - 24, 8), number(list - 24 - number(list - 24, 8) + 16, 8));
        let mut at = list;
        let mut entries = vec![];
        for _ in 0..number(end + 10, 2) {
            assert_eq!((number(at, 4), number(at + 10, 2), number(at + 20, 4)), (0x0201_4b50, 0, number(at + 24, 4)));
            let (letters, more, local) = (number(at + 28, 2), number(at + 30, 2) + number(at + 32, 2), number(at + 42, 4));
            let name = String::from_utf8(bytes[at + 46..at + 46 + letters].to_vec()).unwrap();
            let start = local + 30 + number(local + 26, 2) + number(local + 28, 2);
            entries.push(Entry { name, at: start, size: number(at + 24, 4) });
            at += 46 + letters + more;
        }
        assert_eq!(at, end);
        Package { bytes, entries }
    }
    fn names(&self) -> Vec<&str> {
        self.entries.iter().map(|e| e.name.as_str()).collect()
    }
    fn file(&self, name: &str) -> &[u8] {
        let e = self.entries.iter().find(|e| e.name == name).unwrap_or_else(|| panic!("the package has no {name}, only {:?}", self.names()));
        &self.bytes[e.at..e.at + e.size]
    }
}

fn tool(name: &str) -> Option<PathBuf> {
    let Some(folder) = std::env::var_os("DREAM_ANDROID_TOOLS") else {
        skipped(name, "DREAM_ANDROID_TOOLS is not the folder with the build tools of Android");
        return None;
    };
    Some(PathBuf::from(folder).join(name))
}

fn told(name: &str, args: &[&str], dir: &Path) -> Option<String> {
    let o = Command::new(tool(name)?).args(args).current_dir(dir).output().unwrap();
    let said = String::from_utf8_lossy(&[&o.stdout[..], &o.stderr].concat()).into_owned();
    assert!(o.status.success(), "{name} {args:?}: {said}");
    Some(said)
}

fn agreed(dir: &Path) {
    told("zipalign", &["-c", "-P", "16", "4", "One.apk"], dir);
    if let Some(said) = told("apksigner", &["verify", "-v", "--min-sdk-version", "29", "One.apk"], dir) {
        assert!(said.contains("Verified using v2 scheme (APK Signature Scheme v2): true") && !said.contains("WARNING"), "{said}");
    }
}

#[test]
fn an_app_is_a_signed_package() {
    let dir = place("app");
    for (target, machine) in TARGETS {
        for mode in ["--debug", "-O"] {
            good(dream(&dir, &["build", target, mode, "a.dream", "-o", "One.apk"]), "the app");
            let p = Package::read(&dir.join("One.apk"));
            let program = format!("lib/{machine}/libmain.so");
            assert_eq!(p.names(), ["AndroidManifest.xml", &program]);
            assert!(p.entries.iter().all(|e| e.at % 4 == 0) && p.entries[1].at % PAGE == 0);
            assert!(p.file(&program).starts_with(b"\x7fELF"));
            agreed(&dir);
            if let Some(said) = told("aapt2", &["dump", "badging", "One.apk"], &dir) {
                for wanted in ["package: name='dream.app.one' versionCode='1' versionName='1.0'", "minSdkVersion:'29'", "targetSdkVersion:'36'", "application: label='One'", "launchable-activity: name='android.app.NativeActivity'", &format!("native-code: '{machine}'")] {
                    assert!(said.contains(wanted), "{wanted}: {said}");
                }
                assert_eq!(said.contains("application-debuggable"), mode == "--debug");
            }
        }
    }
    let first = std::fs::read(dir.join("One.apk")).unwrap();
    std::fs::remove_file(dir.join("One.apk")).unwrap();
    good(dream(&dir, &["build", TARGETS[1].0, "-O", "a.dream", "-o", "One.apk"]), "the app again");
    assert!(first == std::fs::read(dir.join("One.apk")).unwrap(), "the same program is packed in the same way");
}

#[test]
fn a_manifest_and_an_icon_of_its_own_go_into_the_package() {
    let dir = place("more");
    std::fs::copy(repository().join("examples/marbles/icon.png"), dir.join("icon.png")).unwrap();
    let own = format!("<manifest {ANDROID} package=\"org.example.two\" android:versionCode=\"12\"><uses-permission android:name=\"android.permission.VIBRATE\"/><application android:label=\"Two &amp; a half\"/></manifest>");
    std::fs::write(dir.join("AndroidManifest.xml"), own).unwrap();
    let build = ["build", TARGETS[0].0, "-O", "a.dream", "-o", "One.apk"];
    good(dream(&dir, &build), "the app with more");
    let p = Package::read(&dir.join("One.apk"));
    assert_eq!(p.names(), ["AndroidManifest.xml", "resources.arsc", "res/icon.xml", "res/front.xml", "res/picture.png", "lib/x86_64/libmain.so"]);
    assert!(p.file("res/picture.png") == std::fs::read(dir.join("icon.png")).unwrap());
    agreed(&dir);
    if let Some(said) = told("aapt2", &["dump", "badging", "One.apk"], &dir) {
        for wanted in ["name='org.example.two' versionCode='12'", "uses-permission: name='android.permission.VIBRATE'", "application: label='Two & a half' icon='res/icon.xml'"] {
            assert!(said.contains(wanted), "{wanted}: {said}");
        }
    }

    let manifest = |inside: &str| format!("<manifest {ANDROID} {inside}</manifest>");
    for (text, why) in [
        ("<manifest", "AndroidManifest.xml"),
        ("<plist/>", "has to be `<manifest>`"),
        (&manifest("package=\"one\">"), "two or more words"),
        (&manifest("><uses-sdk android:minSdkVersion=\"24\"/>"), "from level 29 on"),
        (&manifest("><application android:labell=\"x\"/>"), "labell"),
    ] {
        std::fs::write(dir.join("AndroidManifest.xml"), text).unwrap();
        let o = dream(&dir, &build);
        let said = String::from_utf8_lossy(&o.stderr);
        assert!(!o.status.success() && said.contains(why), "{text}: {said}");
    }
    std::fs::remove_file(dir.join("AndroidManifest.xml")).unwrap();
    std::fs::write(dir.join("icon.png"), "GIF").unwrap();
    let said = String::from_utf8(dream(&dir, &build).stderr).unwrap();
    assert!(said.contains("has to be a PNG that is as wide as high"), "{said}");
}

#[test]
fn what_makes_no_app_is_an_error() {
    let dir = place("none");
    let refused = |args: &[&str], why: &str| {
        let o = dream(&dir, args);
        let said = String::from_utf8_lossy(&o.stderr);
        assert!(!o.status.success() && said.contains(why), "{args:?}: {said}");
    };
    refused(&["build", "a.dream", "-o", "One.apk"], "would be a package of Android");
    std::fs::create_dir_all(dir.join("folder/of/keys")).unwrap();
    std::fs::write(dir.join("folder/of/keys/one.key"), "0").unwrap();
    refused(&["build", TARGETS[0].0, "a.dream", "-o", "One.apk"], "holds no key");
}
