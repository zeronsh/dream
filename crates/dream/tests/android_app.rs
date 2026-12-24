#![cfg(any(all(target_os = "linux", target_arch = "x86_64"), all(target_os = "macos", target_arch = "aarch64")))]

#[path = "common/device.rs"]
mod device;

use device::Device;
use std::cell::Cell;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

const PATIENCE: Duration = Duration::from_secs(40);
const ECHO: Duration = Duration::from_secs(4);
const ANIMATION: Duration = Duration::from_secs(1);
const SWALLOWED: usize = 4;
const PROGRAMS: [&str; 3] = ["java", "app", "picture"];
const FIRST: f64 = 80.0;
const HIGH: f64 = 40.0;

struct App<'a> {
    device: &'a Device,
    name: String,
    scale: f64,
    heard: Cell<usize>,
}

impl App<'_> {
    fn start<'a>(device: &'a Device, target: &str, source: &str) -> App<'a> {
        let from = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/foreign/android").join(source).with_extension("dream");
        let folder = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("android_app");
        std::fs::create_dir_all(&folder).unwrap();
        let package = folder.join(format!("{source}.apk"));
        let o = Command::new(env!("CARGO_BIN_EXE_dream"))
            .args(["build", "-O", "--accept-assume", target])
            .args([&from, Path::new("-o"), &package])
            .env("DREAM_ANDROID_KEY", folder.join("test.key"))
            .output()
            .unwrap();
        assert!(o.status.success(), "{target} {source}: {}", String::from_utf8_lossy(&o.stderr));
        let app = App { device, name: format!("dream.app.{source}"), scale: device.scale(), heard: Cell::new(0) };
        for one in PROGRAMS {
            device.adb(&["uninstall", &format!("dream.app.{one}")]);
        }
        let said = device.adb(&["install", "-r", package.to_str().unwrap()]);
        assert!(said.contains("Success"), "{target} {source}: {said}");
        device.adb(&["logcat", "-c"]);
        app.show();
        app
    }
    fn show(&self) {
        self.device.shell(&format!("am start -n {}/android.app.NativeActivity", self.name));
    }
    fn said(&self) -> Vec<String> {
        self.device.adb(&["logcat", "-d", "-s", "-v", "raw", "dream"]).lines().filter(|l| !l.starts_with("---")).map(String::from).collect()
    }
    fn hears(&self, done: &str, wanted: impl Fn(&str) -> bool, act: impl Fn()) -> String {
        self.heard.set(self.said().len());
        act();
        self.waits(done, wanted)
    }
    fn waits(&self, done: &str, wanted: impl Fn(&str) -> bool) -> String {
        let before = self.heard.get();
        let end = Instant::now() + PATIENCE;
        loop {
            let said = self.said();
            if let Some(at) = (before..said.len()).find(|i| wanted(&said[*i])) {
                self.heard.set(at + 1);
                return said[at].clone();
            }
            assert!(Instant::now() < end, "{done}: heard only {:#?}\n{}", &said[before.min(said.len())..], self.device.adb(&["logcat", "-d", "-t", "60", "-s", "DEBUG", "libc", "AndroidRuntime"]));
            std::thread::sleep(Duration::from_millis(150));
        }
    }
    fn tap(&self, x: f64, y: f64) {
        self.device.shell(&format!("input tap {} {}", (x * self.scale) as i64, (y * self.scale) as i64));
    }
    fn row(&self, row: usize) {
        let before = self.said().len();
        for _ in 0..SWALLOWED {
            self.tap(120.0, FIRST + HIGH * (row as f64 + 0.5));
            let end = Instant::now() + ECHO;
            while Instant::now() < end {
                if self.said().iter().skip(before).any(|l| l.starts_with("released ")) {
                    return;
                }
                std::thread::sleep(Duration::from_millis(100));
            }
        }
        panic!("the system swallows every touch of row {row}");
    }
    fn state(&self, done: &str, wanted: impl Fn(&str) -> bool, act: impl Fn()) -> String {
        self.hears(done, |l| l.starts_with("state ") && wanted(l), act)
    }
    fn has_focus(&self) -> String {
        self.waits("the focus", |l| l.starts_with("state ") && l.contains("focus true"))
    }
    fn is_covered_after(&self, act: impl Fn()) {
        let front = || self.device.shell("dumpsys window | grep mCurrentFocus");
        let before = front();
        act();
        let end = Instant::now() + PATIENCE;
        while [&before[..], "null"].iter().any(|w| front().contains(w)) {
            assert!(Instant::now() < end, "no window over {}", self.name);
            std::thread::sleep(Duration::from_millis(150));
        }
    }
    fn is_gone(&self) {
        let end = Instant::now() + PATIENCE;
        while !self.device.shell(&format!("pidof {}", self.name)).trim().is_empty() {
            assert!(Instant::now() < end, "{} still runs", self.name);
            std::thread::sleep(Duration::from_millis(150));
        }
        self.device.adb(&["uninstall", &self.name]);
    }
}

impl Device {
    fn scale(&self) -> f64 {
        self.shell("wm density").split_whitespace().last().unwrap().parse::<f64>().unwrap() / 160.0
    }
    fn press(&self, key: &str) {
        self.shell(&format!("input keyevent {key}"));
    }
    fn turn(&self, to: u32) {
        self.shell(&format!("settings put system accelerometer_rotation 0; settings put system user_rotation {to}"));
    }
    fn colors_at(&self, places: &[(f64, f64)]) -> Vec<[u8; 3]> {
        let o = Command::new("adb").args(["-s", &self.serial, "exec-out", "screencap"]).output().unwrap().stdout;
        let number = |at: usize| u32::from_le_bytes(o[at..at + 4].try_into().unwrap()) as usize;
        let (width, height) = (number(0), number(4));
        let head = o.len() - width * height * 4;
        places
            .iter()
            .map(|(x, y)| {
                let at = head + ((height as f64 * y) as usize * width + (width as f64 * x) as usize) * 4;
                [o[at], o[at + 1], o[at + 2]]
            })
            .collect()
    }
}

fn is_near(a: [u8; 3], b: [u8; 3]) -> bool {
    a.iter().zip(b).all(|(a, b)| a.abs_diff(b) < 24)
}

fn talks_to_java(device: &Device, target: &str) {
    let app = App::start(device, target, "java");
    app.waits("the end of the program", |l| l == "the end");
    let sorted = |all: &mut dyn Iterator<Item = String>| {
        let mut all: Vec<String> = all.collect();
        all.sort();
        all
    };
    assert_eq!(sorted(&mut app.said().into_iter()), sorted(&mut include_str!("../../../tests/foreign/android/java.expect").lines().map(String::from)), "{target}");
    app.is_gone();
}

fn hears_and_draws(device: &Device, target: &str) {
    device.shell("settings put secure immersive_mode_confirmations confirmed; cmd uimode night no");
    device.turn(0);
    let app = App::start(device, target, "app");
    let usual = app.waits("the first frame", |l| l.starts_with("frame true ") && !l.contains("0x0"));
    if !usual.contains("focus true") {
        app.has_focus();
    }
    let has_colors = |places: &[(f64, f64)]| {
        let end = Instant::now() + PATIENCE;
        loop {
            let seen = device.colors_at(places);
            if is_near(seen[0], [255, 32, 32]) && is_near(seen[1], [32, 64, 255]) {
                return;
            }
            assert!(Instant::now() < end, "{target}: the screen shows {seen:?}");
            std::thread::sleep(Duration::from_millis(200));
        }
    };
    let height = usual["frame true ".len()..].split([' ', 'x']).nth(1).unwrap().parse::<f64>().unwrap();
    has_colors(&[(0.5, (FIRST + HIGH * 2.5) / height), (0.5, (FIRST + HIGH * 3.5) / height)]);

    let covered = |line: &str| line.rsplit(' ').next().unwrap().parse::<f64>().unwrap();
    app.state("the keyboard", |l| covered(l) > 100.0, || app.row(0));
    app.hears("typed text", |l| l == "Text(\"q\")", || {
        device.shell("input text q");
    });
    app.hears("a key that edits", |l| l == "Edit { what: DeleteBack, selects: false }", || device.press("67"));
    app.state("no keyboard", |l| covered(l) < 100.0, || app.row(1));
    app.hears("the clipboard", |l| l == "clip from the app é😀", || app.row(2));
    app.is_covered_after(|| app.row(3));
    app.hears("the way out of the dialog", |l| l == "answer 2", || device.press("4"));
    app.has_focus();
    app.state("the menu", |l| l.contains("focus false"), || app.row(5));
    std::thread::sleep(ANIMATION);
    app.hears("the choice", |l| l == "Chosen(7)", || app.tap(100.0, 224.0));
    app.has_focus();
    app.state("a full screen", |l| l.contains("full true focus true") && l.ends_with(" 0"), || app.row(6));
    app.state("a turned screen", |l| l.contains("full true") && !l.contains(&format!("x{height} ")), || device.turn(1));
    std::thread::sleep(ANIMATION);
    app.state("a screen turned back", |l| l.contains(&format!("x{height} ")), || device.turn(0));
    std::thread::sleep(ANIMATION);
    app.state("the bars again", |l| l.contains("full false"), || app.row(7));
    if device.shell("cmd uimode night yes").contains("yes") {
        app.waits("the night", |l| l.contains("dark true"));
        app.state("the day", |l| l.contains("dark false"), || {
            device.shell("cmd uimode night no");
        });
    }
    app.state("the background", |l| l.contains("seen false"), || device.press("3"));
    app.state("the foreground", |l| l.contains("focus true seen true"), || app.show());
    has_colors(&[(0.5, (FIRST + HIGH * 2.5) / height), (0.5, (FIRST + HIGH * 3.5) / height)]);
    app.hears("the end", |l| l == "closed", || device.press("4"));
    app.is_gone();
}

fn draws_with_vulkan(device: &Device, target: &str) {
    let app = App::start(device, target, "picture");
    let said = app.waits("a picture", |l| l == "shown" || l.starts_with("this device"));
    if said == "shown" {
        let end = Instant::now() + PATIENCE;
        loop {
            let seen = device.colors_at(&[(0.5, 0.25), (0.25, 0.75), (0.75, 0.75)]);
            if is_near(seen[0], [255, 32, 16]) && is_near(seen[1], [16, 32, 255]) && is_near(seen[2], [0, 0, 0]) {
                break;
            }
            assert!(Instant::now() < end, "{target}: the screen shows {seen:?}");
            std::thread::sleep(Duration::from_millis(200));
        }
        device.press("4");
    }
    app.is_gone();
}

#[test]
fn an_app_runs_on_a_device() {
    let Some(device) = Device::given("app") else { return };
    device.shell("am broadcast -a android.intent.action.CLOSE_SYSTEM_DIALOGS; settings put global hide_error_dialogs 1");
    for (target, _) in device.runs() {
        talks_to_java(&device, target);
        hears_and_draws(&device, target);
        draws_with_vulkan(&device, target);
    }
}
