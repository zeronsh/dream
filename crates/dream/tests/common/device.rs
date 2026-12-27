#![allow(dead_code)]
use std::path::Path;
use std::process::Command;

#[path = "skipped.rs"]
mod told;

pub const TARGETS: [(&str, u16); 2] = [("--target=x86_64-android", 62), ("--target=aarch64-android", 183)];

pub struct Device {
    pub serial: String,
    pub folder: String,
}

impl Device {
    pub fn given(name: &str) -> Option<Device> {
        let Ok(serial) = std::env::var("DREAM_ANDROID") else {
            told::skipped("programs on a device", "DREAM_ANDROID does not name a device that `adb devices` lists");
            return None;
        };
        let device = Device { serial, folder: format!("/data/local/tmp/dream-{name}") };
        device.shell(&format!("rm -rf {0}; mkdir -p {0}", device.folder));
        Some(device)
    }
    pub fn adb(&self, args: &[&str]) -> String {
        let o = Command::new("adb").args(["-s", &self.serial]).args(args).output().expect("adb is needed");
        String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned()
    }
    pub fn shell(&self, line: &str) -> String {
        self.adb(&["shell", line])
    }
    pub fn runs(&self) -> Vec<(&'static str, u16)> {
        let known = self.shell("getprop ro.product.cpu.abilist64");
        TARGETS.into_iter().filter(|t| known.contains(if t.1 == 62 { "x86_64" } else { "arm64-v8a" })).collect()
    }
    pub fn send(&self, path: &Path) {
        self.adb(&["push", path.to_str().unwrap(), &self.folder]);
        self.shell(&format!("chmod 755 {}/{}", self.folder, path.file_name().unwrap().to_str().unwrap()));
    }
}
