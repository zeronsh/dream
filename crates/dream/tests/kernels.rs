#![cfg(any(target_os = "linux", target_os = "macos"))]

#[path = "common/foreign.rs"]
mod foreign;
#[allow(dead_code)]
#[path = "common/groups.rs"]
mod groups;
#[allow(dead_code)]
#[path = "common/kernels.rs"]
mod kernels;
#[allow(dead_code)]
#[path = "common/page.rs"]
mod page;

use dream_base::par::par_map_large;
use foreign::{as_wide_as, dream, folder, good, is_skipped, on_a_card, repository};
use kernels::Place;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const EACH: u64 = 12;

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |s| s.parse().unwrap())
}

fn reference(dir: &Path, first: u64, count: u64) -> String {
    std::fs::write(dir.join("reference.dream"), kernels::program(first, count, Place::Reference, true)).unwrap();
    good(dream(dir, &["run", "--interp", "reference.dream"]), &format!("kernels from {first} in the interpreter"))
}

fn judge(o: Output, wanted: &str, what: &str) -> String {
    let said = String::from_utf8_lossy(&o.stdout).replace('\r', "");
    if o.status.success() && (said == wanted || is_skipped("kernels on a card", &said)) {
        return String::new();
    }
    let strange: Vec<&str> = said.lines().filter(|l| !wanted.lines().any(|w| w == *l)).collect();
    format!("{what}: {:?}\n{}\n{}\n", o.status, strange.join("\n"), String::from_utf8_lossy(&o.stderr))
}

fn on_windows(dir: &Path, direct3d: PathBuf, from: u64, count: u64, wanted: &str, mode: &[&str]) -> String {
    std::fs::write(dir.join("there.dream"), kernels::program(from, count, Place::System("gpu.direct"), true)).unwrap();
    good(dream(dir, &[&["build", "--accept-assume", "--target=x86_64-windows"], mode, &["there.dream", "-o", "there.exe"]].concat()), &format!("kernels from {from} for Windows"));
    for part in ["d3d12.dll", "d3d12core.dll"] {
        std::fs::copy(direct3d.join(part), dir.join(part)).unwrap();
    }
    let mut run = on_a_card("wine");
    run.current_dir(dir).arg("there.exe").env("WINEDEBUG", "-all").env("WINEDLLOVERRIDES", "d3d12,d3d12core=n;mscoree=;mshtml=").env("VKD3D_DEBUG", "none").env("VKD3D_SHADER_CACHE_PATH", "0");
    judge(run.output().unwrap(), wanted, &format!("Direct3D, from {from}"))
}

#[test]
fn kernels_do_on_a_card_what_they_do_in_the_interpreter() {
    let (first, count) = (setting("KERNELS_FIRST", 0), setting("KERNELS_COUNT", 8 * EACH));
    let package = if cfg!(target_os = "macos") { "gpu.metal" } else { "gpu.vulkan" };
    let widths: &[&str] = if cfg!(target_os = "macos") { &["the card's"] } else { &["128", "256"] };
    let all = par_map_large(count.div_ceil(EACH) as usize, |i| {
        let from = first + i as u64 * EACH;
        let count = EACH.min(first + count - from);
        let dir = folder(&format!("kernels-{from}"), &repository().join("tests/foreign/linux"));
        let mode: &[&str] = if i % 2 == 0 { &["-O"] } else { &[] };
        let wanted = reference(&dir, from, count);
        let near = i % 4 != 3;
        std::fs::write(dir.join("made.dream"), kernels::program(from, count, Place::System(package), near)).unwrap();
        good(dream(&dir, &[&["build", "--accept-assume"], mode, &["made.dream", "-o", "program"]].concat()), &format!("kernels from {from}"));
        let mut wrong = String::new();
        for width in widths {
            wrong += &judge(as_wide_as(dir.join("program"), width).current_dir(&dir).output().unwrap(), &wanted, &format!("{width} bits, subgroups {near}, from {from}"));
        }
        if let Some(direct3d) = std::env::var_os("DREAM_VKD3D") {
            wrong += &on_windows(&dir, direct3d.into(), from, count, &wanted, mode);
        }
        if wrong.is_empty() {
            _ = std::fs::remove_dir_all(&dir);
        }
        wrong
    });
    let wrong: Vec<String> = all.into_iter().filter(|w| !w.is_empty()).collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn kernels_do_in_a_browser_what_they_do_in_the_interpreter() {
    let chrome = std::env::var("DREAM_CHROME").unwrap_or("google-chrome".into());
    if Command::new(&chrome).arg("--version").output().is_err() {
        return foreign::skipped("kernels in a browser", &format!("there is no {chrome} here, and DREAM_CHROME names no other"));
    }
    let (first, count) = (setting("KERNELS_FIRST", 0), setting("KERNELS_COUNT", 3 * EACH));
    for i in 0..count.div_ceil(EACH) {
        let from = first + i * EACH;
        let count = EACH.min(first + count - from);
        let dir = page::scratch(&format!("kernels-{from}"));
        std::fs::copy(repository().join("tests/web/dream.toml"), dir.join("dream.toml")).unwrap();
        std::fs::write(dir.join("made.expect"), reference(&dir, from, count)).unwrap();
        std::fs::write(dir.join("made.dream"), kernels::program(from, count, Place::Page, i % 4 != 3)).unwrap();
        page::build(&dir.join("made.dream"), &dir.join("made.wasm"), if i % 2 == 0 { &["-O"] } else { &[] });
        std::fs::write(dir.join("index.html"), include_str!("../src/web/page.html").replace("NAME", "made")).unwrap();
        page::node("services.mjs", &[&dir, &dir.join("made.expect"), Path::new("done")]);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
