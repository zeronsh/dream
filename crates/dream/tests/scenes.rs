#![cfg(target_os = "linux")]

#[path = "common/foreign.rs"]
mod foreign;
#[allow(dead_code)]
#[path = "common/groups.rs"]
mod groups;
#[allow(dead_code)]
#[path = "common/kernels.rs"]
mod kernels;
#[path = "common/scenes.rs"]
mod scenes;

use dream_base::par::par_map_large;
use foreign::{as_wide_as, dream, folder, good, is_skipped, on_a_card, repository};
use std::path::{Path, PathBuf};
use std::process::Output;

const EACH: u64 = 8;
const WIDTHS: [&str; 2] = ["256", "128"];

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |s| s.parse().unwrap())
}

fn lavapipe() -> Option<PathBuf> {
    let all = ["/usr/share/vulkan/icd.d", "/etc/vulkan/icd.d"].iter().filter_map(|p| std::fs::read_dir(p).ok()).flatten().flatten().map(|e| e.path());
    all.filter(|p| p.file_name().is_some_and(|n| n.to_string_lossy().starts_with("lvp_icd"))).min()
}

fn judge(o: Output, scenes: u64, what: &str) -> String {
    let said = String::from_utf8_lossy(&o.stdout).replace('\r', "");
    let right = said.lines().filter(|l| l.contains(": 0 wrong, ")).count() as u64;
    if o.status.success() && !said.contains("Validation Error") && (right == scenes || is_skipped("scenes on a card", &said)) {
        return String::new();
    }
    let strange: Vec<&str> = said.lines().filter(|l| !l.contains(": 0 wrong, ")).collect();
    format!("{what}: {:?}, {right} of {scenes} scenes are right\n{}\n{}\n", o.status, strange.join("\n"), String::from_utf8_lossy(&o.stderr))
}

fn on_windows(dir: &Path, lavapipe: &Path, direct3d: &Path, from: u64, count: u64, mode: &[&str]) -> String {
    std::fs::write(dir.join("there.dream"), scenes::program(from, count, "gpu.direct")).unwrap();
    good(dream(dir, &[&["build", "--accept-assume", "--target=x86_64-windows"], mode, &["there.dream", "-o", "there.exe"]].concat()), &format!("scenes from {from} for Windows"));
    for part in ["d3d12.dll", "d3d12core.dll"] {
        std::fs::copy(direct3d.join(part), dir.join(part)).unwrap();
    }
    let mut run = on_a_card("wine");
    run.current_dir(dir).arg("there.exe").env("VK_DRIVER_FILES", lavapipe).env("WINEDEBUG", "-all").env("WINEDLLOVERRIDES", "d3d12,d3d12core=n;mscoree=;mshtml=").env("VKD3D_DEBUG", "none").env("VKD3D_SHADER_CACHE_PATH", "0");
    judge(run.output().unwrap(), count, &format!("Direct3D, from {from}"))
}

#[test]
fn scenes_are_drawn_as_the_processor_works_them_out() {
    let (first, count) = (setting("SCENES_FIRST", 0), setting("SCENES_COUNT", 8 * EACH));
    let Some(lavapipe) = lavapipe() else {
        return foreign::skipped("scenes on a card", "random scenes are drawn by lavapipe alone, and it is not here");
    };
    let validates = Path::new("/usr/share/vulkan/explicit_layer.d/VkLayer_khronos_validation.json").exists();
    let all = par_map_large(count.div_ceil(EACH) as usize, |i| {
        let from = first + i as u64 * EACH;
        let count = EACH.min(first + count - from);
        let dir = folder(&format!("scenes-{from}"), &repository().join("tests/foreign/linux"));
        let mode: &[&str] = if i % 2 == 0 { &["-O"] } else { &[] };
        std::fs::write(dir.join("made.dream"), scenes::program(from, count, "gpu.vulkan")).unwrap();
        good(dream(&dir, &[&["build", "--accept-assume"], mode, &["made.dream", "-o", "program"]].concat()), &format!("scenes from {from}"));
        let mut run = as_wide_as(dir.join("program"), WIDTHS[i / 2 % 2]);
        run.env("VK_DRIVER_FILES", &lavapipe).current_dir(&dir);
        if validates {
            run.env("VK_INSTANCE_LAYERS", "VK_LAYER_KHRONOS_validation");
        }
        let mut wrong = judge(run.output().unwrap(), count, &format!("scenes from {from}, {mode:?}"));
        if let Some(direct3d) = std::env::var_os("DREAM_VKD3D") {
            wrong += &on_windows(&dir, &lavapipe, Path::new(&direct3d), from, count, mode);
        }
        if wrong.is_empty() && std::env::var_os("SCENES_KEPT").is_none() {
            _ = std::fs::remove_dir_all(&dir);
        }
        wrong
    });
    let wrong: Vec<String> = all.into_iter().filter(|w| !w.is_empty()).collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
