#![cfg(any(target_os = "linux", target_os = "macos"))]

#[path = "common/foreign.rs"]
mod foreign;
#[path = "common/groups.rs"]
mod groups;
#[path = "common/page.rs"]
mod page;

use dream_base::par::par_map_large;
use foreign::{dream, folder, good, repository};
use std::path::Path;
use std::process::Command;

const EACH: u64 = 24;
const ON_A_PAGE: u64 = 8;

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |s| s.parse().unwrap())
}

fn of_this_system(text: &str) -> String {
    if cfg!(target_os = "macos") { text.replace("gpu.vulkan", "gpu.metal") } else { text.into() }
}

fn widths() -> &'static [&'static str] {
    if cfg!(target_os = "macos") { &["the card's"] } else { &["128", "256", "512"] }
}

#[test]
fn groups_do_on_a_card_what_they_do_on_a_processor() {
    let (first, count) = (setting("GROUPS_FIRST", 0), setting("GROUPS_COUNT", 4 * EACH));
    let all = par_map_large(count.div_ceil(EACH) as usize, |i| {
        let from = first + i as u64 * EACH;
        let dir = folder(&format!("groups-{from}"), &repository().join("tests/foreign/linux"));
        let near = i % 4 != 3;
        std::fs::write(dir.join("made.dream"), of_this_system(&groups::program(from, EACH.min(first + count - from), near))).unwrap();
        let mode: &[&str] = if i % 2 == 0 { &["-O"] } else { &[] };
        good(dream(&dir, &[&["build", "--accept-assume"], mode, &["made.dream", "-o", "program"]].concat()), &format!("groups from {from}"));
        let mut wrong = String::new();
        for width in widths() {
            let o = Command::new(dir.join("program")).current_dir(&dir).env("LP_NATIVE_VECTOR_WIDTH", width).output().unwrap();
            let said = String::from_utf8_lossy(&o.stdout).into_owned();
            if said.starts_with("skipped") {
                println!("{said}");
                return wrong;
            }
            if !said.is_empty() || !o.status.success() {
                wrong += &format!("{} bits, subgroups {near}, from {from}: {said}{}", width, String::from_utf8_lossy(&o.stderr));
            }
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
fn what_groups_sort_sum_transform_and_blur_is_right() {
    let dir = folder("groups-together", &repository().join("bench/shaders/together"));
    for file in std::fs::read_dir(&dir).unwrap().map(|f| f.unwrap().path()).filter(|f| f.extension().is_some_and(|e| e == "dream")) {
        let text = std::fs::read_to_string(&file).unwrap();
        std::fs::write(&file, of_this_system(&text)).unwrap();
    }
    let text = std::fs::read_to_string(dir.join("check.dream")).unwrap();
    let apart = text.replacen("    let gpu = Gpu.open()", "    shader.keeps_near(0, 0)\n    let gpu = Gpu.open()", 1);
    assert_ne!(text, apart);
    std::fs::write(dir.join("apart.dream"), format!("@trusted\n\nuse std.shader\n{apart}")).unwrap();
    if !cfg!(target_os = "macos") {
        good(dream(&dir, &["build", "--accept-assume", "table.dream", "-o", "table"]), "table");
    }
    for (mode, name) in [(&["-O"][..], "check"), (&[], "check"), (&["-O"], "apart")] {
        good(dream(&dir, &[&["build", "--accept-assume"], mode, &[&format!("{name}.dream"), "-o", name]].concat()), name);
        for width in widths() {
            let o = Command::new(dir.join(name)).env("LP_NATIVE_VECTOR_WIDTH", width).output().unwrap();
            let said = good(o, width);
            if said.starts_with("skipped") {
                return println!("{said}");
            }
            assert!(said.lines().count() == 23 && said.lines().all(|l| l.ends_with(": right")), "{name} {mode:?}, {width}: {said}");
        }
    }
}

#[test]
fn a_group_writes_nothing_where_its_starts_do_not_hold() {
    const HOW: [&str; 9] = ["right", "above", "below", "first", "last", "beyond", "wrapped", "same", "short"];
    let dir = folder("starts", &repository().join("tests/foreign/linux"));
    std::fs::write(dir.join("starts.dream"), of_this_system(include_str!("data/starts.dream"))).unwrap();
    good(dream(&dir, &["build", "-O", "--accept-assume", "starts.dream", "-o", "starts"]), "starts");
    let all: Vec<[&str; 3]> = HOW.iter().flat_map(|how| [("few", "near"), ("few", "apart"), ("many", "near"), ("many", "apart")].map(|(d, n)| [*how, d, n])).collect();
    let said = par_map_large(all.len(), |i| {
        let o = Command::new(dir.join("starts")).args(all[i]).env("NO_COLOR", "1").output().unwrap();
        (o.status.success(), String::from_utf8_lossy(&o.stdout).into_owned(), String::from_utf8_lossy(&o.stderr).into_owned())
    });
    for (way, (ended, out, err)) in all.iter().zip(said) {
        if out.starts_with("skipped") {
            return println!("{out}");
        }
        let line = if way[1] == "few" { "starts.dream:14: " } else { "starts.dream:21: " };
        let is_told = !ended && out.is_empty() && err.contains(line) && err.contains("`starts` does not hold");
        assert!(if way[0] == "right" { ended && out == "right\n" } else { is_told }, "{way:?}: {out}{err}");
    }
}

fn orders_of(built: &str) -> Vec<Vec<u16>> {
    let shaders = built.lines().filter_map(|l| l.strip_prefix("global ")?.split_once(" x03022307").map(|x| x.1));
    shaders.map(|hex| {
        let word = |k: usize| u32::from_str_radix(&hex[k * 8..][..8], 16).unwrap().swap_bytes();
        let (mut at, mut all) = (4, vec![]);
        while at * 8 < hex.trim_end().len() {
            all.push(word(at) as u16);
            at += (word(at) >> 16) as usize;
        }
        all
    }).collect()
}

#[test]
fn counters_that_one_lane_alone_raises_are_no_atomics() {
    const RAISED: u16 = 234;
    const VOTES: u16 = 339;
    let dir = folder("raised", &repository().join("tests/foreign/linux"));
    std::fs::write(dir.join("starts.dream"), include_str!("data/starts.dream")).unwrap();
    let built = good(dream(&dir, &["build", "-O", "--accept-assume", "--emit=ir", "--target=x86_64-linux", "starts.dream", "-o", "starts"]), "starts");
    let raised: Vec<usize> = orders_of(&built).into_iter().filter(|all| all.contains(&VOTES)).map(|all| all.iter().filter(|o| **o == RAISED).count()).collect();
    assert_eq!(raised.len(), 2, "{raised:?}");
    assert!(raised.contains(&0) && raised.contains(&8), "{raised:?}");
}

#[test]
fn groups_do_in_a_browser_what_they_do_on_a_processor() {
    let chrome = std::env::var("DREAM_CHROME").unwrap_or("google-chrome".into());
    if Command::new(&chrome).arg("--version").output().is_err() {
        return eprintln!("no {chrome} here, and DREAM_CHROME names no other");
    }
    let (first, count) = (setting("GROUPS_FIRST", 0), setting("GROUPS_COUNT", 6 * ON_A_PAGE));
    for i in 0..count.div_ceil(ON_A_PAGE) {
        let from = first + i * ON_A_PAGE;
        let dir = page::scratch(&format!("groups-{from}"));
        std::fs::write(dir.join("made.dream"), groups::page(from, ON_A_PAGE.min(first + count - from), i % 4 != 3)).unwrap();
        std::fs::copy(repository().join("tests/web/dream.toml"), dir.join("dream.toml")).unwrap();
        page::build(&dir.join("made.dream"), &dir.join("made.wasm"), if i % 2 == 0 { &["-O"] } else { &[] });
        std::fs::write(dir.join("index.html"), include_str!("../src/web/page.html").replace("NAME", "made")).unwrap();
        std::fs::write(dir.join("made.expect"), "done\n").unwrap();
        page::node("services.mjs", &[&dir, &dir.join("made.expect"), Path::new("done"), Path::new("600")]);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
