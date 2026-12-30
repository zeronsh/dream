#![cfg(target_os = "linux")]

#[path = "common/foreign.rs"]
mod shared;

#[allow(dead_code)]
#[path = "common/groups.rs"]
mod groups;

#[path = "common/loops.rs"]
mod loops;

#[allow(dead_code)]
#[path = "common/stand_in.rs"]
mod stand_in;

use dream_base::par::par_map;
use shared::{dream, folder, good, on_a_card, repository};
use stand_in::StandIn;
use std::path::Path;
use std::process::Command;

const PROGRAMS: usize = 6;
const ONCE_WRONG: [usize; 2] = [1010, 1020];
const LOOPS: usize = 24;

fn number(name: &str, or: usize) -> usize {
    std::env::var(name).map_or(or, |t| t.parse().unwrap())
}

fn seeds() -> Vec<usize> {
    let (from, count) = (number("LOOPS_FROM", 1), number("LOOPS_MANY", PROGRAMS));
    (from..from + count).chain(ONCE_WRONG).collect()
}

#[test]
fn loops_of_runs_give_what_each_run_alone_gives() {
    if !Path::new("/usr/include/vulkan/vk_layer.h").exists() {
        return shared::skipped("what the runs of a loop wait for", "the headers of Vulkan are not here");
    }
    let layer = folder("loops-of-runs-layer", &repository().join("crates/dream/tests/data/waits"));
    good(Command::new("cc").args(["-O1", "-shared", "-fPIC", "-o"]).arg(layer.join("libwaits.so")).arg(layer.join("waits.c")).output().unwrap(), "waits.c");
    let seeds = seeds();
    par_map(seeds.len(), 4, |i| {
        let seed = seeds[i];
        let dir = folder(&format!("loops-of-runs-{i}"), &repository().join("crates/dream/tests/data/loops_of_runs"));
        std::fs::copy(repository().join("tests/foreign/linux/dream.toml"), dir.join("dream.toml")).unwrap();
        std::fs::write(dir.join("loops.dream"), loops::program(seed as u64, LOOPS)).unwrap();
        good(dream(&dir, &["build", "-O", "--accept-assume", "loops.dream", "-o", "program"]), &format!("seed {seed}"));
        let told = dir.join("told");
        let o = on_a_card(dir.join("program")).current_dir(&dir).env("VK_ADD_LAYER_PATH", &layer).env("VK_INSTANCE_LAYERS", "VK_LAYER_DREAM_waits").env("WAITS", &told).output().unwrap();
        let (said, wrong) = (String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
        if shared::is_skipped("loops of runs", &said) {
            return;
        }
        let text = std::fs::read_to_string(&told).unwrap_or_default();
        assert!(o.status.success() && said == "alike\n" && text.ends_with(", 0 missing\n"), "seed {seed}: {text}{said}{wrong}");
        println!("seed {seed}: {}", text.trim());
    });
}

#[test]
fn only_loops_whose_turns_are_alike_are_taken() {
    let dir = folder("loops-of-runs-taken", &repository().join("crates/dream/tests/data/loops_of_runs"));
    std::fs::copy(repository().join("tests/foreign/linux/dream.toml"), dir.join("dream.toml")).unwrap();
    let made = dream(&dir, &["build", "--no-cache", "--accept-assume", "--emit=ir", "taken.dream", "-o", "program"]);
    let text = String::from_utf8_lossy(&made.stdout).into_owned();
    good(made, "taken.dream");
    let (mut within, mut all, mut taken) = ("", vec![], vec![]);
    for line in text.lines() {
        if let Some(name) = line.strip_prefix("func @").map(|l| l.trim_start_matches('"')).and_then(|l| l.strip_prefix("taken.")) {
            within = name.split(['(', '<']).next().unwrap();
            all.push(within);
        } else if line.starts_with("func ") {
            within = "";
        } else if within != "" && line.contains("Work.learns<") && taken.last() != Some(&within) {
            taken.push(within);
        }
    }
    let wanted: Vec<&str> = all.iter().copied().filter(|n| n.starts_with("taken_")).collect();
    assert!(wanted.len() == 5 && all.iter().filter(|n| n.starts_with("left_")).count() == 21, "{all:?}");
    assert_eq!(taken, wanted, "loops whose turns are alike");
    let o = on_a_card(dir.join("program")).current_dir(&dir).output().unwrap();
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
}

#[test]
fn loops_of_runs_ask_metal_and_direct3d_for_the_same() {
    let seeds = seeds();
    for host in ["metal", "direct"] {
        let Some(card) = StandIn::of(host, "loops") else { return };
        par_map(seeds.len(), 4, |i| {
            let seed = seeds[i];
            let text = loops::program(seed as u64, LOOPS).replace("gpu.vulkan", &format!("gpu.{host}")).replace("by > 1000 && here == 4294967295", "by == 2000");
            let name = format!("loops{i}");
            std::fs::write(card.dir.join(format!("{name}.dream")), text).unwrap();
            card.build(&name, &name);
            let o = card.command(&name).output().unwrap();
            let (said, wrong) = (String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
            assert!(o.status.success() && said == "alike\n", "{host}, seed {seed}: {said}{wrong}");
        });
    }
}

#[test]
fn a_kernel_that_reads_more_of_the_same_values_is_told_them_again() {
    let text = std::fs::read_to_string(repository().join("crates/dream/tests/data/loops_of_runs/parts_of_values.dream")).unwrap();
    for host in ["metal", "direct"] {
        let Some(card) = StandIn::of(host, "parts-of-values") else { return };
        std::fs::write(card.dir.join("parts.dream"), text.replace("gpu.vulkan", &format!("gpu.{host}"))).unwrap();
        card.build("parts", "parts");
        let o = card.command("parts").output().unwrap();
        let (said, wrong) = (String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
        assert!(o.status.success() && said == "alike\n", "{host}: {said}{wrong}");
    }
}

#[test]
fn a_kernel_that_runs_at_six_places_is_asked_for_in_each() {
    let text = std::fs::read_to_string(repository().join("crates/dream/tests/data/loops_of_runs/six_places.dream")).unwrap();
    for (host, target) in [("vulkan", "x86_64-linux"), ("direct", "x86_64-windows")] {
        let dir = folder(&format!("six-places-{host}"), &repository().join("tests/foreign/linux"));
        std::fs::write(dir.join("six_places.dream"), text.replace("gpu.vulkan", &format!("gpu.{host}"))).unwrap();
        let made = dream(&dir, &["build", "-O", "--no-cache", "--accept-assume", "--emit=asm", "--target", target, "six_places.dream"]);
        let asm = String::from_utf8_lossy(&made.stdout).into_owned();
        good(made, host);
        let apart: Vec<&str> = asm.lines().filter(|l| ["Work.run<", ".is_on_card<", "Run<G>.first"].iter().any(|f| l.contains(f))).collect();
        assert!(asm.contains("Work.goes<") && apart.is_empty(), "{host}: {apart:#?}");
    }
}
