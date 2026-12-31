#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

#[path = "common/foreign.rs"]
mod foreign;
#[allow(dead_code)]
#[path = "common/groups.rs"]
mod groups;

use dream_base::par::par_map_large;
use foreign::{as_wide_as, dream, folder, good, is_skipped, repository};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::LazyLock;

const PROGRAMS: [&str; 11] = ["groups", "shader_math", "shader_bytes", "shader_counts", "shader_trouble", "gpu_lives", "gpu_of_another", "gpu_quiet", "gpu_quiet_trouble", "gpu_turns", "places_from_below_nothing"];
const EACH: u64 = 24;

static CARD: LazyLock<PathBuf> = LazyLock::new(|| {
    let to = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("strict-card-{}", std::process::id()));
    std::fs::create_dir_all(&to).unwrap();
    let from = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/common/strict_card.rs");
    let args = ["--edition", "2024", "-O", "-A", "dead_code", "-C", "target-feature=-crt-static", "-C", "panic=abort", "--crate-type", "cdylib", from, "-o"];
    good(Command::new(std::env::var("RUSTC").unwrap_or("rustc".into())).args(args).arg(to.join("libvulkan.so.1")).output().expect("rustc runs"), "the strict card");
    to
});

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |s| s.parse().unwrap())
}

fn built(dir: &Path, file: &str, optimized: bool) {
    let mode: &[&str] = if optimized { &["-O"] } else { &[] };
    good(dream(dir, &[&["build", "--accept-assume"], mode, &[file, "-o", "program"]].concat()), file);
}

fn ran(dir: &Path, width: &str, optimized: bool, has_zeros: bool) -> (String, String, bool) {
    let mut program = as_wide_as(dir.join("program"), width);
    if !has_zeros {
        program.env("STRICT_CARD_WITHOUT_ZEROS", "1");
    }
    if !optimized {
        program.env("STRICT_CARD_WITHOUT_PUSHES", "1");
    }
    let o = program.current_dir(dir).env("LD_LIBRARY_PATH", &*CARD).output().unwrap();
    (String::from_utf8_lossy(&o.stdout).into_owned(), String::from_utf8_lossy(&o.stderr).into_owned(), o.status.success())
}

#[test]
fn programs_leave_nothing_open_on_a_card() {
    let wrong = par_map_large(PROGRAMS.len() * 2, |i| {
        let name = PROGRAMS[i / 2];
        let dir = folder(&format!("strict-{i}"), &repository().join("tests/foreign/linux"));
        built(&dir, &format!("{name}.dream"), i % 2 == 1);
        for has_zeros in [true, false] {
            let (said, wrong, good) = ran(&dir, "256", i % 2 == 1, has_zeros);
            if is_skipped(name, &said) {
                return String::new();
            }
            let expected = std::fs::read_to_string(dir.join(format!("{name}.expect"))).unwrap();
            let ends = std::fs::read_to_string(dir.join(format!("{name}.panic"))).map_or(good, |p| !good && wrong.contains(p.trim()));
            if said != expected || !ends {
                return format!("{name}, zeros beyond a picture {has_zeros}: {said}{wrong}");
            }
        }
        String::new()
    });
    let wrong: Vec<String> = wrong.into_iter().filter(|w| !w.is_empty()).collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn groups_leave_nothing_open_on_a_card() {
    let (first, count) = (setting("GROUPS_FIRST", 0), setting("GROUPS_COUNT", 4 * EACH));
    let wrong = par_map_large(count.div_ceil(EACH) as usize, |i| {
        let from = first + i as u64 * EACH;
        let dir = folder(&format!("strict-groups-{from}"), &repository().join("tests/foreign/linux"));
        let near = i % 4 != 3;
        std::fs::write(dir.join("made.dream"), groups::program(from, EACH.min(first + count - from), near, false)).unwrap();
        built(&dir, "made.dream", i % 2 == 0);
        for width in if near { &["128", "256", "512"][..] } else { &["256"] } {
            for has_zeros in [true, false] {
                let (said, wrong, good) = ran(&dir, width, i % 2 == 0, has_zeros);
                if !is_skipped("groups on a card", &said) && !(said.is_empty() && good) {
                    return format!("{width} bits, zeros beyond a picture {has_zeros}, groups from {from}: {said}{wrong}");
                }
            }
        }
        _ = std::fs::remove_dir_all(&dir);
        String::new()
    });
    let wrong: Vec<String> = wrong.into_iter().filter(|w| !w.is_empty()).collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
