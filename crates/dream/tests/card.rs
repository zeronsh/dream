#![cfg(any(target_os = "linux", target_os = "freebsd", target_os = "macos"))]

#[path = "common/foreign.rs"]
mod shared;

#[cfg(target_os = "linux")]
#[path = "common/stand_in.rs"]
mod stand_in;

use dream_base::par::par_map;
use shared::{dream, folder, good, on_a_card, repository};
#[cfg(target_os = "linux")]
use stand_in::StandIn;
use std::process::Command;

const PROGRAMS: [&str; 70] = ["half_numbers", "half_numbers_drawn", "groups_that_ask_what_they_scanned", "a_loop_fails_at_its_first_run", "a_loop_fails_behind_an_empty_run", "a_loop_fails_by_a_value", "runs_of_a_loop", "runs_handed_on", "kernels_ready_again", "groups_beside_the_end", "draws_of_two_lists_in_turn", "draws_that_change_every_place", "draws_that_change_what_nobody_reads", "scenes_that_make_lists", "draws_like_the_last", "runs_like_the_last", "runs_like_those_alone", "kernels_in_turn", "draws_with_a_buffer_of_another", "draws_with_a_picture_of_another_kind", "draws_with_what_is_drawn_into", "groups_that_sort", "cells_of_a_grid", "pictures_of_other_sizes", "groups_left_apart", "groups_that_add_far", "groups_that_move_items", "groups_that_vote", "a_place_written_by_one_run", "places_from_a_list", "a_question_joins_its_phase", "a_walk_stops", "a_card_beside_what_owns_memory", "least_of_atomics", "gpu_memory", "groups_that_know_early", "copies_without_places", "pictures_many", "gpu_rooms", "gpu_pictures", "gpu_turns", "gpu_quiet", "gpu_quiet_trouble", "shaders", "gpu_lives", "gpu_of_another", "gpu_closed", "shader_math", "shader_bytes", "shader_counts", "shader_trouble", "shader_trouble_vertex", "shader_trouble_fragment", "groups", "gpu_frames", "gpu_meshes", "shader_trouble_requires", "gpu_lists", "group_trouble", "group_trouble_scan", "places_never_written", "gpu_surfaces", "gpu_surfaces_wrong", "seats_of_cells", "rows_of_groups", "painted_by_kernels", "draws_of_many_meshes", "readings_of_a_list", "places_from_below_nothing", "reads_beyond_pictures"];

#[test]
fn every_program_for_a_card_is_run_by_a_test() {
    let named = |file: &str| std::fs::read_to_string(repository().join("crates/dream/tests").join(file)).unwrap();
    let tests = ["card.rs", "screens.rs", "foreign.rs"].map(named).concat();
    let files = std::fs::read_dir(repository().join("tests/foreign/linux")).unwrap().map(|e| e.unwrap().path());
    let all: Vec<String> = files.filter(|p| p.extension().is_some_and(|x| x == "expect")).map(|p| p.file_stem().unwrap().to_str().unwrap().to_string()).collect();
    let left: Vec<&String> = all.iter().filter(|n| !tests.contains(&format!("\"{n}\"")) && !tests.contains(&format!("{n}.dream\"")) && !tests.contains(&format!("{n}.expect\""))).collect();
    assert!(all.len() > 40 && left.is_empty(), "no test runs {left:?}");
}

#[test]
fn functions_run_on_a_card() {
    let validates = std::path::Path::new("/usr/share/vulkan/explicit_layer.d/VkLayer_khronos_validation.json").exists();
    if !validates && !cfg!(target_os = "macos") {
        shared::skipped("the validation of what programs ask of Vulkan", "the layer VK_LAYER_KHRONOS_validation is not here (the package vulkan-validationlayers has it)");
    }
    par_map(PROGRAMS.len() * 2, 3, |i| {
        let (name, optimized) = (PROGRAMS[i % PROGRAMS.len()], i >= PROGRAMS.len());
        if cfg!(target_os = "macos") && optimized && ["shader_trouble_vertex", "shader_trouble_fragment"].contains(&name) {
            return shared::skipped(&format!("{name} with -O"), "Metal tells of such a mistake in debug builds only");
        }
        let dir = folder(&format!("card-{i}"), &repository().join("tests/foreign/linux"));
        let file = format!("{name}.dream");
        if cfg!(target_os = "macos") {
            let text = std::fs::read_to_string(dir.join(&file)).unwrap();
            std::fs::write(dir.join(&file), text.replace("gpu.vulkan", "gpu.metal")).unwrap();
        }
        let mode: &[&str] = if optimized { &["-O"] } else { &[] };
        good(dream(&dir, &[&["build", "--accept-assume"], mode, &[&file, "-o", "program"]].concat()), &file);
        let mut run = on_a_card(dir.join("program"));
        run.current_dir(&dir);
        if validates {
            run.env("VK_INSTANCE_LAYERS", "VK_LAYER_KHRONOS_validation").env("VK_LAYER_VALIDATE_SYNC", "1");
        }
        let o = run.output().unwrap();
        let said = String::from_utf8_lossy(&o.stdout).into_owned();
        if shared::is_skipped(name, &said) {
            return;
        }
        let wrong = String::from_utf8_lossy(&o.stderr);
        assert_eq!(said, std::fs::read_to_string(dir.join(format!("{name}.expect"))).unwrap(), "{name}: {}\n{wrong}", o.status);
        match std::fs::read_to_string(dir.join(format!("{name}.panic"))) {
            Ok(panic) => assert!(!o.status.success() && wrong.lines().any(|l| l.contains(panic.trim())), "{name}: {wrong}"),
            Err(_) => assert!(o.status.success(), "{name}: {wrong}"),
        }
    });
}

#[test]
fn programs_for_windows_carry_the_code_their_host_takes() {
    let dir = folder("card-windows", &repository().join("tests/foreign/linux"));
    let has = |bytes: &[u8], what: &[u8]| bytes.windows(what.len()).any(|w| w == what);
    let vulkan = std::fs::read_to_string(dir.join("shaders.dream")).unwrap();
    let direct = std::fs::read_to_string(repository().join("tests/foreign/windows/direct.dream")).unwrap();
    for (text, is_spirv) in [(&vulkan, true), (&direct, false), (&vulkan, true)] {
        std::fs::write(dir.join("turn.dream"), text).unwrap();
        good(dream(&dir, &["build", "--accept-assume", "--target=x86_64-windows", "turn.dream", "-o", "turn.exe"]), "turn.dream");
        let made = std::fs::read(dir.join("turn.exe")).unwrap();
        assert_eq!((has(&made, &0x0723_0203u32.to_le_bytes()) && !has(&made, b"DXBC"), has(&made, b"DXBC")), (is_spirv, !is_spirv));
    }
}

#[test]
#[cfg(target_os = "linux")]
fn kernels_wait_for_what_others_wrote() {
    if !std::path::Path::new("/usr/include/vulkan/vk_layer.h").exists() {
        return shared::skipped("what kernels wait for", "the headers of Vulkan are not here");
    }
    let layer = folder("card-waits", &repository().join("crates/dream/tests/data/waits"));
    good(Command::new("cc").args(["-O1", "-shared", "-fPIC", "-o"]).arg(layer.join("libwaits.so")).arg(layer.join("waits.c")).output().unwrap(), "waits.c");
    let validates = std::path::Path::new("/usr/share/vulkan/explicit_layer.d/VkLayer_khronos_validation.json").exists();
    let programs = ["kernels_in_any_order", "runs_like_those_alone", "runs_like_the_last", "kernels_ready_again", "kernels_in_turn", "draws_like_the_last", "gpu_meshes", "painted_by_kernels", "readings_of_a_list", "gpu_lists"];
    par_map(programs.len(), 4, |i| {
        let name = programs[i];
        let dir = folder(&format!("card-waits-{i}"), &repository().join("tests/foreign/linux"));
        good(dream(&dir, &["build", "-O", "--accept-assume", &format!("{name}.dream"), "-o", "program"]), name);
        let wanted = std::fs::read_to_string(dir.join(format!("{name}.expect"))).unwrap();
        let told = dir.join("told");
        let o = on_a_card(dir.join("program")).current_dir(&dir).env("VK_ADD_LAYER_PATH", &layer).env("VK_INSTANCE_LAYERS", "VK_LAYER_DREAM_waits").env("WAITS", &told).output().unwrap();
        let (said, wrong) = (String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
        if shared::is_skipped(name, &said) {
            return;
        }
        let text = std::fs::read_to_string(&told).unwrap_or_default();
        assert!(o.status.success() && said == wanted && text.ends_with(", 0 missing\n") && !text.starts_with("0 runs"), "{name}: {text}{said}{wrong}");
        assert!(name != "kernels_in_turn" || text == "1500 runs, 0 copies, 1500 waits, 0 missing\n", "{name}: {text}");
        if ["kernels_in_any_order", "kernels_ready_again"].contains(&name) {
            let o = on_a_card(dir.join("program")).current_dir(&dir).env("VK_ADD_LAYER_PATH", &layer).env("VK_INSTANCE_LAYERS", "VK_LAYER_DREAM_waits").env("WAITS_BY_SETS", "1").env("WAITS", dir.join("told-by-sets")).output().unwrap();
            assert!(o.status.success() && String::from_utf8_lossy(&o.stdout) == wanted, "{name} without places that are pushed: {}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
        }
        if validates && name == "kernels_in_any_order" {
            let o = on_a_card(dir.join("program")).current_dir(&dir).env("VK_INSTANCE_LAYERS", "VK_LAYER_KHRONOS_validation").env("VK_LAYER_VALIDATE_SYNC", "1").output().unwrap();
            assert!(o.status.success() && String::from_utf8_lossy(&o.stdout) == wanted, "{name}: {}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
        }
    });
}

#[test]
#[cfg(target_os = "linux")]
fn samplers_are_pushed_before_they_are_used() {
    if !std::path::Path::new("/usr/include/vulkan/vk_layer.h").exists() {
        return shared::skipped("samplers", "the headers of Vulkan are not here");
    }
    let dir = folder("card-samplers", &repository().join("tests/foreign/linux"));
    let hand = repository().join("bench/frames/hand");
    std::fs::copy(hand.join("measure.json"), dir.join("measure.json")).unwrap();
    good(Command::new("cc").args(["-O1", "-shared", "-fPIC", "-o"]).arg(dir.join("libmeasure.so")).arg(hand.join("measure.c")).arg("-lpthread").output().unwrap(), "measure.c");
    for name in ["shaders", "gpu_frames", "gpu_meshes"] {
        good(dream(&dir, &["build", "--accept-assume", &format!("{name}.dream"), "-o", "program"]), name);
        let told = dir.join(format!("{name}.told"));
        let mut run = on_a_card(dir.join("program"));
        run.current_dir(&dir).env("VK_ADD_LAYER_PATH", &dir).env("VK_INSTANCE_LAYERS", "VK_LAYER_DREAM_measure").env("MEASURE", &told).env("MEASURE_COUNTS", "1");
        let said = good(run.output().unwrap(), name);
        if shared::is_skipped(name, &said) {
            return;
        }
        let text = std::fs::read_to_string(&told).unwrap();
        assert!(text.contains("\"unpushed_samplers\":0}"), "{name}: {text}");
    }
}

#[test]
#[cfg(not(target_os = "macos"))]
fn more_groups_than_a_card_starts_are_refused() {
    let dir = folder("card-too-many-groups", &repository().join("tests/foreign/linux"));
    let wanted = |kind: &str| std::fs::read_to_string(dir.join(format!("too_many_groups.{kind}"))).unwrap();
    good(dream(&dir, &["build", "--accept-assume", "too_many_groups.dream", "-o", "program"]), "too_many_groups.dream");
    let o = on_a_card(dir.join("program")).current_dir(&dir).output().unwrap();
    let (said, wrong) = (String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
    if shared::is_skipped("too_many_groups", &said) {
        return;
    }
    assert!(said == wanted("expect") && !o.status.success() && wrong.contains(wanted("panic").trim()), "{said}{wrong}");
}

#[test]
fn a_large_kernel_refuses_what_is_too_short() {
    let dir = folder("card-large", &repository().join("tests/foreign/linux"));
    let file = "a_large_kernel_asks_once.dream";
    let own = if cfg!(target_os = "macos") { "gpu.metal" } else if cfg!(windows) { "gpu.direct" } else { "gpu.vulkan" };
    let text = std::fs::read_to_string(dir.join(file)).unwrap();
    std::fs::write(dir.join(file), text.replace("gpu.vulkan", own)).unwrap();
    good(dream(&dir, &["build", "-O", "--accept-assume", file, "-o", "program"]), file);
    for (given, wanted) in [
        ("3 0 3072 766 3072", Ok("3072 of 3072")),
        ("3 5 3077 766 3072", Ok("3072 of 3072")),
        ("0 0 0 0 0", Ok("0 of 0")),
        ("3 0 3071 766 3072", Err(":44: index out of bounds")),
        ("3 5 3076 766 3072", Err(":44: index out of bounds")),
        ("3 0 2048 766 3072", Err(":44: index out of bounds")),
        ("1 0 0 766 1024", Err(":44: index out of bounds")),
        ("3 0 3072 765 3072", Err(":26: index out of bounds")),
        ("1 0 1024 0 1024", Err(":24: index out of bounds")),
        ("3 0 3072 766 3071", Err(":48: `put` requires")),
        ("1 4294967295 1024 766 1024", Err(":44: integer overflow")),
    ] {
        let o = on_a_card(dir.join("program")).args(given.split(' ')).current_dir(&dir).output().unwrap();
        let (said, wrong) = (String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
        if shared::is_skipped(file, &said) {
            return;
        }
        match wanted {
            Ok(all) => assert!(o.status.success() && said.trim() == all, "{given}: {said}{wrong}"),
            Err(why) => assert!(!o.status.success() && wrong.contains(why) && said.is_empty(), "{given}: {said}{wrong}"),
        }
    }
}

const A_LIST_OF_PLACES: &str = "use std.c.Foreign
use std.shader
use std.shader.Spot
use gpu.HOST.{Buffer, Pass, Work}

@ordered
struct Light { place: [f32; 3], reach: f32 }

pub struct LightAt {
    at: u32
    invariant at < 256
}

@shader.kernel(8, 8)
fn lit(at: Spot, all: [[LightAt; 32]], lights: [[Light; 256]]) -> [f32; 4] {
    if all.len == 0 || lights.len == 0 { return [0.0; 4] }
    var sum = 0.0f32
    for near in all[0] { sum += lights[0][near.at as usize].reach }
    [sum, 0.0, 0.0, 1.0]
}

fn main() needs Out { Out.println(\"{lit.code().troubles}\") }
";

#[test]
fn a_shader_by_hand_gets_no_buffer_whose_items_have_an_invariant() {
    let dir = folder("card-by-hand", &repository().join("tests/foreign/linux"));
    for (host, target) in [("vulkan", "x86_64-linux"), ("metal", "aarch64-macos"), ("direct", "x86_64-windows")] {
        for (by, of, is_taken) in [("Work", "u32", true), ("Work", "LightAt", false), ("Pass", "u32", true), ("Pass", "LightAt", false)] {
            let given = format!("\nfn given(mut work: {by}, some: Buffer<{of}>) needs Foreign {{ work.give_buffer(0, some) }}\n");
            std::fs::write(dir.join("by_hand.dream"), A_LIST_OF_PLACES.replace("HOST", host) + &given).unwrap();
            let o = dream(&dir, &["check", &format!("--target={target}"), "by_hand.dream"]);
            let said = String::from_utf8_lossy(&o.stderr).into_owned() + &String::from_utf8_lossy(&o.stdout);
            assert_eq!(o.status.success(), is_taken, "{host}, {by}, {of}: {said}");
            assert!(is_taken || said.contains("`LightAt` does not implement `Plain`"), "{host}: {said}");
        }
    }
}

#[test]
#[cfg(target_os = "linux")]
fn a_place_that_keeps_its_invariant_is_read_without_a_check() {
    let dir = folder("card-place-of-a-list", &repository().join("tests/foreign/linux"));
    let text = A_LIST_OF_PLACES.replace("HOST", "vulkan").replace("use gpu.vulkan.{Buffer, Pass, Work}\n", "").replace("use std.c.Foreign\n", "");
    let checks = |text: &str| {
        std::fs::write(dir.join("place.dream"), text).unwrap();
        good(dream(&dir, &["build", "-O", "--accept-assume", "place.dream", "-o", "program"]), "place.dream");
        good(Command::new(dir.join("program")).output().unwrap(), "place.dream").matches("index out of bounds").count()
    };
    assert_eq!(checks(&text), 0);
    assert_eq!(checks(&text.replace("invariant at < 256", "invariant at < 257")), 1);
}

#[test]
fn programs_for_a_card_compile_for_a_mac() {
    let dir = folder("card-of-a-mac", &repository().join("tests/foreign/linux"));
    par_map(PROGRAMS.len(), 3, |i| {
        let (file, on_mac) = (format!("{}.dream", PROGRAMS[i]), format!("{}_on_a_mac.dream", PROGRAMS[i]));
        let text = std::fs::read_to_string(dir.join(&file)).unwrap();
        std::fs::write(dir.join(&on_mac), text.replace("gpu.vulkan", "gpu.metal")).unwrap();
        good(dream(&dir, &["build", "--accept-assume", "--target=aarch64-macos", &on_mac, "-o", PROGRAMS[i]]), &on_mac);
    });
}

#[test]
fn groups_for_direct3d_use_its_waves() {
    let dir = folder("card-waves", &repository().join("tests/foreign/linux"));
    let text = std::fs::read_to_string(dir.join("groups.dream")).unwrap();
    std::fs::write(dir.join("waves.dream"), text.replace("gpu.vulkan", "gpu.direct")).unwrap();
    good(dream(&dir, &["build", "-O", "--accept-assume", "--target=x86_64-windows", "waves.dream", "-o", "waves.exe"]), "waves.dream");
    let made = std::fs::read(dir.join("waves.exe")).unwrap();
    let needs = made.windows(16).filter(|w| w.starts_with(b"SFI0")).map(|w| u64::from_le_bytes(w[8..].try_into().unwrap()));
    let with = needs.filter(|k| k & 0x4000 != 0).count();
    let parts = text.matches("group.fold(").count().min(1) + text.matches("group.scan(").count().min(1) + text.matches("group.sorted<").count().min(1);
    assert!(parts == 3 && with >= parts, "{with}");
}

#[test]
fn a_kernel_that_stands_in_for_one_with_subgroups_is_whole() {
    let dir = folder("card-stands-in", &repository().join("tests/foreign/linux"));
    let text = std::fs::read_to_string(dir.join("groups_that_know_early.dream")).unwrap();
    std::fs::write(dir.join("on_a_mac.dream"), text.replace("gpu.vulkan", "gpu.metal")).unwrap();
    good(dream(&dir, &["build", "--accept-assume", "--target=aarch64-macos", "on_a_mac.dream", "-o", "on_a_mac"]), "on_a_mac.dream");
    let program = std::fs::read(dir.join("on_a_mac")).unwrap();
    let texts: Vec<_> = program.split(|b| *b == 0).map(String::from_utf8_lossy).filter(|t| t.contains("kernel void")).collect();
    let without: Vec<_> = texts.iter().flat_map(|t| t.split("#include <metal_stdlib>")).filter(|t| !t.contains("simd_") && t.contains("= lane;")).collect();
    assert_eq!(without.len(), 1, "{without:?}");
    assert_eq!(without[0].matches("= b0[").count(), 2, "{}", without[0]);
}

#[test]
fn whether_a_table_holds_every_cell_of_a_grid_is_asked_once_for_all() {
    let dir = folder("card-cells", &repository().join("tests/foreign/linux"));
    let text = std::fs::read_to_string(dir.join("cells_of_a_grid.dream")).unwrap();
    std::fs::write(dir.join("on_a_mac.dream"), text.replace("gpu.vulkan", "gpu.metal")).unwrap();
    good(dream(&dir, &["build", "-O", "--accept-assume", "--target=aarch64-macos", "on_a_mac.dream", "-o", "on_a_mac"]), "on_a_mac.dream");
    let program = std::fs::read(dir.join("on_a_mac")).unwrap();
    let texts: Vec<_> = program.split(|b| *b == 0).map(String::from_utf8_lossy).filter(|t| t.contains("kernel void")).collect();
    let fails: Vec<_> = texts.iter().flat_map(|t| t.split("#include <metal_stdlib>")).filter(|t| t.contains("kernel void")).map(|t| t.matches("atomic_store_explicit(trouble").count()).collect();
    assert_eq!(fails, [1, 3], "{texts:?}");
}

const TAPS: &str = "use std.shader
use std.shader.{Picture, Spot}
use gpu.metal.Gpu

@shader.kernel(8, 8)
fn halved(at: Spot, from: Picture) -> [f32; 4] {
    let step = [0.5 / at.width as f32, 0.5 / at.height as f32]
    let here = [at.x as f32 + 0.5, at.y as f32 + 0.5] / [at.width as f32, at.height as f32]
    var sum = [0.0f32; 4]
    for (x, y, share) in [(0.0, 0.0, 0.5), (-1.0, 0.0, 0.125), (1.0, 0.0, 0.125), (0.0, -1.0, 0.125), (0.0, 1.0, 0.125)] {
        sum += from.sample(here + [x, y] * step) * share
    }
    sum
}

fn main() needs Out { for b in halved.code().code { Out.print(\"{b} \") } }
";

#[test]
fn taps_around_a_point_are_written_out_and_steps_of_nothing_are_not_taken() {
    let dir = folder("card-taps", &repository().join("tests/foreign/linux"));
    let of_a_target = "[0.5 / at.width as f32, 0.5 / at.height as f32]";
    let of_a_picture = TAPS.replace(of_a_target, "[0.5 / from.size()[0] as f32, 0.5 / from.size()[1] as f32]");
    assert_ne!(of_a_picture, TAPS);
    for text in [TAPS, &of_a_picture] {
        std::fs::write(dir.join("taps.dream"), text).unwrap();
        good(dream(&dir, &["build", "-O", "--accept-assume", "--target=aarch64-macos", "taps.dream", "-o", "taps"]), "taps.dream");
        let program = std::fs::read(dir.join("taps")).unwrap();
        let taps: Vec<_> = program.split(|b| *b == 0).map(String::from_utf8_lossy).filter(|t| t.contains("kernel void")).collect();
        assert_eq!(taps.len(), 1, "{taps:?}");
        assert_eq!((taps[0].matches(".sample(").count(), taps[0].matches("while").count(), taps[0].matches("* 0.0f").count()), (5, 0, 0), "{}", taps[0]);
        let centre = taps[0].split(".sample(").nth(1).unwrap().split("float2(").nth(1).unwrap().split(')').next().unwrap();
        assert!(!centre.contains(['+', '-']), "{centre}: {}", taps[0]);
    }
}

const READS_BEYOND: &str = "use std.shader
use std.shader.{Picture, Shadow, Spot}
use gpu.HOST.Gpu

@shader.kernel(8, 8)
fn lit(at: Spot, from: Picture, depths: Shadow) -> [f32; 4] {
    let sum = from.texel(at.x + 1, at.y).rgb + from.texel(at.x, at.y + 1).rgb
    [..sum * depths.texel(at.x + 1, at.y + 1), 1.0]
}

fn main() needs Out { for b in lit.code().code { Out.print(\"{b} \") } }
";

#[test]
fn a_read_beyond_a_picture_is_checked_where_nobody_promises_zero() {
    let dir = folder("card-reads-beyond", &repository().join("tests/foreign/linux"));
    for (host, target, mark, asks, found) in [("metal", "aarch64-macos", "kernel void", ".get_width()", (3, 0)), ("web", "wasm32-web", "@compute", "=select(0f,", (3, 7))] {
        std::fs::write(dir.join("reads.dream"), READS_BEYOND.replace("HOST", host)).unwrap();
        good(dream(&dir, &["build", "-O", "--accept-assume", &format!("--target={target}"), "reads.dream", "-o", "reads"]), target);
        let program = std::fs::read(dir.join("reads")).unwrap();
        let program = String::from_utf8_lossy(&program);
        let text = &program[program.find(mark).unwrap_or_else(|| panic!("no text for {target}"))..];
        let reads = text.matches(".read(").count() + text.matches("textureLoad(").count();
        assert_eq!((reads, text.matches(asks).count()), found, "{text}");
    }
    std::fs::write(dir.join("reads.dream"), READS_BEYOND.replace("HOST", "vulkan")).unwrap();
    for how in ["-O", "--debug"] {
        good(dream(&dir, &["build", how, "--accept-assume", "--target=x86_64-linux", "reads.dream", "-o", "reads"]), "vulkan");
        let program = std::fs::read(dir.join("reads")).unwrap();
        let begins = |b: &[u8]| b.starts_with(&0x0723_0203u32.to_le_bytes());
        let at = (0..program.len()).step_by(4).find(|k| begins(&program[*k..])).unwrap();
        let words: Vec<u32> = program[at..].as_chunks::<4>().0.iter().map(|b| u32::from_le_bytes(*b)).collect();
        let orders = std::iter::successors(Some(5), |k| Some(k + (words[*k] >> 16) as usize).filter(|k| words[*k] >> 16 != 0 && words[*k] != 1 << 16 | 56));
        let all: Vec<&[u32]> = orders.map(|k| &words[k..][..(words[k] >> 16) as usize]).collect();
        let switch: Vec<u32> = all.iter().filter(|o| o[0] & 0xffff == 48).map(|o| o[2]).collect();
        assert_eq!(switch.len(), 1, "{how}");
        assert!(all.iter().any(|o| **o == [4 << 16 | 71, switch[0], 1, 0]), "{how}: the card cannot be told that reads beyond a picture give zero");
    }
}

#[test]
fn work_that_a_mac_gave_up_is_told() {
    let dir = folder("card-gave-up", &repository().join("tests/foreign/linux"));
    let text = std::fs::read_to_string(dir.join("shaders.dream")).unwrap();
    std::fs::write(dir.join("on_a_mac.dream"), text.replace("gpu.vulkan", "gpu.metal")).unwrap();
    let ir = good(dream(&dir, &["build", "--accept-assume", "--target=aarch64-macos", "--emit=ir", "on_a_mac.dream", "-o", "on_a_mac"]), "on_a_mac.dream");
    let of = |name: &str| ir.split("\nfunc @").find(|f| f.starts_with(name)).unwrap_or_else(|| panic!("no {name}"));
    let end = of("gpu.metal.end_of(");
    let waits = end.find("selector.waitUntilCompleted").unwrap();
    assert!(end[waits..].contains("selector.status+") && end[waits..].contains("call @gpu.metal.failed("), "{end}");
    let failed = of("gpu.metal.failed(");
    let (tells, counts) = failed.rsplit_once("trap.panic\n").unwrap();
    assert!(tells.contains("iconst.i64 7\n") && counts.contains("store ") && counts.contains("ret\n"), "{failed}");
}

#[test]
fn the_least_of_an_atomic_is_one_instruction_on_a_card() {
    let dir = folder("card-least", &repository().join("tests/foreign/linux"));
    let text = std::fs::read_to_string(dir.join("least_of_atomics.dream")).unwrap();
    std::fs::write(dir.join("on_a_mac.dream"), text.replace("gpu.vulkan", "gpu.metal")).unwrap();
    good(dream(&dir, &["build", "--accept-assume", "--target=aarch64-macos", "on_a_mac.dream", "-o", "on_a_mac"]), "on_a_mac.dream");
    let made = std::fs::read(dir.join("on_a_mac")).unwrap();
    let made = String::from_utf8_lossy(&made);
    let count = |what: &str| made.matches(what).count();
    let found = (count("atomic_fetch_min_explicit("), count("atomic_fetch_max_explicit("), count("atomic_compare_exchange"));
    assert!(found.0 >= 2 && found.0 == found.1 && found.2 == 0, "{found:?}");
}

#[test]
fn whole_programs_for_a_card_are_understood() {
    let page_only = folder("card-frames-passes", &repository().join("bench/frames/passes"));
    good(dream(&page_only, &["check", "--target=wasm32-web", "page.dream"]), "passes/page.dream for wasm32-web");
    for name in ["damage", "filters", "scene", "swarm"] {
        let dir = folder(&format!("card-frames-{name}"), &repository().join("bench/frames").join(name));
        for (file, target) in [(name, "x86_64-linux"), (name, "aarch64-macos"), (name, "x86_64-windows"), ("page", "wasm32-web")] {
            good(dream(&dir, &["check", &format!("--target={target}"), &format!("{file}.dream")]), &format!("{name}/{file}.dream for {target}"));
        }
    }
}

fn word(bytes: &[u8], at: usize) -> usize {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize
}

fn shaders_in(bytes: &[u8]) -> Vec<&[u8]> {
    let starts = (0..bytes.len() - 32).filter(|at| bytes[*at..].starts_with(b"DXBC") && word(bytes, at + 20) == 1 && word(bytes, at + 24) <= bytes.len() - at);
    starts.map(|at| &bytes[at..at + word(bytes, at + 24)]).collect()
}

#[cfg(target_os = "linux")]
fn passed_on(shader: &[u8]) -> Vec<u8> {
    const NAMED: u8 = 0;
    let part = (0..word(shader, 28)).map(|k| word(shader, 32 + 4 * k)).find(|at| shader[*at..].starts_with(b"PSV0")).unwrap() + 8;
    let taken = shader[part + 4 + 28] as usize;
    let mut at = part + 4 + word(shader, part);
    at += 4 + if word(shader, at) > 0 { 4 + word(shader, at) * word(shader, at + 4) } else { 0 };
    at += 4 + word(shader, at);
    at += 4 + 4 * word(shader, at);
    (0..taken).map(|k| &shader[at + 4 + 16 * k..][..16]).filter(|e| e[11] == NAMED).map(|e| e[13]).collect()
}

fn checked_by_microsoft(tool: &std::ffi::OsStr, program: &std::path::Path) -> usize {
    let bytes = std::fs::read(program).unwrap();
    let shaders = shaders_in(&bytes);
    for (k, shader) in shaders.iter().enumerate() {
        let file = program.with_extension(format!("{k}.dxil"));
        std::fs::write(&file, shader).unwrap();
        let o = Command::new(tool).arg(&file).output().unwrap();
        assert!(o.status.success(), "{}: {}{}", file.display(), String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
    }
    shaders.len()
}

fn runs_in_wine(dir: &std::path::Path, direct3d: &std::path::Path, name: &str) {
    for part in ["d3d12.dll", "d3d12core.dll"] {
        if !dir.join(part).exists() {
            std::fs::copy(direct3d.join(part), dir.join(part)).unwrap();
        }
    }
    let mut run = on_a_card("wine");
    run.current_dir(dir).arg(format!("{name}.exe")).env("WINEDEBUG", "-all").env("WINEDLLOVERRIDES", "d3d12,d3d12core=n;mscoree=;mshtml=").env("VKD3D_DEBUG", "none").env("VKD3D_SHADER_CACHE_PATH", "0");
    let o = run.output().unwrap();
    let (said, wrong) = (String::from_utf8_lossy(&o.stdout).replace('\r', ""), String::from_utf8_lossy(&o.stderr));
    assert_eq!(said, std::fs::read_to_string(dir.join(format!("{name}.expect"))).unwrap(), "{name} for Windows: {wrong}");
    match std::fs::read_to_string(dir.join(format!("{name}.panic"))) {
        Ok(panic) => {
            let told = panic.trim().replace(&format!("{name}.dream"), &format!("{name}_on_windows.dream"));
            assert!(!o.status.success() && wrong.lines().any(|l| l.contains(&told)), "{name} for Windows: {wrong}");
        }
        Err(_) => assert!(o.status.success(), "{name} for Windows: {wrong}"),
    }
}

#[test]
#[cfg(target_os = "linux")]
fn what_is_like_the_last_one_asks_a_card_for_the_same() {
    for host in ["metal", "direct"] {
        let Some(card) = StandIn::of(host, "alike") else { return };
        for name in ["draws_like_the_last", "draws_with_a_buffer_of_another", "draws_with_a_picture_of_another_kind", "draws_with_what_is_drawn_into", "runs_like_those_alone"] {
            let (ended, said, wrong) = card.run(name);
            match std::fs::read_to_string(card.dir.join(format!("{name}.panic"))) {
                Ok(panic) => assert!(!ended && wrong.contains(panic.trim()) && !said.contains("not here"), "{host} {name}: {said}{wrong}"),
                Err(_) => assert!(ended && (said.starts_with("200 of 200 frames alike") || said.starts_with("300 of 300 lists alike")), "{host} {name}: {said}{wrong}"),
            }
        }
    }
}

#[test]
#[cfg(target_os = "linux")]
fn kernels_that_share_a_seat_are_not_taken_for_each_other() {
    for host in ["metal", "direct"] {
        let Some(card) = StandIn::of(host, "few-seats") else { return };
        for (from, to) in [("(spread(first) >> 24) as usize", "(spread(first) >> 28) as usize"), ("for k in 0..16 {", "for k in 0..4 {")] {
            card.instead("packages/gpu/src/gpu/places.dream", from, to);
        }
        let (ended, said, wrong) = card.run("runs_like_those_alone");
        assert!(ended && said.starts_with("300 of 300 lists alike"), "{host}: {said}{wrong}");
    }
}

#[test]
#[cfg(target_os = "linux")]
fn what_is_the_same_on_all_corners_is_passed_on_flat() {
    let Some(card) = StandIn::of("metal", "flat") else { return };
    let (ended, said, passed) = card.run("passed_on_flat");
    let expected = std::fs::read_to_string(card.dir.join("passed_on_flat.expect")).unwrap();
    assert!(ended && said.lines().take(2).eq(expected.lines().take(2)), "{said}{passed}");
    let mut passed: Vec<&str> = passed.lines().map(str::trim).collect();
    passed.sort();
    assert_eq!(passed, ["user(l0) user(l1) user(l2)", "user(l0) user(l1) user(l2), flat", "user(l0) user(l1), flat user(l2), flat", "user(l0), flat"]);

    let Some(card) = StandIn::of("direct", "flat") else { return };
    let (ended, said, wrong) = card.run("passed_on_flat");
    assert!(ended && said.lines().take(2).eq(expected.lines().take(2)), "{said}{wrong}");
    let bytes = std::fs::read(card.dir.join("passed")).unwrap();
    let shaders = shaders_in(&bytes);
    assert_eq!(shaders.iter().map(|s| passed_on(s)).collect::<Vec<_>>(), [vec![2, 1, 1], vec![2, 2, 2], vec![2, 2, 1], vec![1]]);
    for shader in &shaders {
        assert!(shader[4..20] == dream_gpu::seal(&shader[20..]), "a shader with another seal than its own");
    }
    match std::env::var_os("DREAM_DXV") {
        Some(tool) => assert_eq!(checked_by_microsoft(&tool, &card.dir.join("passed")), 4),
        None => shared::skipped("flat shaders by the checker of Microsoft", "DREAM_DXV names no dxv"),
    }
}

#[test]
#[cfg(not(target_os = "macos"))]
fn the_bound_of_a_run_that_is_handed_on_is_written_by_a_fix() {
    let dir = folder("card-handed-on", &repository().join("tests/foreign/linux"));
    let file = dir.join("runs_handed_on.dream");
    let right = std::fs::read_to_string(&file).unwrap();
    let older = right.replace("use std.shader.RunShape\n", "").replace("impl<G: RunShape>", "impl<G>").replace("Copy + RunShape", "Copy");
    std::fs::write(&file, &older).unwrap();
    let told = dream(&dir, &["check", "--accept-assume", "runs_handed_on.dream"]);
    let shown = String::from_utf8_lossy(&told.stderr);
    assert!(shown.contains("`G` does not implement `RunShape`") && shown.contains("add the bound `G: RunShape`") && shown.contains("bring it into scope with `use std.shader.RunShape`"), "{shown}");
    good(dream(&dir, &["fix", "--accept-assume", "runs_handed_on.dream"]), "runs_handed_on");
    assert_eq!(std::fs::read_to_string(&file).unwrap(), right);
}

#[test]
#[cfg(target_os = "linux")]
fn all_that_a_program_takes_of_a_card_is_given_back() {
    for host in ["metal", "direct"] {
        let Some(card) = StandIn::of(host, "given-back") else { return };
        let from = repository().join("tests/foreign/linux/given_back");
        std::fs::copy(from.join("all.dream"), card.dir.join("all.dream")).unwrap();
        std::fs::copy(from.join(format!("{}.dream", card.shaders)), card.dir.join("by_hand.dream")).unwrap();
        let (ended, said, wrong) = card.run("all");
        assert!(ended && said == "1000 of 1000 pictures shown\n", "{host}: {said}{wrong}");
    }
}

#[test]
#[cfg(target_os = "linux")]
fn what_comes_between_kernels_that_run_again_changes_nothing_of_them() {
    for host in ["metal", "direct"] {
        let Some(card) = StandIn::of(host, "between") else { return };
        let from = repository().join("tests/foreign/linux/between");
        for name in ["all", "of_another", "in_turn", "written"] {
            std::fs::copy(from.join(format!("{name}.dream")), card.dir.join(format!("{name}.dream"))).unwrap();
        }
        std::fs::copy(from.join(format!("{}.dream", card.shaders)), card.dir.join("by_hand.dream")).unwrap();
        let (ended, said, wrong) = card.run("all");
        assert!(ended && said.lines().count() == 36 && said.lines().all(|l| l.ends_with(": true")), "{host}: {said}{wrong}");
        let (ended, said, wrong) = card.run("of_another");
        assert!(!ended && said == "here\n" && wrong.contains("this belongs to another `Gpu`"), "{host}: {said}{wrong}");
        let (ended, said, wrong) = card.run("in_turn");
        assert!(ended && said.starts_with("120 of 120 lists alike"), "{host}: {said}{wrong}");
        card.make("written");
        for way in ["two lists", "ended", "drawn", "0", "1", "2", "3", "4", "5", "6"] {
            let (ended, said, wrong) = card.start(&[way]);
            assert!(!ended && said == "here\n" && wrong.contains("what a list of commands uses cannot be written before it is sent"), "{host} {way}: {said}{wrong}");
        }
    }
}

#[cfg(not(target_os = "macos"))]
#[test]
fn a_kernel_that_ran_before_is_refused_when_what_it_takes_is_wrong() {
    let dir = folder("card-refused", &repository().join("tests/foreign/linux"));
    good(dream(&dir, &["build", "--accept-assume", "runs_refused.dream", "-o", "program"]), "runs_refused");
    for (what, why) in [("gpu", "this belongs to another `Gpu`"), ("list", "uses what another one uses that was not sent yet"), ("depths", "so they are gone"), ("large", "this graphics card reads buffers of up to"), ("uncounted", "4294967297 elements are more than a graphics card counts"), ("kind", "one of whole numbers as `Numbers`"), ("longer", "`from.len == self.len`"), ("longer list", "there is room for 17"), ("gpu in turn", "this belongs to another `Gpu`"), ("gpu written in turn", "this belongs to another `Gpu`"), ("written", "cannot be written before it is sent"), ("halved", "nine is not a half"), ("rooted", "a root of what is below"), ("halved later", "nine is not a half"), ("rooted later", "a root of what is below")] {
        let o = on_a_card(dir.join("program")).arg(what).output().unwrap();
        let (said, wrong) = (String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
        if shared::is_skipped("runs_refused", &said) {
            return;
        }
        assert!(said.is_empty() && !o.status.success() && wrong.contains(why), "{what}: {said}{wrong}");
    }
}

#[test]
#[cfg(not(target_os = "macos"))]
fn a_draw_with_what_another_list_uses_is_refused_by_vulkan() {
    let dir = folder("card-two-lists", &repository().join("tests/foreign/linux"));
    good(dream(&dir, &["build", "--accept-assume", "draws_with_what_another_list_uses.dream", "-o", "program"]), "two lists");
    let o = on_a_card(dir.join("program")).output().unwrap();
    let said = String::from_utf8_lossy(&o.stdout);
    if shared::is_skipped("draws_with_what_another_list_uses", &said) {
        return;
    }
    let wrong = String::from_utf8_lossy(&o.stderr);
    let wanted = |kind: &str| std::fs::read_to_string(dir.join(format!("draws_with_what_another_list_uses.{kind}"))).unwrap();
    assert!(said == wanted("expect") && !o.status.success() && wrong.contains(wanted("panic").trim()), "{said}{wrong}");
}

#[test]
fn programs_for_a_card_compile_for_windows() {
    let dir = folder("card-of-windows", &repository().join("tests/foreign/linux"));
    for (name, what, tool) in [("DREAM_DXV", "shaders of whole programs by the checker of Microsoft", "dxv"), ("DREAM_VKD3D", "programs for Direct3D in wine", "vkd3d")] {
        if std::env::var_os(name).is_none() {
            shared::skipped(what, &format!("{name} names no {tool}"));
        }
    }
    par_map(PROGRAMS.len(), 3, |i| {
        let (file, there) = (format!("{}.dream", PROGRAMS[i]), format!("{}_on_windows.dream", PROGRAMS[i]));
        let text = std::fs::read_to_string(dir.join(&file)).unwrap();
        std::fs::write(dir.join(&there), text.replace("gpu.vulkan", "gpu.direct")).unwrap();
        let program = format!("{}.exe", PROGRAMS[i]);
        let built = dream(&dir, &["build", "--accept-assume", "--target=x86_64-windows", &there, "-o", &program]);
        good(built, &there);
        if let Some(tool) = std::env::var_os("DREAM_DXV") {
            assert!(checked_by_microsoft(&tool, &dir.join(&program)) > 0, "{there} holds no shader");
        }
        if let Some(direct3d) = std::env::var_os("DREAM_VKD3D") {
            runs_in_wine(&dir, std::path::Path::new(&direct3d), PROGRAMS[i]);
        }
    });
}

#[cfg(target_os = "linux")]
fn instructions_of_its_own(program: &std::path::Path, way: &str, lists: u32) -> u64 {
    let counted = program.with_extension(format!("{}{lists}", way.replace(' ', "-")));
    let mut valgrind = on_a_card("valgrind");
    valgrind.args(["--tool=callgrind", &format!("--callgrind-out-file={}", counted.display())]).arg(program).args([way, &lists.to_string()]);
    valgrind.env("LD_LIBRARY_PATH", program.parent().unwrap()).current_dir(program.parent().unwrap());
    good(valgrind.output().unwrap(), way);
    let name = |l: &str, names: &mut std::collections::HashMap<String, String>| {
        let (number, name) = l.split_once(')').unwrap();
        if !name.trim().is_empty() {
            names.insert(number.to_string(), name.trim().to_string());
        }
        names[number].clone()
    };
    let (mut all, mut names, mut is_own, mut is_a_call) = (0, std::collections::HashMap::new(), false, false);
    for l in std::fs::read_to_string(&counted).unwrap().lines() {
        if let Some(l) = l.strip_prefix("ob=(") {
            is_own = std::path::Path::new(&name(l, &mut names)).file_name() == program.file_name();
        } else if let Some(l) = l.strip_prefix("cob=(") {
            name(l, &mut names);
        } else if l.starts_with("calls=") {
            is_a_call = true;
        } else if l.starts_with(|c: char| c.is_ascii_digit() || "+-*".contains(c)) && !std::mem::take(&mut is_a_call) && is_own {
            all += l.split(' ').nth(1).unwrap().parse::<u64>().unwrap();
        }
    }
    all
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn a_run_like_one_before_takes_few_instructions() {
    const RUNS_OF_TWO_LISTS: f64 = 4000.0;
    if !Command::new("valgrind").arg("--version").output().is_ok_and(|o| o.status.success()) {
        return shared::skipped("what a run costs", "there is no `valgrind`");
    }
    let mut programs = vec![];
    for host in ["metal", "direct"] {
        let Some(card) = StandIn::of(host, "cost") else { return };
        card.make("runs_of_a_loop");
        programs.push((host, card.dir.join("program")));
    }
    let dir = folder("card-cost-vulkan", &repository().join("tests/foreign/linux"));
    good(dream(&dir, &["build", "-O", "--accept-assume", "runs_of_a_loop.dream", "-o", "program"]), "runs_of_a_loop");
    let said = on_a_card(dir.join("program")).output().unwrap();
    if !shared::is_skipped("what a run costs on Vulkan", &String::from_utf8_lossy(&said.stdout)) {
        programs.push(("vulkan", dir.join("program")));
    }
    let limits = [("metal", [108.0, 78.0, 192.0]), ("direct", [126.0, 102.0, 210.0]), ("vulkan", [109.0, 95.0, 182.0])];
    let mut told = vec![];
    for (host, program) in &programs {
        let most = limits.iter().find(|l| l.0 == *host).unwrap().1;
        for (way, most) in ["in turn", "into one", "into many"].into_iter().zip(most) {
            let counts = par_map(2, 1, |k| instructions_of_its_own(program, way, 1 + 2 * k as u32));
            let each = (counts[1] - counts[0]) as f64 / RUNS_OF_TWO_LISTS;
            told.push((format!("{host:<8} {way:<10} {each:>6.1} of {most}"), each > most));
        }
    }
    let table = told.iter().map(|t| t.0.as_str()).collect::<Vec<_>>().join("\n");
    println!("instructions a run\n{table}");
    assert!(told.iter().all(|t| !t.1), "a run on a graphics card takes more instructions than this test allows\n{table}");
}

#[cfg(target_os = "linux")]
struct Told {
    ended: bool,
    said: String,
    own: usize,
    beside: usize,
    rest: String,
}

#[cfg(target_os = "linux")]
fn made_where(mut program: Command, args: &[&str], told: &[(&str, &str)]) -> Told {
    let o = program.args(args).env("SHOWS_WHERE", "1").env_remove("SHOWS_WHAT_IS_PASSED").envs(told.iter().copied()).output().unwrap();
    let wrong = String::from_utf8_lossy(&o.stderr).into_owned();
    let made = |by: &str| wrong.lines().filter(|l| l.ends_with(by)).count();
    let (own, beside) = (made(" made by the program"), made(" made beside it"));
    let rest = wrong.lines().filter(|l| !l.ends_with(" made by the program") && !l.ends_with(" made beside it")).collect::<Vec<_>>().join("\n");
    Told { ended: o.status.success(), said: String::from_utf8_lossy(&o.stdout).into(), own, beside, rest }
}

#[cfg(target_os = "linux")]
fn prepares_beside(host: &str, command: &(dyn Fn(&str) -> Command + Sync)) {
    let run = |name: &str, args: &[&str], told: &[(&str, &str)]| made_where(command(name), args, told);
    let alone = run("prepared", &["alone"], &[]);
    if shared::is_skipped("prepared", &alone.said) {
        return;
    }
    let refused = [("REFUSED_BESIDE", "3"), ("REFUSED_WITH", "-13")];
    let lost = [("REFUSED_ALWAYS", "1"), ("REFUSED_BESIDE", "1"), ("REFUSED_WITH", "-4")];
    std::thread::scope(|s| {
        s.spawn(|| {
            let all = run("prepared", &[], &[]);
            assert!(all.ended && all.rest.is_empty() && alone.rest.is_empty(), "{host}: {}{}", all.rest, alone.rest);
            assert_eq!((&all.said, all.own), (&alone.said, 0), "{host}: a draw behind `prepare` makes a pipeline, or draws something else");
            assert!(alone.own > 80 && alone.beside == 0 && all.beside >= alone.own, "{host}: {} {} {}", alone.own, alone.beside, all.beside);
            let o = run("prepared", &[], &lost);
            assert!(!o.ended && o.rest.contains("this graphics card refuses a function made for it"), "{host}: {}{}", o.said, o.rest);
        });
        for (seed, told) in [("1", &[][..]), ("2", &[("SLOW_BESIDE", "15")]), ("3", &refused), ("4", &[]), ("5", &[("SLOW_BESIDE", "4")])] {
            let run = &run;
            s.spawn(move || {
                let o = run("prepared_in_any_order", &[seed, "15"], told);
                let (wrong, most) = o.said.trim().strip_suffix(" at most").and_then(|t| t.rsplit_once(", ")).unwrap_or_else(|| panic!("{host}, seed {seed}: {}{}", o.said, o.rest));
                assert!(o.ended && o.rest.is_empty() && (host != "vulkan" || wrong.starts_with("0 of ")), "{host}, seed {seed}: {}{}", o.said, o.rest);
                let twice = if told == refused { o.beside } else { 0 };
                assert!(o.beside > 0 && o.own + o.beside <= most.parse::<usize>().unwrap() + twice, "{host}, seed {seed}: {} and {} of {most}", o.own, o.beside);
            });
        }
        s.spawn(|| {
            for (args, own) in [(&[][..], 0), (&["uses"], 1)] {
                let o = run("prepared_and_left", args, &[("SLOW_BESIDE", "2000")]);
                assert!(o.ended && o.rest.is_empty(), "{host}: {}", o.rest);
                assert_eq!(o.said, "4 asked at once: true, used: true, left: true, in all true\n", "{host}");
                assert!(o.own == own && o.beside <= 3, "{host} {args:?}: {} {}", o.own, o.beside);
            }
            let begun = std::time::Instant::now();
            let o = run("prepared_and_left", &["stops"], &[("SLOW_BESIDE", "20000")]);
            assert!(o.rest.contains("index out of bounds") && begun.elapsed().as_secs() < 10, "{host}: {}{}", o.said, o.rest);
        });
    });
}

#[cfg(target_os = "linux")]
const PREPARED: [&str; 3] = ["prepared", "prepared_in_any_order", "prepared_and_left"];

#[test]
#[cfg(target_os = "linux")]
fn what_is_prepared_is_made_beside_the_program_and_once() {
    let from = repository().join("tests/foreign/linux");
    let dir = folder("card-prepared", &from);
    if !Command::new("cc").arg("--version").output().is_ok_and(|o| o.status.success()) {
        return shared::skipped("where pipelines are made", "there is no `cc`");
    }
    let between = dir.join("between");
    std::fs::create_dir_all(&between).unwrap();
    good(Command::new("cc").args(["-O1", "-shared", "-fPIC", "-o"]).arg(between.join("libvulkan.so.1")).arg(from.join("vulkan/between.c")).arg("-ldl").output().unwrap(), "between.c");
    par_map(PREPARED.len(), 3, |i| {
        let mode: &[&str] = if i == 1 { &[] } else { &["-O"] };
        good(dream(&dir, &[&["build", "--accept-assume"], mode, &[&format!("{}.dream", PREPARED[i]), "-o", PREPARED[i]]].concat()), PREPARED[i]);
    });
    let validates = std::path::Path::new("/usr/share/vulkan/explicit_layer.d/VkLayer_khronos_validation.json").exists();
    prepares_beside("vulkan", &|name| {
        let mut program = on_a_card(dir.join(name));
        program.current_dir(&dir).env("LD_LIBRARY_PATH", &between);
        if validates {
            program.env("VK_INSTANCE_LAYERS", "VK_LAYER_KHRONOS_validation");
        }
        program
    });
}

#[test]
#[cfg(target_os = "linux")]
fn what_is_prepared_is_made_beside_the_program_with_metal_and_direct3d_too() {
    for host in ["metal", "direct"] {
        let Some(card) = StandIn::of(host, "prepared") else { return };
        par_map(PREPARED.len(), 3, |i| {
            card.instead(&format!("{}.dream", PREPARED[i]), "gpu.vulkan", &format!("gpu.{host}"));
            card.build(PREPARED[i], PREPARED[i]);
        });
        prepares_beside(host, &|name| card.command(name));
    }
}

#[test]
fn what_paints_and_what_prepares_it_take_the_same_settings() {
    for backend in ["vulkan", "metal", "direct", "web"] {
        let text = std::fs::read_to_string(repository().join(format!("packages/gpu/src/gpu/{backend}.dream"))).unwrap();
        let settings = |name: &str| -> Vec<String> {
            let from = text.find(&format!("pub fn {name}<")).unwrap_or_else(|| panic!("{backend}: {name}"));
            let head = &text[from..][..text[from..].find("needs").unwrap()];
            let head = &head[head.find('(').unwrap() + 1..head.rfind(')').unwrap()];
            head.split(',').map(|p| p.trim().to_owned()).filter(|p| p.contains(" = ") && !p.starts_with("copies")).collect()
        };
        for (paints, prepares) in [("paint", "prepare_paint"), ("paint_meshes", "prepare_paint"), ("paint_depth", "prepare_depth"), ("paint_depth_meshes", "prepare_depth")] {
            let taken = settings(prepares);
            let left: Vec<_> = settings(paints).into_iter().filter(|p| !taken.contains(p)).collect();
            assert!(!taken.is_empty() && left.is_empty(), "{backend}: `{paints}` takes {left:?}, `{prepares}` does not: {taken:?}");
        }
    }
}
