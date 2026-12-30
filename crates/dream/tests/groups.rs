#![cfg(any(target_os = "linux", target_os = "macos"))]

#[path = "common/foreign.rs"]
mod foreign;
#[path = "common/groups.rs"]
mod groups;
#[path = "common/page.rs"]
mod page;

use dream_base::par::par_map_large;
use foreign::{as_wide_as, dream, folder, good, on_a_card, repository};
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
        let (these, tells) = (EACH.min(first + count - from), i % 4 == 1);
        std::fs::write(dir.join("made.dream"), of_this_system(&groups::program(from, these, near, tells))).unwrap();
        let mut wanted = String::new();
        if tells {
            std::fs::write(dir.join("reference.dream"), groups::reference(from, these)).unwrap();
            wanted = good(dream(&dir, &["run", "--interp", "reference.dream"]), &format!("groups from {from} in the interpreter"));
        }
        let mode: &[&str] = if i % 2 == 0 { &["-O"] } else { &[] };
        good(dream(&dir, &[&["build", "--accept-assume"], mode, &["made.dream", "-o", "program"]].concat()), &format!("groups from {from}"));
        let mut wrong = String::new();
        for width in widths() {
            let o = as_wide_as(dir.join("program"), width).current_dir(&dir).output().unwrap();
            let said = String::from_utf8_lossy(&o.stdout).into_owned();
            if foreign::is_skipped("groups on a card", &said) {
                return wrong;
            }
            if said != wanted || !o.status.success() {
                let strange: Vec<&str> = said.lines().filter(|l| !wanted.lines().any(|w| w == *l)).collect();
                wrong += &format!("{width} bits, subgroups {near}, from {from}, {}: {}\n{}", o.status, strange.join("\n"), String::from_utf8_lossy(&o.stderr));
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
            let o = as_wide_as(&dir.join(name), width).output().unwrap();
            let said = good(o, width);
            if foreign::is_skipped("groups that sort, sum, transform and blur", &said) {
                return;
            }
            assert!(said.lines().count() == 23 && said.lines().all(|l| l.ends_with(": right")), "{name} {mode:?}, {width}: {said}");
        }
    }
}

#[test]
fn groups_move_their_items_only_to_starts_that_hold() {
    const WRONG: [&str; 12] = ["above", "below", "first", "last", "beyond", "wrapped", "same", "short", "round 0", "round 1", "round 2", "round 3"];
    const MANY: [&str; 13] = ["1", "1023", "1024", "1025", "2047", "2048", "2049", "4095", "4097", "8191", "8192", "8193", "20000"];
    const WAYS: [(&str, u32); 5] = [("few", 12), ("many", 19), ("few_in_rounds", 25), ("many_in_rounds", 38), ("pairs_in_rounds", 51)];
    let dir = folder("starts", &repository().join("tests/foreign/linux"));
    std::fs::write(dir.join("starts.dream"), of_this_system(include_str!("data/starts.dream"))).unwrap();
    good(dream(&dir, &["build", "-O", "--accept-assume", "starts.dream", "-o", "starts"]), "starts");
    let mut all = vec![];
    for (way, line) in WAYS {
        for near in ["near", "apart"] {
            all.extend(WRONG.map(|how| ([how, way, near, "9000"], line)));
            all.extend(["right", "alike"].iter().flat_map(|how| MANY.map(|many| ([*how, way, near, many], line))));
        }
    }
    let said = par_map_large(all.len(), |i| {
        let o = on_a_card(dir.join("starts")).args(all[i].0).env("NO_COLOR", "1").output().unwrap();
        (o.status.success(), String::from_utf8_lossy(&o.stdout).into_owned(), String::from_utf8_lossy(&o.stderr).into_owned())
    });
    for ((way, line), (ended, out, err)) in all.iter().zip(said) {
        if foreign::is_skipped("groups that move their items", &out) {
            return;
        }
        let is_told = !ended && out.is_empty() && err.contains(&format!("starts.dream:{line}: ")) && err.contains("`starts` does not hold");
        assert!(if WRONG.contains(&way[0]) { is_told } else { ended && out == "right\n" }, "{way:?}: {out}{err}");
    }
}

const RAISED: u16 = 234;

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
fn groups_count_the_digits_of_every_item_once() {
    let dir = folder("tallies", &repository().join("tests/foreign/linux"));
    std::fs::write(dir.join("tallies.dream"), of_this_system(include_str!("data/tallies.dream"))).unwrap();
    for mode in [&["-O"][..], &[]] {
        good(dream(&dir, &[&["build", "--accept-assume"], mode, &["tallies.dream", "-o", "tallies"]].concat()), "tallies");
        for (most, ends) in [("300", true), ("301", false)] {
            let o = on_a_card(dir.join("tallies")).arg(most).env("NO_COLOR", "1").output().unwrap();
            let (out, err) = (String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
            if foreign::is_skipped("groups that count digits", &out) {
                return;
            }
            let is_told = err.contains("tallies.dream:25: ") && err.contains("a digit is not below the number of digits");
            assert!(if ends { out == "done\n" } else { is_told }, "{mode:?} {most}: {out}{err}");
        }
    }
}

#[test]
fn a_loop_is_made_for_each_number_of_turns_that_is_known() {
    let dir = folder("turns", &repository().join("tests/foreign/linux"));
    std::fs::write(dir.join("tallies.dream"), include_str!("data/tallies.dream")).unwrap();
    let built = good(dream(&dir, &["build", "-O", "--accept-assume", "--emit=ir", "--target=x86_64-linux", "tallies.dream", "-o", "tallies"]), "tallies");
    let raised: Vec<usize> = orders_of(&built).iter().map(|all| all.iter().filter(|o| **o == RAISED).count()).collect();
    assert_eq!(raised, [13, 13, 2, 3]);
}

#[test]
fn a_loop_in_which_lanes_meet_stands_once_for_all_of_them() {
    let dir = folder("lanes", &repository().join("tests/foreign/linux"));
    std::fs::write(dir.join("lanes.dream"), include_str!("data/lanes.dream")).unwrap();
    for target in ["x86_64-linux", "x86_64-windows", "aarch64-macos"] {
        good(dream(&dir, &["build", "-O", "--accept-assume", &format!("--target={target}"), "lanes.dream", "-o", target]), target);
    }
}

#[test]
fn counters_that_one_lane_alone_raises_are_no_atomics() {
    const VOTES: u16 = 339;
    let dir = folder("raised", &repository().join("tests/foreign/linux"));
    std::fs::write(dir.join("starts.dream"), include_str!("data/starts.dream")).unwrap();
    let built = good(dream(&dir, &["build", "-O", "--accept-assume", "--emit=ir", "--target=x86_64-linux", "starts.dream", "-o", "starts"]), "starts");
    let raised: Vec<usize> = orders_of(&built).into_iter().filter(|all| all.contains(&VOTES)).map(|all| all.iter().filter(|o| **o == RAISED).count()).collect();
    assert_eq!(raised, [0, 8, 0, 8, 4]);
}

#[test]
fn where_the_copies_of_a_mesh_begin_is_read_plainly() {
    const ATOMIC_LOAD: u16 = 227;
    let dir = folder("draws", &repository().join("tests/foreign/linux"));
    std::fs::write(dir.join("draws.dream"), include_str!("data/draws.dream")).unwrap();
    let built = good(dream(&dir, &["build", "-O", "--accept-assume", "--emit=ir", "--target=x86_64-linux", "draws.dream", "-o", "draws"]), "draws");
    let count = |order: u16| orders_of(&built).iter().map(|all| all.iter().filter(|o| **o == order).count()).collect::<Vec<_>>();
    assert_eq!((count(ATOMIC_LOAD), count(RAISED)), (vec![0, 1, 0], vec![1, 1, 1]), "what no kernel writes, what kernels write");
}

#[test]
fn an_edited_shader_leaves_the_function_that_runs_it_as_it_was() {
    let dir = folder("beside", &repository().join("tests/foreign/linux"));
    let text = "@trusted\n\nuse gpu.vulkan.{Buffer, Gpu}\nuse std.c.Foreign\nuse std.shader\nuse std.shader.{Group, Scatter}\n\n@shader.kernel(64)\nfn moved(mut here: u32, wide: u32) {\n    here += wide * 1000 / 7\n}\n\n@shader.kernel(16)\nfn spread(group: Group<16>, from: [u32], out: Scatter<u32>) {\n    group.run(|k| out.put(group.index * 1000 + k.index, from[k.index]))\n}\n\n@noinline\nfn runs(mut all: Buffer<u32>, from: Buffer<u32>) -> usize {\n    let first = moved.with(mut all, 3).shader().code.len\n    first + spread.times(5, from, mut all).shader().code.len\n}\n\nfn main()\n    needs Foreign, Out, Alloc\n{\n    let gpu = Gpu.open() else { return }\n    defer gpu.close()\n    var all = gpu.buffer([0u32; 64])\n    defer all.close()\n    let from = gpu.buffer([1u32; 16])\n    defer from.close()\n    Out.println(\"{runs(mut all, from) > 0}\")\n}\n";
    let around = |number: &str| {
        std::fs::write(dir.join("beside.dream"), text.replace("1000", number)).unwrap();
        let built = good(dream(&dir, &["build", "--release", "--accept-assume", "--emit=ir", "--target=x86_64-linux", "beside.dream", "-o", "beside"]), number);
        let of = |start: &str| built.split("\n}\n").filter_map(|f| f.split_once(start)).map(|(_, body)| body.to_string()).collect::<Vec<_>>();
        (of("func @beside.runs("), of("func @beside.moved.code"), of("func @beside.spread.otherwise"))
    };
    let (before, after) = (around("1024"), around("1300"));
    assert!(before.0.len() == 1 && !before.1.is_empty() && !before.2.is_empty(), "{before:?}");
    assert_eq!(before.0, after.0);
}

fn metal_of(name: &str, text: &str) -> Vec<String> {
    let dir = folder(name, &repository().join("tests/foreign/linux"));
    let file = format!("{name}.dream");
    std::fs::write(dir.join(&file), text).unwrap();
    let built = good(dream(&dir, &["build", "-O", "--accept-assume", "--emit=ir", "--target=aarch64-macos", &file, "-o", name]), name);
    let words = built.lines().filter(|l| l.starts_with("global ")).filter_map(|l| l.rsplit_once(" x"));
    let bytes = words.map(|(_, hex)| (0..hex.len() / 2).filter_map(|k| u8::from_str_radix(hex.get(2 * k..2 * k + 2)?, 16).ok()).collect::<Vec<u8>>());
    bytes.filter_map(|b| String::from_utf8_lossy(&b).split_once("#include <metal_stdlib>").map(|x| x.1.to_string())).collect()
}

#[test]
fn the_first_copy_of_the_only_mesh_is_given_and_those_of_more_are_read_plainly_by_metal() {
    let made = metal_of("many", include_str!("data/draws.dream"));
    let count = |part: &str| made.iter().map(|text| text.matches(part).count()).collect::<Vec<_>>();
    assert_eq!((count("*(const device uint*)&b1["), count("atomic_load_explicit("), count("atomic_fetch_add_explicit(")), (vec![2, 0, 0], vec![0, 1, 0], vec![1, 1, 1]), "{made:#?}");
}

#[test]
fn metal_asks_once_a_group_but_not_where_a_kernel_reads_again_what_it_writes_out() {
    let made = metal_of("scans", include_str!("data/scans.dream"));
    let asks: Vec<bool> = made.iter().map(|text| text.contains("group < (")).collect();
    assert_eq!(asks, [true, false], "{made:#?}");
}

#[test]
fn pieces_of_sixteen_bytes_are_even_for_metal_where_they_are_written_whole() {
    let made = metal_of("pieces", include_str!("data/pieces.dream"));
    let count = |part: &str| made.iter().map(|text| text.matches(part).count()).collect::<Vec<_>>();
    assert_eq!((count("  float4 m"), count("  packed_float4 m"), count("  uint4 m"), count("  packed_uint4 m")), (vec![1, 0], vec![0, 1], vec![1, 0], vec![0, 0]), "{made:#?}");
}

#[test]
fn a_group_goes_on_by_what_it_scanned_for_every_card() {
    let dir = folder("ask-what-they-scanned", &repository().join("tests/foreign/linux"));
    let text = include_str!("../../../tests/foreign/linux/groups_that_ask_what_they_scanned.dream");
    let page = text[..text.find("fn main()").unwrap()].replace("use gpu.vulkan.Gpu\nuse std.c.Foreign\n", "use gpu.web.{Buffer, Gpu, GpuError, compute}\n")
        + "fn main()\n    needs Gpu, Io, Alloc\n    fails GpuError\n{\n    Gpu.open()?\n    var there = Buffer.storage([0u32; 256])\n    defer there.destroy()\n    let values = [1u32; 256]\n    compute(|mut pass| pass.run(beside.times(40, values, mut there)))\n    compute(|mut pass| pass.run(behind.times(40, values, mut there)))\n    compute(|mut pass| pass.run(odd.times(40, values, mut there)))\n}\n";
    for (target, text) in [("x86_64-linux", text.into()), ("aarch64-macos", text.replace("gpu.vulkan", "gpu.metal")), ("x86_64-windows", text.replace("gpu.vulkan", "gpu.direct")), ("wasm32-web", page)] {
        std::fs::write(dir.join("asked.dream"), text).unwrap();
        for mode in ["--debug", "-O"] {
            good(dream(&dir, &["build", "--accept-assume", mode, &format!("--target={target}"), "asked.dream", "-o", "asked"]), target);
        }
    }
}

#[test]
fn metal_goes_on_leaves_and_returns_where_it_happens() {
    let grid = metal_of("steps", include_str!("data/grid.dream"));
    let all = metal_of("tree", include_str!("data/tree.dream"));
    let of = |part: &str| all.iter().find(|t| t.contains(part)).unwrap_or_else(|| panic!("no {part} in {all:#?}"));
    let (tree, sifted, gathered) = (of("uint s0["), of("100.0f"), of("== 63u"));
    for text in [&grid[0], tree, sifted] {
        assert!(!text.contains("way0"), "a jump is told by a number:\n{text}");
    }
    let count = |text: &str, part: &str| text.matches(part).count();
    let within = &grid[0][grid[0].find("while (true)").unwrap()..];
    assert_eq!((count(within, "b0[index] = "), count(within, " + 1u;\n      return;")), (2, 1), "{within}");
    let lines: Vec<&str> = within.lines().map(str::trim).collect();
    let at = lines.iter().position(|l| l.contains("> 127u) | (")).unwrap_or_else(|| panic!("the check of the list is not asked with the edge:\n{within}"));
    let place = lines[at].strip_prefix("if (((").and_then(|l| l.split_once(") > 127u")).unwrap_or_else(|| panic!("the edge has a name:\n{within}")).0;
    let wanted = [format!("if (({place}) <= 127u) {{"), "atomic_store_explicit(trouble, 2u, memory_order_relaxed);".into(), "return;".into(), "}".into(), "break;".into()];
    assert_eq!(lines[at + 1..][..5], wanted, "{within}");
    let turns: Vec<&str> = tree.split("\n  while (true) {").skip(1).map(|t| t.split_once("\n  }\n").map_or(t, |t| t.0)).collect();
    assert_eq!(turns.iter().map(|t| count(t, "continue;")).collect::<Vec<_>>(), [1, 1], "a turn that is in doubt is done again by a loop of its own:\n{tree}");
    assert_eq!((count(turns[0], "trouble"), count(turns[1], "trouble")), (0, 3), "only the turn done again tells of a triangle, a node or a list that is full:\n{tree}");
    let (before, behind) = turns[0].split_once("= b2[").unwrap_or_else(|| panic!("the first turn reads no triangle:\n{tree}"));
    let asks = before.lines().map(str::trim).rfind(|l| l.starts_with("if ((")).unwrap_or("");
    assert!(asks.contains(" < ") && asks.contains(" <= "), "the first and the last triangle of a leaf are asked for before one is read:\n{tree}");
    let otherwise = behind.split_once("\n      } else {\n").map_or("", |x| x.1).lines().next().unwrap_or("").trim();
    assert!(otherwise.contains(" | (uint(true) << 5u)") && count(turns[0], "= b2[") == 3, "a leaf that is in doubt is read by the turn done again only:\n{tree}");
    let one_by_one = turns[1].rsplit_once("while (true) {").unwrap().1;
    assert!(one_by_one.find("trouble").unwrap() < one_by_one.find("= b2[").unwrap(), "a leaf that is in doubt is asked for each triangle before it is read:\n{tree}");
    assert_eq!((count(gathered, "way0 = 1u;"), count(gathered, "if (way0 == 1u) {")), (1, 1), "a way out below many conditions is told behind them:\n{gathered}");
}

#[test]
fn a_walk_through_a_grid_asks_once_a_turn_and_ends_with_its_answer() {
    const LOOP_MERGE: u16 = 246;
    const SELECTION_MERGE: u16 = 247;
    const RETURN: u16 = 253;
    let dir = folder("grid", &repository().join("tests/foreign/linux"));
    std::fs::write(dir.join("grid.dream"), include_str!("data/grid.dream")).unwrap();
    let built = good(dream(&dir, &["build", "-O", "--accept-assume", "--emit=ir", "--target=x86_64-linux", "grid.dream", "-o", "grid"]), "grid");
    let made = orders_of(&built);
    assert_eq!(made.len(), 1);
    let loops: Vec<usize> = (0..made[0].len()).filter(|k| made[0][*k] == LOOP_MERGE).collect();
    let within = &made[0][loops[0]..];
    let count = |some: &dyn Fn(u16) -> bool| within.iter().filter(|o| some(**o)).count();
    assert_eq!((loops.len(), count(&|o| o == SELECTION_MERGE), count(&|o| (170..=179).contains(&o)), count(&|o| o == RETURN)), (1, 5, 4, 3), "loops, conditions, comparisons of whole numbers, ends");
}

#[test]
fn groups_do_in_a_browser_what_they_do_on_a_processor() {
    let chrome = std::env::var("DREAM_CHROME").unwrap_or("google-chrome".into());
    if Command::new(&chrome).arg("--version").output().is_err() {
        return foreign::skipped("groups in a browser", &format!("there is no {chrome} here, and DREAM_CHROME names no other"));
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
        page::node("services.mjs", &[&dir, &dir.join("made.expect"), Path::new("done")]);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}

#[test]
#[cfg(target_os = "linux")]
fn no_kernel_takes_more_instructions_on_an_amd_card_than_are_written_down() {
    const DRIVER: &str = "/usr/share/vulkan/icd.d/radeon_icd.json";
    const HEADER: &str = "/usr/include/vulkan/vulkan.h";
    const WRITTEN: &str = include_str!("data/instructions_on_amd.txt");
    if let Some(missing) = [DRIVER, HEADER].into_iter().find(|f| !Path::new(f).exists()) {
        return foreign::skipped("the instructions on an AMD card", &format!("{missing} is not here"));
    }
    let dir = folder("groups-amd", &repository().join("bench/shaders/together"));
    let built = good(dream(&dir, &["build", "-O", "--accept-assume", "--emit=ir", "--target=x86_64-linux", "table.dream", "-o", "table"]), "table");
    let shaders: Vec<String> = built.lines().filter_map(|l| l.strip_prefix("global ")?.split_once(" x").map(|x| x.1.trim_end()).filter(|x| x.starts_with("03022307"))).enumerate().map(|(k, hex)| {
        let name = format!("{k}.spv");
        let code: Vec<u8> = (0..hex.len() / 2).map(|at| u8::from_str_radix(&hex[at * 2..][..2], 16).unwrap()).collect();
        std::fs::write(dir.join(&name), code).unwrap();
        name
    }).collect();
    std::fs::write(dir.join("instructions.c"), include_str!("data/instructions.c")).unwrap();
    good(Command::new("cc").args(["-O1", "instructions.c", "-o", "instructions", "-lvulkan"]).current_dir(&dir).output().unwrap(), "instructions.c");
    let mut count = Command::new(dir.join("instructions"));
    count.args(&shaders).current_dir(&dir).env("VK_DRIVER_FILES", DRIVER).env("RADV_FORCE_FAMILY", "navi31").env("XDG_RUNTIME_DIR", &dir).env("MESA_SHADER_CACHE_DISABLE", "true");
    let said = good(count.output().unwrap(), "instructions");
    let ((card, now), (known, before)) = (said.split_once('\n').unwrap(), WRITTEN.split_once('\n').unwrap());
    if card.split('-').next() != Some(known) {
        return foreign::skipped("the instructions on an AMD card", &format!("they are written down for {known}, here is {card}"));
    }
    let numbers = |t: &str| t.lines().map(|l| l.parse().unwrap_or(0)).collect::<Vec<u32>>();
    let (now, before) = (numbers(now), numbers(before));
    let more: Vec<String> = now.iter().zip(&before).enumerate().filter(|(_, (now, before))| now > before).map(|(k, (now, before))| format!("{}: {now} instead of {before}", dir.join(&shaders[k]).display())).collect();
    assert!(more.is_empty() && now.len() == before.len(), "{} kernels, {} are written down\n{}\n{said}", now.len(), before.len(), more.join("\n"));
}
