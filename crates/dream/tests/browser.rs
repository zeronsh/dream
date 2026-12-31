#[path = "common/page.rs"]
mod page;
#[path = "common/skipped.rs"]
mod told;

use page::{Site, build, node, repository, scratch};
use std::path::Path;
use std::sync::{Mutex, MutexGuard, PoisonError};
use told::skipped;

const PAGE: &str = include_str!("../src/web/page.html");

static ONE_AT_A_TIME: Mutex<()> = Mutex::new(());

fn chrome() -> Option<MutexGuard<'static, ()>> {
    let name = std::env::var("DREAM_CHROME").unwrap_or("google-chrome".into());
    if std::process::Command::new(&name).arg("--version").output().is_err() {
        skipped("pages in a browser", &format!("there is no {name} here, and DREAM_CHROME names no other"));
        return None;
    }
    Some(ONE_AT_A_TIME.lock().unwrap_or_else(PoisonError::into_inner))
}

fn looks_as_before(name: &str, source: &str) {
    let Some(_held) = chrome() else { return };
    let dir = scratch(name);
    let site = Site::start(&dir, &repository().join("examples/web").join(source));
    node("examples.mjs", &[&dir, Path::new(name), &repository().join(format!("tests/web/pictures/{name}.png")), Path::new(&site.address)]);
    drop(site);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_page_asks_a_program_to_read_a_large_file() {
    looks_as_before("rides", "rides/main.dream");
}

#[test]
fn moving_shapes_follow_the_mouse() {
    looks_as_before("shapes", "shapes.dream");
}

#[test]
fn the_gpu_moves_and_draws_many_stars() {
    looks_as_before("stars", "stars.dream");
}

fn says(name: &str, last: &str) {
    let Some(_held) = chrome() else { return };
    let (dir, own) = (scratch(name), repository().join("tests/web"));
    build(&own.join(format!("{name}.dream")), &dir.join(format!("{name}.wasm")), &["-O"]);
    std::fs::write(dir.join("index.html"), PAGE.replace("NAME", name)).unwrap();
    std::fs::copy(own.join("later.js"), dir.join("later.js")).unwrap();
    node("services.mjs", &[&dir, &own.join(format!("{name}.expect")), Path::new(last)]);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_program_reaches_what_a_page_offers() {
    says("services", "done");
}

#[test]
fn the_gpu_counts_paints_and_names_mistakes() {
    says("card", "painted");
}

#[test]
fn functions_of_dream_run_on_the_card_as_on_the_processor() {
    says("shaders", "[100, 50, 33, 25, 20]");
}

#[test]
fn a_run_of_many_groups_starts_hardly_more_than_it_needs() {
    says("rows_of_groups", "counted");
    says("places", "found");
}

#[test]
fn a_shader_is_written_as_a_person_writes_it() {
    says("plain", "told");
}

#[test]
fn a_function_of_a_shader_stays_a_function() {
    says("kept", "kept");
}

#[test]
fn the_gpu_draws_what_kernels_count_and_reads_its_depths() {
    says("meshes", "drawn");
}

#[test]
fn the_gpu_draws_numbers_colors_and_depths_at_once() {
    says("surfaces", "drawn");
}

fn tells(name: &str, source: &Path, trouble: &str) {
    let dir = scratch(&format!("{name}_ends"));
    let site = Site::start(&dir, source);
    node("shader_trouble.mjs", &[Path::new(&site.address), Path::new(trouble)]);
    drop(site);
    std::fs::remove_dir_all(&dir).unwrap();
}

fn ends(name: &str, line: usize) {
    let Some(_held) = chrome() else { return };
    tells(name, &repository().join(format!("tests/web/{name}.dream")), &format!("{name}.dream:{line}: nine is not a divisor, on the graphics card"));
}

#[test]
fn what_is_written_during_a_pass_does_not_get_ahead_of_it() {
    says("written", "written");
    let Some(_held) = chrome() else { return };
    let (dir, own) = (scratch("written_ways"), repository().join("tests/web"));
    let source = std::fs::read_to_string(own.join("written.dream")).unwrap();
    ["dream.toml", "dream.lock"].iter().for_each(|name| _ = std::fs::copy(own.join(name), dir.join(name)).unwrap());
    for way in 0..6 {
        let program = dir.join(format!("way_{way}.dream"));
        std::fs::write(&program, source.replace("WAY: u32 = 9", &format!("WAY: u32 = {way}"))).unwrap();
        tells(&format!("way_{way}"), &program, "what a list of commands uses cannot be written before it is sent");
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_panic_on_the_card_ends_the_program() {
    ends("shader_trouble", 7);
}

#[test]
fn a_panic_on_the_card_is_told_when_nothing_is_read() {
    ends("quiet_trouble", 8);
}

#[test]
fn a_panic_on_the_card_is_told_after_many_equal_frames() {
    ends("late_trouble", 7);
}

#[test]
fn turns_that_repeat_change_and_swap_leave_what_the_processor_counts() {
    says("turns", "the same");
}

#[test]
fn the_gpu_is_given_values_of_all_sizes() {
    says("given", "given");
}

#[test]
fn a_socket_of_a_page_loses_nothing_and_ends_with_its_program() {
    let Some(_held) = chrome() else { return };
    let dir = scratch("sockets");
    build(&repository().join("tests/web/sockets.dream"), &dir.join("sockets.wasm"), &["-O"]);
    let page = PAGE.replace("NAME", "sockets").replace("start({ say })", "start({ say, args: [location.search.slice(1)] })");
    std::fs::write(dir.join("index.html"), page).unwrap();
    node("sockets.mjs", &[&dir]);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_page_outlives_a_lost_card_other_sizes_and_too_many_events() {
    let Some(_held) = chrome() else { return };
    let dir = scratch("life");
    build(&repository().join("tests/web/life.dream"), &dir.join("life.wasm"), &["-O"]);
    let page = PAGE.replace("NAME", "life").replace("start({ say })", "start({ say, args: [location.search.slice(1)] })");
    std::fs::write(dir.join("index.html"), page).unwrap();
    node("life.mjs", &[&dir]);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn every_function_for_the_card_reads_several_pictures() {
    let Some(_held) = chrome() else { return };
    let dir = scratch("pictures_many");
    let site = Site::start(&dir, &repository().join("tests/web/pictures_many.dream"));
    node("pictures_many.mjs", &[Path::new(&site.address)]);
    drop(site);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn frames_that_repeat_make_nothing_new_on_the_card() {
    let Some(_held) = chrome() else { return };
    let dir = scratch("steady");
    let site = Site::start(&dir, &repository().join("tests/web/steady.dream"));
    node("steady.mjs", &[Path::new(&site.address)]);
    drop(site);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn what_is_prepared_is_made_beside_the_page_and_once() {
    let Some(_held) = chrome() else { return };
    let dir = scratch("prepared");
    let site = Site::start(&dir, &repository().join("tests/web/prepared.dream"));
    node("prepared.mjs", &[Path::new(&site.address)]);
    drop(site);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_page_shows_why_its_program_ended() {
    let Some(_held) = chrome() else { return };
    let dir = scratch("problem");
    let site = Site::start(&dir, &repository().join("tests/web/problem.dream"));
    node("problem.mjs", &[Path::new(&site.address)]);
    drop(site);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_page_asks_for_its_module_and_the_card_side_by_side() {
    let Some(_held) = chrome() else { return };
    let dir = scratch("ahead");
    let site = Site::start(&dir, &repository().join("examples/web/stars.dream"));
    node("ahead.mjs", &[Path::new(&site.address)]);
    drop(site);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_debugger_stops_at_lines_and_names_functions() {
    let Some(_held) = chrome() else { return };
    for (how, callers) in [(&["--debug"][..], &["steps.all:11", "steps.main:20", "start:16"][..]), (&["-O", "-g"], &["start:11"])] {
        let dir = scratch("steps");
        build(&repository().join("tests/web/steps.dream"), &dir.join("steps.wasm"), how);
        std::fs::write(dir.join("index.html"), PAGE.replace("NAME", "steps")).unwrap();
        let args: Vec<&Path> = std::iter::once(dir.as_path()).chain(callers.iter().map(Path::new)).collect();
        node("debugger.mjs", &args);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}

#[test]
fn players_of_one_server_see_each_other() {
    let Some(_held) = chrome() else { return };
    let (dir, game) = (scratch("embers"), repository().join("examples/embers"));
    build(&game.join("page.dream"), &dir.join("page.wasm"), &["-O"]);
    std::fs::copy(game.join("page.html"), dir.join("page.html")).unwrap();
    let built = std::process::Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "--no-cache", "-O", "-o"]).arg(dir.join("server")).arg(game.join("main.dream")).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    node("embers.mjs", &[&dir]);
    std::fs::remove_dir_all(&dir).unwrap();
}
