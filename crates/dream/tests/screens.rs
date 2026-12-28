#![cfg(target_os = "linux")]

#[path = "common/foreign.rs"]
mod shared;

use dream_base::par::par_map;
use shared::*;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdout, Command, Stdio};
use std::sync::mpsc::{channel, Receiver};
use std::time::{Duration, Instant};

const GIVES_UP_AFTER: Duration = Duration::from_secs(600);
const MODES: [&[&str]; 2] = [&[], &["-O"]];

fn has(program: &str) -> bool {
    std::env::var_os("PATH").is_some_and(|p| std::env::split_paths(&p).any(|d| d.join(program).is_file()))
}

struct Running(Child);

impl Drop for Running {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

struct Server {
    _run: Running,
    _said: ChildStdout,
    name: String,
}

fn x_server() -> Option<Server> {
    if !has("Xvfb") {
        skipped("screens", "this system has no Xvfb");
        return None;
    }
    let mut run = Command::new("Xvfb").args(["-displayfd", "1", "-screen", "0", "800x600x24", "-ac", "-noreset", "-nolisten", "tcp"]).stdout(Stdio::piped()).stderr(Stdio::null()).spawn().unwrap();
    let mut said = BufReader::new(run.stdout.take().unwrap());
    let mut line = String::new();
    said.read_line(&mut line).unwrap();
    let name = format!(":{}", line.trim());
    Some(Server { _run: Running(run), _said: said.into_inner(), name })
}

fn built(name: &str, mode: usize) -> PathBuf {
    let dir = folder(&format!("screen-{name}-{mode}"), &repository().join("tests/foreign/linux"));
    let file = format!("{name}.dream");
    good(dream(&dir, &[&["build", "--accept-assume"], MODES[mode % 2], &[&file, "-o", "program"]].concat()), &file);
    dir.join("program")
}

fn on(program: &Path, server: &str) -> Command {
    let mut c = on_a_card(program);
    c.env_remove("WAYLAND_DISPLAY").env_remove("XAUTHORITY").env("DBUS_SESSION_BUS_ADDRESS", "unix:path=/nowhere").env("DISPLAY", server).current_dir(program.parent().unwrap());
    c
}

#[test]
fn programs_draw_with_vulkan() {
    let Some(server) = x_server() else { return };
    par_map(2, 1, |i| {
        let name = "vulkan";
        let program = built(name, i);
        let said = good(on(&program, &server.name).output().unwrap(), name);
        if is_skipped(name, &said) {
            return;
        }
        assert_eq!(said, std::fs::read_to_string(program.with_file_name(format!("{name}.expect"))).unwrap(), "{name} {:?}", MODES[i]);
    });
}

fn draws_on_when_no_picture_was_free(command: Command) {
    let run = Watched::start(command);
    let said = run.lines.recv_timeout(GIVES_UP_AFTER).expect("no frame came after none of the pictures was free");
    assert!(is_skipped("frames", &said) || said == include_str!("../../../tests/foreign/linux/frames.expect").trim_end(), "{said}");
}

#[test]
fn a_program_that_found_no_free_picture_gets_another_frame() {
    let Some(server) = x_server() else { return };
    par_map(2, 1, |mode| draws_on_when_no_picture_was_free(on(&built("frames", mode), &server.name)));
}

struct Watched {
    run: Running,
    lines: Receiver<String>,
}

impl Watched {
    fn start(mut command: Command) -> Watched {
        let mut run = command.stdout(Stdio::piped()).spawn().unwrap();
        let said = BufReader::new(run.stdout.take().unwrap());
        let (tell, lines) = channel();
        std::thread::spawn(move || said.lines().map_while(Result::ok).all(|l| tell.send(l).is_ok()));
        Watched { run: Running(run), lines }
    }
    fn until(&self, wanted: &str) -> Vec<String> {
        let end = Instant::now() + GIVES_UP_AFTER;
        let mut all = vec![];
        loop {
            match self.lines.recv_timeout(end.saturating_duration_since(Instant::now())) {
                Ok(l) if l == wanted => return all,
                Ok(l) => all.push(l),
                Err(_) => panic!("no `{wanted}` after {all:?}"),
            }
        }
    }
}

#[test]
fn a_window_of_x11_shows_and_hears() {
    if !has("xdotool") || !has("import") {
        return skipped("screens", "this system has no xdotool or no import of ImageMagick");
    }
    par_map(2, 1, |mode| {
        let Some(server) = x_server() else { return };
        let program = built("window", mode);
        let tell = |args: &[&str]| good(on(Path::new("/usr/bin/env"), &server.name).arg("xdotool").args(args).output().unwrap(), "xdotool").trim().to_owned();
        let window = Watched::start(on(&program, &server.name));
        window.until("drawn");
        let id = tell(&["search", "--name", "^watched$"]);
        tell(&["windowfocus", "--sync", &id]);
        tell(&["type", "aB"]);
        assert_eq!(window.until("up Char('b')").iter().filter(|l| l.starts_with("text")).collect::<Vec<_>>(), ["text a", "text B"]);
        tell(&["key", "Return"]);
        window.until("down Enter false");
        good(on(Path::new("/usr/bin/env"), &server.name).args(["setxkbmap", "de"]).output().unwrap(), "setxkbmap");
        tell(&["key", "udiaeresis"]);
        window.until("text ü");
        tell(&["keydown", "x"]);
        window.until("down Char('x') true");
        tell(&["keyup", "x"]);
        window.until("up Char('x')");
        tell(&["mousemove", "--window", &id, "70", "40", "click", "1", "click", "1"]);
        window.until("pushed 70 40 1");
        window.until("pushed 70 40 2");
        tell(&["key", "ctrl+c"]);
        window.until("up Char('c')");
        let mut other = on(&program, &server.name);
        assert_eq!(good(other.arg("paste").output().unwrap(), "the other program"), "pasted from the program ü\n");
        tell(&["key", "ctrl+g"]);
        window.until("chosen 7");
        let offer = || {
            tell(&["mousemove", "--window", &id, "30", "30", "click", "3"]);
            window.until("offered");
        };
        offer();
        tell(&["key", "Up", "Return"]);
        window.until("chosen 3");
        for (keys, answer) in [(&["Return"][..], "answer 0"), (&["Tab", "Return"], "answer 1"), (&["Escape"], "answer 2")] {
            offer();
            tell(&["key", "Down", "Return"]);
            window.until("chosen 2");
            let question = tell(&["search", "--sync", "--name", "^Really[?]$"]);
            tell(&["windowfocus", "--sync", &question]);
            tell(&[&["key"], keys].concat());
            window.until(answer);
            tell(&["windowfocus", "--sync", &id]);
        }
        tell(&["windowsize", &id, "400", "250"]);
        window.until("size 400 250");
        let end = Instant::now() + GIVES_UP_AFTER;
        loop {
            let shot = on(Path::new("/usr/bin/env"), &server.name).args(["import", "-window", &id, "-depth", "8", "rgb:-"]).output().unwrap();
            if shot.stdout.len() == 400 * 250 * 3 && shot.stdout.chunks(3).all(|p| p == [0x30, 0x50, 0x80]) {
                break;
            }
            assert!(Instant::now() < end, "the picture of the window is wrong: {} bytes", shot.stdout.len());
        }
        tell(&["windowclose", &id]);
        window.until("closing");
    });
}

const BUS: &str = r#"<busconfig><type>session</type><listen>unix:dir=/tmp</listen><auth>EXTERNAL</auth><policy context="default"><allow send_destination="*" eavesdrop="true"/><allow eavesdrop="true"/><allow own="*"/></policy></busconfig>"#;

fn session() -> Option<Server> {
    if !has("dbus-daemon") {
        return None;
    }
    let plan = std::env::temp_dir().join(format!("dream-session-{}.conf", std::process::id()));
    std::fs::write(&plan, BUS).unwrap();
    let mut run = Command::new("dbus-daemon").arg("--config-file").arg(&plan).args(["--nofork", "--print-address"]).stdout(Stdio::piped()).stderr(Stdio::null()).spawn().unwrap();
    let mut said = BufReader::new(run.stdout.take().unwrap());
    let mut line = String::new();
    said.read_line(&mut line).unwrap();
    std::fs::remove_file(plan).unwrap();
    Some(Server { _run: Running(run), _said: said.into_inner(), name: line.trim().into() })
}

#[test]
fn a_window_at_rest_costs_nothing() {
    let Some(server) = x_server() else { return };
    let program = built("window", 6);
    let session = session();
    for bus in [Some("unix:path=/nowhere"), session.as_ref().map(|s| s.name.as_str())].into_iter().flatten() {
        let mut command = on(&program, &server.name);
        command.env("DBUS_SESSION_BUS_ADDRESS", bus);
        let window = Watched::start(command);
        window.until("drawn");
        let status = format!("/proc/{}/status", window.run.0.id());
        let slept = || -> u64 { std::fs::read_to_string(&status).unwrap().lines().find_map(|l| l.strip_prefix("voluntary_ctxt_switches:")).unwrap().trim().parse().unwrap() };
        let end = Instant::now() + Duration::from_secs(60);
        let mut before = slept();
        loop {
            std::thread::sleep(Duration::from_millis(500));
            let now = slept();
            if now == before { break }
            assert!(Instant::now() < end, "a window at rest wakes in every half second of a minute, with the session {bus}");
            before = now;
        }
        std::thread::sleep(Duration::from_secs(1));
        let woke = slept() - before;
        assert!(woke < 3, "a window at rest woke {woke} times in a second, with the session {bus}");
    }
}

#[test]
fn a_window_of_wayland_shows() {
    if !has("weston") {
        return skipped("screens", "this system has no weston");
    }
    let place = PathBuf::from(format!("/tmp/dream-screen-{}", std::process::id()));
    std::fs::create_dir_all(&place).unwrap();
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(&place, std::fs::Permissions::from_mode(0o700)).unwrap();
    {
        let mut server = Command::new("weston");
        server.args(["--backend=headless", "--socket=dream-test", "--idle-time=0", "--no-config"]).env("XDG_RUNTIME_DIR", &place).env_remove("WAYLAND_DISPLAY").env_remove("DISPLAY");
        let _run = Running(server.stdout(Stdio::null()).stderr(Stdio::null()).spawn().unwrap());
        let end = Instant::now() + GIVES_UP_AFTER;
        while !place.join("dream-test").exists() {
            assert!(Instant::now() < end, "weston does not start");
            std::thread::sleep(Duration::from_millis(20));
        }
        par_map(2, 1, |mode| {
            let mut run = on_a_card(built("window", 2 + mode));
            run.arg("brief").env("DBUS_SESSION_BUS_ADDRESS", "unix:path=/nowhere").env("XDG_RUNTIME_DIR", &place).env("WAYLAND_DISPLAY", "dream-test").env_remove("DISPLAY");
            assert!(good(run.output().unwrap(), "a window of Wayland").contains("drawn\n"));
            let mut run = on_a_card(built("frames", 2 + mode));
            run.env("DBUS_SESSION_BUS_ADDRESS", "unix:path=/nowhere").env("XDG_RUNTIME_DIR", &place).env("WAYLAND_DISPLAY", "dream-test").env_remove("DISPLAY");
            draws_on_when_no_picture_was_free(run);
        });
    }
    let _ = std::fs::remove_dir_all(&place);
}

#[test]
fn without_a_screen_there_is_an_error() {
    let program = built("window", 4);
    let o = on(&program, "").output().unwrap();
    assert!(o.status.code() == Some(1), "{o:?}");
}

fn words_of(std: &str, name: &str, len: usize) -> Vec<u32> {
    let text = std.split_once(&format!("const {name}: [u32; {len}] = [")).and_then(|t| t.1.split_once(']')).unwrap_or_else(|| panic!("ui.paint has no {name} of {len} words")).0;
    text.split(',').map(|w| w.trim().replace('_', "")).filter(|w| !w.is_empty()).map(|w| w.strip_prefix("0x").map_or_else(|| w.parse(), |h| u32::from_str_radix(h, 16)).unwrap()).collect()
}

fn under_wine(program: &Path, server: &str) -> Command {
    let dir = program.parent().unwrap();
    let (fonts, own) = (dir.join("Microsoft/Windows"), format!("set LOCALAPPDATA=Z:{}&&", dir.display()).replace('/', "\\"));
    std::fs::create_dir_all(&fonts).unwrap();
    let _ = std::os::unix::fs::symlink("/usr/share/fonts", fonts.join("Fonts"));
    let mut c = on_a_card("wine");
    c.args(["cmd", "/c", &own]).arg(program.file_name().unwrap()).envs([("WINEDEBUG", "-all"), ("VKD3D_CONFIG", "virtual_heaps"), ("DISPLAY", server)]).env_remove("WAYLAND_DISPLAY").current_dir(dir);
    c
}

fn built_for_windows(name: &str, from: &str, mode: usize) -> PathBuf {
    let dir = folder(&format!("wine-{name}-{mode}"), &repository().join(from));
    let file = format!("{name}.dream");
    good(dream(&dir, &[&["build", "--accept-assume", "--target=x86_64-windows"], MODES[mode], &[&file, "-o", "program.exe"]].concat()), &file);
    dir.join("program.exe")
}

#[test]
fn std_draws_with_direct3d_and_compiles_no_shader() {
    if !has("wine") {
        return skipped("screens", "this system has no wine");
    }
    let Some(server) = x_server() else { return };
    for mode in 0..2 {
        let program = built_for_windows("paint", "tests/foreign/packages", mode);
        let said = good(under_wine(&program, &server.name).env("WINEDLLOVERRIDES", "d3dcompiler_47=d").output().unwrap(), "paint").replace("\r\n", "\n");
        if !is_skipped("paint", &said) {
            assert_eq!(said, std::fs::read_to_string(repository().join("tests/foreign/packages/paint.expect")).unwrap(), "{:?}", MODES[mode]);
        }
    }
    let Some(compiler) = std::env::var_os("DREAM_D3D_COMPILER") else {
        return skipped("shaders for Windows", "DREAM_D3D_COMPILER names no compiler of Microsoft for wine");
    };
    let program = built_for_windows("compiled", "tests/shaders", 0);
    let said = good(under_wine(&program, &server.name).arg(compiler).args(["paint.hlsl", "corner", "vs_5_0", "paint", "ps_5_0"]).output().unwrap(), "compiled.dream");
    let std = std::fs::read_to_string(repository().join("packages/ui/src/ui/paint.dream")).unwrap();
    for (line, name) in said.lines().zip(["DIRECT_CORNER", "DIRECT_PAINT"]) {
        let made: Vec<u32> = line.split_once(':').unwrap().1.split_whitespace().map(|w| u32::from_str_radix(w.trim_start_matches("0x"), 16).unwrap()).collect();
        assert!(made == words_of(&std, name, made.len()), "{name} of ui.paint is not what paint.hlsl becomes");
    }
}

#[test]
fn shaders_of_ui_are_their_sources() {
    let from = repository().join("tests/shaders");
    let std = std::fs::read_to_string(repository().join("packages/ui/src/ui/paint.dream")).unwrap();
    let version = |c: &str| Command::new(c).arg("--version").output().is_ok_and(|o| o.status.success());
    let same = Command::new("glslangValidator").arg("--version").output().is_ok_and(|o| String::from_utf8_lossy(&o.stdout).contains("11:15.1.0"));
    if !same || !version("spirv-opt") {
        return skipped("screens", "this system has no glslang 15.1 with spirv-opt");
    }
    let dir = folder("shaders", &from);
    for (file, name) in [("paint.vert", "CORNER"), ("paint.frag", "PAINT")] {
        good(Command::new("glslangValidator").args(["-V", "--target-env", "vulkan1.3", "-g0", "-o", "made", file]).current_dir(&dir).output().unwrap(), file);
        good(Command::new("spirv-opt").args(["-O", "made", "-o", "small"]).current_dir(&dir).output().unwrap(), file);
        let made: Vec<u32> = std::fs::read(dir.join("small")).unwrap().chunks(4).map(|b| u32::from_le_bytes(b.try_into().unwrap())).collect();
        let held = words_of(&std, name, made.len());
        assert!(made == held, "{name} of ui.paint is not what {file} becomes");
    }
}

#[test]
fn a_program_holds_the_windows_of_its_own_system_only() {
    par_map(4, 1, |i| {
        let dir = folder(&format!("screen-own-{i}"), &repository().join("tests/foreign/linux"));
        let is_windows = i > 1;
        let target = if is_windows { "--target=x86_64-windows" } else { "--target=x86_64-linux" };
        good(dream(&dir, &[&["build", "--accept-assume", target], MODES[i % 2], &["window.dream", "-o", "program"]].concat()), "window.dream");
        let bytes = std::fs::read(dir.join("program")).unwrap();
        let holds = |text: &str| bytes.windows(text.len()).any(|w| w == text.as_bytes());
        assert_eq!((holds("WAYLAND_DISPLAY"), holds("DreamWindow")), (!is_windows, is_windows), "{target} {:?}", MODES[i % 2]);
    });
}

#[test]
fn a_window_alone_brings_nothing_that_draws() {
    const DRAWS: [&str; 14] = ["ui.typeface.", "ui.shelf.", "ui.fonts.", "ui.png.", "ui.cards.", "ui.graphics.", "ui.paint.", "ui.pixels.", "gpu.vulkan.", "gpu.vk.", "gpu.metal.", "gpu.direct.", "gpu.dx.", "gpu.web."];
    let dir = folder("screen-alone", &repository().join("tests/sizes"));
    par_map(3, 1, |i| {
        let target = ["--target=x86_64-linux", "--target=x86_64-windows", "--target=aarch64-macos"][i];
        let made = good(dream(&dir, &["build", "-O", "--accept-assume", "--emit=ir", target, "alone.dream"]), target);
        let named: Vec<&str> = made.lines().filter_map(|l| l.strip_prefix("func @")?.split('(').next()).collect();
        assert!(named.iter().any(|n| n.starts_with("ui.window.")), "{target}");
        let drawing: Vec<&&str> = named.iter().filter(|n| DRAWS.iter().any(|d| n.starts_with(d))).collect();
        assert!(drawing.is_empty(), "{target}: {drawing:?}");
    });
}
