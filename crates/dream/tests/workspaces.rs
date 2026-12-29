#[path = "common/places.rs"]
mod places;
#[path = "common/states.rs"]
mod states;
#[path = "common/skipped.rs"]
mod told;
#[path = "common/patient.rs"]
mod patient;

use places::{address_of, whole};
use states::wait_for_new_states;
use std::collections::BTreeSet;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

struct Place {
    folder: PathBuf,
}

fn said(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned() + &String::from_utf8_lossy(&o.stderr)
}

fn git(folder: &Path, args: &[&str]) {
    let identity = ["-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "init.defaultBranch=main"];
    let out = Command::new("git").arg("-C").arg(folder).args(identity).args(args).env("GIT_CONFIG_GLOBAL", "/dev/null").output().unwrap();
    assert!(out.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&out.stderr));
}

const CORE: &str = "pub fn double(n: u32) -> u32 { n *% 2 }\n\npub fn half(n: u32) -> u32 { n / 2 }\n\ntest \"double\" {\n    for n in 0u32..9 { assert double(n) == n +% n }\n}\n\ntest \"half\" {\n    assert half(4) == 2\n}\n";
const WEB: &str = "use core.double\n\npub fn page(n: u32) -> u32 { double(n) +% 1 }\n\ntest \"page\" {\n    for n in 0u32..9 { assert page(n) == n +% n +% 1 }\n}\n";
const SHOP: &str = "use web.page\nuse names.own\n\nfn main() needs Out {\n    Out.println(\"shop {page(1)} {own()}\")\n}\n";
const DESK: &str = "use core.half\nuse names.own\n\nfn main() needs Out {\n    Out.println(\"desk {half(8)} {own()}\")\n}\n";

impl Place {
    fn empty(name: &str) -> Place {
        let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("workspaces").join(name);
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(&folder).unwrap();
        Place { folder: whole(&folder) }
    }
    fn new(name: &str) -> Place {
        let p = Place::empty(name);
        p.write("dream.toml", "[workspace]\nmembers = [\"packages\", \"apps\"]\n");
        p.package("core", CORE);
        p.package("web", WEB);
        p.write("apps/shop/src/main.dream", SHOP);
        p.write("apps/shop/src/names.dream", "pub fn own() -> u32 { 1 }\n\ntest \"names of the shop\" {\n    assert own() == 1\n}\n");
        p.write("apps/desk/main.dream", DESK);
        p.write("apps/desk/names.dream", "pub fn own() -> str { \"two\" }\n\ntest \"names of the desk\" {\n    assert own() == \"two\"\n}\n");
        p
    }
    fn package(&self, name: &str, text: &str) {
        self.write(&format!("packages/{name}/dream.toml"), &format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\n"));
        self.write(&format!("packages/{name}/src/{name}.dream"), text);
    }
    fn write(&self, path: &str, text: &str) {
        let at = self.folder.join(path);
        std::fs::create_dir_all(at.parent().unwrap()).unwrap();
        std::fs::write(at, text).unwrap();
    }
    fn read(&self, path: &str) -> String {
        std::fs::read_to_string(self.folder.join(path)).unwrap()
    }
    fn forgets(&self) {
        self.once_nobody_writes(|own| std::fs::remove_dir_all(own));
    }
    fn moves_to(&self, kept: &Path) {
        let _ = std::fs::remove_dir_all(kept);
        self.once_nobody_writes(|own| std::fs::rename(own, kept));
    }
    fn once_nobody_writes(&self, goes: impl Fn(&Path) -> std::io::Result<()>) {
        let since = std::time::Instant::now();
        while let Err(e) = goes(&self.folder.join(".dream")) {
            assert!(cfg!(windows) && since.elapsed().as_secs() < 60, "{e}: what a build left behind still writes in its folder");
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
    }
    fn of_user(&self) -> PathBuf {
        self.folder.join(".dream/of_user")
    }
    fn dream(&self, folder: &str, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_dream")).args(args).current_dir(self.folder.join(folder)).env("NO_COLOR", "1").env("DREAM_DIAGNOSTICS", "text").env("XDG_CACHE_HOME", self.of_user()).output().unwrap()
    }
    #[track_caller]
    fn succeeds(&self, folder: &str, args: &[&str]) -> String {
        let o = self.dream(folder, args);
        assert!(o.status.success(), "dream {args:?} in `{folder}`: {}", said(&o));
        said(&o)
    }
    #[track_caller]
    fn fails(&self, folder: &str, args: &[&str], wanted: &[&str]) -> String {
        let o = self.dream(folder, args);
        let text = said(&o);
        assert_eq!(o.status.code(), Some(1), "dream {args:?} in `{folder}`: {text}");
        wanted.iter().for_each(|w| assert!(text.contains(w), "dream {args:?} does not say `{w}`:\n{text}"));
        text
    }
    #[track_caller]
    fn tested(&self, folder: &str, args: &[&str], counts: &str) {
        let o = self.dream(folder, &[&["test"], args].concat());
        assert!(said(&o).lines().any(|l| l == counts), "dream test {args:?} does not say `{counts}`:\n{}", said(&o));
        assert_eq!(o.status.success(), counts.contains(" 0 failed"), "{}", said(&o));
    }
    fn built(&self, name: &str) -> PathBuf {
        self.folder.join(".dream/build").join(name).with_added_extension(std::env::consts::EXE_EXTENSION)
    }
    fn runs(&self, name: &str) -> String {
        let o = Command::new(self.built(name)).output().unwrap_or_else(|e| panic!("{name}: {e}"));
        said(&o)
    }
}

#[test]
fn all_members_are_checked_built_and_tested_at_once() {
    let p = Place::new("at-once");
    p.succeeds("", &["check", "."]);
    p.succeeds("", &["build", "."]);
    assert_eq!((p.runs("shop"), p.runs("desk")), ("shop 3 1\n".into(), "desk 4 two\n".into()));
    p.tested("", &["."], "5 passed, 0 failed");
    assert_eq!(p.succeeds("", &["run", "shop"]), "shop 3 1\n");
    assert_eq!(p.succeeds("", &["run", "apps/desk"]), "desk 4 two\n");
    assert_eq!(p.succeeds("apps/shop", &["run"]), "shop 3 1\n");
    assert!(!p.folder.join("apps/shop/.dream").exists() && !p.folder.join("dream.lock").exists());

    p.package("core", &CORE.replace("n / 2", "n / two"));
    let text = p.fails("", &["check", "."], &["packages/core/src/core.dream:3:", "two"]);
    assert_eq!(text.matches("error[E").count(), 1, "{text}");
    p.fails("apps/desk", &["check"], &["core.dream:3:"]);
    p.fails("", &["check", "web"], &["core.dream:3:"]);
    p.package("core", CORE);
    p.write("apps/desk/main.dream", &DESK.replace("own()}", "own() + 1}"));
    p.fails("", &["build"], &["apps/desk/main.dream:5:"]);
    p.succeeds("", &["check", "packages"]);
    p.succeeds("", &["check", "shop", "core"]);
    p.fails("", &["check", "nothing"], &["nothing"]);
    p.write("apps/desk/main.dream", &DESK.replace("use names.own\n", "use names\n").replace("use core.half\n", ""));
    let text = p.fails("", &["check", "."], &["`use names.own`", "`use core.half`"]);
    assert!(!text.contains('@'), "{text}");
}

#[test]
fn a_program_that_is_built_is_there_whatever_was_chosen_before() {
    let p = Place::new("chosen");
    p.succeeds("", &["build", "."]);
    std::fs::remove_file(p.built("shop")).unwrap();
    p.succeeds("", &["build", "."]);
    assert_eq!(p.runs("shop"), "shop 3 1\n");
    p.package("web", &WEB.replace("+% 1", "+% 2"));
    p.succeeds("", &["build", "desk"]);
    p.succeeds("", &["build", "apps"]);
    assert_eq!((p.runs("shop"), p.runs("desk")), ("shop 4 1\n".into(), "desk 4 two\n".into()));
    for release in [true, false, true] {
        p.package("core", &CORE.replace("*% 2", if release { "*% 5" } else { "*% 3" }));
        p.succeeds("", if release { &["build", ".", "--release"] } else { &["build", "."] });
        assert_eq!(p.runs("shop"), if release { "shop 7 1\n" } else { "shop 5 1\n" });
    }
    p.write("apps/shop/src/main.dream", &SHOP.replace("shop ", "store "));
    p.write("apps/new/main.dream", "fn main() needs Out {\n    Out.println(\"new\")\n}\n");
    p.succeeds("", &["build", "."]);
    assert_eq!((p.runs("shop"), p.runs("new")), ("store 7 1\n".into(), "new\n".into()));
}

#[test]
fn a_program_is_built_again_when_a_file_it_holds_changes() {
    let p = Place::new("held-files");
    let edit = |path: &str, text: &str| {
        std::thread::sleep(std::time::Duration::from_millis(40));
        p.write(path, text);
    };
    p.write("packages/core/data/x.txt", "one");
    p.write("apps/shop/page.html", "page");
    p.package("core", &format!("const DATA: str = file_text! {{ \"data/x.txt\" }}\npub fn data() -> str {{ DATA }}\n\n{CORE}"));
    p.write("apps/shop/src/main.dream", "use core.data\n\nconst PAGE: str = file_text! { \"page.html\" }\n\nfn main() needs Out {\n    Out.println(\"{PAGE} {data()} {comptime Package.has(\"more.html\")}\")\n}\n");
    for how in ["--debug", "--release"] {
        p.succeeds("", &["build", ".", how]);
        edit("packages/core/data/x.txt", &format!("two{how}"));
        p.succeeds("", &["build", ".", how]);
        edit("apps/shop/page.html", &format!("other{how}"));
        p.succeeds("", &["build", ".", how]);
        assert_eq!(p.runs("shop"), format!("other{how} two{how} false\n"));
        edit("apps/shop/more.html", "");
        p.succeeds("", &["build", ".", how]);
        assert_eq!(p.runs("shop"), format!("other{how} two{how} true\n"));
        assert!(p.succeeds("", &["build", ".", how]).contains("nothing had changed"));
        std::fs::remove_file(p.folder.join("apps/shop/more.html")).unwrap();
    }
}

#[test]
fn only_tests_that_an_edit_reaches_run_again() {
    let p = Place::new("tests");
    p.tested("", &["."], "5 passed, 0 failed");
    p.tested("", &["."], "0 passed, 0 failed, 5 unchanged");
    p.tested("", &[".", "--again"], "5 passed, 0 failed");
    p.package("core", &CORE.replace("n *% 2", "n *% 2 +% (n >> 20)"));
    p.tested("", &["."], "2 passed, 0 failed, 3 unchanged");
    p.package("core", &CORE.replace("*% 2", "*% 3"));
    for _ in 0..2 {
        p.tested("", &["."], "0 passed, 2 failed, 3 unchanged");
    }
    let json = p.dream("", &["test", ".", "--json"]);
    let text = String::from_utf8_lossy(&json.stdout).into_owned();
    assert_eq!((text.matches("\"unchanged\":true").count(), text.matches("\"passed\":false").count()), (3, 2), "{text}");
    p.package("core", CORE);
    p.tested("", &["."], "0 passed, 0 failed, 5 unchanged");
    p.tested("", &["core", "web"], "0 passed, 0 failed, 3 unchanged");
    p.tested("", &["packages", "apps/desk"], "0 passed, 0 failed, 4 unchanged");
    p.tested("", &["apps"], "0 passed, 0 failed, 2 unchanged");
}

#[test]
fn a_test_that_reads_the_world_always_runs_again() {
    let p = Place::new("world");
    p.package("web", "use std.os.{OsClock, OsEnv, OsFs}\nuse std.rand.{OsRand, system_seed}\nuse std.rt\n\ntest \"how many processors\" {\n    let n = rt.cpu_count()\n    assert n > 0\n}\n\nfn moment() -> u64 {\n    provide Clock = OsClock {}\n    Clock.now().nanos\n}\n\ntest \"the time goes on\" {\n    provide Clock = OsClock {}\n    assert Clock.now().nanos > 0\n}\n\ntest \"the time behind a function\" {\n    let m = moment()\n    assert m > 0\n}\n\ntest \"the date\" {\n    provide Clock = OsClock {}\n    assert Clock.time().seconds > 0\n}\n\ntest \"chance\" {\n    provide Rand = OsRand {}\n    assert Rand.next() | 1 != 0\n}\n\ntest \"a seed\" {\n    let s = system_seed()\n    assert s | 1 != 0\n}\n\ntest \"a variable\" {\n    provide Env = OsEnv {}\n    if Env.get(\"HOME\") is Some(h) { assert h.len < 9999 }\n}\n\ntest \"a file\" {\n    provide Fs = OsFs {}\n    let t = Fs.read_text(\"none.txt\") else { \"\".to_string() }\n    assert t.len == 0\n}\n\ntest \"only numbers\" {\n    for n in 0u32..9 { assert n +% n == n *% 2 }\n}\n\ntest \"only a list\" {\n    var l: Vec<u32> = Vec.new()\n    for n in 0u32..99 { l.push(n) }\n    assert l.len == 99\n}\n");
    p.tested("", &["web"], "10 passed, 0 failed");
    p.tested("", &["web"], "8 passed, 0 failed, 2 unchanged");
}

#[test]
fn members_that_would_disturb_each_other_are_worked_on_alone() {
    let p = Place::new("apart");
    p.package("web", "pub struct Page { pub n: u32 }\n");
    let shows = |text: &str| format!("use web.Page\n\nimpl Display for Page {{\n    fn fmt(self, mut out: Fmt) {{ out.write(\"{text}\") }}\n}}\n\nfn main() needs Out {{\n    Out.println(\"{{Page {{ n: 3 }}}}\")\n}}\n");
    p.write("apps/shop/src/main.dream", &shows("shop {self.n}"));
    p.write("apps/desk/main.dream", &shows("desk {self.n}"));
    for how in ["check", "build", "test"] {
        p.succeeds("", &[how, ".", "--no-cache"]);
        p.forgets();
    }
    p.succeeds("", &["check", "."]);
    p.succeeds("", &["build", "."]);
    assert_eq!((p.runs("shop"), p.runs("desk")), ("shop 3\n".into(), "desk 3\n".into()));
    p.write("apps/desk/main.dream", &DESK.replace("half(8)", "half(6)"));
    p.succeeds("", &["build", "."]);
    assert_eq!((p.runs("shop"), p.runs("desk")), ("shop 3\n".into(), "desk 3 two\n".into()));
    p.write("apps/desk/main.dream", &shows("desk {self.n}"));
    p.write("apps/third/main.dream", "fn main( {}\n");
    p.forgets();
    for _ in 0..2 {
        let text = p.fails("", &["check", "."], &["apps/third/main.dream:1:"]);
        assert_eq!(text.matches("1 error").count(), 1, "{text}");
    }
}

#[cfg(unix)]
fn closed(folder: &Path) -> impl Drop {
    use std::os::unix::fs::PermissionsExt as _;
    struct Closed(PathBuf);
    impl Drop for Closed {
        fn drop(&mut self) {
            std::fs::set_permissions(&self.0, std::fs::Permissions::from_mode(0o755)).unwrap();
        }
    }
    std::fs::set_permissions(folder, std::fs::Permissions::from_mode(0)).unwrap();
    Closed(folder.to_owned())
}

#[cfg(windows)]
fn closed(folder: &Path) -> std::fs::File {
    use std::os::windows::fs::OpenOptionsExt as _;
    const ALSO_A_FOLDER: u32 = 0x0200_0000;
    std::fs::File::options().read(true).share_mode(0).custom_flags(ALSO_A_FOLDER).open(folder).unwrap()
}

#[cfg(unix)]
fn nobody_may_read(folder: &Path) -> bool {
    let is_so = std::fs::read_dir(folder).is_err();
    if !is_so {
        told::skipped("folders that nobody may read", "this user may read all");
    }
    is_so
}

#[cfg(unix)]
#[test]
fn a_folder_that_nobody_may_read_is_left_out_with_a_warning() {
    let p = Place::new("forbidden");
    p.write("apps/data/deep/main.dream", "fn main( {}\n");
    let folder = p.folder.join("apps/data");
    let _closed = closed(&folder);
    if !nobody_may_read(&folder) {
        return;
    }
    let is_told_once = |text: String| assert_eq!((text.matches("warning: `apps/data` is left out").count(), text.matches("error:").count()), (1, 0), "{text}");
    for how in ["check", "check", "build", "test"] {
        is_told_once(p.succeeds("", &[how, "."]));
    }
    p.write("dream.toml", "[workspace]\n");
    is_told_once(p.succeeds("", &["check", "."]));
    p.package("web", "pub struct Page { pub n: u32 }\n");
    let shows = |text: &str| format!("use web.Page\n\nimpl Display for Page {{\n    fn fmt(self, mut out: Fmt) {{ out.write(\"{text}\") }}\n}}\n\nfn main() needs Out {{\n    Out.println(\"{{Page {{ n: 3 }}}}\")\n}}\n");
    p.write("apps/shop/src/main.dream", &shows("shop"));
    p.write("apps/desk/main.dream", &shows("desk"));
    is_told_once(p.succeeds("", &["check", "."]));
    is_told_once(p.succeeds("", &["check", "."]));
    p.write("apps/third/main.dream", "fn main( {}\n");
    let text = p.fails("", &["check", "."], &["apps/third/main.dream:1:"]);
    assert_eq!(text.matches("warning: `apps/data` is left out").count(), 1, "{text}");
}

#[cfg(unix)]
#[test]
fn a_listed_folder_that_nobody_may_read_is_an_error() {
    let p = Place::new("forbidden-listed");
    p.write("dream.toml", "[workspace]\nmembers = [\"packages\", \"apps\", \"data\"]\n");
    p.write("data/main.dream", "fn main() {}\n");
    p.succeeds("", &["check", "."]);
    let folder = p.folder.join("data");
    let _closed = closed(&folder);
    if nobody_may_read(&folder) {
        p.fails("", &["check", "."], &["dream.toml:2: cannot look into `data`"]);
    }
}

#[cfg(windows)]
#[test]
fn a_folder_that_another_program_holds_is_an_error() {
    let p = Place::new("held");
    p.write("apps/third/main.dream", "fn main( {}\n");
    for member in ["apps/third", "apps"] {
        let held = closed(&p.folder.join(member));
        p.fails("", &["check", "."], &["cannot look into", member]);
        drop(held);
        p.fails("", &["check", "."], &["apps/third/main.dream:1:"]);
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_folder_that_cannot_be_read_for_another_reason_is_an_error() {
    use std::os::unix::ffi::OsStrExt as _;
    let p = Place::new("odd-name");
    p.write("apps/third/main.dream", "fn main() {}\n");
    let odd = p.folder.join("apps/third").join(std::ffi::OsStr::from_bytes(b"\xff"));
    std::fs::write(&odd, "").unwrap();
    p.fails("", &["check", "."], &["cannot look into `apps/third`"]);
    std::fs::remove_file(odd).unwrap();
    p.succeeds("", &["check", "."]);
}

#[test]
fn what_was_noted_of_a_member_holds_only_as_long_as_it_is_true() {
    let p = Place::new("noted");
    p.package("web", "pub struct Page { pub n: u32 }\n\ntest \"a page\" { assert Page { n: 3 }.n == 3 }\n");
    let shows = |name: &str| format!("use web.Page\n\nimpl Display for Page {{\n    fn fmt(self, mut out: Fmt) {{ out.write(\"{name} {{self.n}}\") }}\n}}\n\nfn main() needs Out {{\n    Out.println(\"{{Page {{ n: 3 }}}}\")\n}}\n\ntest \"{name}\" {{ assert 1 + 1 == 2 }}\n");
    p.write("apps/shop/src/main.dream", &shows("shop"));
    let desk = shows("desk");
    let kept = p.folder.with_file_name("noted-kept");
    let edits = [("impl Display", "imp Display"), ("use web.Page", "use web.Pag"), ("use web.Page", "use web.Page\nuse nowhere.x"), ("impl Display for Page", "impl Page"), ("1 + 1 == 2", "1 + 1 == true")];
    let without_counts = |o: Output| said(&o).lines().filter(|l| !l.contains(" passed, 0 failed")).collect::<Vec<_>>().join("\n");
    for (before, after) in edits {
        for how in ["check", "build", "test"] {
            p.write("apps/desk/main.dream", &desk);
            p.succeeds("", &["check", "."]);
            assert!(p.read(".dream/apart").contains("apps/desk/main.dream\n"));
            p.write("apps/desk/main.dream", &desk.replace(before, after));
            let incremental = without_counts(p.dream("", &[how, "."]));
            p.moves_to(&kept);
            assert_eq!(incremental, without_counts(p.dream("", &[how, "."])), "{how} after `{before}` became `{after}`");
        }
    }
    p.write("apps/desk/main.dream", &desk);
    p.succeeds("", &["check", "."]);
    std::fs::remove_file(p.folder.join("packages/web/src/web.dream")).unwrap();
    for how in ["check", "build", "test"] {
        let incremental = said(&p.dream("", &[how, "."]));
        assert!(incremental.contains("cannot read packages/web/src/web.dream") && !incremental.contains("apps/desk"), "{incremental}");
        p.moves_to(&kept);
        assert_eq!(incremental, said(&p.dream("", &[how, "."])), "{how} without the main file of a package");
        p.forgets();
        std::fs::rename(&kept, p.folder.join(".dream")).unwrap();
    }
}

#[test]
fn commands_that_look_at_a_new_workspace_at_once_say_what_one_says() {
    let p = &Place::new("new-at-once");
    p.package("web", "pub struct Page { pub n: u32 }\n");
    for name in ["shop", "desk", "third", "fourth"] {
        p.write(&format!("apps/{name}/main.dream"), &format!("use web.Page\n\nimpl Display for Page {{\n    fn fmt(self, mut out: Fmt) {{ out.write(\"{name} {{self.n}}\") }}\n}}\n\nfn main() needs Out {{\n    Out.println(\"{{Page {{ n: 3 }}}}\")\n}}\n"));
    }
    std::fs::remove_dir_all(p.folder.join("apps/shop/src")).unwrap();
    for _ in 0..6 {
        let _ = std::fs::remove_dir_all(p.folder.join(".dream"));
        std::thread::scope(|s| {
            for how in ["check", "test", "check", "test", "check", "build"] {
                s.spawn(|| p.succeeds("", &[how, "."]));
            }
        });
        assert_eq!(p.read(".dream/apart").lines().count(), 4);
    }
    let desk = p.read("apps/desk/main.dream");
    for how in ["check", "test", "build", "check", "test", "build"] {
        p.write("apps/desk/main.dream", &desk);
        std::thread::scope(|s| {
            for _ in 0..3 {
                s.spawn(|| p.dream("", &["check", "."]));
            }
            std::thread::sleep(std::time::Duration::from_millis(30));
            p.write("apps/desk/main.dream", &desk.replace("web.Page", "web.Leaf"));
            for how in [how, "check"] {
                s.spawn(move || p.fails("", &[how, "."], &["apps/desk/main.dream:1:", "`Leaf`"]));
            }
        });
    }
}

#[test]
fn what_is_found_for_one_target_is_said_once_when_another_one_is_planned_again() {
    let p = Place::new("targets-again");
    p.package("web", "pub struct Page { pub n: u32 }\n");
    std::fs::remove_dir_all(p.folder.join("apps/shop")).unwrap();
    p.write("apps/desk/main.dream", "fn main() { let n: u32 = true }\n");
    p.write("apps/page/dream.toml", "[program]\ntarget = \"wasm32-wasi\"\n");
    for name in ["page", "leaf"] {
        p.write(&format!("apps/{name}/main.dream"), "use web.Page\n\nimpl Display for Page {\n    fn fmt(self, mut out: Fmt) { out.write(\"{self.n}\") }\n}\n\nfn main() needs Out { Out.println(\"{Page { n: 3 }}\") }\n");
    }
    p.write("apps/leaf/dream.toml", &p.read("apps/page/dream.toml"));
    for _ in 0..2 {
        let text = p.fails("", &["check", "."], &["apps/desk/main.dream:1:"]);
        assert_eq!((text.matches("apps/desk/main.dream:1:").count(), text.matches("apps/page").count(), text.matches("apps/leaf").count()), (1, 1, 1), "{text}");
    }
}

#[test]
fn a_member_is_named_once_when_another_process_changes_what_was_noted() {
    let p = Place::new("named-once");
    p.package("web", "pub struct Page { pub n: u32 }\n");
    for name in ["desk", "shop"] {
        let _ = std::fs::remove_dir_all(p.folder.join("apps").join(name));
        p.write(&format!("apps/{name}/main.dream"), &format!("use web.Page\n\nimpl Display for Page {{\n    fn fmt(self, mut out: Fmt) {{ out.write(\"{name} {{self.n}}\") }}\n}}\n\nfn main() needs Out {{\n    Out.println(\"{{Page {{ n: 3 }}}}\")\n}}\n"));
    }
    for _ in 0..6 {
        let _ = std::fs::remove_dir_all(p.folder.join(".dream"));
        let mut child = Command::new(env!("CARGO_BIN_EXE_dream")).args(["check", "."]).current_dir(&p.folder).env("XDG_CACHE_HOME", p.of_user()).stdout(Stdio::piped()).spawn().unwrap();
        let mut said = vec![];
        for line in BufReader::new(child.stdout.take().unwrap()).lines() {
            said.push(line.unwrap());
            if said == ["apps/desk"] {
                p.write(".dream/apart", "apps/desk/main.dream\n");
            }
        }
        assert!(patient::status(&mut child).success());
        assert_eq!(said, ["apps/desk", "apps/shop"]);
    }
}

#[test]
fn a_file_that_a_package_shares_with_the_program_beside_it_is_read_again_by_both() {
    let p = Place::new("shared");
    let area = |by: u32| format!("pub fn area() -> u32 {{ {by} }}\n");
    let shows = |name: &str, more: &str| format!("use shapes.area\n{more}\nfn main() needs Out {{ Out.println(\"{name} {{area()}}\") }}\n");
    p.package("shapes", &area(1));
    p.write("packages/shapes/src/main.dream", &shows("shapes", ""));
    p.write("apps/desk/main.dream", &shows("desk", ""));
    for how in [&["build", "."][..], &["build", ".", "--release"]] {
        for by in 1..5 {
            p.write("packages/shapes/src/shapes.dream", &area(by));
            if by == 3 {
                p.write("packages/shapes/src/more.dream", "pub fn more() -> u32 { 1 }\n");
                p.write("packages/shapes/src/main.dream", &shows("shapes", "use more.more\n"));
            }
            p.succeeds("", how);
            assert_eq!((p.runs("desk"), p.runs("shapes")), (format!("desk {by}\n"), format!("shapes {by}\n")), "{how:?}");
        }
        let broken = "pub fn area() -> u32 { 1 } }\n";
        p.write("packages/shapes/src/shapes.dream", broken);
        let after = said(&p.dream("", how));
        let _ = std::fs::remove_dir_all(p.folder.join(".dream"));
        assert_eq!(after, said(&p.dream("", how)));
    }
}

const GIVES_A_TYPE: &str = "pub trait First {
    type One
    fn number(self) -> u32
}
pub trait Second { type One }

pub struct Both<A, B> { pub a: A, pub b: B }
pub struct Twice<A> { pub a: A }

impl<A, B> First for Both<A, B> {
    type One = A
    fn number(self) -> u32 { 7 }
}
impl<A> First for Twice<A> {
    type One = A
    fn number(self) -> u32 { 8 }
}
impl<A> Second for Twice<A> { type One = u64 }
";

#[test]
fn an_associated_type_of_another_package_is_found_as_its_methods_are() {
    let p = Place::empty("associated");
    p.write("dream.toml", "[workspace]\nmembers = [\"packages\", \"apps\"]\n");
    p.package("core", GIVES_A_TYPE);
    p.package("web", "use core.{Both, Second, Twice}\n\npub macro shown(input: Tokens) -> Code {\n    quote {\n        fn first(x: Both<u8, u8>.One) -> Both<u8, u8>.One { x }\n        fn large() -> Twice<u8>.One { 70000 }\n    }\n}\n");
    let main = |uses: &str, more: &str| format!("use core.{{Both{uses}}}\nuse web.shown\n\nshown! {{}}\n\nfn main() needs Out {{\n    let both = Both {{ a: 1u32, b: true }}\n    let one: Both<u32, bool>.One = both.a\n    Out.println(\"{{both.number()}} {{one}} {{first(2)}} {{large()}}\")\n{more}}}\n");
    p.write("apps/shop/src/main.dream", &main("", ""));
    assert_eq!(p.succeeds("apps/shop", &["run"]), "7 1 2 70000\n");
    let twice = "    let twice: Twice<bool>.One = true\n    Out.println(\"{twice}\")\n";
    p.write("apps/shop/src/main.dream", &main(", Twice", twice));
    let told = said(&p.dream("apps/shop", &["check"]));
    let expected = ["error[E0241]: `One` is ambiguous: `Twice<bool>` has one from each of `First` and `Second`", "src/main.dream:10:28", "name the trait that is meant: `use core.First` or `use core.Second`", "1 error"];
    assert!(expected.iter().all(|e| told.contains(e)), "{told}");
    p.write("apps/shop/src/main.dream", &main(", First, Twice", twice));
    assert_eq!(p.succeeds("apps/shop", &["run"]), "7 1 2 70000\ntrue\n");
    p.package("core", &GIVES_A_TYPE.replace("impl<A, B> First for Both<A, B> {\n    type One = A\n", "impl<A, B> First for Both<A, B> {\n    type One = u64\n"));
    let told = said(&p.dream("apps/shop", &["check"]));
    assert!(told.contains("error[E0200]: expected `u64`, found `u32`") && told.contains("src/main.dream:8:36"), "{told}");
    p.package("core", &GIVES_A_TYPE.replace("pub trait Second", "trait Second"));
    p.package("web", "pub macro shown(input: Tokens) -> Code { quote { fn first(x: u8) -> u8 { x }  fn large() -> u8 { 3 } } }\n");
    p.write("apps/shop/src/main.dream", &main(", Twice", twice));
    let told = said(&p.dream("apps/shop", &["fix"]));
    assert!(std::fs::read_to_string(p.folder.join("apps/shop/src/main.dream")).unwrap().contains("use core.First\n"), "{told}");
    assert_eq!(p.succeeds("apps/shop", &["run"]), "7 1 2 3\ntrue\n");
}

#[test]
fn a_remark_or_a_file_that_nobody_reads_starts_no_whole_check() {
    let p = Place::new("remarks");
    p.package("web", &format!("@trusted\n\n{WEB}\nconst NOTE: str = file_text! {{ \"note.txt\" }}\n\npub fn note() -> str {{ NOTE }}\n"));
    p.write("packages/web/note.txt", "a note");
    let begin = std::time::Instant::now();
    while p.succeeds("", &["check", ".", "--time"]).contains("not prepared yet") {
        assert!(begin.elapsed().as_secs() < 300, "std is not laid aside");
        std::thread::sleep(std::time::Duration::from_millis(100));
        p.forgets();
    }
    p.forgets();
    p.succeeds("", &["check", "."]);
    wait_for_new_states(&p.folder);
    let web = p.read("packages/web/src/web.dream");
    let steps = [
        ("packages/web/dream.toml", format!("# a remark\n\n{}", p.read("packages/web/dream.toml"))),
        ("dream.toml", format!("\n{}", p.read("dream.toml"))),
        ("packages/web/unused.txt", "nobody reads this".to_owned()),
        ("packages/web/src/web.dream", format!("\n// a remark\n{web}")),
        ("packages/web/src/web.dream", web.clone()),
    ];
    for (path, text) in steps {
        p.write(path, &text);
        std::thread::sleep(std::time::Duration::from_millis(40));
        let told = p.succeeds("", &["check", ".", "--time"]);
        wait_for_new_states(&p.folder);
        assert!(told.contains("\ncompare "), "{path}: {told}");
        assert!(!p.succeeds("", &["check", ".", "--time"]).contains("\ncheck "), "{path}: it is known by now");
    }
    p.write("packages/web/dream.toml", "[package]\nname = \"web\"\nversion = \"0.2.0\"\n");
    assert!(!p.succeeds("", &["check", ".", "--time"]).contains("\ncompare "), "a program can ask for the version");
}

#[test]
fn what_comes_from_outside_is_listed_once_at_the_root() {
    let p = Place::new("outside");
    p.write("beside/dream.toml", "[package]\nname = \"beside\"\nversion = \"2.0.0\"\n");
    p.write("beside/src/beside.dream", "pub fn nine() -> u32 { 9 }\n");
    p.fails("apps/shop", &["add", "../../beside"], &["\"beside\" to `members`", "dream.toml"]);
    std::fs::rename(p.folder.join("beside"), p.folder.with_file_name("outside-beside")).unwrap_or_else(|_| {
        std::fs::remove_dir_all(p.folder.with_file_name("outside-beside")).unwrap();
        std::fs::rename(p.folder.join("beside"), p.folder.with_file_name("outside-beside")).unwrap();
    });
    assert!(p.succeeds("apps/shop", &["add", "../../packages/core"]).contains("`use core` is enough"));
    p.succeeds("apps/shop", &["add", "../../../outside-beside"]);
    assert!(p.read("dream.toml").contains("beside = { path = \"../outside-beside\" }") && p.read("dream.toml").contains("[workspace]"));
    assert!(p.read("dream.lock").contains("beside") && !p.folder.join("apps/shop/dream.toml").exists());
    p.write("apps/desk/main.dream", &DESK.replace("use core.half", "use beside.nine as half").replace("half(8)", "half()"));
    p.package("web", &WEB.replace("use core.double", "use beside.nine\nuse core.double").replace("+% 1", "+% nine()").replace("+% n +% 1 }", "+% n +% 9 }"));
    p.succeeds("", &["build", "."]);
    assert_eq!((p.runs("shop"), p.runs("desk")), ("shop 11 1\n".into(), "desk 9 two\n".into()));
    p.tested("", &["."], "5 passed, 0 failed");
    assert_eq!(p.succeeds("apps/desk", &["update"]), "nothing is newer\n");

    p.write("packages/web/dream.toml", "[package]\nname = \"web\"\nversion = \"0.1.0\"\n\n[dependencies]\nbeside = { path = \"../../../outside-beside\" }\n");
    p.fails("", &["check", "."], &["packages/web/dream.toml:6", "listed once, at its root", "`use beside` is enough"]);
    p.write("packages/web/dream.toml", "[package]\nname = \"web\"\nversion = \"0.1.0\"\n");
    p.succeeds("apps/desk", &["remove", "beside"]);
    assert!(!p.read("dream.toml").contains("beside"));
    p.fails("", &["check", "."], &["there is no module `beside`"]);
}

#[test]
fn trusted_code_of_members_is_accepted_by_nobody_and_that_of_others_once_for_all() {
    let p = Place::new("trust");
    let trusted = "@trusted\n\nuse std.memory.ready\n\npub fn first(at: ptr<u32>) -> u32\n    requires ready(at, 1)\n{\n    at.load()\n}\n\npub fn one() -> u32 { 1 }\n";
    p.package("web", trusted);
    p.write("apps/shop/src/main.dream", "use web.one\n\nfn main() needs Out {\n    Out.println(\"{one()}\")\n}\n");
    let own = p.succeeds("", &["build", "."]);
    assert!(!own.contains("E0723"), "{own}");
    let other = Place::empty("trust-other");
    other.write("dream.toml", "[package]\nname = \"other\"\nversion = \"1.0.0\"\n");
    other.write("src/other.dream", trusted);
    p.succeeds("", &["add", "../trust-other"]);
    for app in ["shop/src", "desk"] {
        p.write(&format!("apps/{app}/main.dream"), "use other.one\n\nfn main() needs Out {\n    Out.println(\"{one()}\")\n}\n");
    }
    p.fails("", &["check", "."], &["E0723", "other"]);
    p.succeeds("apps/desk", &["trust", "--accept", "other"]);
    assert!(p.read("dream.lock").contains("accepted"), "{}", p.read("dream.lock"));
    p.succeeds("", &["build", "."]);
    assert_eq!((p.runs("shop"), p.runs("desk")), ("1\n".into(), "1\n".into()));
    p.succeeds("apps/shop", &["check"]);
}

#[test]
fn packages_in_a_circle_are_named_whoever_is_looked_at() {
    let p = Place::new("circle");
    p.package("core", &format!("use web.page as other\n\n{CORE}"));
    p.fails("", &["check", "."], &["E0725", "`core` -> `web` -> `core`"]);
    p.fails("", &["check", "core"], &["E0725", "circle"]);
    p.package("core", CORE);
    p.succeeds("", &["check", "."]);
}

#[test]
fn a_folder_with_members_that_is_no_workspace_says_how_to_become_one() {
    let p = Place::new("hint");
    let root = p.read("dream.toml");
    std::fs::remove_file(p.folder.join("dream.toml")).unwrap();
    p.fails("", &["check", "."], &["[workspace]", "members = [\"apps\", \"packages\"]"]);
    p.write("dream.toml", "[workspace]\nmembers = [\"apps\", \"packages\"]\n");
    p.succeeds("", &["check", "."]);
    p.write("dream.toml", "[workspace]\n");
    p.succeeds("", &["check", "."]);
    p.write("dream.toml", &root);
}

#[test]
fn a_new_member_says_where_it_belongs() {
    let p = Place::new("new");
    assert!(p.succeeds("", &["new", "--package", "packages/numbers"]).contains("use it with `use numbers`"));
    assert!(p.succeeds("apps", &["new", "till"]).contains("it belongs to ../dream.toml"));
    assert!(p.succeeds("", &["new", "tools/count"]).contains("add \"tools/count\" to `members`"));
    let ignores = |f: &str| p.folder.join(f).join(".gitignore").exists();
    assert!(!ignores("packages/numbers") && !ignores("apps/till") && ignores("tools/count"));
    p.write("apps/till/src/main.dream", "use numbers.double\n\nfn main() needs Out {\n    Out.println(\"{double(21)}\")\n}\n");
    assert_eq!(p.succeeds("", &["run", "till"]), "42\n");
    p.tested("", &["."], "6 passed, 0 failed");
}

#[test]
fn formatting_the_root_formats_its_members_and_nothing_else() {
    let p = Place::new("fmt");
    let ugly = "fn main( ) { }\n";
    p.write("tests/wrong.dream", ugly);
    p.write("apps/shop/src/names.dream", "pub fn own( ) -> u32 { 1 }\n");
    p.fails("", &["fmt", "--check", "."], &["names.dream"]);
    p.succeeds("", &["fmt"]);
    assert_eq!(p.read("apps/shop/src/names.dream"), "pub fn own() -> u32 { 1 }\n");
    assert_eq!(p.read("tests/wrong.dream"), ugly);
    p.succeeds("", &["fmt", "tests"]);
    assert_ne!(p.read("tests/wrong.dream"), ugly);
}

#[test]
fn every_package_is_compared_with_its_own_last_version() {
    let p = Place::new("compare");
    git(&p.folder, &["init", "-q"]);
    p.write(".gitignore", ".dream\n");
    git(&p.folder, &["add", "-A"]);
    git(&p.folder, &["commit", "-q", "-m", "x"]);
    let text = p.succeeds("", &["compare"]);
    assert!(text.contains("core: no tag is a version of it yet") && text.contains("web: no tag"), "{text}");
    git(&p.folder, &["tag", "core-v0.1.0"]);
    git(&p.folder, &["tag", "web-v0.1.0"]);
    p.package("core", &CORE.replace("half", "part"));
    p.package("web", &WEB.replace("page(n: u32) -> u32 { double(n) +% 1 }", "page(n: u32) -> u64 { double(n) as u64 }").replace("n +% n +% 1", "(n +% n) as u64"));
    p.fails("", &["compare"], &["fn core.half is gone", "fn web.page: result was `u32` and is `u64`"]);
    let one = p.fails("", &["compare", "core"], &["fn core.half is gone"]);
    assert!(!one.contains("web"), "{one}");
    p.write("packages/core/dream.toml", "[package]\nname = \"core\"\nversion = \"0.2.0\"\n");
    p.succeeds("", &["compare", "packages/core", "core-v0.1.0"]);
}

#[test]
fn names_are_looked_up_in_all_members() {
    let p = Place::new("names");
    let text = p.succeeds("", &["query", "core.double"]);
    assert!(text.contains("packages/core/src/core.dream:1:8") && text.contains("packages/web/src/web.dream:3:"), "{text}");
    let text = p.succeeds("", &["query", "packages/core/src/core.dream:3:8"]);
    assert!(text.contains("apps/desk/main.dream:5:"), "{text}");
    let text = p.succeeds("", &["query", "own"]);
    assert!(text.contains("apps/desk/names.dream:1:") && text.contains("apps/shop/src/names.dream:1:") && !text.contains('@'), "{text}");
    let text = p.succeeds("", &["api"]);
    assert!(text.contains("\ncore: double half") && text.contains("\nprograms: apps/desk apps/shop"), "{text}");
    assert!(p.succeeds("", &["api", "web.page"]).contains("fn page(n: u32) -> u32  [web]"));
}

#[test]
fn a_member_is_used_from_other_repositories_as_a_package_alone() {
    let p = Place::new("published");
    p.package("web", &WEB.replace("page", "sheet"));
    git(&p.folder, &["init", "-q"]);
    p.write(".gitignore", ".dream\n");
    git(&p.folder, &["add", "-A"]);
    git(&p.folder, &["commit", "-q", "-m", "x"]);
    git(&p.folder, &["tag", "web-v0.1.0"]);
    let user = Place::empty("published-user");
    let address = address_of(&p.folder);
    user.write("src/main.dream", "use web.sheet\n\nfn main() needs Out {\n    Out.println(\"{sheet(2)}\")\n}\n");
    user.succeeds("", &["add", &address, "--folder=packages/web"]);
    assert_eq!(user.succeeds("", &["run"]).lines().last(), Some("5"));
    assert!(user.read("dream.lock").contains("name = \"core\""), "{}", user.read("dream.lock"));
}

#[test]
fn members_for_another_system_are_built_for_it() {
    let p = Place::new("targets");
    p.write("apps/kernel/dream.toml", "[program]\ntarget = \"wasm32-wasi\"\n");
    p.write("apps/kernel/main.dream", "use core.double\n\nfn main() needs Out {\n    Out.println(\"{double(2)}\")\n}\n");
    p.succeeds("", &["check", "."]);
    p.succeeds("", &["build", "."]);
    assert!(std::fs::read(p.folder.join(".dream/build/kernel.wasm")).unwrap().starts_with(b"\0asm"));
    assert_eq!(p.runs("shop"), "shop 3 1\n");
    p.write("apps/kernel/dream.toml", "[program]\ntarget = \"wasm32\"\n");
    for how in ["check", "build", "test"] {
        let told = p.fails("", &[how, "."], &["apps/kernel/dream.toml: unknown target `wasm32`"]);
        assert_eq!(told.lines().count(), 1, "nothing is begun: {told}");
    }
}

#[test]
fn a_length_that_an_implementation_of_one_program_says_is_not_asked_for_in_the_others() {
    let p = Place::new("lengths");
    p.write("apps/desk/main.dream", "trait Wide { const WIDE: usize }\n\nimpl Wide for i32 { const WIDE: usize = 4 }\n\nfn main() needs Out {\n    let k = [0u8; i32.WIDE]\n    Out.println(\"{k.len}\")\n}\n");
    for how in [vec![], vec!["--release"], vec!["--no-cache"]] {
        p.succeeds("", &[vec!["build", "."], how].concat());
        assert_eq!((p.runs("shop"), p.runs("desk")), ("shop 3 1\n".into(), "4\n".into()));
    }
}

#[test]
fn what_one_program_hides_or_starts_changes_nothing_in_the_others() {
    const COUNTS: &str = "fn yes() -> bool { true }\n\nfn count(f: static fn() -> bool, all: Vec<String>) -> usize { if f() { all.len } else { 0 } }\n\nfn main() needs Out, Alloc {\n    let f: static fn() -> bool = yes\n    var (sum, last) = (0usize, \"\".to_string())\n    for i in 0..50usize {\n        let all: Vec<String> = (0..20usize).map(|k| \"{i} {k}\".to_string()).collect()\n        sum += count(f, all)\n        if i % 10 == 0 { last = \"at {i}\".to_string() }\n    }\n    Out.println(\"{sum} {last}\")\n}\n";
    const HIDES: &str = "@trusted\n\nuse std.intrinsics.ptr_to_int\n\nstruct Kept { at: usize }\n\nfn hide(p: ptr<u32>) -> Kept { Kept { at: ptr_to_int(p) } }\n\nfn main() needs Out, shared Alloc {\n    let all = [1u32, 2].par_map(|x| x + 1)\n    Out.println(\"{all[0] + all[1]}\")\n}\n";
    let p = Place::empty("told-apart");
    p.write("dream.toml", "[workspace]\nmembers = [\"apps\"]\n");
    p.write("apps/counts/main.dream", COUNTS);
    p.write("apps/hides/main.dream", HIDES);
    for how in ["check", "check", "build"] {
        let said = p.succeeds("", &[how, "."]);
        assert!(!said.contains("W0524"), "{how}: {said}");
    }
    for how in ["--debug", "--release"] {
        let said = p.succeeds("", &["build", ".", "--no-cache", how]);
        assert!(!said.contains("W0524"), "{said}");
        let alone = p.folder.join("alone").with_added_extension(std::env::consts::EXE_EXTENSION);
        p.succeeds("", &["build", "apps/counts", how, "-o", alone.to_str().unwrap()]);
        assert!(std::fs::read(&alone).unwrap() == std::fs::read(p.built("counts")).unwrap(), "{how}");
        assert_eq!((p.runs("counts"), p.runs("hides")), ("1000 at 40\n".into(), "5\n".into()));
    }
    p.write("dream.toml", "[workspace]\nmembers = [\"packages\", \"apps\"]\n");
    p.package("keeps", &HIDES[..HIDES.find("fn main").unwrap()].replace("fn hide", "pub fn hide").replace("struct Kept { at", "pub struct Kept { pub at"));
    for how in ["check", "build", "check"] {
        let said = p.succeeds("", &[how, "."]);
        assert!(!said.contains("W0524"), "{how}: {said}");
    }
    p.write("apps/both/main.dream", &format!("@trusted\n\nuse keeps.hide\nuse std.intrinsics.slice_ptr\n\nfn is_there() -> bool {{\n    let one = [1u32]\n    hide(slice_ptr(one[..])).at > 0\n}}\n\n{}", COUNTS.replace("    let f:", "    Out.println(\"{is_there()}\")\n    let f:")));
    for how in ["check", "build"] {
        let said = p.succeeds("", &[how, ".", "--accept-assume"]);
        assert!(said.contains("W0524") && said.contains("apps/both/main.dream") && !said.contains("apps/counts/main.dream"), "{how}: {said}");
    }
}

#[test]
fn a_program_is_the_same_whether_it_is_built_alone_or_with_all_others() {
    let p = Place::new("alone");
    p.write("packages/core/src/core.proof.dream", "ghost fn nothing() {}\n");
    p.write("apps/desk/main.dream", &DESK.replace("use core.half\nuse names.own", "use names.own\nuse web.page\nuse core.half").replace("half(8)", "half(page(4))"));
    for how in ["--debug", "--release"] {
        p.succeeds("", &["build", ".", how]);
        for (name, folder) in [("shop", "apps/shop"), ("desk", "apps/desk")] {
            let alone = p.folder.join("alone").with_added_extension(std::env::consts::EXE_EXTENSION);
            p.succeeds("", &["build", folder, how, "-o", alone.to_str().unwrap()]);
            assert!(std::fs::read(&alone).unwrap() == std::fs::read(p.built(name)).unwrap(), "{name} {how}");
        }
    }
}

#[test]
fn a_macro_sees_the_module_of_a_type_under_the_name_it_has_in_its_program() {
    const PLACED: &str = "pub trait Placed {\n    fn place() -> str\n}\n\npub comptime fn derive_placed(t: Type) -> Code {\n    let at = \"{t.module}.{t.name}\"\n    quote {\n        impl Placed for $t {\n            fn place() -> str { $at }\n        }\n    }\n}\n\n@derive(Placed)\npub struct Price { pub cents: u32 }\n\n";
    let p = Place::new("modules");
    p.package("core", &format!("{PLACED}{CORE}"));
    p.write("apps/desk/names.dream", "use core.{Placed, derive_placed}\n\n@derive(Placed)\npub struct Order { pub n: u32 }\n");
    p.write("apps/desk/main.dream", "use core.{Placed, Price}\nuse names.Order\n\nfn main() needs Out {\n    Out.println(\"{Order.place()} {Price.place()}\")\n}\n");
    p.succeeds("", &["build", "."]);
    assert_eq!(p.runs("desk"), "names.Order core.Price\n");
    assert_eq!(p.succeeds("apps/desk", &["run"]), "names.Order core.Price\n");
}

#[test]
fn what_several_threads_may_use_is_judged_in_every_program() {
    const SIZES: &str = "pub fn sizes(xs: [u64]) -> Vec<usize>\n    needs shared Alloc\n{\n    xs.par_map(|x| \"{x}\".len)\n}\n\n";
    let p = Place::new("threads");
    p.package("core", &format!("{SIZES}{CORE}"));
    let desk = |needs: &str, sum: &str| p.write("apps/desk/main.dream", &format!("use core.sizes\n\nfn main()\n    needs Out, {needs}\n{{\n    Out.println(\"{{{sum}}}\")\n}}\n"));
    desk("Alloc", "1");
    p.succeeds("", &["build", "."]);
    for _ in 0..2 {
        desk("Alloc", "sizes([7, 100]).len");
        p.fails("", &["check", "."], &["E0514", "apps/desk/main.dream:6:"]);
        p.fails("", &["build", "."], &["E0514", "apps/desk/main.dream:6:"]);
        desk("shared Alloc", "sizes([7, 100]).len");
        p.succeeds("", &["build", "."]);
        assert_eq!((p.runs("desk"), p.runs("shop")), ("2\n".into(), "shop 3 1\n".into()));
    }
    p.tested("", &["."], "4 passed, 0 failed");
    desk("shared Alloc, shared Io", "1");
    let whole = p.dream("", &["check", "."]);
    let alone = p.dream("apps/desk", &["check"]);
    assert_eq!((whole.status.code(), said(&whole)), (alone.status.code(), said(&alone).replace("main.dream:", "apps/desk/main.dream:")));
}

#[test]
fn a_callback_that_a_package_begins_to_run_on_another_thread_is_judged_where_it_is_given() {
    let p = Place::new("elsewhere");
    let core = |body: &str| p.package("core", &format!("use std.thread.outside\n\npub fn twice(probe: fn(u32)) needs Io {{\n    {body}\n    probe(2)\n}}\n\n{CORE}"));
    p.package("web", &format!("use core.twice\n\npub fn passed(probe: fn(u32)) needs Io {{ twice(|i| probe(i + 1)) }}\n\n{WEB}"));
    let desk = |act: &str| p.write("apps/desk/main.dream", &format!("use web.passed\n\nfn main()\n    needs Out, Io\n{{\n    var n = 0\n    passed(|i| {{ {act} }})\n    Out.println(\"{{n}}\")\n}}\n"));
    git(&p.folder, &["init", "-q"]);
    p.write(".gitignore", ".dream\n");
    let (here, there) = ("probe(1)", "outside(|| probe(1))");
    core(here);
    git(&p.folder, &["add", "-A"]);
    git(&p.folder, &["commit", "-q", "-m", "x"]);
    git(&p.folder, &["tag", "core-v0.1.0"]);
    git(&p.folder, &["tag", "web-v0.1.0"]);
    for _ in 0..2 {
        core(here);
        desk("n += i; Out.print(\"{i} \")");
        p.succeeds("", &["build", "."]);
        assert_eq!(p.runs("desk"), "2 3 5\n");
        p.succeeds("", &["compare"]);
        core(there);
        let told = p.fails("", &["build", "."], &["E0514", "apps/desk/main.dream:7:", "runs on another thread"]);
        assert!(!told.contains("web.dream"), "{told}");
        p.fails("", &["compare"], &["fn core.twice", "fn web.passed", "`probe` runs on another thread"]);
        desk("n += i");
        p.succeeds("", &["build", "."]);
        assert_eq!(p.runs("desk"), "5\n");
    }
}

#[test]
fn a_result_that_begins_to_look_into_another_argument_is_judged_where_the_function_is_called() {
    let p = Place::new("looks-into");
    let core = |result: &str, error: &str| p.package("core", &format!("pub fn pick(all: str, key: str) -> str fails str {{\n    if key.len == 0 {{ fail {error} }}\n    {result}\n}}\n\n{CORE}"));
    p.package("web", &format!("use core.pick\n\npub fn picked(all: str, key: str) -> str fails str {{ pick(all, key)? }}\n\n{WEB}"));
    p.write("apps/desk/main.dream", "use web.picked\nuse std.alloc.Heap\n\nfn key(n: u32) -> String\n    needs Alloc\n{\n    \"key {n}\".to_string()\n}\n\nfn found(all: str) -> str\n    needs Alloc\n    fails str\n{\n    picked(all, key(1))?\n}\n\nfn main()\n    needs Out\n{\n    provide Alloc = Heap {}\n    Out.println(try found(\"all\") catch e { e })\n}\n");
    git(&p.folder, &["init", "-q"]);
    p.write(".gitignore", ".dream\n");
    core("all", "\"none\"");
    git(&p.folder, &["add", "-A"]);
    git(&p.folder, &["commit", "-q", "-m", "x"]);
    git(&p.folder, &["tag", "core-v0.1.0"]);
    git(&p.folder, &["tag", "web-v0.1.0"]);
    for _ in 0..2 {
        core("all", "\"none\"");
        p.succeeds("", &["build", "."]);
        assert_eq!(p.runs("desk"), "all\n");
        p.succeeds("", &["compare"]);
        for (result, error, what) in [("if all.len > key.len { all } else { key }", "\"none\"", "the result"), ("all", "key", "the error")] {
            core(result, error);
            p.fails("", &["build", "."], &["E0504", "apps/desk/main.dream:14:", &format!("{what} would point into `this temporary value`")]);
            p.fails("", &["compare"], &["fn core.pick", "fn web.picked", &format!("{what} looks into `key`")]);
        }
    }
}

#[test]
fn a_parameter_that_begins_to_ask_for_what_is_written_is_judged_where_the_function_is_called() {
    let p = Place::new("asks-for-written");
    let core = |clause: &str| p.package("core", &format!("pub fn size(title: str{clause}) -> usize {{ title.len }}\n\n{CORE}"));
    p.write("apps/desk/main.dream", "use core.size\nuse std.alloc.Heap\n\nfn main()\n    needs Out\n{\n    provide Alloc = Heap {}\n    let title = \"{1 + 1} words\"\n    Out.println(\"{size(title)}\")\n}\n");
    git(&p.folder, &["init", "-q"]);
    p.write(".gitignore", ".dream\n");
    core("");
    git(&p.folder, &["add", "-A"]);
    git(&p.folder, &["commit", "-q", "-m", "x"]);
    git(&p.folder, &["tag", "core-v0.1.0"]);
    git(&p.folder, &["tag", "web-v0.1.0"]);
    for _ in 0..2 {
        core("");
        p.succeeds("", &["build", "."]);
        assert_eq!(p.runs("desk"), "7\n");
        core(" from ()");
        p.fails("", &["build", "."], &["E0505", "apps/desk/main.dream:9:", "parameter `title` of `size` takes only what is written in the program"]);
        p.fails("", &["compare"], &["fn core.size", "`title` says `from ()`"]);
    }
}

#[test]
fn types_of_two_modules_with_one_name_are_not_taken_for_each_other() {
    let p = Place::new("two-of-a-name");
    p.package("core", &format!("use std.pack.Pack\n\n@derive(Pack)\npub struct Price {{ pub cents: u32 }}\n\n{CORE}"));
    p.package("web", &format!("use std.pack.Pack\nuse core.Price\n\n@derive(Pack)\npub struct Page {{ pub price: Price }}\n\n{WEB}"));
    p.write("apps/desk/core.dream", "use std.pack.Pack\nuse web.Page\n\n@derive(Pack)\npub struct Price { pub page: Page }\n");
    p.write("apps/desk/main.dream", "use std.pack.shape_of\nuse core.Price\n\nfn main() needs Out, Alloc {\n    Out.println(\"{shape_of<Price>()}\")\n}\n");
    p.succeeds("", &["build", "."]);
    assert_eq!(p.runs("desk"), "{page:{price:{cents:u32}}}\n");
    assert_eq!(p.succeeds("apps/desk", &["run"]), "{page:{price:{cents:u32}}}\n");
}

#[test]
#[cfg(target_os = "linux")]
fn debug_information_is_named_after_the_main_file_of_its_own_program() {
    let p = Place::new("units");
    p.succeeds("", &["build", "."]);
    for (name, main) in [("shop", "apps/shop/src/main.dream"), ("desk", "apps/desk/main.dream")] {
        let wanted = format!("dream\0{main}\0.\0");
        assert!(std::fs::read(p.built(name)).unwrap().windows(wanted.len()).any(|w| w == wanted.as_bytes()), "{name}");
    }
}

#[test]
fn the_map_of_a_wasm_module_names_the_files_of_its_own_program() {
    let p = Place::new("wasm-maps");
    p.succeeds("", &["build", ".", "--target=wasm32-wasi"]);
    for (name, own, other) in [("shop", "apps/shop/src/main.dream", "apps/desk/"), ("desk", "apps/desk/main.dream", "apps/shop/")] {
        let map = p.read(&format!(".dream/build/wasm32-wasi/{name}.wasm.map"));
        let (_, rest) = map.split_once("\"sources\":[").unwrap();
        let sources = rest.split_once(']').unwrap().0;
        assert!(sources.contains(own) && !sources.contains(other), "{name}: {sources}");
    }
}

#[test]
fn what_dies_in_a_trusted_module_is_given_back_unless_its_package_frees_by_hand() {
    let p = Place::new("gives-back");
    p.package("bag", "@trusted\n\nuse std.alloc.{Alloc, Heap}\n\nstruct Shelf { names: Vec<String> = [] }\n\nfn add(mut s: Shelf, n: usize)\n    needs Alloc\n{\n    s.names.push(\"book {n}\".to_string())\n}\n\npub fn one() -> u32 { 1 }\n\ntest \"a shelf\" {\n    provide Alloc = Heap {}\n    var shelf = Shelf {}\n    for i in 0..9 { add(mut shelf, i) }\n    assert shelf.names.len == 9\n}\n");
    p.succeeds("", &["test", "bag"]);
    p.succeeds("", &["test", "bag", "--release"]);
    p.succeeds("", &["test", "."]);
    p.write("packages/bag/dream.toml", &(p.read("packages/bag/dream.toml") + "gives_back = false\n"));
    p.fails("", &["test", "bag"], &["10 blocks made here and never given back"]);
}

#[test]
fn what_one_program_implements_is_unknown_to_the_others() {
    let p = Place::new("worlds");
    p.package("core", "pub trait Named {\n    fn name(self) -> u32\n}\n\npub struct Tree { pub n: u32 }\n\npub fn name_of<T: Named>(x: T) -> u32 { x.name() }\n");
    p.package("web", "pub fn page(n: u32) -> u32 { n }\n");
    let app = |n: u32| format!("use core.{{Named, Tree, name_of}}\n\nimpl Named for Tree {{\n    fn name(self) -> u32 {{ self.n +% {n} }}\n}}\n\nfn main() needs Out {{\n    Out.println(\"{{name_of(Tree {{ n: 1 }})}}\")\n}}\n");
    p.write("apps/shop/src/main.dream", &app(10));
    p.write("apps/desk/main.dream", &app(20));
    p.succeeds("", &["build", "."]);
    assert_eq!((p.runs("shop"), p.runs("desk")), ("11\n".into(), "21\n".into()));
    p.write("apps/desk/main.dream", &app(20).replace("impl Named for Tree {\n    fn name(self) -> u32 { self.n +% 20 }\n}\n", ""));
    p.fails("", &["build", "."], &["apps/desk/main.dream", "Named"]);
    p.succeeds("", &["build", "shop"]);
}

#[test]
fn a_member_may_be_named_beside_a_folder() {
    let p = Place::new("named_beside");
    p.package("core", &CORE.replace("half(4) == 2", "half(4) == 3"));
    for args in [["test", "core", "apps/shop"], ["test", "core", "packages/web"]] {
        let o = p.dream("", &args);
        assert!(o.status.code() == Some(1) && said(&o).contains("FAILED core: half"), "{args:?}: {}", said(&o));
    }
    assert!(p.succeeds("", &["test", "page", "."]).contains("1 passed, 0 failed"));
}

const OF_APPLE: &str = "@trusted\n\nuse std.c.Foreign\nuse std.objc.objc\n\nobjc! {\n    from \"Foundation.framework\"\n\n    class NSProcessInfo {\n        fn processInfo() -> view NSProcessInfo\n        fn processorCount(self) -> usize\n    }\n}\n\npub fn cores() -> usize\n    needs Foreign\n{\n    NSProcessInfo.processInfo().processorCount()\n}\n";
const TELLS_CORES: &str = "use std.c.Foreign\n\nfn main()\n    needs Out, Foreign\n{\n    Out.println(\"{cores()}\")\n}\n";
const RIGHT: &str = "fn main()\n    needs Out\n{\n    Out.println(\"right\")\n}\n";

fn errors_in(text: &str) -> BTreeSet<String> {
    let lines: Vec<&str> = text.lines().collect();
    lines.windows(2).filter(|l| l[0].starts_with("error[") && l[1].trim_start().starts_with("--> ")).map(|l| format!("{} {}", l[0], l[1].trim_start())).collect()
}

fn this_target_and_another() -> [&'static str; 2] {
    if cfg!(target_os = "macos") { ["", "--target=x86_64-linux"] } else { ["", "--target=aarch64-macos"] }
}

#[test]
fn errors_that_only_the_machine_shows_are_told_for_one_and_for_many_programs() {
    let p = Place::empty("told-for-many");
    p.write("dream.toml", "[workspace]\nmembers = [\"packages\", \"apps\"]\n");
    p.package("cocoa", OF_APPLE);
    p.package("quiet", &OF_APPLE.replace("cores", "quiet_cores"));
    let own = [
        ("apple", format!("{OF_APPLE}\n{}", TELLS_CORES.replace("use std.c.Foreign\n\n", ""))),
        ("by_package", format!("use cocoa.cores\n{TELLS_CORES}")),
        ("in_a_test", format!("{OF_APPLE}\n{RIGHT}\ntest \"cores\" {{\n    expect cores() > 0\n}}\n")),
        ("for_c", format!("{RIGHT}\npub foreign fn sum(a: u32, b: u32) -> u32 {{ a +% b }}\n")),
        ("right", RIGHT.to_owned()),
    ];
    own.iter().for_each(|(name, text)| p.write(&format!("apps/{name}/main.dream"), text));
    let refused = ["wide_vector", "types_too_large_in_one_function_twice", "an_iterator_of_a_handler_is_kept_in_another", "spec/constant_overflows", "panic_at_compile_time", "foreign/a_variable_read_too_early"];
    let refused = refused.map(|path| {
        let text = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fail").join(path).with_added_extension("dream")).unwrap();
        let name = path.replace('/', "_");
        p.write(&format!("apps/{name}/main.dream"), &text);
        name
    });
    let all: Vec<String> = own.iter().map(|o| o.0.to_owned()).chain(refused).map(|name| format!("apps/{name}")).collect();
    let mut told = vec![];
    for target in this_target_and_another() {
        let targets: Vec<&str> = [target].into_iter().filter(|t| !t.is_empty()).collect();
        for how in [&["check"][..], &["build"], &["test", "--no-run"]] {
            let look = |of: &[&str]| {
                let o = p.dream("", &[how, of, &["--no-cache", "--accept-assume"], &targets[..]].concat());
                (o.status.code(), errors_in(&said(&o)), said(&o))
            };
            let alone: Vec<_> = all.iter().map(|a| look(&[a])).collect();
            if how == ["check"] {
                told.push(alone.iter().filter(|a| a.0 == Some(1)).count());
            }
            let is_same = |of: &[usize], (status, found, text): (Option<i32>, BTreeSet<String>, String)| {
                let wanted: BTreeSet<String> = of.iter().flat_map(|i| alone[*i].1.iter().cloned()).collect();
                let has_failed = of.iter().any(|i| alone[*i].0 != Some(0));
                let names: Vec<&String> = of.iter().map(|i| &all[*i]).collect();
                assert!(status == Some(has_failed as i32) && wanted == found, "{how:?} {target} {names:?}: {status:?}\nalone {wanted:#?}\ntogether {found:#?}\n{text}");
            };
            for i in 0..all.len() {
                let next = (i + 1) % all.len();
                is_same(&[i, next], look(&[&all[i], &all[next]]));
            }
            let every: Vec<usize> = (0..all.len()).collect();
            is_same(&every, look(&["apps"]));
            is_same(&every, look(&["."]));
        }
    }
    told.sort();
    assert_eq!(told, [6, 9]);
}

#[test]
fn what_a_build_leaves_to_each_program_a_check_tells_before_and_after_it() {
    let p = Place::empty("told-again");
    let other = this_target_and_another()[if cfg!(target_os = "macos") { 1 } else { 0 }];
    let dream = |how: &str| p.dream("", &[&[how, ".", "--accept-assume"][..], if other.is_empty() { &[] } else { std::slice::from_ref(&other) }].concat());
    let tells = |how: &str, wanted: &[&str]| {
        let o = dream(how);
        let found = errors_in(&said(&o));
        let is_told = |w: &&str| found.iter().any(|f| f.contains(*w));
        assert!(o.status.code() == Some(!wanted.is_empty() as i32) && wanted.iter().all(is_told) && found.len() == wanted.len(), "{how} wants {wanted:?}: {}", said(&o));
        said(&o)
    };
    p.write("dream.toml", "[workspace]\nmembers = [\"packages\", \"apps\"]\n");
    p.package("cocoa", OF_APPLE);
    p.write("apps/right/main.dream", RIGHT);
    let reaches = format!("use cocoa.cores\n{TELLS_CORES}");
    let user = |text: &str| p.write("apps/user/main.dream", text);
    user(RIGHT);
    for how in ["check", "build", "build", "check"] {
        tells(how, &[]);
    }
    for first in ["check", "build"] {
        user(&reaches);
        for how in [first, "check", "build", "check", "build"] {
            tells(how, &["E0900"]);
        }
        user(&reaches.replace("{cores()}", "none"));
        for how in [first, "check", "build"] {
            tells(how, &[]);
        }
        user(&format!("{RIGHT}\nconst BIG: u8 = 200 + 100\n"));
        for how in [first, "check", "build", "build", "check"] {
            tells(how, if how == "check" { &["E0903"] } else { &[] });
        }
        user(&format!("{}\nconst BIG: u8 = 200 + 100\n", RIGHT.replace("right", "{BIG}")));
        for how in [first, "check", "build", "build"] {
            tells(how, &["E0903"]);
        }
        user(RIGHT);
        tells(first, &[]);
    }
    p.forgets();
    user(&reaches);
    assert!(tells("build", &["E0900"]).contains("not built: user"));
    let mut folder = p.folder.join(".dream/build");
    if let Some(target) = other.strip_prefix("--target=") {
        folder.push(target);
    }
    assert!(folder.join("right").with_added_extension(if other.is_empty() { std::env::consts::EXE_EXTENSION } else { "" }).is_file());
}
