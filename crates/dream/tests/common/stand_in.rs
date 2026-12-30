use crate::shared::{self, folder, good, repository};
use std::process::Command;

pub struct StandIn {
    pub host: &'static str,
    pub shaders: &'static str,
    pub dir: std::path::PathBuf,
}

impl StandIn {
    pub fn of(host: &'static str, test: &str) -> Option<StandIn> {
        if !Command::new("cc").arg("--version").output().is_ok_and(|o| o.status.success()) {
            shared::skipped(&format!("what programs ask of {host}"), "there is no `cc`");
            return None;
        }
        let root = repository();
        let from = root.join("tests/foreign/linux");
        let (shaders, library) = if host == "metal" { ("metal", "libobjc.so") } else { ("direct3d", "d3d12.dll") };
        let me = StandIn { host, shaders, dir: folder(&format!("card-{test}-{host}"), &from) };
        for part in ["std", "packages"] {
            good(Command::new("cp").arg("-r").arg(root.join(part)).arg(me.dir.join(part)).output().unwrap(), part);
        }
        let names: &[&str] = if host == "metal" {
            me.instead("std/objc.dream", "foreign \"objc selector\"", "foreign \"objc\"");
            me.instead("std/objc.dream", "@symbol($(Code.str(m.selector)))", "@symbol($(Code.str(\"sel${m.selector}\")))");
            let queue = "    fn dispatch_get_global_queue";
            me.instead("packages/gpu/src/gpu/metal.dream", queue, &format!("}}\n\nforeign \"objc\"\n    needs ()\n{{\n{queue}"));
            &["libMetal.framework.so", "libFoundation.framework.so", "libAppKit.framework.so", "libQuartzCore.framework.so", "libstand_in.so"]
        } else {
            me.instead("packages/gpu/src/gpu/direct.dream", "slice_ptr, windows_call\n}", "slice_ptr\n}\nuse gpu.stands_in.windows_call");
            std::fs::copy(from.join("direct3d/stands_in.dream"), me.dir.join("packages/gpu/src/gpu/stands_in.dream")).unwrap();
            &["dxgi.dll", "libd3d12.so", "libstand_in.so"]
        };
        good(Command::new("cc").args(["-O1", "-w", "-shared", "-fPIC", "-o"]).arg(me.dir.join(library)).arg(from.join(shaders).join("stand_in.c")).output().unwrap(), "stand_in.c");
        for name in names {
            std::os::unix::fs::symlink(library, me.dir.join(name)).unwrap();
        }
        Some(me)
    }

    pub fn instead(&self, file: &str, from: &str, to: &str) {
        let text = std::fs::read_to_string(self.dir.join(file)).unwrap();
        assert_eq!(text.matches(from).count(), 1, "{from} in {file}");
        std::fs::write(self.dir.join(file), text.replace(from, to)).unwrap();
    }

    pub fn run(&self, name: &str) -> (bool, String, String) {
        self.make(name);
        self.start(&[])
    }

    pub fn make(&self, name: &str) {
        self.instead(&format!("{name}.dream"), "gpu.vulkan", &format!("gpu.{}", self.host));
        self.build(name, "program");
    }

    pub fn build(&self, name: &str, into: &str) {
        let file = format!("{name}.dream");
        let mut build = Command::new(env!("CARGO_BIN_EXE_dream"));
        build.args(["build", "-O", "--accept-assume", "--no-cache", "--library-path=.", &file, "-o", into]).current_dir(&self.dir);
        good(build.env("DREAM_STD", self.dir.join("std")).env("DREAM_PACKAGES", self.dir.join("packages")).env("DREAM_SHADERS", self.shaders).output().unwrap(), &file);
    }

    pub fn command(&self, program: &str) -> Command {
        let mut c = Command::new(self.dir.join(program));
        c.current_dir(&self.dir).env("LD_LIBRARY_PATH", &self.dir).env("SHOWS_WHAT_IS_PASSED", "1");
        c
    }

    pub fn start(&self, args: &[&str]) -> (bool, String, String) {
        let o = self.command("program").args(args).output().unwrap();
        (o.status.success(), String::from_utf8_lossy(&o.stdout).into(), String::from_utf8_lossy(&o.stderr).into())
    }
}
