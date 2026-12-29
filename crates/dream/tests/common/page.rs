#[path = "patient.rs"]
mod patient;

use std::io::BufReader;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdout, Command, Stdio};

pub fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

pub fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dream-web-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

pub fn build(source: &Path, module: &Path, more: &[&str]) {
    let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "--no-cache", "--target=wasm32-web", "--accept-assume"]).args(more).arg("-o").arg(module).arg(source).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
}

pub fn node(script: &str, args: &[&Path]) {
    let node = std::env::var("DREAM_NODE").unwrap_or("node".into());
    let ran = Command::new(node).arg(repository().join("tests/web").join(script)).args(args).output().expect("node runs the tests of pages");
    let told = String::from_utf8_lossy(&ran.stdout);
    assert!(ran.status.success() && told.ends_with("ok\n"), "{told}{}", String::from_utf8_lossy(&ran.stderr));
}

#[allow(dead_code)]
pub struct Site {
    pub address: String,
    server: Child,
    _says: BufReader<ChildStdout>,
}

#[allow(dead_code)]
impl Site {
    pub fn start(dir: &Path, source: &Path) -> Site {
        let mut server = Command::new(env!("CARGO_BIN_EXE_dream")).args(["run", "-O", "--target=wasm32-web"]).arg(source).current_dir(dir).stdout(Stdio::piped()).spawn().unwrap();
        let says = BufReader::new(server.stdout.take().unwrap());
        let (said, says) = patient::line(&mut server, says);
        let address = said.split_whitespace().next().unwrap_or_default().to_owned();
        assert!(address.starts_with("http://localhost:"), "{said}");
        Site { address, server, _says: says }
    }
}

impl Drop for Site {
    fn drop(&mut self) {
        let _ = self.server.kill();
        let _ = self.server.wait();
    }
}
