#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

const ADDRESS_SPACE: i32 = 9;
const ROOM: u64 = 64 << 20;

unsafe extern "C" {
    fn setrlimit(resource: i32, limits: *const [u64; 2]) -> i32;
}

#[test]
fn what_dies_gives_its_memory_back() {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("memory");
    std::fs::create_dir_all(&folder).unwrap();
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/memory.dream");
    for mode in ["--debug", "--release"] {
        let program = folder.join(&mode[2..]);
        let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", mode, "--no-cache"]).arg(&source).arg("-o").arg(&program).output().unwrap();
        assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
        for case in ["lists", "words", "texts", "viewed", "unnamed", "read_once", "large", "structs", "walked", "grown", "own_arena"].iter().flat_map(|c| if *c == "grown" { vec![vec![*c]] } else { vec![vec![*c], vec![*c, "heap"]] }) {
            let mut run = Command::new(&program);
            run.args(&case);
            unsafe {
                run.pre_exec(|| if setrlimit(ADDRESS_SPACE, &[ROOM, ROOM]) == 0 { Ok(()) } else { Err(std::io::Error::last_os_error()) });
            }
            let ran = run.output().unwrap();
            assert!(ran.status.success() && ran.stdout != b"0\n", "{mode} {case:?}: {} {}", ran.status, String::from_utf8_lossy(&ran.stderr));
        }
    }
}
