use crate::*;
use dream_base::Span;
use dream_ir::{FuncAttrs, FuncId, Sig, Sym, TrapCode};
use dream_obj::{Arch, Form, Reloc, RelocKind, RelocTarget};
use std::path::Path;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU32, Ordering};

#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
mod arm_linux;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
mod macos;
#[cfg(all(target_arch = "riscv64", target_os = "linux"))]
mod riscv;
#[cfg(all(target_arch = "riscv64", target_os = "linux"))]
#[path = "../../dream/tests/common/skipped.rs"]
mod skipped;
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
mod endings;
mod arm_endings;
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
mod x86_64;

#[derive(Default)]
struct Case {
    module: Module,
    code: Vec<Option<Code>>,
    sources: SourceMap,
}
impl Case {
    fn function(&mut self, name: &str, bytes: &[&[u8]]) -> FuncId {
        self.code.push(Some(Code { bytes: bytes.concat(), frame_size: 8, ..Default::default() }));
        let id = self.module.declare(name, Sig::default(), FuncAttrs::default());
        self.module.entry.get_or_insert(id);
        id
    }
    fn at(&mut self, f: FuncId) -> &mut Code {
        self.code[f.0 as usize].as_mut().unwrap()
    }
    fn reloc(&mut self, f: FuncId, offset: u32, kind: RelocKind, target: RelocTarget, addend: i64) {
        self.at(f).relocs.push(Reloc { offset, kind, target, addend });
    }
    fn program(&self, target: Target) -> Program<'_> {
        Program { target, module: &self.module, code: &self.code, cut: &[], sources: &self.sources, needs: Needs::default() }
    }
    fn link(&self, options: Options) -> Result<Vec<u8>, LinkError> {
        link(&self.program(Target::host()), options)
    }
    fn run(&self) -> (i32, String, String) {
        self.run_with(Options::default())
    }
    fn run_with(&self, options: Options) -> (i32, String, String) {
        self.run_changed(options, |_| {})
    }
    fn run_changed(&self, options: Options, change: impl FnOnce(&mut Vec<u8>)) -> (i32, String, String) {
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let mut image = self.link(options).unwrap();
        change(&mut image);
        let path = std::env::temp_dir().join(format!("dream-link-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
        write_executable(&path, &image).unwrap();
        let mut result = Command::new(&path).output();
        while result.as_ref().is_err_and(|e| e.kind() == std::io::ErrorKind::ExecutableFileBusy) {
            result = Command::new(&path).output();
        }
        std::fs::remove_file(&path).unwrap();
        let Output { status, stdout, stderr } = result.unwrap();
        #[cfg(unix)]
        let signal = std::os::unix::process::ExitStatusExt::signal(&status);
        #[cfg(windows)]
        let signal = None::<i32>;
        let code = status.code().unwrap_or_else(|| -signal.unwrap());
        (code, String::from_utf8(stdout).unwrap(), String::from_utf8(stderr).unwrap())
    }
}

#[test]
fn functions_begin_at_the_multiple_they_ask_for_on_every_target() {
    const ASKED: [u8; 10] = [0, 6, 2, 8, 0, 12, 5, 10, 2, 7];
    let begins = |arch: Arch| -> [u8; 4] {
        match arch {
            Arch::X64 => [0x0f, 0x1f, 0x40, 0],
            Arch::A64 => 0xd503_201f_u32.to_le_bytes(),
            _ => 0x13_u32.to_le_bytes(),
        }
    };
    let libc = [SharedLibrary::unchecked("c", "libc.so")];
    for target in Target::MACHINES {
        let mut c = Case::default();
        for (i, log2) in ASKED.iter().enumerate() {
            let own = [&begins(target.arch)[..], &0x5ead_0000_u32.wrapping_add(i as u32 * 0x0101).to_le_bytes(), &0x7eab_1e55_u32.to_le_bytes()].concat();
            let f = c.function(&format!("f{i}"), &[&own, &vec![0; i * 8 + 4]]);
            let code = std::mem::take(c.at(f));
            *c.at(f) = code.at_a_multiple_of(*log2, i % 2 == 1);
            c.module.decls[f].attrs.export = true;
            c.module.decls[f].attrs.cold = i % 2 == 1;
        }
        for relax in [false, true] {
            let needs = Needs { libraries: if target.form == Form::Hosted { &libc } else { &[] }, ..Needs::default() };
            let image = link(&Program { needs, ..c.program(target) }, Options { relax, ..Options::default() }).unwrap_or_else(|e| panic!("{}: {e:?}", target.name()));
            for (i, log2) in ASKED.iter().enumerate() {
                let own = c.at(FuncId(i as u32)).bytes[..12].to_vec();
                let at = image.windows(12).position(|w| w == own).unwrap_or_else(|| panic!("{}: f{i} is there", target.name()));
                let begin = if image.starts_with(b"MZ") { address_in_windows(&image, at) } else { at };
                assert_eq!(begin % (1 << log2), 0, "{} relax {relax}: f{i} begins at {begin:#x}", target.name());
            }
        }
    }
}

fn address_in_windows(image: &[u8], at: usize) -> usize {
    let word = |at: usize| u32::from_le_bytes(image[at..at + 4].try_into().unwrap()) as usize;
    let head = word(0x3c);
    let sections = head + 24 + (word(head + 20) & 0xffff);
    let count = word(head + 4) >> 16;
    let holds = |s: &usize| (word(s + 20)..word(s + 20) + word(s + 16)).contains(&at);
    let section = (0..count).map(|i| sections + i * 40).find(holds).unwrap();
    at - word(section + 20) + word(section + 12)
}

#[test]
fn outputs_have_the_new_content_and_copies_keep_theirs() {
    let dir = std::env::temp_dir().join(format!("dream-output-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("out");
    let inode = || dream_base::system::Facts::of(&path).unwrap().inode;
    let mut image: Vec<u8> = (0..1_000_000u32).map(|i| (i * 7 >> 3) as u8).collect();
    write_executable(&path, &image).unwrap();
    let first = inode();
    for (at, len) in [(5, 1_000_000), (700_000, 1_200_000), (65_536, 300_000), (0, 10), (3, 200_000)] {
        image.resize(len, 9);
        image[at] ^= 0xff;
        write_executable(&path, &image).unwrap();
        assert!(std::fs::read(&path).unwrap() == image);
    }
    assert_eq!(inode() == first, !cfg!(target_os = "macos"));
    let unchanged = inode();
    write_executable(&path, &image).unwrap();
    assert_eq!(inode(), unchanged);
    std::fs::hard_link(&path, dir.join("copy")).unwrap();
    write_executable(&path, b"new").unwrap();
    assert!(std::fs::read(dir.join("copy")).unwrap() == image);
    assert_eq!(std::fs::read(&path).unwrap(), b"new");
    std::fs::remove_dir_all(&dir).unwrap();
}

#[cfg(unix)]
#[test]
fn a_program_that_runs_is_replaced_without_a_moment_in_which_it_is_missing() {
    use std::io::{Read, Write};
    use std::process::Stdio;
    use std::sync::atomic::AtomicBool;
    let path = std::env::temp_dir().join(format!("dream-running-{}", std::process::id()));
    let cat = std::fs::read("/bin/cat").unwrap();
    write_executable(&path, &cat).unwrap();
    let (is_over, missing) = (AtomicBool::new(false), AtomicU32::new(0));
    std::thread::scope(|s| {
        for _ in 0..2 {
            s.spawn(|| {
                while !is_over.load(Ordering::Relaxed) {
                    missing.fetch_add(!path.exists() as u32, Ordering::Relaxed);
                }
            });
        }
        let ended = std::panic::catch_unwind(|| {
            for _ in 0..200 {
                let mut child = loop {
                    match Command::new(&path).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn() {
                        Err(e) if e.kind() == std::io::ErrorKind::ExecutableFileBusy => {}
                        child => break child.unwrap(),
                    }
                };
                child.stdin.as_mut().unwrap().write_all(b"runs").unwrap();
                child.stdout.as_mut().unwrap().read_exact(&mut [0; 4]).unwrap();
                let written = write_executable(&path, &cat);
                child.kill().unwrap();
                child.wait().unwrap();
                written.unwrap();
            }
        });
        is_over.store(true, Ordering::Relaxed);
        ended.unwrap();
    });
    std::fs::remove_file(&path).unwrap();
    assert_eq!(missing.into_inner(), 0);
}

#[test]
fn a_device_takes_any_program() {
    let nowhere = Path::new(if cfg!(windows) { "NUL" } else { "/dev/null" });
    for _ in 0..2 {
        let facts = write_executable(nowhere, b"image").unwrap();
        assert!(!facts.is_file && !facts.is_folder && facts.size == 0);
    }
}

#[test]
fn a_program_that_is_held_stays_in_its_place_whoever_writes_another_there() {
    const WRITERS: usize = 8;
    const ROUNDS: usize = 200;
    let dir = std::env::temp_dir().join(format!("dream-held-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let place = dir.join("named.exe");
    let (held, moved) = (AtomicU32::new(0), AtomicU32::new(0));
    std::thread::scope(|s| {
        for writer in 0..WRITERS {
            let (dir, place, held, moved) = (&dir, &place, &held, &moved);
            s.spawn(move || {
                let other_name = dir.join(format!("other{writer}"));
                for round in 0..ROUNDS {
                    let image = format!("{writer} {round}");
                    let written = write_executable(place, image.as_bytes()).unwrap();
                    let Ok(file) = std::fs::File::open(place) else { continue };
                    let inode = |f: std::io::Result<dream_base::system::Facts>| f.ok().map(|f| f.inode);
                    if file.try_lock_shared().is_err() || inode(dream_base::system::Facts::of_file(&file)) != Some(written.inode) || !std::fs::read(place).is_ok_and(|b| b == image.as_bytes()) {
                        continue;
                    }
                    held.fetch_add(1, Ordering::Relaxed);
                    let _ = std::fs::remove_file(&other_name);
                    let is_there = std::fs::hard_link(place, &other_name).is_ok() && (0..20).all(|_| {
                        std::thread::yield_now();
                        inode(dream_base::system::Facts::of(place)) == Some(written.inode)
                    });
                    moved.fetch_add(!is_there as u32, Ordering::Relaxed);
                }
            });
        }
    });
    std::fs::remove_dir_all(&dir).unwrap();
    assert!(held.into_inner() > 0);
    assert_eq!(moved.into_inner(), 0);
}

#[cfg(unix)]
#[test]
fn special_files_are_never_removed() {
    let path = std::env::temp_dir().join(format!("dream-link-socket-{}", std::process::id()));
    let socket = std::os::unix::net::UnixListener::bind(&path).unwrap();
    assert!(write_executable(&path, b"image").is_err());
    assert!(path.exists());
    drop(socket);
    std::fs::remove_file(&path).unwrap();
}

#[test]
fn pieces_after_an_edit_link_like_new_ones() {
    let old = "fn a() {\n  x\n  y\n}\nfn b() {\n  z\n}\nfn c() {\n  w w\n}\n";
    let other = "fn far() {\n  q\n}\n";
    let build = |texts: [&str; 2], long: bool, moved: &dyn Fn(usize, usize) -> usize| {
        let mut c = Case::default();
        c.sources.add("a.dream", "a", texts[0]);
        c.sources.add("other.dream", "other", texts[1]);
        let base = [1, 2 + texts[0].len()];
        let span = |file: usize, text: &str, nth: usize| {
            let at = [old, other][file].match_indices(text).nth(nth).unwrap().0;
            let at = (base[file] + moved(file, at)) as u32;
            Span::new(at, at + 1)
        };
        let spans = [
            vec![span(0, "x", 0), span(0, "y", 0)],
            vec![span(0, "z", 0), Span::NONE],
            vec![span(0, "w", 1), span(0, "w", 0)],
            vec![span(1, "q", 0)],
            vec![span(1, "q", 0), span(0, "w", 0)],
            vec![Span::NONE, span(0, "w", 0)],
            vec![],
        ];
        for (i, spans) in spans.iter().enumerate() {
            let f = c.function(&format!("f{i}"), &[&[0x53], &vec![0x90; if long && i == 0 { 90 } else { 40 }]]);
            let code = c.at(f);
            code.traps = spans.iter().enumerate().map(|(k, s)| (k as u32 * 9 + 3, TrapCode::Bounds, *s)).collect();
            code.lines = spans.iter().enumerate().map(|(k, s)| (k as u32 * 11, *s)).collect();
        }
        for i in 1..7 {
            c.reloc(FuncId(0), i * 5, RelocKind::Pc32, RelocTarget::Sym(Sym::Func(FuncId(if long { 7 - i } else { i }))), -4);
        }
        c
    };
    let options = Options { debug_info: true, ..Options::default() };
    let first = build([old, other], false, &|_, at| at);
    let from = old.find('y').unwrap();
    for (new, lines, long) in [("y\n  y2\n\n", 3, true), ("y", 0, true), ("yyyy", 0, false), ("", -1, true)] {
        let removed = if lines < 0 { 2 } else { 1 };
        let text = format!("{}{new}{}", &old[..from], &old[from + removed..]);
        let after = build([&text, other], long, &|file, at| if file == 0 && at > from { at + new.len() - removed } else { at });
        let edit = Edit { start: from as u32 + 1, end: (from + 3) as u32, end_of_file: old.len() as u32 + 1, lines };
        let libc = [SharedLibrary::unchecked(LIBC, "libc.so")];
        for target in Target::MACHINES {
            let needs = Needs { libraries: if target.form == Form::Hosted { &libc } else { &[] }, ..Needs::default() };
            let program = Program { needs, ..after.program(target) };
            let mut pieces = Pieces::new(&Program { needs, ..first.program(target) }, true);
            pieces.update(&program, &[FuncId(0)], &[edit], false, None);
            assert!(link_pieces(&program, &pieces, options).unwrap() == link(&program, options).unwrap(), "{new:?} for {target}");
        }
    }
}

#[cfg(windows)]
#[test]
fn a_place_whose_file_is_removed_but_still_open_is_waited_for() {
    use std::os::windows::fs::OpenOptionsExt;
    const REMOVED_WHEN_CLOSED: u32 = 0x400_0000;
    let place = std::env::temp_dir().join(format!("dream-leaving-{}.exe", std::process::id()));
    for write in [|p: &Path| write_executable(p, b"new").is_ok(), |p: &Path| write_unless_taken(p, b"new").unwrap().is_some()] {
        std::fs::write(&place, "old").unwrap();
        let removed = std::fs::OpenOptions::new().read(true).custom_flags(REMOVED_WHEN_CLOSED).open(&place).unwrap();
        let open = std::fs::File::open(&place).unwrap();
        drop(removed);
        assert_eq!(std::fs::File::open(&place).unwrap_err().kind(), std::io::ErrorKind::PermissionDenied);
        let closed = std::thread::spawn(move || {
            std::thread::sleep(std::time::Duration::from_millis(100));
            drop(open);
        });
        assert!(write(&place));
        closed.join().unwrap();
        assert_eq!(std::fs::read(&place).unwrap(), b"new");
    }
    std::fs::remove_file(&place).unwrap();
}
