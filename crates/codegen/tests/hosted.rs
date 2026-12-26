#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use dream_base::{SourceMap, Span};
use dream_codegen::Ctx;
use dream_ir::parse::parse_module;
use dream_ir::*;
use dream_link::{Needs, Options, Pieces, Program, SharedLibrary, link, link_archive, write_executable};
use dream_obj::{Code, Form, Target};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const LIBRARIES: [(&str, &str); 2] = [("c", "libc.so.6"), ("z", "libz.so.1")];

fn libraries() -> Vec<SharedLibrary> {
    let read = |(name, file): (&str, &str)| {
        let bytes = std::fs::read(Path::new("/usr/lib/x86_64-linux-gnu").join(file)).unwrap();
        SharedLibrary::read(name, file, &bytes, Target::host().arch).unwrap()
    };
    LIBRARIES.into_iter().filter(|l| Path::new("/usr/lib/x86_64-linux-gnu").join(l.1).exists()).map(read).collect()
}

fn compiled(m: &Module, target: Target, debug: bool) -> Vec<Option<Code>> {
    let one = |id: FuncId, f: &Function| {
        if debug { dream_fast::compile_for(target, m, id, f) } else { dream_codegen::compile(m, id, f, &Ctx { target, check: true, ..Ctx::default() }) }
    };
    m.bodies.iter_enumerated().map(|(id, f)| f.as_ref().map(|f| one(id, f))).collect()
}

fn built(text: &str, form: Form, debug: bool, name: &str) -> PathBuf {
    let path = std::env::temp_dir().join(format!("dream-hosted-{}-{debug}-{name}", std::process::id()));
    write_executable(&path, &image(text, form, debug, name.ends_with(".a"))).unwrap();
    path
}

fn image(text: &str, form: Form, debug: bool, is_archive: bool) -> Vec<u8> {
    let mut m = parse_module(text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    m.entry = m.find("main");
    dream_ir::verify::module(&m).unwrap();
    let mut sources = SourceMap::default();
    sources.add("place.dream", "place", "x".repeat(40));
    let target = Target::host().with(form);
    let mut code = compiled(&m, target, debug);
    for t in code.iter_mut().flatten().flat_map(|c| &mut c.traps) {
        t.2 = Span::new(5, 6);
    }
    let libraries = libraries();
    let needs = Needs { libraries: &libraries, ..Needs::default() };
    let program = Program { target, module: &m, code: &code, cut: &[], sources: &sources, needs };
    if is_archive { link_archive(&program, &Pieces::new(&program, false), Options::default()) } else { link(&program, Options::default()) }.unwrap()
}

fn output(c: &mut Command) -> (i32, String, String) {
    let mut ran = c.output();
    while ran.as_ref().is_err_and(|e| e.kind() == std::io::ErrorKind::ExecutableFileBusy) {
        std::thread::yield_now();
        ran = c.output();
    }
    let Output { status, stdout, stderr } = ran.unwrap();
    use std::os::unix::process::ExitStatusExt;
    (status.code().unwrap_or_else(|| -status.signal().unwrap()), String::from_utf8(stdout).unwrap(), String::from_utf8(stderr).unwrap())
}

#[test]
fn a_program_calls_the_libraries_it_names() {
    let text = "
global $hello align 1 x68656c6c6f00
global $format align 1 x25732025642025660a00
declare @\"extern.puts@c\"(ptr) sysv -> i32
declare @\"extern.printf@c\"(ptr, ptr, i32, f64, i64 vectorcount) sysv -> i32
declare @\"extern.zlibVersion@z\"() sysv -> ptr
declare @\"extern.exit@c\"(i32) sysv
func @main(v0: ptr) {
b0:
  v1 = global $hello+0
  v2 = call @\"extern.puts@c\"(v1)
  v3 = call @\"extern.zlibVersion@z\"()
  v4 = load.i8 v3
  v5 = zext.i32 v4
  v6 = load.i64 v0
  v7 = trunc.i32 v6
  v8 = global $format+0
  v9 = fconst.f64 0x3ff8000000000000
  v10 = iconst.i64 1
  v11 = call @\"extern.printf@c\"(v8, v1, v7, v9, v10)
  v12 = threadptr
  v13 = load.i64 v12
  v14 = ptrtoint.i64 v12
  v15 = cmp.ne v13, v14
  v16 = zext.i32 v15
  v17 = add v5, v16
  call @\"extern.exit@c\"(v17)
  ret
}";
    for debug in [false, true] {
        let path = built(text, Form::Hosted, debug, "calls");
        assert_eq!(output(Command::new(&path).args(["a", "b"])), (b'1' as i32, "hello\nhello 3 1.500000\n".into(), "".into()));
        std::fs::remove_file(&path).unwrap();
    }
}

#[test]
fn a_panic_beside_a_c_library_names_its_place() {
    let text = "
func @main(v0: ptr) {
b0:
  trap.bounds
}";
    for debug in [false, true] {
        let path = built(text, Form::Hosted, debug, "panics");
        assert_eq!(output(&mut Command::new(&path)), (101, "".into(), "panic: index out of bounds at place.dream:1:5\n".into()));
        std::fs::remove_file(&path).unwrap();
    }
}

const LIBRARY: &str = "
global $block align 16 writable x zero 2048
global $values align 8 x0000000000000000 reloc 0 $numbers+4
global $numbers align 4 x0a000000140000001e000000
declare @\"extern.strlen@c\"(ptr) sysv -> i64
declare @\"extern.attach@\"(ptr)
func @\"export.sum\"(v0: i64, v1: ptr) sysv -> i64 export {
b0:
  v2 = threadptr
  v3 = ptrtoint.i64 v2
  v4 = iconst.i64 0
  v5 = cmp.eq v3, v4
  br v5, b1, b2
b1:
  v6 = global $block+0
  call @\"extern.attach@\"(v6)
  jump b2
b2:
  v7 = global $values+0
  v8 = load.ptr v7
  v9 = addr v8 + v0*4
  v10 = load.i32 v9
  v11 = zext.i64 v10
  v12 = global $numbers+0
  v13 = addr v12 + v0*4
  v14 = load.i32 v13
  v15 = zext.i64 v14
  v16 = add v11, v15
  v17 = call @\"extern.strlen@c\"(v1)
  v18 = add v16, v17
  ret v18
}
func @\"export.breaks\"() sysv export {
b0:
  v1 = global $block+0
  call @\"extern.attach@\"(v1)
  trap.bounds
}";

const USER: &str = "
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
int main(int n, char** v) {
  void* l = dlopen(v[1], RTLD_NOW);
  if (!l) { puts(dlerror()); return 1; }
  long (*sum)(long, const char*) = (long (*)(long, const char*))dlsym(l, \"sum\");
  void (*breaks)(void) = (void (*)(void))dlsym(l, \"breaks\");
  if (dlsym(l, \"missing\")) return 2;
  printf(\"%ld %ld\\n\", sum(0, \"abc\"), sum(1, \"\"));
  fflush(stdout);
  if (n > 2) breaks();
  return 0;
}";

#[test]
fn a_c_program_opens_a_library() {
    let dir = std::env::temp_dir().join(format!("dream-library-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("user.c"), USER).unwrap();
    assert!(Command::new("gcc").arg("-o").arg(dir.join("user")).arg(dir.join("user.c")).status().unwrap().success());
    for debug in [false, true] {
        let path = built(LIBRARY, Form::Library, debug, "library.so");
        assert_eq!(output(Command::new(dir.join("user")).arg(&path)), (0, "33 50\n".into(), "".into()));
        assert_eq!(output(Command::new(dir.join("user")).arg(&path).arg("break")), (-6, "33 50\n".into(), "panic: index out of bounds at place.dream:1:5\n".into()));
        std::fs::remove_file(&path).unwrap();
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

const LINKED_USER: &str = "
#include <stdio.h>
#include <pthread.h>
extern long sum(long, const char*);
extern void breaks(void);
static __thread long own = 5;
static void* other(void* x) { own += 1; return (void*)(sum(1, \"abcd\") + own); }
int main(int n, char** v) {
  pthread_t t;
  void* r;
  long first = sum(0, \"abc\");
  pthread_create(&t, 0, other, 0);
  pthread_join(t, &r);
  printf(\"%ld %ld %ld\\n\", first, (long)r, own);
  fflush(stdout);
  if (n > 1) breaks();
  return 0;
}";

#[test]
fn c_programs_link_a_static_library() {
    let dir = std::env::temp_dir().join(format!("dream-archive-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("user.c"), LINKED_USER).unwrap();
    for debug in [false, true] {
        let path = built(LIBRARY, Form::Library, debug, "library.a");
        for (compiler, options) in [("gcc", &[][..]), ("gcc", &["-no-pie"]), ("clang", &[]), ("gcc", &["-static"]), ("gcc", &["-pie", "-O2", "-Wl,--gc-sections"])] {
            let user = dir.join("user");
            let made = Command::new(compiler).args(options).arg("-o").arg(&user).arg(dir.join("user.c")).arg(&path).output().unwrap();
            assert!(made.status.success(), "{}", String::from_utf8_lossy(&made.stderr));
            assert_eq!(String::from_utf8_lossy(&made.stderr), "");
            assert_eq!(output(&mut Command::new(&user)), (0, "33 60 5\n".into(), "".into()), "{compiler} {options:?}");
            assert_eq!(output(Command::new(&user).arg("break")), (-6, "33 60 5\n".into(), "panic: index out of bounds at place.dream:1:5\n".into()));
        }
        std::fs::remove_file(&path).unwrap();
    }
    std::fs::remove_dir_all(&dir).unwrap();
}
