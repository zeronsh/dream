import concurrent.futures, hashlib, os, pathlib, shutil, subprocess, sys

from setup import PLACE, TOOLS

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
BUILT = PLACE / "built"
DREAM = pathlib.Path(os.environ.get("DREAM", ROOT / "target/release/dream"))
LLVM, GCC, RUST = TOOLS / "llvm/bin", TOOLS / "gcc/bin", TOOLS / "rust/bin"
CARGO = PLACE / "cargo"
ENV = {
    **os.environ, "PATH": f"{LLVM}:{GCC}:{RUST}:{os.environ['PATH']}", "LD_LIBRARY_PATH": f"{TOOLS}/gcc/lib64",
    "CARGO_HOME": str(CARGO), "RUSTUP_HOME": "/nonexistent", "RUSTFLAGS": "-Ctarget-cpu=native",
}
ENDINGS = {"dream": ".dream", "rust": ".rs", "zig": ".zig", "odin": ".odin", "blood": ".blood", "clang": ".c", "gcc": ".c"}
RIVALS = ["rust", "zig", "odin", "blood", "clang", "gcc"]
C_NATIVE = ["-march=native", "-pthread"]


def dream(source, out, mode, extra):
    how = [] if mode == "debug" else ["--release", "--cpu=native"]
    return [[DREAM, "build", "--no-cache", *how, source, "-o", out]]


def rust(source, out, mode, extra):
    if (HERE / extra.get("crate", "/nonexistent")).exists():
        folder = PLACE / "cargo-built" / mode
        profile = [] if mode == "debug" else ["--release"]
        name = source.stem
        return [
            ["cargo", "build", "--quiet", *profile, "--manifest-path", HERE / extra["crate"] / "Cargo.toml", "--target-dir", folder, "--locked", "--bin", name],
            ["cp", folder / ("debug" if mode == "debug" else "release") / name, out],
        ]
    how = ["-Cdebuginfo=2"] if mode == "debug" else ["-Copt-level=3", "-Ccodegen-units=1", "-Clto=fat", "-Ctarget-cpu=native", "-Cstrip=symbols"]
    return [["rustc", "--edition=2024", "-Awarnings", *how, source, "-o", out]]


def zig(source, out, mode, extra):
    how = ["-ODebug"] if mode == "debug" else ["-OReleaseSafe" if mode == "safe" else "-OReleaseFast", "-mcpu=native", "-fstrip"]
    return [[TOOLS / "zig/zig", "build-exe", *how, *extra.get("zig", []), source, f"-femit-bin={out}"]]


def odin(source, out, mode, extra):
    how = ["-debug"] if mode == "debug" else ["-o:speed", "-microarch:native"]
    return [[TOOLS / "odin/odin", "build", source, "-file", *how, *extra.get("odin", []), f"-out:{out}"]]


def blood(source, out, mode, extra):
    folder = pathlib.Path(f"{out}.package")
    shutil.rmtree(folder, ignore_errors=True)
    folder.mkdir(parents=True)
    shutil.copy(source, folder)
    common = source.parent / "common.blood"
    if common.exists():
        shutil.copy(common, folder)
    (folder / "package.blood").write_text('Package { name: "app", entry: "app.main" }\n')
    how = ["--dev"] if mode == "debug" else ["--release", "--opt=3"]
    return [[TOOLS / "blood/blood", "build", *how, "-o", out]]


def c(compiler):
    def make(source, out, mode, extra):
        base = [compiler, "-w", *C_NATIVE, source, "-o", out, "-lm", *extra.get("c", [])]
        if mode == "debug":
            return [[*base, "-O0", "-g"]]
        if mode != "profile":
            return [[*base, "-O3"]]
        kept = pathlib.Path(f"{out}.profile")
        shutil.rmtree(kept, ignore_errors=True)
        kept.mkdir(parents=True)
        learn = [out, *extra.get("learn", [])]
        if compiler == "gcc":
            return [[*base, "-O3", "-flto", f"-fprofile-generate={kept}"], learn, [*base, "-O3", "-flto", f"-fprofile-use={kept}", "-fprofile-partial-training"]]
        merge = ["llvm-profdata", "merge", "-o", kept / "all", kept]
        return [[*base, "-O3", "-flto", "-fuse-ld=lld", f"-fprofile-generate={kept}"], learn, merge, [*base, "-O3", "-flto", "-fuse-ld=lld", f"-fprofile-use={kept}/all"]]

    return make


MAKERS = {"dream": dream, "rust": rust, "zig": zig, "odin": odin, "blood": blood, "clang": c("clang"), "gcc": c("gcc")}


def fingerprint(who, commands, source, extra):
    h = hashlib.sha256(repr(commands).encode())
    beside = [p for p in source.parent.rglob("*") if p.is_file() and (p.suffix == source.suffix or p.suffix in (".h", ".toml")) and (p == source or "common" in str(p.relative_to(source.parent)))]
    for path in sorted(beside):
        h.update(path.read_bytes())
    mark = TOOLS / {"clang": "llvm"}.get(who, who) / "version"
    h.update(DREAM.read_bytes() if who == "dream" else mark.read_bytes())
    return h.hexdigest()


def make(job):
    who, source, out, mode, extra = job
    out.parent.mkdir(parents=True, exist_ok=True)
    env = {**ENV, "HOME": str(PLACE / "home")} if who == "blood" else ENV
    commands = [[str(x) for x in one] for one in MAKERS[who](source, out, mode, extra)]
    key, mark = fingerprint(who, commands, source, extra), pathlib.Path(f"{out}.key")
    if out.exists() and mark.exists() and mark.read_text() == key:
        return None
    mark.unlink(missing_ok=True)
    out.unlink(missing_ok=True)
    for one in commands:
        done = subprocess.run(one, capture_output=True, text=True, env=env, cwd=f"{out}.package" if who == "blood" else out.parent)
        if done.returncode:
            return f"{who}: {source.name} is not built\n{(done.stdout + done.stderr)[:1500]}"
    mark.write_text(key)
    return None


def build_all(jobs, workers=None):
    (PLACE / "home").mkdir(parents=True, exist_ok=True)
    good = []
    with concurrent.futures.ThreadPoolExecutor(workers or os.cpu_count()) as pool:
        for job, wrong in zip(jobs, pool.map(make, jobs)):
            if wrong:
                print(wrong, file=sys.stderr, flush=True)
            else:
                good.append(job)
    return good


def job(who, source, name, mode="release", **extra):
    return (who, pathlib.Path(source), BUILT / name / (who if mode == "release" else f"{who}-{mode}"), mode, extra)
