import hashlib, json, os, pathlib, shutil, subprocess, sys
os.environ.setdefault("DREAM_VERIFY", "0")

HERE = pathlib.Path(__file__).resolve().parent
PLACE = pathlib.Path(os.environ.get("DREAM_VERSUS", "/home/user/versus"))
ARCHIVES = PLACE / "archives"
TOOLS = PLACE / "tools"


def run(job, **more):
    done = subprocess.run([str(x) for x in job], capture_output=True, text=True, **more)
    if done.returncode:
        sys.exit(f"{' '.join(map(str, job))}\n{(done.stdout + done.stderr)[-3000:]}")
    return done.stdout


def fetch(address, digest):
    ARCHIVES.mkdir(parents=True, exist_ok=True)
    path = ARCHIVES / address.rsplit("/", 1)[1]
    if not path.exists():
        run(["curl", "-fsSL", "--retry", "3", "-o", f"{path}.part", address])
        os.rename(f"{path}.part", path)
    with open(path, "rb") as f:
        found = hashlib.file_digest(f, "sha256").hexdigest()
    if found != digest:
        sys.exit(f"{path}: sha256 {found}, expected {digest}")
    return path


def unpack(archive, to, strip=1):
    shutil.rmtree(to, ignore_errors=True)
    to.mkdir(parents=True)
    opener = ["--use-compress-program=zstd -d --long=30"] if archive.suffix == ".zst" else []
    run(["tar", *opener, "-xf", archive, "-C", to, f"--strip-components={strip}", "--no-same-owner"])


def make_gcc(archive, to):
    source, build = PLACE / "work/gcc-source", PLACE / "work/gcc-build"
    unpack(archive, source)
    shutil.rmtree(build, ignore_errors=True)
    build.mkdir(parents=True)
    run(["./contrib/download_prerequisites"], cwd=source)
    run([source / "configure", f"--prefix={to}", "--enable-languages=c,c++,lto", "--disable-multilib", "--disable-bootstrap", "--enable-checking=release"], cwd=build)
    run(["make", f"-j{os.cpu_count()}"], cwd=build)
    run(["make", "install-strip"], cwd=build)
    shutil.rmtree(PLACE / "work")


def make_rust(archive, to):
    source = PLACE / "rust-source"
    unpack(archive, source)
    run([source / "install.sh", f"--prefix={to}", "--components=rustc,cargo,rust-std-x86_64-unknown-linux-gnu", "--disable-ldconfig"])
    shutil.rmtree(source)
    shutil.rmtree(TOOLS / "rust-arm", ignore_errors=True)


def make_rust_arm(archive, to):
    unpack(archive, to)
    run([to / "install.sh", f"--prefix={TOOLS / 'rust'}", "--disable-ldconfig"])
    shutil.rmtree(to)
    to.mkdir()


def make_qemu(archive, to):
    source, build = PLACE / "work/qemu-source", PLACE / "work/qemu-build"
    unpack(archive, source)
    shutil.rmtree(build, ignore_errors=True)
    build.mkdir(parents=True)
    run([source / "configure", f"--prefix={to}", "--target-list=aarch64-linux-user", "--enable-plugins", "--disable-docs", "--disable-system", "--disable-tools", "--disable-rust"], cwd=build)
    run(["ninja", "qemu-aarch64"], cwd=build)
    to.mkdir(parents=True)
    shutil.copy(build / "qemu-aarch64", to)
    shutil.copy(source / "include/plugins/qemu-plugin.h", to)
    shutil.rmtree(PLACE / "work")


def make_blood(archive, to):
    unpack(archive, to, 0)


MAKERS = {"blood": make_blood, "gcc": make_gcc, "qemu": make_qemu, "rust": make_rust, "rust-arm": make_rust_arm}


SOURCES = PLACE / "sources"


def processor():
    told = ("vendor_id", "cpu family", "model", "stepping", "cache size", "flags", "CPU implementer", "CPU part", "Features")
    lines = pathlib.Path("/proc/cpuinfo").read_text().split("\n\n")[0].splitlines()
    return hashlib.sha256("\n".join(line for line in lines if line.split(":")[0].strip() in told).encode()).hexdigest()[:12]


PROCESSOR = processor()


def ready(folder, mark):
    path = folder / "version"
    return path.exists() and path.read_text() == mark


def tools(names):
    known = json.loads((HERE / "toolchains.json").read_text())
    for name, about in known.items():
        if names and name not in names or ready(TOOLS / name, about["sha256"]):
            continue
        print(f"{name} {about['version']}, {about['licence']}, {about['made']}", flush=True)
        archive, to = fetch(about["from"], about["sha256"]), TOOLS / name
        shutil.rmtree(to, ignore_errors=True)
        MAKERS.get(name, unpack)(archive, to)
        (to / "version").write_text(about["sha256"])


def source(name, about):
    from build import ENV

    to = SOURCES / name
    mark = about["commit"] + repr(about["make"]) + (PROCESSOR if about["make"] else "")
    if ready(to, mark):
        return
    print(f"{name} {about['version']} by {about['by']}, {about['licence']}", flush=True)
    shutil.rmtree(to, ignore_errors=True)
    to.mkdir(parents=True)
    run(["git", "init", "-q"], cwd=to)
    run(["git", "fetch", "-q", "--depth", "1", about["from"], about["commit"]], cwd=to)
    run(["git", "checkout", "-q", "FETCH_HEAD"], cwd=to)
    if about.get("deep"):
        run(["git", "submodule", "update", "-q", "--init", "--depth", "1"], cwd=to)
    for step in about["make"]:
        run(["bash", "-ec", step], cwd=to, env=ENV)
    (to / "version").write_text(mark)


def sources(names):
    known = json.loads((HERE / "sources.json").read_text())
    wrong = []
    for name, about in known.items():
        if names and name not in names:
            continue
        try:
            source(name, about)
        except SystemExit as e:
            wrong.append(name)
            print(e, file=sys.stderr, flush=True)
    return wrong


def main(names):
    tools(names)
    if sources(names):
        sys.exit("not everything is built")


if __name__ == "__main__":
    main(sys.argv[1:])
