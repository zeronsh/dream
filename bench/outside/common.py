import concurrent.futures, json, os, pathlib, statistics, subprocess, sys
os.environ.setdefault("DREAM_VERIFY", "0")

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
OUTSIDE = pathlib.Path(os.environ.get("DREAM_OUTSIDE", "/home/user/outside"))
TOOLS = OUTSIDE / "tools"
BUILT = OUTSIDE / "built"
RESULTS = OUTSIDE / "results"
DREAM = pathlib.Path(os.environ.get("DREAM", ROOT / "target/fastrel/dream"))
GCC = TOOLS / "gcc/bin"
CLANG = TOOLS / "llvm/LLVM-23.1.8-Linux-X64/bin"
ZIG = TOOLS / "zig/zig-x86_64-linux-0.17.1/zig"
LIBRARIES = f"{TOOLS}/gcc/lib64"
RUST = {
    "RUSTUP_HOME": str(TOOLS / "rust"),
    "CARGO_HOME": str(TOOLS / "cargo"),
    "PATH": f"{TOOLS}/rust/toolchains/1.100.1-x86_64-unknown-linux-gnu/bin:{os.environ['PATH']}",
}


class Entry:
    def __init__(self, name, language, command, source=None, stdin="/dev/null", tag=""):
        self.name, self.language, self.command, self.source, self.stdin, self.tag = name, language, [str(c) for c in command], source, str(stdin), tag
        self.wall, self.cpu, self.peak, self.wrong = [], [], [], False

    def size(self):
        return pathlib.Path(self.command[0]).stat().st_size / 1000

    def lines(self):
        if self.source is None:
            return 0
        text = pathlib.Path(self.source).read_text(errors="replace")
        return sum(1 for line in text.splitlines() if line.strip())

    def row(self):
        return {
            "name": self.name, "language": self.language, "tag": self.tag, "min": min(self.wall), "median": statistics.median(self.wall),
            "cpu": min(self.cpu), "peak": min(self.peak) / 1024, "size": self.size(), "lines": self.lines(), "wrong": self.wrong,
        }


def shell(job, **more):
    env = {**os.environ, **more.pop("env", {})}
    done = subprocess.run([str(x) for x in job], capture_output=True, text=True, env=env, **more)
    return done.returncode == 0, (done.stdout + done.stderr)


def build_all(jobs, workers=None):
    with concurrent.futures.ThreadPoolExecutor(workers or os.cpu_count()) as pool:
        outcome = list(pool.map(lambda j: shell(j[1], **(j[2] if len(j) > 2 else {})), jobs))
    good = set()
    for (name, *_), (ok, text) in zip(jobs, outcome):
        if ok:
            good.add(name)
        else:
            print(f"not built: {name}\n    " + "\n    ".join(text.strip().splitlines()[:6]), file=sys.stderr)
    return good


def dream_job(source, to, cpu="native", *more):
    return [DREAM, "build", "-O", "--no-cache", f"--cpu={cpu}", *more, source, "-o", to]


def launcher():
    BUILT.mkdir(parents=True, exist_ok=True)
    path = BUILT / "spawn"
    if not path.exists() or path.stat().st_mtime < (HERE / "spawn.c").stat().st_mtime:
        subprocess.run(["cc", "-O2", "-static", HERE / "spawn.c", "-o", path], check=True)
    return path


def once(entry, out="/dev/null", limit=300):
    env = {**os.environ, "LD_LIBRARY_PATH": LIBRARIES}
    done = subprocess.run([launcher(), entry.stdin, out, *entry.command], stderr=subprocess.PIPE, env=env, timeout=limit)
    status, wall, cpu, peak = done.stderr.decode(errors="replace").rsplit("@ ", 1)[1].split()
    return int(status), float(wall), float(cpu), int(peak)


def race(entries, rounds=5, budget=60.0):
    spent = 0.0
    for r in range(rounds):
        order = entries[r % len(entries):] + entries[:r % len(entries)]
        for e in order:
            status, wall, cpu, peak = once(e)
            e.wrong |= status != 0
            e.wall.append(wall)
            e.cpu.append(cpu)
            e.peak.append(peak)
            spent += wall
        if r >= 2 and spent * (r + 2) / (r + 1) > budget:
            break


def keep(suite, rows):
    RESULTS.mkdir(parents=True, exist_ok=True)
    path = RESULTS / f"{suite}.json"
    old = json.loads(path.read_text()) if path.exists() else {}
    old.update(rows)
    path.write_text(json.dumps(old, indent=1))
