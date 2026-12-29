import argparse, collections, concurrent.futures, os, pathlib, re, shutil, subprocess, sys, tempfile, time
os.environ.setdefault("DREAM_VERIFY", "0")

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
ON_FREEBSD = sys.platform.startswith("freebsd")
KINDS = ["dream", "best", "libc"] + (["rust"] if shutil.which("rustc") else [])
CC = "cc" if ON_FREEBSD else "gcc"
EVENTS = ["instructions:u", "instructions:k", "page-faults", "duration_time"]
REPS = {
    "now": 300000, "time": 300000, "recent": 1000000, "random_16": 20000, "rand": 3000000, "env": 100000,
    "open_close": 20000, "stat": 30000, "stat_beside": 30000, "stat_missing": 30000, "stat_open": 40000, "read_at_64": 40000, "read_blocks": 20,
    "load_small": 10000, "load_large": 4, "save_small": 10000, "save_large": 4, "append": 10000, "write_synced": 10000, "copy_small": 5000, "copy_large": 4, "map_large": 20,
    "create_remove": 10000, "rename": 10000, "folder": 5000, "list": 100, "walk": 40, "read_line": 10000, "read_lines": 8, "write_lines": 8,
    "print_lines": 500000, "error_lines": 40000, "run_true": 40, "start_true": 60, "capture_echo": 40,
    "parallel": 3000, "memory_1m": 200, "memory_64m": 4,
    "tcp_accept": 1500, "tcp_echo": 3000, "tcp_bulk": 1000, "request": 4000, "cat": 5000, "udp_echo": 4000,
}


START = ["empty", "hello"]
STARTS = 300


def prepare(folder):
    folder.mkdir()
    (folder / "small").write_bytes(b"x" * 100)
    (folder / "large").write_bytes(bytes(i % 251 for i in range(1 << 16)) * 256)
    (folder / "lines").write_bytes(b"a line of text of forty bytes, no more.\n" * 100000)
    (folder / "many").mkdir()
    for i in range(1000):
        (folder / "many" / f"file{i * 7919 % 100003}").touch()
    for a in range(10):
        for b in range(10):
            inner = folder / "tree" / f"a{a}" / f"b{b}"
            inner.mkdir(parents=True)
            for c in range(10):
                (inner / f"c{c}").touch()


def build(out, dream):
    jobs = [
        *([dream, "build", "--release", "--no-cache", f"start/{n}.dream", "-o", f"{out}/dream.{n}"] for n in START),
        *([CC, "-O2", "-static", "-nostdlib", "-s", f"start/best_{n}.c", "-o", f"{out}/best.{n}"] for n in START),
        *([CC, "-O2", "-s", f"start/libc_{n}.c", "-o", f"{out}/libc.{n}"] for n in START),
        [dream, "build", "--release", "--no-cache", "system.dream", "-o", f"{out}/dream"],
        [CC, "-O2", "-static", "-pthread", "best.c", "-o", f"{out}/best"],
        [CC, "-O2", "-pthread", "libc.c", "-o", f"{out}/libc"],
    ]
    if "rust" in KINDS:
        jobs += [["rustc", "--edition", "2024", "-O", "-Cstrip=symbols", f"start/{n}.rs", "-o", f"{out}/rust.{n}"] for n in START]
        jobs.append(["rustc", "--edition", "2024", "-O", "system.rs", "-o", f"{out}/rust"])
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        for job, done in zip(jobs, pool.map(lambda j: subprocess.run(j, cwd=HERE, capture_output=True, text=True), jobs)):
            if done.returncode:
                sys.exit(f"{' '.join(job)}\n{done.stdout}{done.stderr}")


def quiet(command):
    done = subprocess.run(command, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    if done.returncode:
        sys.exit(f"{' '.join(command)} ended with {done.returncode}")


def timed(command, times=1):
    nothing = [(os.POSIX_SPAWN_OPEN, fd, "/dev/null", os.O_RDWR, 0) for fd in range(3)]
    begun, faults = time.perf_counter_ns(), 0
    for _ in range(times):
        _, status, usage = os.wait4(os.posix_spawn(command[0], command, os.environ, file_actions=nothing), 0)
        if status:
            sys.exit(f"{' '.join(command)} ended with {os.waitstatus_to_exitcode(status)}")
        faults += usage.ru_minflt
    return [0, 0, faults / times, (time.perf_counter_ns() - begun) / times]


def counted(program, name, reps, folder, note):
    if ON_FREEBSD:
        return timed([program, name, str(reps), folder])
    quiet(["perf", "stat", "-x,", "-o", note, "-e", ",".join(EVENTS), program, name, str(reps), folder])
    text = pathlib.Path(note).read_text()
    return [int(re.search(rf"^(\d+),[^\n]*{e}", text, re.M).group(1)) for e in EVENTS]


def traced(command, note):
    quiet([*(["truss", "-f"] if ON_FREEBSD else ["strace", "-f", "-qq"]), "-o", note, *command])
    lines = pathlib.Path(note).read_text(errors="replace").splitlines()
    return collections.Counter(m.group(1) for l in lines if (m := re.match(r" *\d+:? +(\w+)\(", l)))


def calls(program, name, reps, folder, note):
    return traced([program, name, str(reps), folder], note)


ONLY_BEST = ("append", "read_line", "write_synced")


def missing(kind, name):
    return kind not in ("dream", "best") and name in ONLY_BEST or kind == "rust" and name in ("recent", "rand", "map_large") or kind == "before" and name in ("cat", "request", "recent") or kind != "dream" and name in ("request", "stat_beside")


def measure(out, folder, names, rounds):
    found = {}
    for name in names:
        reps = REPS[name]
        least = {}
        for _ in range(rounds):
            for kind in KINDS:
                if not missing(kind, name):
                    for n in (1, reps + 1):
                        new = counted(f"{out}/{kind}", name, n, folder, f"{out}/note")
                        least[kind, n] = [min(a, b) for a, b in zip(new, least.get((kind, n), new))]
        found[name] = {k: [(b - a) / reps for a, b in zip(least[k, 1], least[k, reps + 1])] for k in KINDS if (k, 1) in least}
    return found


def trace(out, folder, names):
    more = 8

    def one(job):
        kind, name = job
        own = f"{folder}.{kind}.{name}"
        shutil.copytree(folder, own)
        few, many = [calls(f"{out}/{kind}", name, n, own, f"{out}/{kind}.{name}.{n}") for n in (1, more + 1)]
        shutil.rmtree(own)
        return {c: round((many[c] - few[c]) / more, 2) for c in many if many[c] - few[c] >= more / 4}

    jobs = [(k, n) for n in names for k in KINDS if not missing(k, n)]
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        return dict(zip(jobs, pool.map(one, jobs)))


def starts(out, kinds, rounds):
    rows = {}
    for name in START:
        for kind in kinds:
            program, note, least = f"{out}/{kind}.{name}", f"{out}/note", None
            if not os.path.exists(program):
                continue
            for _ in range(rounds):
                if ON_FREEBSD:
                    new = timed([program], STARTS)
                else:
                    quiet(["perf", "stat", "-x,", "-r", str(STARTS), "-o", note, "-e", ",".join(EVENTS), program])
                    text = pathlib.Path(note).read_text()
                    new = [float(re.search(rf"^([\d.]+),[^\n]*{e}", text, re.M).group(1)) for e in EVENTS]
                least = [min(a, b) for a, b in zip(new, least or new)]
            asked = traced([program], note)
            rows.setdefault(f"start {name}", {})[kind] = {"cost": least, "calls": asked, "size": os.path.getsize(program)}
    return rows


def in_words(counts):
    return " ".join(f"{n}{'' if c == 1 else f' x{c:g}'}" for n, c in sorted(counts.items(), key=lambda c: -c[1]))


def short(n):
    return f"{n:.1f}" if n < 100 else f"{n:.0f}" if n < 1e6 else f"{n / 1e6:.2f}M"


def main():
    p = argparse.ArgumentParser()
    p.add_argument("pattern", nargs="?", default="")
    p.add_argument("--rounds", type=int, default=5)
    p.add_argument("--dream", default=str(ROOT / "target/fastrel/dream"))
    p.add_argument("--folder", default="/tmp" if ON_FREEBSD else "/dev/shm")
    p.add_argument("--before", help="a program made of system.dream by an earlier compiler")
    options = p.parse_args()
    names = [n for n in REPS if re.search(options.pattern, n)]
    if options.before:
        KINDS.append("before")
    with tempfile.TemporaryDirectory(dir=options.folder) as folder, tempfile.TemporaryDirectory() as out:
        folder = f"{folder}/files"
        prepare(pathlib.Path(folder))
        build(out, options.dream)
        if options.before:
            shutil.copy(options.before, f"{out}/before")
            for name in START:
                if os.path.exists(f"{options.before}.{name}"):
                    shutil.copy(f"{options.before}.{name}", f"{out}/before.{name}")
        asked = trace(out, folder, names)
        found = measure(out, folder, names, options.rounds)
        begun = starts(out, KINDS, options.rounds) if re.search(options.pattern, "start empty start hello") else {}
    rows = {n: {k: {"cost": found[n][k], "calls": asked[k, n]} for k in found[n]} for n in names}
    rows.update(begun)
    ratio = lambda n: rows[n]["dream"]["cost"][3] / max(rows[n]["best"]["cost"][3], 0.1) if "best" in rows[n] else 0
    print(f"{'operation':<14}{'ns: dream':>10}{'before':>9}{'best C':>9}{'libc':>9}{'rust':>9}{'ratio':>7}{'user i.':>9}{'best C':>8}{'faults':>8}{'best C':>7}  system calls")
    for n in sorted(rows, key=ratio, reverse=True):
        r = rows[n]
        ns = lambda k: short(r[k]["cost"][3]) if k in r else "-"
        d, b = r["dream"], r.get("best", r["dream"])
        print(f"{n:<14}{ns('dream'):>10}{ns('before'):>9}{ns('best'):>9}{ns('libc'):>9}{ns('rust'):>9}{ratio(n):>7.2f}{short(d['cost'][0]):>9}{short(b['cost'][0]):>8}{d['cost'][2]:>8.1f}{b['cost'][2]:>7.1f}  {in_words(d['calls'])}")
        if "size" in d:
            sizes = " ".join(f"{k} {x['size']}" for k, x in r.items())
            print(f"{'':<99}bytes of the file: {sizes}")
        for k in KINDS[1:]:
            if k in r and r[k]["calls"] != d["calls"]:
                print(f"{'':<99}{k}: {in_words(r[k]['calls'])}")


if __name__ == "__main__":
    main()
