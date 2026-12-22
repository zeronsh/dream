import argparse, collections, concurrent.futures, json, os, pathlib, re, shutil, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
KINDS = ["dream", "best", "libc", "rust"]
EVENTS = ["instructions:u", "instructions:k", "page-faults", "duration_time"]
REPS = {
    "now": 300000, "time": 300000, "recent": 1000000, "random_16": 20000, "rand": 3000000, "env": 100000,
    "open_close": 20000, "stat": 30000, "stat_missing": 30000, "stat_open": 40000, "read_at_64": 40000, "read_blocks": 20,
    "load_small": 10000, "load_large": 4, "save_small": 10000, "save_large": 4, "copy_small": 5000, "copy_large": 4, "map_large": 20,
    "create_remove": 10000, "rename": 10000, "folder": 5000, "list": 100, "walk": 40, "read_lines": 8, "write_lines": 8,
    "print_lines": 500000, "error_lines": 40000, "run_true": 40, "start_true": 60, "capture_echo": 40,
    "parallel": 3000, "memory_1m": 200, "memory_64m": 4,
    "tcp_accept": 1500, "tcp_echo": 3000, "tcp_bulk": 1000, "udp_echo": 4000,
}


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
        [dream, "build", "--release", "--no-cache", "system.dream", "-o", f"{out}/dream"],
        ["gcc", "-O2", "-static", "-pthread", "best.c", "-o", f"{out}/best"],
        ["gcc", "-O2", "-pthread", "libc.c", "-o", f"{out}/libc"],
        ["rustc", "--edition", "2024", "-O", "system.rs", "-o", f"{out}/rust"],
    ]
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        for job, done in zip(jobs, pool.map(lambda j: subprocess.run(j, cwd=HERE, capture_output=True, text=True), jobs)):
            if done.returncode:
                sys.exit(f"{' '.join(job)}\n{done.stdout}{done.stderr}")


def quiet(command):
    done = subprocess.run(command, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    if done.returncode:
        sys.exit(f"{' '.join(command)} ended with {done.returncode}")


def counted(program, name, reps, folder, note):
    quiet(["perf", "stat", "-x,", "-o", note, "-e", ",".join(EVENTS), program, name, str(reps), folder])
    text = pathlib.Path(note).read_text()
    return [int(re.search(rf"^(\d+),[^\n]*{e}", text, re.M).group(1)) for e in EVENTS]


def calls(program, name, reps, folder, note):
    quiet(["strace", "-f", "-qq", "-o", note, program, name, str(reps), folder])
    lines = pathlib.Path(note).read_text().splitlines()
    return collections.Counter(m.group(1) for l in lines if (m := re.match(r"\d+ +(\w+)\(", l)))


def missing(kind, name):
    return kind == "rust" and name in ("recent", "rand", "map_large")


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


def in_words(counts):
    return " ".join(f"{n}{'' if c == 1 else f' x{c:g}'}" for n, c in sorted(counts.items(), key=lambda c: -c[1]))


def short(n):
    return f"{n:.1f}" if n < 100 else f"{n:.0f}" if n < 1e6 else f"{n / 1e6:.2f}M"


def main():
    p = argparse.ArgumentParser()
    p.add_argument("pattern", nargs="?", default="")
    p.add_argument("--rounds", type=int, default=5)
    p.add_argument("--dream", default=str(ROOT / "target/fastrel/dream"))
    p.add_argument("--folder", default="/dev/shm")
    p.add_argument("--save")
    p.add_argument("--against")
    options = p.parse_args()
    names = [n for n in REPS if re.search(options.pattern, n)]
    before = json.loads(pathlib.Path(options.against).read_text()) if options.against else {}
    with tempfile.TemporaryDirectory(dir=options.folder) as folder, tempfile.TemporaryDirectory() as out:
        folder = f"{folder}/files"
        prepare(pathlib.Path(folder))
        build(out, options.dream)
        asked = trace(out, folder, names)
        found = measure(out, folder, names, options.rounds)
    rows = {n: {k: {"cost": found[n][k], "calls": asked[k, n]} for k in found[n]} for n in names}
    if options.save:
        pathlib.Path(options.save).write_text(json.dumps(rows))
    ratio = lambda n: rows[n]["dream"]["cost"][3] / max(rows[n]["best"]["cost"][3], 0.1)
    print(f"{'operation':<14}{'ns: dream':>10}{'before':>9}{'best C':>9}{'libc':>9}{'rust':>9}{'ratio':>7}{'user i.':>9}{'best C':>8}{'faults':>8}{'best C':>7}  system calls")
    for n in sorted(names, key=ratio, reverse=True):
        r = rows[n]
        ns = lambda k: short(r[k]["cost"][3]) if k in r else "-"
        old = short(before[n]["dream"]["cost"][3]) if n in before else ""
        d, b = r["dream"], r["best"]
        print(f"{n:<14}{ns('dream'):>10}{old:>9}{ns('best'):>9}{ns('libc'):>9}{ns('rust'):>9}{ratio(n):>7.2f}{short(d['cost'][0]):>9}{short(b['cost'][0]):>8}{d['cost'][2]:>8.1f}{b['cost'][2]:>7.1f}  {in_words(d['calls'])}")
        for k in KINDS[1:]:
            if k in r and r[k]["calls"] != d["calls"]:
                print(f"{'':<99}{k}: {in_words(r[k]['calls'])}")


main()
