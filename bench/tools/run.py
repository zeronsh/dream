import argparse, collections, concurrent.futures, hashlib, json, os, pathlib, random, socket, statistics, subprocess, sys, time

import data
os.environ.setdefault("DREAM_VERIFY", "0")

HERE = pathlib.Path(__file__).resolve().parent
BENCH = HERE.parent
PLACE = pathlib.Path(os.environ.get("DREAM_TOOLS", pathlib.Path.home() / "tools-data"))
BUILT = PLACE / "built"
OUT = pathlib.Path("/dev/shm")
DREAM = os.environ.get("DREAM", str(BENCH.parent / "target/release/dream"))
WHO = ["dream", "clang", "gcc", "rust"]
YYJSON = "https://raw.githubusercontent.com/ibireme/yyjson/0.12.0/src/"
YYJSON_HASHES = {"yyjson.c": "ac2e9bbb2e2d9149d90878d40506a1d624fa0b33c979a11b61075c54782c6d6a", "yyjson.h": "175867c5493a5df648cec566717fa1c29aa2f6096f5f0cf1efad0b65e1f6d7b3"}
OLDER = "binary_trees crc32 dijkstra errors fannkuch hash_map json log_analyzer lru mandelbrot matmul nbody nqueens regexes sha256 sieve sort_ints sort_strings spectral_norm string_building word_count".split()
JOBS = {
    "orders": ("orders", ["{data}/orders.json", "{out}"], None),
    "any_json": ("any_json", ["{data}/orders.json", "{out}"], None),
    "words": ("words", ["{data}/prose.txt"], None),
    "names": ("names", [], None),
    "access": ("access", ["{data}/access.log"], None),
    "search": ("search", ["TODO_LATER", "{data}/tree"], None),
    "pack": ("pack", ["pack", "{data}/prose.txt", "{out}"], None),
    "unpack": ("pack", ["unpack", "{packed}", "{out}"], None),
    "hello": ("hello", [], None),
}
ON_ALL_CORES = {"search"}
LOOSE = {"any_json", "pack", "orders"}
SETTINGS = [("one_core", 1, 64, 1), ("many_open", 1, 1000, 1), ("three_cores", 3, 128, 1)]


def fetch():
    folder = PLACE / "yyjson"
    folder.mkdir(parents=True, exist_ok=True)
    for name, wanted in YYJSON_HASHES.items():
        path = folder / name
        if not path.exists():
            subprocess.run(["curl", "-sSfL", "-o", path, YYJSON + name], check=True)
        assert hashlib.sha256(path.read_bytes()).hexdigest() == wanted, f"{path} is not the file that was meant"
    return folder


def commands(cpu):
    yyjson = fetch()
    made = []
    sources = [(name, HERE, name) for name in dict.fromkeys(job[0] for job in JOBS.values())] + [("server", HERE / "server", "server")] + [(name, BENCH / "programs", name) for name in OLDER]
    for name, folder, stem in sources:
        made.append((name, "dream", [DREAM, "build", "-O", "--strip", "--no-cache", f"--cpu={cpu}", folder / f"{stem}.dream", "-o"], {}))
        source = folder / f"{stem}.c"
        more = [yyjson / "yyjson.c", f"-I{yyjson}"] if source.exists() and "yyjson.h" in source.read_text() else []
        for cc in ("clang", "gcc"):
            made.append((name, cc, [cc, "-O3", f"-march={cpu}", "-ffp-contract=off", "-w", "-s", source, *more, "-lz", "-lm", "-pthread", "-o"], {}))
        if folder == BENCH / "programs":
            made.append((name, "rust", ["rustc", "--edition=2024", "-Awarnings", "-Copt-level=3", "-Ccodegen-units=1", "-Clto=fat", f"-Ctarget-cpu={cpu}", "-Cstrip=symbols", "-Cpanic=abort", folder / f"{stem}.rs", "-o"], {}))
    return made


def build(o):
    BUILT.mkdir(parents=True, exist_ok=True)

    def one(job):
        name, who, command, env = job
        out = BUILT / f"{name}.{who}"
        if o.keep and who != "dream" and out.exists():
            return None
        out.unlink(missing_ok=True)
        done = subprocess.run([str(x) for x in [*command, out]], capture_output=True, text=True, env={**os.environ, **env}, cwd=BUILT)
        return f"{name} {who}: {done.stderr[-800:]}" if done.returncode else None

    with concurrent.futures.ThreadPoolExecutor(5) as pool:
        troubles = [t for t in pool.map(one, [c for c in commands(o.cpu) if c[1] in o.who]) if t]
    if troubles:
        sys.exit("\n".join(troubles))
    if "rust" in o.who:
        folder = PLACE / "cargo-built"
        subprocess.run(["cargo", "build", "--release", "--quiet", "--manifest-path", HERE / "Cargo.toml", "--target-dir", folder], check=True, env={**os.environ, "RUSTFLAGS": f"-Ctarget-cpu={o.cpu}"})
        for name in [*dict.fromkeys(job[0] for job in JOBS.values()), "server"]:
            (BUILT / f"{name}.rust").write_bytes((folder / "release" / name).read_bytes())
            (BUILT / f"{name}.rust").chmod(0o755)


def launcher():
    out, source = BUILT / "launcher", BENCH / "outside/spawn.c"
    if not out.exists() or out.stat().st_mtime < source.stat().st_mtime:
        subprocess.run(["cc", "-O2", "-static", source, "-o", out], check=True)
    return out


def once(start, name, who):
    program, args, _ = JOBS.get(name, (name, [], None))
    out, said = OUT / f"tools.{name}.{who}", OUT / f"tools.said.{name}.{who}"
    args = [a.format(data=PLACE, out=out, packed=PLACE / "prose.gz") for a in args]
    pinned = [] if name in ON_ALL_CORES else ["taskset", "-c", "7"]
    done = subprocess.run([str(x) for x in [*pinned, start, "/dev/null", said, BUILT / f"{program}.{who}", *args]], stderr=subprocess.PIPE)
    status, wall, cpu, peak = done.stderr.decode(errors="replace").rsplit("@ ", 1)[1].split()
    if int(status):
        raise RuntimeError(f"{name} of {who} ended with {status}")
    out.unlink(missing_ok=True)
    return float(wall) * 1000, float(cpu) * 1000, int(peak) / 1024, said.read_bytes()


def middle(values):
    return statistics.median(values)


def against(rows, name, rivals):
    rounds = rows[name]
    best = min(rivals, key=lambda w: middle([r[w] for r in rounds]))
    return best, middle([r["dream"] / r[best] for r in rounds])


def table(o, times, peaks):
    c = [w for w in ("clang", "gcc") if w in o.who]
    print(f"{'':<16} {'of C':>6} {'of Rust':>8} | {'ms':>8} {'C':>8} {'Rust':>8} | {'MB':>7} {'C':>7} {'Rust':>7} | {'kB':>5} {'C':>5} {'Rust':>5}")
    sums = collections.defaultdict(list)
    for name in times:
        who, of_c = against(times, name, c)
        _, of_rust = against(times, name, ["rust"])
        sums["C"].append(of_c), sums["Rust"].append(of_rust)
        ms = [middle([r[w] for r in times[name]]) for w in ("dream", who, "rust")]
        mb = [min(r[w] for r in peaks[name]) for w in ("dream", who, "rust")]
        program = JOBS.get(name, (name,))[0]
        kb = [(BUILT / f"{program}.{w}").stat().st_size / 1000 for w in ("dream", who, "rust")]
        print(f"{name:<16} {of_c:>6.2f} {of_rust:>8.2f} | {ms[0]:>8.1f} {ms[1]:>8.1f} {ms[2]:>8.1f} | {mb[0]:>7.1f} {mb[1]:>7.1f} {mb[2]:>7.1f} | {kb[0]:>5.0f} {kb[1]:>5.0f} {kb[2]:>5.0f}  {who}")
    for who, ratios in sums.items():
        print(f"mean of {who}: {statistics.geometric_mean(ratios):.3f}")


def programs(o, names):
    start = launcher()
    data.make(PLACE, ["orders.json", "prose.txt", "access.log", "tree"])
    if not (PLACE / "prose.gz").exists():
        subprocess.run("gzip -6 -c prose.txt > prose.gz", shell=True, check=True, cwd=PLACE)
    times, peaks, said = collections.defaultdict(list), collections.defaultdict(list), {}
    for r in range(o.rounds):
        for name in random.sample(names, len(names)):
            found = {w: once(start, name, w) for w in random.sample(o.who, len(o.who))}
            at = 1 if o.cpu_time else 0
            times[name].append({w: v[at] for w, v in found.items()})
            peaks[name].append({w: v[2] for w, v in found.items()})
            if name not in said:
                said[name] = found
    for name, found in said.items():
        words = {w: v[3] for w, v in found.items()}
        if len(set(words.values())) > 1 and name not in LOOSE | {"regexes", "errors"}:
            print(f"{name}: the answers differ: { {w: t[:60] for w, t in words.items()} }")
    table(o, {n: times[n] for n in names if n in times}, peaks)


def servers(o):
    load = BUILT / "load"
    if not load.exists():
        subprocess.run(["cc", "-O2", "-pthread", BENCH / "net/load.c", "-o", load, "-lssl", "-lcrypto"], check=True)
    port = random.randrange(20000, 40000)
    for name, cores, connections, together in SETTINGS:
        rounds, running = [], {}
        for who in o.who:
            port += 1
            cpus = "0" if cores == 1 else f"0-{cores - 1}"
            process = subprocess.Popen(["taskset", "-c", cpus, BUILT / f"server.{who}", str(port), str(cores)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            for _ in range(300):
                try:
                    socket.create_connection(("127.0.0.1", port)).close()
                    break
                except OSError:
                    time.sleep(0.01)
            running[who] = (process, port)
        try:
            for r in range(max(o.rounds, 5)):
                found = {}
                for who in random.sample(o.who, len(o.who)):
                    job = [load, "-p", running[who][1], "-c", connections, "-t", 4, "-C", cores, "-d", o.seconds, "-P", together, "-u", "/users/17"]
                    done = subprocess.run([str(x) for x in job], capture_output=True, text=True, timeout=30)
                    if done.returncode:
                        raise RuntimeError(f"{who}: {done.stderr}")
                    found[who] = json.loads(done.stdout)
                rounds.append(found)
            for who, (process, _) in running.items():
                with open(f"/proc/{process.pid}/status") as f:
                    peak = next(int(line.split()[1]) for line in f if line.startswith("VmHWM")) / 1024
                rate, late = (middle([r[who][k] for r in rounds]) for k in ("rate", "p99"))
                gain = middle([r["dream"]["rate"] / r[who]["rate"] for r in rounds])
                print(f"server {name:<12} {who:<6} {rate:>10.0f} answers/s  slowest 1 % {late:>8.0f} us  {peak:>6.1f} MB  Dream's rate / this {gain:.2f}")
        finally:
            for process, _ in running.values():
                process.kill()
                process.wait()


def main():
    p = argparse.ArgumentParser()
    p.add_argument("names", nargs="*", help="programs, or `server`")
    p.add_argument("--cpu", default="x86-64-v3")
    p.add_argument("--rounds", type=int, default=5)
    p.add_argument("--who", default=",".join(WHO))
    p.add_argument("--keep", action="store_true", help="build only what is of Dream again")
    p.add_argument("--no-build", action="store_true")
    p.add_argument("--cpu-time", action="store_true", help="processor time in place of the clock")
    p.add_argument("--seconds", default="1")
    o = p.parse_args()
    o.who = o.who.split(",")
    if not o.no_build:
        build(o)
    names = [n for n in o.names if n != "server"] or ([] if o.names else [*JOBS, *OLDER])
    if names:
        programs(o, names)
    if not o.names or "server" in o.names:
        servers(o)


if __name__ == "__main__":
    sys.exit(main())
