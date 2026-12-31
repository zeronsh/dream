import collections, concurrent.futures, os, pathlib, random, re, shutil, subprocess, sys, tempfile, time
os.environ.setdefault("DREAM_VERIFY", "1")
os.environ.setdefault("DREAM_CLOSES", "never")

HERE = pathlib.Path(__file__).resolve().parent / "large"
OVER = ["over " + k for k in "heap heaps arenas shared sharedheaps sharedarenas together arenatogether apart handed sent growing".split()]
WIDE = [way + k for way in ("over ", "plain ") for k in "wideheap wideheaps wideshared wideshareds widearenas widesharedarena widesharedarenas widetogether widearenatogether wideapart widepassed widearenaspassed".split()]
LONG = set(OVER + WIDE)
PREPARES = ["        for turn in 0..steps {\n", "                for s in 0..steps * 4 {\n", "    for _ in 0..steps * 20 {\n"]
MORE = {
    "prepared": ("ready ", "if r.below(12) == 0 { Alloc.prepare(r.amount(bytes)) }"),
    "resting": ("resting ", "if r.below(5) == 0 { give_back_idle() } else if r.below(400) == 0 { rested() }"),
}
RESTS = """use std.alloc.give_back_idle
use std.time.millis
fn rested() {
    provide Clock = os.OsClock {}
    Clock.pause(millis(1100))
}
"""
READY, RESTING = ([start + k for k in "heap arena shared sharedarena together apart handed heavy sharedheavy".split()] for start, _ in MORE.values())
WITH_THREADS = {k for k in [*LONG, *READY, *RESTING] if re.search("together|apart|handed|sent|growing|passed", k)} | {"cores resting"}
STARTS = {"large": None, "without_cores": "plain ", "on_cores": "cores ", **{name: start for name, (start, _) in MORE.items()}}
KINDS = [k for k in os.environ["KINDS"].split(",") for k in {"over": OVER, "wide": WIDE, "ready": READY, "resting": RESTING, "cores": ["cores resting"]}.get(k, [k])] if os.environ.get("KINDS") else ["heap"] * 4 + ["arena"] * 2 + ["shared"] * 2 + ["sharedarena"] * 2 + ["together"] * 3 + ["apart"] * 2 + ["handed", "sent", "pools", "heavy", "sharedheavy"] + OVER + WIDE[::4]
SIZES = [s for s in [(300_000, 400, 4), (3_000_000, 300, 4), (30_000_000, 150, 4), (120_000_000, 60, 3), (400_000_000, 30, 1)] if s[0] >= int(os.environ.get("SMALLEST") or 0)]
MODES = {"-O": 1, "--release": 1, "--small": 1, "--debug": 0.3, "arm": 0.15}
KEPT_WITH_DEBUG = 200_000
LARGEST = int(os.environ.get("LARGEST") or 1 << 40)
MOST_MEMORY = int(os.environ.get("MOST_MEMORY") or 3 << 30)
MOST_WORK, TICKS = 3600, os.sysconf("SC_CLK_TCK")


def finished(command, folder):
    with open(folder / "said", "wb") as said:
        run = subprocess.Popen(command, cwd=folder, stdout=said, stderr=said, start_new_session=True)
        most, used, asleep = 0, 0, time.time() + 120
        while run.poll() is None:
            time.sleep(0.02)
            try:
                most = max(most, int(pathlib.Path(f"/proc/{run.pid}/statm").read_text().split()[1]) * 4096)
                worked = sum(map(int, pathlib.Path(f"/proc/{run.pid}/stat").read_text().rpartition(")")[2].split()[11:13])) / TICKS
            except (OSError, IndexError):
                continue
            if worked > used:
                used, asleep = worked, time.time() + 120
            if most > MOST_MEMORY or used > MOST_WORK or time.time() > asleep:
                run.kill()
                run.wait()
                return "too much memory" if most > MOST_MEMORY else "no end", "", most
    return run.returncode, (folder / "said").read_text(errors="replace"), most


def built(dream, mode, home, name="large"):
    way = ["-O", "--target=aarch64-linux"] if mode == "arm" else [mode]
    out, source = home / f"{name}{mode}", home / f"source{name}{mode}"
    shutil.copytree(HERE, source)
    if name in MORE:
        text = (source / "large.dream").read_text()
        for loop in PREPARES:
            assert text.count(loop) == 1, loop
            text = text.replace(loop, f"{loop}        {MORE[name][1]}\n")
        (source / f"{name}.dream").write_text(RESTS + text if name == "resting" else text)
    done = subprocess.run([dream, "build", *way, "--no-cache", "--accept-assume", "-o", str(out), str(source / f"{name}.dream")], capture_output=True, text=True, env={**os.environ, "DREAM_DIAGNOSTICS": "text"})
    if done.returncode:
        sys.exit(f"{name}.dream does not compile with {mode}\n{done.stderr[-3000:]}")
    return out


def grows(kind, mode, rounds):
    parts = [sorted(rounds[i:i + 9]) for i in (9, 18, 27)]
    room = 2048 + 0.08 * parts[1][4] if kind in WITH_THREADS else 64
    most, middle, least = ((parts[2][i] - parts[1][i], parts[1][i] - parts[0][i]) for i in (8, 4, 0))
    return middle[0] > room and middle[1] > room / 2 and min(most[0], least[0]) > room / 2 and parts[2][8] > (KEPT_WITH_DEBUG if mode == "--debug" else 0)


def over(command, folder, kind, mode):
    at_first = 0
    for times in (1, 4, 16) if kind in WIDE else (1, 10, 40, 200):
        code, said, most = finished([*command, str(times)], folder)
        rounds = [int(n) for n in said.split()[2:]]
        if code or not said.startswith("right") or len(rounds) != 36:
            return code, said, most, rounds
        second, last = (sorted(rounds[i:i + 9])[4] for i in (9, 27))
        if kind in WITH_THREADS and kind not in WIDE and at_first and last > max(3 * at_first + 8192, KEPT_WITH_DEBUG if mode == "--debug" else 0):
            break
        at_first = at_first or last
        still = last > 2048 + 1.15 * second if kind in WIDE else max(rounds[27:]) - max(rounds[18:27]) > (512 if kind in WITH_THREADS else 32)
        if not still or os.environ.get("DREAM_CLOSES") == "always" or times > 1 and not grows(kind, mode, rounds):
            return code, said, most, rounds
    return "memory grows without end", said, most, rounds


def ran(program, mode, seed, home):
    r = random.Random(seed)
    kind = r.choice([k for k in KINDS if mode != "arm" or k not in WITH_THREADS] or KINDS)
    bytes, steps, _ = r.choices(SIZES, [s[2] for s in SIZES])[0]
    bytes, steps = min(bytes, LARGEST), max(8, int(steps * MODES[mode]))
    if "peak" in kind:
        bytes = 200_000_000
    if "heavy" in kind:
        bytes, steps = 30_000_000, int(50 * MODES[mode])
    if kind in LONG:
        bytes, steps = min(bytes, 10_000_000), min(steps, [60, 12, 15, 4][2 * (mode == "--debug") + (kind in WIDE)])
    if "cores" in kind:
        steps = min(steps, 120)
    start = next((s for s in STARTS.values() if s and kind.startswith(s)), None)
    program = program[start]
    folder = home / str(seed)
    folder.mkdir()
    command = [*(["qemu-aarch64"] if mode == "arm" else []), str(program), kind.removeprefix("ready ").removeprefix("resting "), str(seed), str(steps), str(bytes)]
    if kind in LONG:
        code, said, most, rounds = over(command, folder, kind, mode)
    else:
        code, said, most = finished(command, folder)
    shutil.rmtree(folder)
    numbers = [int(n) for n in re.findall(r"(?:held|resident|emptied|ended) (\d+)", said)]
    if "peak" in kind:
        numbers = [1024 * n for n in map(int, re.findall(r"(?:held|top|emptied|later) (\d+)", said))]
        if os.environ.get("SHOW"):
            print(f"{kind} {seed}: {said.strip()}", flush=True)
    if kind in LONG:
        numbers = [0, 0, max(rounds, default=0), rounds[-1] if rounds else 0]
    return code == 0 and said.startswith("right"), f"{mode} {kind} {seed} {steps} {bytes}", kind, bytes, numbers, f"{code}: {said.strip()[-300:]}"


def main():
    if len(sys.argv) < 2:
        sys.exit("usage: large.py COMPILER [SECONDS] [SEED], with MODES=-O,--small,--debug,arm JOBS=COUNT PROGRAMS=COUNT KINDS=peak,sharedpeak,over,wide,ready,resting,cores,.. SHOW=1")
    dream = str(pathlib.Path(sys.argv[1]).resolve())
    seconds, seed = float(sys.argv[2]) if len(sys.argv) > 2 else 60, int(sys.argv[3]) if len(sys.argv) > 3 else random.randrange(1 << 30)
    home = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-large-"))
    home.mkdir(parents=True, exist_ok=True)
    modes = (os.environ.get("MODES") or "-O,--small,--debug").split(",")
    jobs, count = int(os.environ.get("JOBS") or 4), int(os.environ.get("PROGRAMS") or 1 << 60)
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        makes = [(m, name) for m in modes for name, start in STARTS.items() if not start or any(k.startswith(start) for k in KINDS)]
        made = dict(zip(makes, pool.map(lambda x: built(dream, x[0], home, x[1]), makes)))
        programs = {m: {start: made.get((m, name)) for name, start in STARTS.items()} for m in modes}
        until, at, right, wrong, kept, waiting = time.time() + seconds, seed, collections.Counter(), 0, collections.defaultdict(list), set()
        while waiting or time.time() < until and at < seed + count:
            while len(waiting) < jobs and time.time() < until and at < seed + count:
                mode = modes[at % len(modes)]
                waiting.add(pool.submit(ran, programs[mode], mode, at, home))
                at += 1
            done, waiting = concurrent.futures.wait(waiting, return_when=concurrent.futures.FIRST_COMPLETED)
            for x in done:
                is_right, name, kind, bytes, numbers, said = x.result()
                right[kind] += is_right
                wrong += not is_right
                if is_right:
                    kept[kind, bytes].append((*numbers, name))
                else:
                    print(f"WRONG {name}: {said}", flush=True)
    shutil.rmtree(home, ignore_errors=True)
    for (kind, bytes), all in sorted(kept.items()):
        if os.environ.get("SHOW"):
            print(f"{kind} {bytes}: {len(all)} runs, most held {max(n[0] for n in all) // 1024} MB, emptied {max(n[2] for n in all) // 1024} MB ({max(all, key=lambda n: n[2])[4]}), ended {max(n[3] for n in all) // 1024} MB ({max(all, key=lambda n: n[3])[4]})")
    print(f"seed {seed}: {sum(right.values())} right, {wrong} WRONG; " + ", ".join(f"{k} {n}" for k, n in right.most_common()))
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
